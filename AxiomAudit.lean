module

public import Solution

/-!
# Axiom audit

Prints the axioms used by each of the twelve compared theorems. Building this module
(`lake build AxiomAudit`) shows the output; every theorem should report exactly
`[propext, Classical.choice, Quot.sound]` (or a subset).
-/

#print axioms Green22.green_22.variants.lower_nine
#print axioms Erdos1127.erdos_1127.variants.erdos_hajnal
#print axioms Erdos590.erdos_590.variants.ge_three_false
#print axioms Erdos877.erdos_877.variants.cameron_erdos
#print axioms WrittenOnTheWallII.GraphConjecture255.conjecture255.variants.fixed_total_domination_sharp
#print axioms Erdos762.erdos_762.variants.steiner
#print axioms WrittenOnTheWallII.GraphConjecture401a.conjecture401a
#print axioms Erdos214.erdos_214.variants.egmrss
#print axioms Erdos214.erdos_214.variants.juhasz_twelve_points
#print axioms Erdos1100.erdos_1100.variants.erdos_tenenbaum_g
#print axioms Erdos860.erdos_860.variants.erdos_selfridge_lower
#print axioms Erdos1041.exists_connected_component_contains_two_roots
