module

public import FormalConjecturesProofs.GreensOpenProblems.Green22LowerNine
public import FormalConjecturesProofs.ErdosProblems.Erdos1127
public import FormalConjecturesProofs.WrittenOnTheWallII.GraphConjecture255Sharp
public import FormalConjecturesProofs.ErdosProblems.Erdos762Steiner
public import FormalConjecturesProofs.WrittenOnTheWallII.GraphConjecture401a
public import FormalConjecturesProofs.ErdosProblems.Erdos214
public import FormalConjecturesProofs.ErdosProblems.Erdos1100Tenenbaum
public import FormalConjecturesProofs.ErdosProblems.Erdos860SelfridgeLower

/-!
# Solution

Re-exports the proof modules. Each of the nine theorems named in `comparator.json` is proved
in the module listed next to it, which also defines (verbatim, under the same names) every
definition that `Challenge.lean` states it with:

- `Green22.green_22.variants.lower_nine`: `GreensOpenProblems.Green22LowerNine`
- `Erdos1127.erdos_1127.variants.erdos_hajnal`: `ErdosProblems.Erdos1127`
- `WrittenOnTheWallII.GraphConjecture255.conjecture255.variants.fixed_total_domination_sharp`:
  `WrittenOnTheWallII.GraphConjecture255Sharp`
- `Erdos762.erdos_762.variants.steiner`: `ErdosProblems.Erdos762Steiner`
- `WrittenOnTheWallII.GraphConjecture401a.conjecture401a`: `WrittenOnTheWallII.GraphConjecture401a`
- `Erdos214.erdos_214.variants.egmrss` and `Erdos214.erdos_214.variants.juhasz_twelve_points`:
  `ErdosProblems.Erdos214`
- `Erdos1100.erdos_1100.variants.erdos_tenenbaum_g`: `ErdosProblems.Erdos1100Tenenbaum`
- `Erdos860.erdos_860.variants.erdos_selfridge_lower`: `ErdosProblems.Erdos860SelfridgeLower`
-/
