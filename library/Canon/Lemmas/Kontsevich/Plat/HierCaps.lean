/-
The caps and cups of the hierarchical family of a plat word are negligible.
-/
import Canon.Lemmas.Kontsevich.Plat.DatumCaps
import Canon.Lemmas.Kontsevich.Plat.HierFamily

/-!
# The caps and cups of the hierarchical family are negligible

For the family `F` of the link pictures of the hierarchical plat data of a plat word, a nonempty
word of pairs of edges that has a completion without isolated chord has a negligible iterated
integral over the heights above `1`, and likewise over the heights below `-1`.  These are the
hypotheses on the caps and the cups of `Kontsevich.Plat.tendsto_term_of_tendsto_kappa_holBetween`
for this family, with the levels `1` and `-1`.

## Main results

* `Kontsevich.Plat.mem_negligible_aboveCoeff_hier`: the caps.
* `Kontsevich.Plat.mem_negligible_belowCoeff_hier`: the cups.
-/

open KZAssociator ChordDiagram

noncomputable section

namespace Kontsevich

namespace Plat

open Braid LinkInvariance Invariance

variable {n k : ℕ}

/-- **The caps of the hierarchical family are negligible.**  In the family of the pictures of
the hierarchical plats of a plat word, the iterated integral over the heights above `1` of a
nonempty word of pairs of edges with a completion without isolated chord is a negligible
function of the scale. -/
theorem mem_negligible_aboveCoeff_hier {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W)
    {f : Fin k → Fin n} {g : Fin n → Fin k} (hf : IsBase (hierFamily W).τ f g)
    (v x : List (Fin ((hierFamily W).picture f g).c × Fin ((hierFamily W).picture f g).c))
    (hv : v ≠ []) (hl : ∀ q ∈ v ++ x, q.1 < q.2)
    (hD : ¬ (wordDiagram ((hierFamily W).picture f g).up ((hierFamily W).picture f g).comp
      ((hierFamily W).picture f g).rank (v ++ x).get).HasIsolatedChord) :
    (fun ε => aboveCoeff (((hierFamily W).picture f g).pic ε).toPicture 1 v) ∈ negligible :=
  mem_negligible_aboveCoeff_hierDatum hW hf v x hv (fun q hq => (hl q hq).ne) hD

/-- **The cups of the hierarchical family are negligible.**  In the family of the pictures of
the hierarchical plats of a plat word, the iterated integral over the heights below `-1` of a
nonempty word of pairs of edges with a completion without isolated chord is a negligible
function of the scale. -/
theorem mem_negligible_belowCoeff_hier {W : List (Fin (2 * n - 1) × Bool)} (hW : IsPlatWord W)
    {f : Fin k → Fin n} {g : Fin n → Fin k} (hf : IsBase (hierFamily W).τ f g)
    (x y : List (Fin ((hierFamily W).picture f g).c × Fin ((hierFamily W).picture f g).c))
    (hy : y ≠ []) (hl : ∀ q ∈ x ++ y, q.1 < q.2)
    (hD : ¬ (wordDiagram ((hierFamily W).picture f g).up ((hierFamily W).picture f g).comp
      ((hierFamily W).picture f g).rank (x ++ y).get).HasIsolatedChord) :
    (fun ε => belowCoeff (((hierFamily W).picture f g).pic ε).toPicture (-1) y) ∈ negligible :=
  mem_negligible_belowCoeff_hierDatum hW hf x y hy (fun q hq => (hl q hq).ne) hD

end Plat

end Kontsevich

end
