/-
The limit of the terms of the Kontsevich integral of the hierarchical plats of a braid word.
-/
import Canon.Lemmas.Kontsevich.Plat.ClosingMap
import Canon.Lemmas.Kontsevich.Plat.HierBraidSlab
import Canon.Lemmas.Kontsevich.Plat.HierCaps
import Canon.Lemmas.Kontsevich.Plat.TermLimitBraid

/-!
# The terms of the hierarchical plats converge to the plat closure of the word

Let `W` be a plat word on `2 * n` strands.  As the scale `ε` tends to `0⁺`, the term of degree
`m` of the Kontsevich integral of the picture of the hierarchical plat datum
`Kontsevich.Plat.hierDatum W ε` converges, against every linear functional, to the term of
degree `m` of the plat closure `StrandChord.Plat.comb` of the word for the
Knizhnik–Zamolodchikov associator (`Kontsevich.Plat.tendsto_term`).

The proof assembles the pieces of the analysis of the hierarchical plats:

* the caps and the cups drop out in the limit (`Kontsevich.Plat.tendsto_term_of_isMorseLike`
  with `Kontsevich.Plat.mem_negligible_aboveCoeff_hier` and
  `Kontsevich.Plat.mem_negligible_belowCoeff_hier`);
* the holonomy of the braid between the heights `-1` and `1` is, up to a negligible family, the
  braid representation of the associator between two regularising factors
  (`Kontsevich.Plat.asympEq_dilate_holBetween_hierFamily`);
* the closing map of the pictures is the closing map of the plat
  (`Kontsevich.Plat.Datum.kappa_picture_pull`), which removes the regularising factors
  (`Kontsevich.Plat.tendsto_kappa_holBetween_comb`).
-/

open Filter Topology StrandChord KZAssociator Braid ChordDiagram

noncomputable section

namespace Kontsevich

namespace Plat

open LinkInvariance Invariance

variable {n k : ℕ}

/-- **The limit of the terms of the hierarchical plats.**  For a plat word `W` with base pairs
`f` and component map `g`, every linear functional of the term of degree `m` of the Kontsevich
integral of the picture of the hierarchical plat of `W` at the scale `ε` converges, as `ε` tends
to `0⁺`, to its value at the term of degree `m` of the plat closure of `W` for the
Knizhnik–Zamolodchikov associator. -/
theorem tendsto_term (hΦ : IsAssociator ℂ kzAssociator) {W : List (Fin (2 * n - 1) × Bool)}
    (hW : IsPlatWord W) {f : Fin k → Fin n} {g : Fin n → Fin k}
    (hf : IsBase (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) f g)
    (m : ℕ) (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ) :
    Tendsto (fun ε => ℓ (((hierDatum W ε).picture f g).term m)) (𝓝[>] 0)
      (𝓝 (ℓ ((StrandChord.Plat.comb hΦ W f) m).1)) := by
  have hA := asympEq_dilate_holBetween_hierFamily hΦ hW f g
  exact tendsto_term_of_isMorseLike ((hierFamily W).picture f g) (by norm_num : (-1 : ℝ) ≤ 1)
    (eventually_isMorseLike_hierFamily hW hf) (mem_negligible_aboveCoeff_hier hW hf)
    (mem_negligible_belowCoeff_hier hW hf)
    (isTempered_holBetween_of_asympEq_regularised ((hierFamily W).picture f g) _ _ _
      log_mem_tempered hA) m ℓ
    (tendsto_kappa_holBetween_comb ((hierFamily W).picture f g) hΦ W f _
      (fun y => Datum.kappa_picture_pull ℂ (hierDatum W 0) hW hf y) hA m ℓ)

end Plat

end Kontsevich

end
