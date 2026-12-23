import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Simplices around the origin

In a normed space of dimension `n + 1` let `n + 2` points span the space, and let some combination
of them with positive coefficients vanish. Then they are the vertices of a simplex that contains the
origin in its interior.

## Main results

* `Manifold.Surrounds.affineBasis`: the points as an affine basis.
* `Manifold.Surrounds.zero_mem_interior`: the origin is an interior point of the simplex.
-/

open Set

namespace Manifold.Surrounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {v : Fin (n + 2) → E}
  (hv : Surrounds v)
include hv

/-- The origin is a mean of the points with positive weights. -/
theorem exists_affineCombination_eq_zero : ∃ w : Fin (n + 2) → ℝ, (∀ i, 0 < w i) ∧
    ∑ i, w i = 1 ∧ Finset.univ.affineCombination ℝ v w = 0 := by
  obtain ⟨γ, hγ, h⟩ := hv.exists_pos
  have hs : 0 < ∑ i, γ i := Finset.sum_pos (fun i _ => hγ i) Finset.univ_nonempty
  have h1 : ∑ i, γ i / ∑ j, γ j = 1 := by rw [← Finset.sum_div, div_self hs.ne']
  refine ⟨fun i => γ i / ∑ j, γ j, fun i => div_pos (hγ i) hs, h1, ?_⟩
  rw [Finset.univ.affineCombination_eq_linear_combination _ _ h1]
  simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, h, smul_zero]

/-- The affine span of the points is the whole space. -/
theorem affineSpan_eq_top : affineSpan ℝ (range v) = ⊤ := by
  obtain ⟨w, -, h1, h⟩ := hv.exists_affineCombination_eq_zero
  rw [← affineSpan_insert_eq_affineSpan ℝ (h ▸ affineCombination_mem_affineSpan h1 v)]
  refine SetLike.coe_injective ?_
  rw [affineSpan_insert_zero, hv.span_eq_top]
  rfl

/-- The points that surround the origin, as an affine basis. -/
@[simps]
def affineBasis (hE : Module.finrank ℝ E = n + 1) : AffineBasis (Fin (n + 2)) ℝ E where
  toFun := v
  ind' := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (n := n + 1) (by simp),
      ← direction_affineSpan, hv.affineSpan_eq_top, AffineSubspace.direction_top, finrank_top, hE]
  tot' := hv.affineSpan_eq_top

/-- The origin is an interior point of the simplex with the given vertices. -/
theorem zero_mem_interior (hE : Module.finrank ℝ E = n + 1) :
    (0 : E) ∈ interior (convexHull ℝ (range (hv.affineBasis hE))) := by
  obtain ⟨w, hw, h1, h⟩ := hv.exists_affineCombination_eq_zero
  have := Module.finite_of_finrank_eq_succ hE
  rw [AffineBasis.interior_convexHull]
  intro i
  have h2 := (hv.affineBasis hE).coord_apply_combination_of_mem (Finset.mem_univ i) h1
  exact (hw i).trans_eq (h2.symm.trans (congrArg ((hv.affineBasis hE).coord i) h))

end Manifold.Surrounds
