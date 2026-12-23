import Canon.Lemmas.HigherFusion.Ribbon.Regions.Basic
import Canon.Lemmas.HigherFusion.Ribbon.RowPairs

/-!
# Constructible bundles without framings

A framed map of regions is a link map, which describes a constructible bundle over the 1-simplex,
with a homotopy of frames.  The adjoint of the derivative of a link map is injective on the tangent
space of the stratum of the image, and joined there to every right inverse of the derivative by a
segment of injections.

## Main definitions

* `HigherFusion.Region.tangentSpace K y`: the tangent space of the stratum of `y`.
* `HigherFusion.Region.IsLinkMap`: the conditions on a link map.
* `HigherFusion.Region.IsFrameHomotopy`: the conditions on a homotopy of frames.

## Main results

* `HigherFusion.Region.isFramedMap_iff`
* `HigherFusion.Region.IsLinkMap.eq_zero_of_combination`
-/

open Set
open scoped ContDiff Matrix unitInterval

noncomputable section

namespace HigherFusion.Region

variable {P : ParameterSpace}

/-- The tangent space of the stratum of a point: the horizontal plane at a wall, else `ℝ³`. -/
def tangentSpace (K : Region P) (y : P.Space) : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {v | y ∈ K.wall → v 2 = 0}
  add_mem' hv hw h := by simp [hv h, hw h]
  zero_mem' _ := rfl
  smul_mem' c v hv h := by simp [hv h]

/-- The conditions on the open part `U` and the map `ψ`, with its derivative `D`, of a constructible
bundle over the 1-simplex from `K` to `R` without a framing: those of
`HigherFusion.Region.IsFramedMap` that do not speak of the homotopy of frames.  That `D` does not
reverse the orientation follows from a lift where `R` is three-dimensional and the walls of `K` are
thin (`HigherFusion.Region.IsTangentLift.zero_le_det`). -/
structure IsLinkMap (R K : Region P) (U : Set P.Space) (ψ : P.Space → Fin 3 → ℝ)
    (D : P.Space → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  exists_isOpen : ∃ O, IsOpen O ∧ U = O ∩ R.space
  eq_zero : ∀ x ∉ U, ψ x = 0 ∧ D x = 0
  mapsTo : ∀ x ∈ U, (ψ x, x.2) ∈ K.space
  contDiffOn : ContDiffOn ℝ ∞ (fun v => ψ (P.point v)) (P.point ⁻¹' U)
  continuousOn : ContinuousOn D U
  hasFDerivWithinAt : ∀ x ∈ U, HasFDerivWithinAt (fun y => ψ (y, x.2))
    (Matrix.toLin' (D x)).toContinuousLinearMap {y | (y, x.2) ∈ R.space} x.1
  det_nonneg : ∀ x ∈ U, 0 ≤ (D x).det
  submersion : ∀ x ∈ U, ∀ w : Fin 3 → ℝ, ∃ v, (D x *ᵥ v) 0 = w 0 ∧ (D x *ᵥ v) 1 = w 1
  singular : ∀ x ∈ U, (D x).det = 0 → (ψ x, x.2) ∈ K.wall ∧ ∀ v, (D x *ᵥ v) 2 = 0
  cut : ∀ x ∈ U, x ∈ R.wall → (ψ x, x.2) ∈ K.wall ∧
    (∀ v, v 2 = 0 → (D x *ᵥ v) 2 = 0) ∧
      ∀ w : Fin 3 → ℝ, ∃ v, v 2 = 0 ∧ (D x *ᵥ v) 0 = w 0 ∧ (D x *ᵥ v) 1 = w 1
  bounded : ∀ L ⊆ R.box, IsCompact L → ∃ L' ⊆ K.box, IsCompact L' ∧
    ∀ x ∈ U, x ∈ L → (ψ x, x.2) ∈ L'
  proper : ∀ L ⊆ R.box, IsCompact L → ∀ W ⊆ K.space, IsCompact W →
    IsCompact {x ∈ U | x ∈ L ∧ (ψ x, x.2) ∈ W}

/-- The conditions on a homotopy of frames on the set `U` that starts at `D`: a continuous family of
paths of matrices from `D` to `1`, of positive determinant after time zero, and zero outside `U`. -/
structure IsFrameHomotopy (U : Set P.Space) (D : P.Space → Matrix (Fin 3) (Fin 3) ℝ)
    (F : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  eq_zero : ∀ x ∉ U, F x = 0
  continuousOn : ContinuousOn (fun z : P.Space × I => F z.1 z.2) (U ×ˢ univ)
  zero : ∀ x ∈ U, F x 0 = D x
  det_pos : ∀ x ∈ U, ∀ t, 0 < t → 0 < (F x t).det
  one : ∀ x ∈ U, F x 1 = 1

variable {R K : Region P} {U : Set P.Space} {ψ : P.Space → Fin 3 → ℝ}
  {D : P.Space → Matrix (Fin 3) (Fin 3) ℝ} {F L : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ}

/-- A framed map is a link map with a homotopy of frames. -/
theorem isFramedMap_iff :
    IsFramedMap R K U ψ F ↔ IsLinkMap R K U ψ (F · 0) ∧ IsFrameHomotopy U (F · 0) F := by
  constructor
  · intro h
    refine ⟨⟨h.exists_isOpen, fun x hx => ⟨(h.eq_zero x hx).1, congrFun (h.eq_zero x hx).2 0⟩,
      h.mapsTo, h.contDiffOn, ?_, h.hasFDerivWithinAt, ?_, h.submersion, h.singular, h.cut,
      h.bounded, h.proper⟩, fun x hx => (h.eq_zero x hx).2, h.continuousOn, fun _ _ => rfl,
      h.det_pos, h.frame_one⟩
    · exact h.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx => ⟨hx, mem_univ _⟩
    · intro x hx
      have hc : Continuous (F x) := by
        rw [← continuousOn_univ]
        exact h.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht => ⟨hx, ht⟩
      have h0 : (0 : I) ∈ closure (Ioi 0) := by
        rw [closure_Ioi' ⟨1, zero_lt_one⟩]
        exact mem_Ici.2 le_rfl
      exact (isClosed_Ici.preimage hc.matrix_det).closure_subset_iff.2
        (fun t ht => (h.det_pos x hx t ht).le) h0
  · rintro ⟨h, h'⟩
    exact ⟨h.exists_isOpen, fun x hx => ⟨(h.eq_zero x hx).1, h'.eq_zero x hx⟩, h.mapsTo,
      h.contDiffOn, h'.continuousOn, h.hasFDerivWithinAt, h'.det_pos, h'.one, h.submersion,
      h.singular, h.cut, h.bounded, h.proper⟩

/-- The adjoint of the derivative is injective on the tangent space of the stratum. -/
theorem IsLinkMap.eq_zero_of_vecMul (h : IsLinkMap R K U ψ D) {x : P.Space} (hx : x ∈ U)
    {v : Fin 3 → ℝ} (hv : v ∈ K.tangentSpace (ψ x, x.2)) (h0 : v ᵥ* D x = 0) : v = 0 := by
  by_cases hd : (D x).det = 0
  · have hv2 := hv (h.singular x hx hd).1
    obtain ⟨w, hw0, hw1⟩ := h.submersion x hx v
    have h1 : v ⬝ᵥ (D x *ᵥ w) = 0 := by rw [Matrix.dotProduct_mulVec, h0, zero_dotProduct]
    rw [dotProduct, Fin.sum_univ_three, hw0, hw1, hv2, zero_mul, add_zero] at h1
    have h2 := (add_eq_zero_iff_of_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).1 h1
    ext i
    fin_cases i
    exacts [mul_self_eq_zero.1 h2.1, mul_self_eq_zero.1 h2.2, hv2]
  · exact (Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (Ne.isUnit hd))) (h0.trans (Matrix.zero_vecMul _).symm)

/-- **On the tangent space of the stratum the segment from a right inverse of the derivative to its
adjoint consists of injections.** -/
theorem IsLinkMap.eq_zero_of_combination (h : IsLinkMap R K U ψ D) {x : P.Space} (hx : x ∈ U)
    {v w : Fin 3 → ℝ} (hv : v ∈ K.tangentSpace (ψ x, x.2)) (hw : v ⬝ᵥ (D x *ᵥ w) = v ⬝ᵥ v) {c : ℝ}
    (hc : c ∈ Icc 0 1) (h0 : (1 - c) • w + c • (v ᵥ* D x) = 0) : v = 0 := by
  have h1 := congrArg (fun w => v ⬝ᵥ (D x *ᵥ w)) h0
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, hw,
    Matrix.mulVec_zero, dotProduct_zero, smul_eq_mul] at h1
  rw [Matrix.dotProduct_mulVec v (D x) (v ᵥ* D x)] at h1
  have h2 := (add_eq_zero_iff_of_nonneg
    (mul_nonneg (sub_nonneg.2 hc.2) (dotProduct_self_nonneg v))
    (mul_nonneg hc.1 (dotProduct_self_nonneg (v ᵥ* D x)))).1 h1
  rcases mul_eq_zero.1 h2.2 with h3 | h3
  · exact dotProduct_self_eq_zero.1 (by simpa [h3] using h2.1)
  · exact h.eq_zero_of_vecMul hx hv (dotProduct_self_eq_zero.1 h3)

/-- A homotopy of frames starts at the derivative. -/
theorem IsFrameHomotopy.zero_eq {F : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsFrameHomotopy U D F) (h : IsLinkMap R K U ψ D) : (F · 0) = D := by
  funext x
  by_cases hx : x ∈ U
  · exact hF.zero x hx
  · exact (congrFun (hF.eq_zero x hx) 0).trans (h.eq_zero x hx).2.symm

/-- A link map with a homotopy of frames is a framed map. -/
theorem IsFrameHomotopy.isFramedMap {F : P.Space → I → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsFrameHomotopy U D F) (h : IsLinkMap R K U ψ D) : IsFramedMap R K U ψ F := by
  refine isFramedMap_iff.2 ?_
  rw [hF.zero_eq h]
  exact ⟨h, hF⟩

end HigherFusion.Region

end
