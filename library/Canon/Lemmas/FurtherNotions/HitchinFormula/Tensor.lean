/-
Hitchin's tensor exists for every tangent vector of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation
import Canon.QuantumRep.SUn.HitchinConnection

/-!
# Existence of Hitchin's tensor

The variation of the complex structure along a path in Teichmüller space is symmetric for the
symplectic form of the moduli space.  So it is the contraction of a symmetric tensor with this form.

## Main results

* `FurtherNotions.HitchinFormula.exists_isContractedBivector`
* `FurtherNotions.HitchinFormula.exists_isHitchinTensor`
* `FurtherNotions.HitchinFormula.existsUnique_isHitchinTensor`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- **The contracted bivector exists** for an endomorphism that is symmetric for the form, like its
composite with the complex structure. -/
theorem exists_isContractedBivector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ v, (∀ w, B v w = 0) → v = 0)
    (hs : ∀ v w, B v w = -B w v) (J J' : E →ₗ[ℝ] E) (h1 : ∀ v w, B (J' v) w = B (J' w) v)
    (h2 : ∀ v w, B (J (J' v)) w = B (J (J' w)) v) :
    ∃ G, IsContractedBivector J J' (complexCovector B) G := by
  have hB' : LinearMap.BilinForm.Nondegenerate B.toLinearMap₁₂ :=
    ⟨hB, fun v hv => hB v fun w => (hs v w).trans (neg_eq_zero.2 (hv w))⟩
  let b := Module.finBasis ℝ E
  let e := LinearMap.BilinForm.dualBasis _ hB' b
  -- the coordinates of a vector in the two bases
  have he : ∀ v, v = ∑ i, B v (b i) • e i := fun v => by
    conv_lhs => rw [← e.sum_repr v]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· • e i) (LinearMap.BilinForm.dualBasis_repr_apply hB' b v i)
  have hb : ∀ v, v = ∑ i, B (e i) v • b i := fun v => by
    have h3 : ∀ i j, B (e i) (b j) = if j = i then 1 else 0 :=
      LinearMap.BilinForm.apply_dualBasis_left hB' b
    have h4 : ∀ i, B (e i) v = b.repr v i := fun i => by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, h3, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [h4, b.sum_repr]
  let A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℂ := fun i j =>
    (1 / 2 : ℂ) * (B (J' (b j)) (b i) - Complex.I * B (J (J' (b j))) (b i))
  have hA : ∀ i j, A i j = A j i := fun i j => by simp only [A, h1 (b j), h2 (b j)]
  let G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ) :=
    LinearMap.mk₂ ℂ (fun α β => ∑ i, ∑ j, A i j * α (e i) * β (e j))
      (fun α α' β => by simp only [add_apply, mul_add, add_mul, Finset.sum_add_distrib])
      (fun c α β => by
        simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
      (fun α β β' => by simp only [add_apply, mul_add, Finset.sum_add_distrib])
      (fun c α β => by
        simp only [smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have hG0 : ∀ α β, G α β = ∑ i, ∑ j, A i j * α (e i) * β (e j) := fun _ _ => rfl
  have hG : ∀ α β, G α β = ∑ j, (1 / 2 : ℂ) * (α (J' (b j)) - Complex.I * α (J (J' (b j)))) *
      β (e j) := fun α β => by
    have h3 : ∀ v, α v = ∑ i, (B v (b i) : ℂ) * α (e i) := fun v => by
      conv_lhs => rw [he v]
      simp
    rw [hG0, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h3 (J' (b j)), h3 (J (J' (b j))), ← Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact congrArg (· * β (e j)) (Finset.sum_congr rfl fun i _ => by simp only [A]; ring)
  refine ⟨G, fun α β => ?_, fun α β hα => ?_, fun α Y => ?_⟩
  · rw [hG0, hG0, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hA, mul_right_comm]
  · rw [hG]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hα]
    linear_combination (1 / 2 * α (J' (b j)) * β (e j)) * Complex.I_sq
  · rw [hG]
    have h3 : ∀ L : E →ₗ[ℝ] ℂ, L Y = ∑ j, L (b j) * (B (e j) Y : ℂ) := fun L => by
      conv_lhs => rw [hb Y]
      simp [mul_comm]
    have h4 := h3 (α.toLinearMap ∘ₗ J')
    have h5 := h3 (α.toLinearMap ∘ₗ J ∘ₗ J')
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h4 h5
    rw [h4, h5, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ * (B (e j) Y : ℂ) = _
    ring

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- **Hitchin's tensor exists** for every tangent vector of Teichmüller space. -/
theorem exists_isHitchinTensor {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) : ∃ G, Q.IsHitchinTensor c hc t G := by
  let := Q.charted
  let := Q.isManifold
  refine Classical.skolem.1 fun m => ?_
  let B : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    ℝ := Q.symplecticForm m
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  have hB : ∀ v, (∀ w, B v w = 0) → v = 0 := fun v hv =>
    σ.nondegenerate m v fun w => (hσ m v w).trans (hv w)
  have hJ : ∀ v, HasDerivAt (fun τ => Q.complexStructure (c τ) (hc.1 τ) m v)
      (Q.complexStructureVariation c hc t m v) t := fun v =>
    ((contDiff_complexStructure (hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 m
      v).differentiable (by simp) t).hasDerivAt
  have hlin := fun τ => isLinearMap_complexStructure (Q := Q) (hc.1 τ) m
  have hlin' : IsLinearMap ℝ (Q.complexStructureVariation c hc t m) := by
    refine ⟨fun v w => (hJ (v + w)).unique ?_, fun a v => (hJ (a • v)).unique ?_⟩
    · simp only [(hlin _).map_add]
      exact (hJ v).add (hJ w)
    · simp only [(hlin _).map_smul]
      exact (hJ v).const_smul a
  -- the variation is symmetric for the form and anticommutes with the complex structure
  have h1 : ∀ v w, B (Q.complexStructureVariation c hc t m v) w =
      B (Q.complexStructureVariation c hc t m w) v := fun v w => by
    have h2 : ∀ v w, HasDerivAt (fun τ => B (Q.complexStructure (c τ) (hc.1 τ) m v) w)
        (B (Q.complexStructureVariation c hc t m v) w) t := fun v w =>
      (B.flip w).hasFDerivAt.comp_hasDerivAt t (hJ v)
    refine (h2 v w).unique ((h2 w v).congr_of_eventuallyEq (.of_forall fun τ => ?_))
    exact form_complexStructure_comm (hc.1 τ) m v w
  have h2 : ∀ v w,
      B (Q.complexStructureVariation c hc t m v) (Q.complexStructure (c t) (hc.1 t) m w) =
        -B (Q.complexStructure (c t) (hc.1 t) m v) (Q.complexStructureVariation c hc t m w) :=
    fun v w => by
    have h3 := (B.hasFDerivAt_of_bilinear (hJ v).hasFDerivAt (hJ w).hasFDerivAt).hasDerivAt
    have h4 := (h3.congr_of_eventuallyEq (.of_forall fun τ =>
      (form_complexStructure Q (c τ) (hc.1 τ) m v w).symm)).unique (hasDerivAt_const t (B v w))
    refine eq_neg_of_add_eq_zero_right (Eq.trans ?_ h4)
    simp
  obtain ⟨G, hG⟩ := exists_isContractedBivector hB (form_swap m) ((hlin t).mk' _) (hlin'.mk' _) h1
    fun v w => (form_complexStructure_comm (hc.1 t) m _ w).trans ((form_swap m _ _).trans
      ((neg_eq_iff_eq_neg.2 (h2 v w)).trans (form_complexStructure_comm (hc.1 t) m v _)))
  exact ⟨G, hG⟩

/-- **Every tangent vector of Teichmüller space has exactly one Hitchin tensor**
(`QuantumRep.SUn.QuantumModuli.IsHitchinTensor`). -/
theorem existsUnique_isHitchinTensor {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) : ∃! G, Q.IsHitchinTensor c hc t G := by
  obtain ⟨G, hG⟩ := exists_isHitchinTensor Q hc t
  refine ⟨G, hG, fun G' hG' => funext fun m => LinearMap.ext₂ fun α β => ?_⟩
  let := Q.charted
  let := Q.isManifold
  let B : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
    ℝ := Q.symplecticForm m
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  -- every real covector is the contraction of the form with a vector
  have hB (γ : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ) : ∃ Y, ∀ X, B X Y = γ X := by
    have h : LinearMap.ker B.toLinearMap₁₂.flip = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv =>
      σ.nondegenerate m v fun w => (hσ m v w).trans
        ((form_swap m v w).trans (neg_eq_zero.2 (LinearMap.congr_fun hv w)))
    obtain ⟨Y, hY⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 (LinearMap.ker_eq_bot.1 h) γ.toLinearMap
    exact ⟨Y, LinearMap.congr_fun hY⟩
  obtain ⟨Y, hY⟩ := hB (Complex.reCLM.comp β)
  obtain ⟨Z, hZ⟩ := hB (Complex.imCLM.comp β)
  obtain rfl : β = Q.formCovector m Y + Complex.I • Q.formCovector m Z :=
    ContinuousLinearMap.ext fun X => by
      change β X = (B X Y : ℂ) + Complex.I * (B X Z : ℂ)
      rw [hY, hZ, mul_comm]
      exact (Complex.re_add_im (β X)).symm
  simp only [map_add, map_smul, (hG m).contract, (hG' m).contract]

end FurtherNotions.HitchinFormula

end
