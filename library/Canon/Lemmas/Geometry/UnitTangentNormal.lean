/-
The unit tangent and the unit normal do not depend on the basis.
-/
import Canon.Geometry.Manifold.Instances.Grassmannian
import Mathlib.LinearAlgebra.Alternating.Curry

/-!
# The unit tangent and the unit normal

The unit tangent of an oriented immersed curve and the unit normal of an oriented immersed
hypersurface are defined with one fixed basis of the model space.  Every positively oriented basis
gives the same vectors.

## Main results

* `Manifold.unitTangent_eq`: the unit tangent is the normalised image of any positive vector.
* `Manifold.unitNormal_eq_iff`: the unit normal is the only unit vector orthogonal to the
  hypersurface that, followed by the image of a positive basis, is a positive basis.
-/

open Module Set
open scoped Manifold ContDiff RealInnerProductSpace

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The sign that compares the fixed basis with the orientation at a point is the sign of the
determinant of the fixed basis in any positive basis. -/
theorem ite_orientation_eq_sign (o : ManifoldOrientation I M) {x : M}
    {b : Basis (Fin (finrank ℝ E)) ℝ E} (hb : b.orientation = o.toFun x) [Decidable
      ((finBasis ℝ E).orientation = o.toFun x)] :
    (if (finBasis ℝ E).orientation = o.toFun x then (1 : ℝ) else -1) =
      SignType.sign (b.det (finBasis ℝ E)) := by
  have h := b.orientation_eq_iff_det_pos (finBasis ℝ E)
  rw [hb, eq_comm] at h
  split_ifs with h1
  · rw [sign_pos (h.1 h1)]
    rfl
  · rw [sign_neg (lt_of_le_of_ne (not_lt.1 (mt h.2 h1)) (b.isUnit_det _).ne_zero)]
    rfl

/-- **The unit tangent is the normalised image of any positive vector.** -/
theorem unitTangent_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}
    (o : ManifoldOrientation I M) (hE : finrank ℝ E = 1)
    (hf : IsSmoothImmersion I 𝓘(ℝ, W) f) {x : M} {D : E →L[ℝ] W}
    (hD : HasMFDerivAt I 𝓘(ℝ, W) f x D) {b : Basis (Fin (finrank ℝ E)) ℝ E}
    (hb : b.orientation = o.toFun x) (i : Fin (finrank ℝ E)) :
    (unitTangent I o hE hf x : W) = ‖D (b i)‖⁻¹ • D (b i) := by
  classical
  have : Subsingleton (Fin (finrank ℝ E)) := by rw [hE]; infer_instance
  set c : ℝ := b.det (finBasis ℝ E) with hc
  have hc0 : c ≠ 0 := (b.isUnit_det _).ne_zero
  have hfb (j) : finBasis ℝ E j = c • b i := by
    rw [← b.sum_repr (finBasis ℝ E j), Fintype.sum_subsingleton _ i, hc, Basis.det_apply,
      Matrix.det_eq_elem_of_subsingleton _ i, Basis.toMatrix_apply, Subsingleton.elim j i]
  have hv : D ((if (finBasis ℝ E).orientation = o.toFun x then (1 : ℝ) else -1) •
      finBasis ℝ E ⟨0, hE ▸ Nat.one_pos⟩) = |c| • D (b i) := by
    rw [ite_orientation_eq_sign o hb, hfb, smul_smul, ← hc, sign_mul_self, map_smul]
  have e (D' : E →L[ℝ] W) (h : D' = D) (v : E) : ‖D' v‖⁻¹ • D' v = ‖D v‖⁻¹ • D v := by rw [h]
  refine (e _ hD.mfderiv _).trans ?_
  rw [hv, norm_smul, Real.norm_eq_abs, abs_abs, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (abs_ne_zero.2 hc0), mul_one]

/-- **The unit normal of an oriented hypersurface.**  It is the only unit vector orthogonal to the
image of the derivative that, followed by the image of a positive basis, is a positive basis. -/
theorem unitNormal_eq_iff {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] {k : ℕ} [Fact (finrank ℝ U = k + 1)]
    (ωU : Orientation ℝ U (Fin (k + 1))) (o : ManifoldOrientation I M) (hE : finrank ℝ E = k)
    {f : M → U} (hf : IsSmoothImmersion I 𝓘(ℝ, U) f) {x : M} {D : E →L[ℝ] U}
    (hD : HasMFDerivAt I 𝓘(ℝ, U) f x D) {b : Basis (Fin (finrank ℝ E)) ℝ E}
    (hb : b.orientation = o.toFun x) {ν : U} :
    (unitNormal I ωU o hE hf x : U) = ν ↔ ‖ν‖ = 1 ∧ (∀ v, ⟪ν, D v⟫ = 0) ∧
      0 < ωU.volumeForm (Fin.cons ν fun j => D (b (Fin.cast hE.symm j))) := by
  classical
  subst hE
  have hU : finrank ℝ U = finrank ℝ E + 1 := Fact.out
  have hinj : Function.Injective D := by
    have := hf.2 x
    rwa [hD.mfderiv] at this
  set ρ : U := (normalLine I hU hf x).rep with hρ
  -- the chosen normal vector spans the orthogonal complement
  have hspan : Submodule.span ℝ {ρ} = (LinearMap.range (D : E →ₗ[ℝ] U))ᗮ := by
    have h : (normalLine I hU hf x).submodule = (LinearMap.range (D : E →ₗ[ℝ] U))ᗮ := by
      refine (Projectivization.submodule_mk'' _ _).trans ?_
      exact congrArg (fun T : E →L[ℝ] U => (LinearMap.range (T : E →ₗ[ℝ] U))ᗮ) hD.mfderiv
    rw [← h, ← Projectivization.submodule_mk ρ (Projectivization.rep_nonzero _),
      Projectivization.mk_rep]
  have hρ0 : ρ ≠ 0 := Projectivization.rep_nonzero _
  -- the volume of a vector followed by images
  let φ (w : U) : E [⋀^Fin (finrank ℝ E)]→ₗ[ℝ] ℝ :=
    (ωU.volumeForm.curryLeft w).compLinearMap (D : E →ₗ[ℝ] U)
  have hφ (w : U) : φ w (finBasis ℝ E) = φ w b * b.det (finBasis ℝ E) := by
    conv_lhs => rw [(φ w).eq_smul_basis_det b]
    rfl
  have hlin (w : U) (r : ℝ) : φ (r • w) b = r * φ w b := by
    simp only [φ, map_smul]
    rfl
  have hmem (w : U) : (∀ v, ⟪w, D v⟫ = 0) ↔ ∃ r : ℝ, r • ρ = w := by
    rw [← Submodule.mem_span_singleton, hspan, Submodule.mem_orthogonal']
    exact ⟨fun h u hu => by obtain ⟨v, rfl⟩ := hu; exact h v, fun h v => h _ ⟨v, rfl⟩⟩
  have hρb : φ ρ b ≠ 0 := by
    have hli : LinearIndependent ℝ (Fin.cons ρ (fun j => D (b j)) : Fin (finrank ℝ E + 1) → U) := by
      refine linearIndependent_finCons.2 ⟨b.linearIndependent.map' (D : E →ₗ[ℝ] U)
        (LinearMap.ker_eq_bot.2 hinj), fun h => hρ0 ?_⟩
      have h2 : ρ ∈ LinearMap.range (D : E →ₗ[ℝ] U) :=
        Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ⟨b j, rfl⟩) h
      obtain ⟨v, hv⟩ := h2
      exact inner_self_eq_zero.1 (hv ▸ (hmem ρ).2 ⟨1, one_smul _ _⟩ v)
    have h3 := (AlternatingMap.map_basis_ne_zero_iff
      (basisOfLinearIndependentOfCardEqFinrank hli (by simp [hU])) ωU.volumeForm).2 ?_
    · rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at h3
    · intro h0
      have := ωU.abs_volumeForm_apply_of_orthonormal
        ((stdOrthonormalBasis ℝ U).reindex (finCongr hU))
      rw [h0] at this
      simp at this
  have key : (unitNormal I ωU o rfl hf x : U) =
      (SignType.sign (φ ρ b) : ℝ) • ‖ρ‖⁻¹ • ρ := by
    have e (D' : E →L[ℝ] U) (h : D' = D) (r : ℝ) : (r * if 0 < ωU.volumeForm (Fin.cons ρ fun j =>
        D' (finBasis ℝ E j)) then 1 else -1) = r * if 0 < φ ρ (finBasis ℝ E) then 1 else -1 := by
      rw [h]
      rfl
    refine (congrArg (· • ‖ρ‖⁻¹ • ρ) (e _ hD.mfderiv _)).trans ?_
    rw [ite_orientation_eq_sign o hb, hφ]
    have sgn {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
        ((SignType.sign c : ℝ) * if 0 < a * c then 1 else -1) = SignType.sign a := by
      rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hc with h' | h'
      · simp [mul_pos_of_neg_of_neg h h', sign_neg h, sign_neg h']
      · simp [(mul_neg_of_neg_of_pos h h').not_gt, sign_neg h, sign_pos h']
      · simp [(mul_neg_of_pos_of_neg h h').not_gt, sign_pos h, sign_neg h']
      · simp [mul_pos h h', sign_pos h, sign_pos h']
    rw [sgn hρb (b.isUnit_det _).ne_zero]
  have hn : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  constructor
  · rintro rfl
    refine ⟨norm_eq_of_mem_sphere _, (hmem _).2 ⟨SignType.sign (φ ρ b) * ‖ρ‖⁻¹, ?_⟩, ?_⟩
    · rw [key, smul_smul]
    · show 0 < φ _ b
      rw [key, hlin, hlin, mul_left_comm, sign_mul_self]
      exact mul_pos (inv_pos.2 hn) (abs_pos.2 hρb)
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨r, rfl⟩ := (hmem ν).1 h2
    have h4 : 0 < r * φ ρ b := by
      rw [← hlin]
      exact h3
    have h5 : |r| = ‖ρ‖⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have h6 : SignType.sign (φ ρ b) = SignType.sign r := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h4 with h | h
      · rw [sign_pos h.1, sign_pos h.2]
      · rw [sign_neg h.1, sign_neg h.2]
    rw [key, h6, ← h5, smul_smul, sign_mul_abs]

end Manifold
