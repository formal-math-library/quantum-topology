/-
Vector fields along the fibres that are dual to one-forms.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.RegularFibre

/-!
# Dual vector fields along the fibres

Two-forms and one-forms on the kernels of surjective complex linear maps depend smoothly on a
parameter.  Where the two-form is positive on complex lines, there is one vector of the kernel
whose product with the vectors of the kernel is the one-form, and it depends smoothly on the
parameter.

## Main results

* `SeidelSmith.exists_fibreField`
-/

open Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- A bilinear form without kernel is invertible. -/
theorem isInvertible_of_injective {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : Injective B) : B.IsInvertible := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have h : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← Subspace.dual_finrank_eq (K := ℝ) (V := E)]
    exact LinearEquiv.finrank_eq LinearMap.toContinuousLinearMap
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (B : E →ₗ[ℝ] E →L[ℝ] ℝ) hB
    h).toContinuousLinearEquiv, rfl⟩

omit [FiniteDimensional ℂ E] in
/-- The product of a vector with its multiple by `i` vanishes only for the zero vector. -/
theorem eq_zero_of_im_inner_I {v : E} (h : (⟪v, Complex.I • v⟫_ℂ).im = 0) : v = 0 := by
  simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h

/-- The orthogonal projections to the kernels of surjective maps form a smooth family of real linear
maps. -/
theorem exists_kerProjection {A : Q → E →L[ℂ] W} (hA : ContDiff ℝ ∞ A) :
    ∃ P : Q → E →L[ℝ] E, ContDiffOn ℝ ∞ P {q | Surjective (A q)} ∧ (∀ q v, A q (P q v) = 0) ∧
      (∀ q w, A q w = 0 → P q w = w) ∧ ∀ q v, P q (Complex.I • v) = Complex.I • P q v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  refine ⟨fun q => (A q).ker.starProjection.restrictScalars ℝ, ?_, fun q v => ?_, fun q w hw => ?_,
    fun q v => ?_⟩
  · refine contDiffOn_clm_apply.2 fun v q hq => ContDiffAt.contDiffWithinAt ?_
    exact ((ContinuousLinearMap.apply ℂ E v).contDiff.restrict_scalars ℝ).contDiffAt.comp q
      ((contDiffAt_starProjection_ker hq).comp q hA.contDiffAt)
  · change A q ((A q).ker.starProjection v) = 0
    exact Submodule.starProjection_apply_mem (A q).ker v
  · change (A q).ker.starProjection w = w
    exact Submodule.starProjection_eq_self_iff.2 hw
  · change (A q).ker.starProjection (Complex.I • v) = Complex.I • (A q).ker.starProjection v
    exact map_smul (A q).ker.starProjection Complex.I v

/-- **Dual fields.**  Let `Ω` be two-forms and `ℓ` one-forms that depend smoothly on a parameter, as
do complex linear maps `A`.  If `Ω` is positive on the complex lines of the kernels of `A`, there
are vectors in these kernels whose products with the vectors of the kernels are the values of `ℓ`,
and that depend smoothly on the parameter. -/
theorem exists_fibreField {A : Q → E →L[ℂ] W} {Ω : Q → E →L[ℝ] E →L[ℝ] ℝ} {ℓ : Q → E →L[ℝ] ℝ}
    (hA : ContDiff ℝ ∞ A) (hΩ : ContDiff ℝ ∞ Ω) (hℓ : ContDiff ℝ ∞ ℓ) {K : Set Q}
    (hs : ∀ q ∈ K, Surjective (A q))
    (hpos : ∀ q ∈ K, ∀ v, A q v = 0 → v ≠ 0 → 0 < Ω q v (Complex.I • v)) :
    ∃ (U : Set Q) (X : Q → E), IsOpen U ∧ K ⊆ U ∧ ContDiffOn ℝ ∞ X U ∧
      ∀ q ∈ U, A q (X q) = 0 ∧ ∀ w, A q w = 0 → Ω q (X q) w = ℓ q w := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := FiniteDimensional.complete ℝ E
  obtain ⟨P, hP, hPA, hPw, hPI⟩ := exists_kerProjection hA
  have hV : IsOpen {q | Surjective (A q)} := isOpen_setOf_surjective.preimage hA.continuous
  -- the two-form on the kernel, and a fixed one on its complement
  obtain ⟨B, hB, hBv⟩ : ∃ B : Q → E →L[ℝ] E →L[ℝ] ℝ, ContDiffOn ℝ ∞ B {q | Surjective (A q)} ∧
      ∀ q v w, B q v w = Ω q (P q v) (P q w) + (⟪v - P q v, w - P q w⟫_ℂ).im := by
    refine ⟨fun q => (Ω q).bilinearComp (P q) (P q) +
      (imInner E).bilinearComp (1 - P q) (1 - P q), ?_, fun q v w => rfl⟩
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
    have hPv : ∀ v, ContDiffOn ℝ ∞ (fun q => P q v) {q | Surjective (A q)} := fun v =>
      hP.clm_apply contDiffOn_const
    have h1 := (hΩ.contDiffOn.clm_apply (hPv v)).clm_apply (hPv w)
    have h2 := ((contDiffOn_const (c := imInner E)).clm_apply
      ((contDiffOn_const (c := v)).sub (hPv v))).clm_apply ((contDiffOn_const (c := w)).sub (hPv w))
    exact h1.add h2
  have hBi : ∀ q ∈ K, (B q).IsInvertible := fun q hq => by
    refine isInvertible_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    replace hv : ∀ w, Ω q (P q v) (P q w) + (⟪v - P q v, w - P q w⟫_ℂ).im = 0 := fun w => by
      rw [← hBv, hv, zero_apply]
    have h1 : P q v = 0 := by
      by_contra h0
      have h2 := hv (Complex.I • P q v)
      rw [hPI, hPw q _ (hPA q v), sub_self, inner_zero_right, Complex.zero_im, add_zero] at h2
      exact (hpos q hq _ (hPA q v) h0).ne' h2
    have h2 := hv (Complex.I • v)
    rw [hPI, h1] at h2
    exact eq_zero_of_im_inner_I (by simpa using h2)
  refine ⟨{q | Surjective (A q)} ∩ B ⁻¹' {T | T.IsInvertible},
    fun q => (B q).inverse ((ℓ q).comp (P q)),
    hB.continuousOn.isOpen_inter_preimage hV ContinuousLinearEquiv.isOpen,
    fun q hq => ⟨hs q hq, hBi q hq⟩, fun q hq => ?_, fun q hq => ?_⟩
  · have hq' := hV.mem_nhds hq.1
    have h1 : ContDiffAt ℝ ∞ (fun q => (B q).inverse) q :=
      (ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hq.2).comp q (hB.contDiffAt hq')
    exact (h1.clm_apply (hℓ.contDiffAt.clm_comp (hP.contDiffAt hq'))).contDiffWithinAt
  · set x := (B q).inverse ((ℓ q).comp (P q)) with hx
    have h1 : ∀ w, Ω q (P q x) (P q w) + (⟪x - P q x, w - P q w⟫_ℂ).im = ℓ q (P q w) := fun w => by
      rw [← hBv, hx, hq.2.self_apply_inverse]
      rfl
    have h2 : x = P q x := by
      have h3 := h1 (Complex.I • (x - P q x))
      rw [hPI, map_sub, hPw q (P q x) (hPA q x), sub_self, smul_zero, sub_zero, map_zero, map_zero,
        zero_add] at h3
      exact sub_eq_zero.1 (eq_zero_of_im_inner_I h3)
    refine ⟨(congrArg (A q) h2).trans (hPA q x), fun w hw => ?_⟩
    have h3 := h1 w
    rwa [hPw q w hw, sub_self, inner_zero_right, Complex.zero_im, add_zero, ← h2] at h3

end SeidelSmith
