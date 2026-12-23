import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The angles between two transverse Lagrangian planes

Two transverse Lagrangian planes of a complex inner product space have a common orthonormal basis:
the first is its real span, and the second is spanned by its vectors turned by angles between `0`
and `π`.
-/

open Set Module
open scoped InnerProductSpace

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- A real subspace on which the complex inner product is real, of the dimension of a complex
subspace that contains it, has a real basis that is a complex orthonormal basis there. -/
theorem exists_orthonormal_basis_of_isotropic {T : Submodule ℂ E} [FiniteDimensional ℂ T]
    (hT : finrank ℂ T = d) {Λ : Submodule ℝ E} (h : Λ ≤ T.restrictScalars ℝ)
    (hd : finrank ℝ Λ = d) (hω : ∀ v ∈ Λ, ∀ w ∈ Λ, (⟪v, w⟫_ℂ).im = 0) :
    ∃ e : Fin d → E, Orthonormal ℂ e ∧ Submodule.span ℂ (range e) = T ∧
      Submodule.span ℝ (range e) = Λ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ (T.restrictScalars ℝ) := FiniteDimensional.complexToReal T
  have : FiniteDimensional ℝ Λ := Submodule.finiteDimensional_of_le h
  let b := (stdOrthonormalBasis ℝ Λ).reindex (finCongr hd)
  have hb : Orthonormal ℂ fun i => (b i : E) := by
    rw [orthonormal_iff_ite]
    intro i j
    have h1 : (⟪(b i : E), (b j : E)⟫_ℂ).re = if i = j then 1 else 0 :=
      orthonormal_iff_ite.1 b.orthonormal i j
    refine Complex.ext ?_ ?_
    · rw [h1]; split_ifs <;> rfl
    · rw [hω _ (b i).2 _ (b j).2]; split_ifs <;> rfl
  refine ⟨fun i => b i, hb, ?_, ?_⟩
  · refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact h (b i).2
    · rw [finrank_span_eq_card hb.linearIndependent, Fintype.card_fin, hT]
  · have h1 := congrArg (Submodule.map Λ.subtype) b.toBasis.span_eq
    rw [Submodule.map_span, Submodule.map_subtype_top, ← range_comp] at h1
    simpa [Function.comp_def] using h1

/-- Multiplying the vectors of an independent family by nonzero scalars keeps it independent. -/
theorem linearIndependent_smul {V : Type*} [AddCommGroup V] [Module ℂ V] {v : Fin d → V}
    (hv : LinearIndependent ℂ v) {c : Fin d → ℂ} (hc : ∀ j, c j ≠ 0) :
    LinearIndependent ℂ fun j => c j • v j :=
  hv.units_smul fun j => Units.mk0 (c j) (hc j)

/-- Two transverse Lagrangian planes of a complex inner product space have a common orthonormal
basis with angles: the first is the real span of `e`, the second that of `exp (iπ α_j) e_j`. -/
theorem exists_angles {T : Submodule ℂ E} [FiniteDimensional ℂ T]
    (hT : finrank ℂ T = d) {Λ₀ Λ₁ : Submodule ℝ E} (h₀ : Λ₀ ≤ T.restrictScalars ℝ)
    (h₁ : Λ₁ ≤ T.restrictScalars ℝ) (hd₀ : finrank ℝ Λ₀ = d) (hd₁ : finrank ℝ Λ₁ = d)
    (hω₀ : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, (⟪v, w⟫_ℂ).im = 0)
    (hω₁ : ∀ v ∈ Λ₁, ∀ w ∈ Λ₁, (⟪v, w⟫_ℂ).im = 0) (h : Λ₀ ⊓ Λ₁ = ⊥) :
    ∃ (e : Fin d → E) (α : Fin d → ℝ), Orthonormal ℂ e ∧ Submodule.span ℂ (range e) = T ∧
      (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧ Submodule.span ℝ (range e) = Λ₀ ∧
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) = Λ₁ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ (T.restrictScalars ℝ) := FiniteDimensional.complexToReal T
  have : FiniteDimensional ℝ Λ₀ := Submodule.finiteDimensional_of_le h₀
  have : FiniteDimensional ℝ Λ₁ := Submodule.finiteDimensional_of_le h₁
  obtain ⟨b, hb, hbT, hbΛ⟩ := exists_orthonormal_basis_of_isotropic hT h₀ hd₀ hω₀
  have hre : ∀ v w : E, ⟪v, w⟫_ℝ = (⟪v, w⟫_ℂ).re := fun _ _ => rfl
  have hc : ∀ v ∈ Λ₀, ∀ w ∈ Λ₀, ⟪v, w⟫_ℂ = ((⟪v, w⟫_ℝ : ℝ) : ℂ) := fun v hv w hw =>
    Complex.ext (by simp [hre]) (by simp [hω₀ v hv w hw])
  -- every vector is `x + i y` with `x`, `y` in the first plane
  have hxy : ∀ v ∈ Λ₁, ∃ x ∈ Λ₀, ∃ y ∈ Λ₀, v = x + Complex.I • y := fun v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun (R := ℂ).1 (hbT ▸ h₁ hv)
    refine ⟨∑ i, (c i).re • b i, hbΛ ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self i)), ∑ i, (c i).im • b i, hbΛ ▸ Submodule.sum_mem _
      fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)), ?_⟩
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Complex.re_add_im (c i), add_smul, mul_comm, mul_smul]
    simp only [Complex.coe_smul]
  let P := Λ₀.orthogonalProjectionOnto
  have hP : ∀ x ∈ Λ₀, ∀ y ∈ Λ₀, (P (x + Complex.I • y) : E) = x := fun x hx y hy => by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hx fun w hw => ?_
    rw [add_sub_cancel_left, hre, inner_smul_left, hc y hy w hw]
    simp
  have hQ : ∀ x ∈ Λ₀, ∀ y ∈ Λ₀, (P (-(Complex.I • (x + Complex.I • y))) : E) = y :=
    fun x hx y hy => by
      have : -(Complex.I • (x + Complex.I • y)) = y + Complex.I • -x := by
        rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg]
        abel
      rw [this, hP y hy _ (neg_mem hx)]
  let J : E →ₗ[ℝ] E := (-LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ
  let R : Λ₁ →ₗ[ℝ] Λ₀ := P.toLinearMap ∘ₗ Λ₁.subtype
  let Q : Λ₁ →ₗ[ℝ] Λ₀ := P.toLinearMap ∘ₗ J ∘ₗ Λ₁.subtype
  have hRQ : ∀ v : Λ₁, (v : E) = R v + Complex.I • (Q v : E) := fun v => by
    obtain ⟨x, hx, y, hy, hv⟩ := hxy v v.2
    have h1 : (R v : E) = x := (congrArg (fun u => (P u : E)) hv).trans (hP x hx y hy)
    have h2 : (Q v : E) = y := (congrArg (fun u => (P (-(Complex.I • u)) : E)) hv).trans
      (hQ x hx y hy)
    rw [h1, h2, hv]
  have hinj : Function.Injective Q := (injective_iff_map_eq_zero Q).2 fun v hv => by
    have h1 : (v : E) ∈ Λ₀ ⊓ Λ₁ := ⟨by
      rw [hRQ v, hv, Submodule.coe_zero, smul_zero, add_zero]
      exact (R v).2, v.2⟩
    rw [h, Submodule.mem_bot] at h1
    exact Subtype.ext h1
  let q : Λ₁ ≃ₗ[ℝ] Λ₀ := LinearEquiv.ofInjectiveOfFinrankEq Q hinj (hd₁.trans hd₀.symm)
  have hq : ∀ v, q v = Q v := fun _ => rfl
  let S : Λ₀ →ₗ[ℝ] Λ₀ := R ∘ₗ q.symm.toLinearMap
  have hS : ∀ y : Λ₀, (S y : E) + Complex.I • (y : E) ∈ Λ₁ := fun y => by
    have := hRQ (q.symm y)
    rw [← hq, q.apply_symm_apply] at this
    exact this ▸ (q.symm y).2
  have hsymm : S.IsSymmetric := fun y z => by
    have h1 := hω₁ _ (hS y) _ (hS z)
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, hc _ (S y).2 _ (S z).2, hc _ (S y).2 _ z.2,
      hc _ y.2 _ (S z).2, hc _ y.2 _ z.2] at h1
    simp only [Complex.conj_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.neg_re, Complex.neg_im, Complex.mul_re] at h1
    rw [Submodule.coe_inner, Submodule.coe_inner]
    linarith
  let f := hsymm.eigenvectorBasis hd₀
  let s := hsymm.eigenvalues hd₀
  have hf : ∀ j, S (f j) = s j • f j := fun j => hsymm.apply_eigenvectorBasis hd₀ j
  let z : Fin d → ℂ := fun j => s j + Complex.I
  have hz : ∀ j, 0 < (z j).im := fun j => by simp [z]
  have hz0 : ∀ j, z j ≠ 0 := fun j h0 => (hz j).ne' (by rw [h0]; rfl)
  have hexp : ∀ j, (Circle.exp (Real.pi * (Complex.arg (z j) / Real.pi)) : ℂ) =
      ((‖z j‖⁻¹ : ℝ) : ℂ) * z j := fun j => by
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (z j)]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    simp [norm_ne_zero_iff.2 (hz0 j)]
  have he : Orthonormal ℂ fun j => (f j : E) := by
    rw [orthonormal_iff_ite]
    intro i j
    have h1 := orthonormal_iff_ite.1 f.orthonormal i j
    rw [hc _ (f i).2 _ (f j).2, ← Submodule.coe_inner, h1]
    split_ifs <;> simp
  have hmem : ∀ j, (Circle.exp (Real.pi * (Complex.arg (z j) / Real.pi)) : ℂ) • (f j : E) ∈ Λ₁ :=
    fun j => by
      have h1 := hS (f j)
      rw [hf, Submodule.coe_smul, ← Complex.coe_smul, ← add_smul] at h1
      rw [hexp, mul_smul, Complex.coe_smul]
      exact Λ₁.smul_mem _ h1
  have hspan : ∀ {Λ : Submodule ℝ E} [FiniteDimensional ℝ Λ] (g : Fin d → E),
      LinearIndependent ℂ g → (∀ j, g j ∈ Λ) → finrank ℝ Λ = d →
      Submodule.span ℝ (range g) = Λ := fun g hg hm hd =>
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hm)) (by
      rw [finrank_span_eq_card (hg.restrict_scalars' ℝ), Fintype.card_fin, hd])
  refine ⟨fun j => f j, fun j => Complex.arg (z j) / Real.pi, he, ?_, fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact h₀ (f i).2
    · rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin, hT]
  · exact div_pos ((Complex.arg_nonneg_iff.2 (hz j).le).lt_of_ne' fun h0 =>
      (hz j).ne' (Complex.arg_eq_zero_iff.1 h0).2) Real.pi_pos
  · exact (div_lt_one Real.pi_pos).2 (Complex.arg_lt_pi_iff.2 (Or.inr (hz j).ne'))
  · exact hspan _ he.linearIndependent (fun j => (f j).2) hd₀
  · exact hspan _ (linearIndependent_smul he.linearIndependent fun j => Circle.coe_ne_zero _)
      hmem hd₁

end FurtherTheory.SymplecticKhovanov
