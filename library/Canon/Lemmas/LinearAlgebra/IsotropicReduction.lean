/-
The signature of a real quadratic form on the orthogonal of an isotropic subspace.
-/
import Canon.Lemmas.Goeritz.Signature
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Reduction of a quadratic form by an isotropic subspace

Let `Q` be a quadratic form on a real vector space of finite dimension and let `I` be a subspace
on which the polar form of `Q` vanishes.  The restriction of `Q` to the orthogonal of `I` has the
signature of `Q`: passing to the orthogonal of `I` removes as many positive squares as negative
ones.  In the same way `Q` and its pull-back along a linear map whose range is the orthogonal of
`I` have the same signature.

## Main results

* `Goeritz.sig_restrict_orthogonal`: the restriction to the orthogonal of an isotropic subspace
  has the same signature.
* `Goeritz.sig_comp_of_range_eq_orthogonal`: the pull-back along a linear map onto the orthogonal
  of an isotropic subspace has the same signature.
-/

open QuadraticMap Module

namespace Goeritz

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Restricting a form to a subspace lowers the largest dimension of a positive definite subspace
by at most the codimension of the subspace. -/
theorem sigPos_add_finrank_le [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (N : Submodule ℝ V) : sigPos Q + finrank ℝ N ≤ sigPos (Q.restrict N) + finrank ℝ V := by
  obtain ⟨P, hP, hpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  have h₁ : finrank ℝ (P.comap N.subtype) ≤ sigPos (Q.restrict N) := by
    apply le_sigPos_of_posDef
    rintro ⟨x, hx⟩ hne
    have hx0 : (x : V) ≠ 0 := fun h0 => hne (Subtype.ext (Subtype.ext h0))
    have h := hpos ⟨(x : V), hx⟩ fun h0 => hx0 (congrArg Subtype.val h0)
    simpa using h
  have h₂ : finrank ℝ (P.comap N.subtype) = finrank ℝ ↥(N ⊓ P) := by
    rw [← Submodule.finrank_map_subtype_eq N (P.comap N.subtype), Submodule.map_comap_subtype]
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq N P
  have h₄ := Submodule.finrank_le (N ⊔ P)
  omega

/-- Restricting a form to a subspace lowers the largest dimension of a negative definite subspace
by at most the codimension of the subspace. -/
theorem sigNeg_add_finrank_le [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (N : Submodule ℝ V) : sigNeg Q + finrank ℝ N ≤ sigNeg (Q.restrict N) + finrank ℝ V := by
  have h : -(Q.restrict N) = (-Q).restrict N := by
    ext x
    simp
  rw [← sigPos_neg, ← sigPos_neg (Q := Q.restrict N), h]
  exact sigPos_add_finrank_le (-Q) N

/-- **Reduction by an isotropic subspace.**  If the polar form of `Q` vanishes on a subspace `I`,
the restriction of `Q` to the orthogonal of `I` has the signature of `Q`. -/
theorem sig_restrict_orthogonal [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (I : Submodule ℝ V) (hI : ∀ x ∈ I, ∀ y ∈ I, polar Q x y = 0) :
    sig (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin I)) = sig Q := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  set N := LinearMap.BilinForm.orthogonal Q.polarBilin I with hN
  have hIN : I ≤ N := fun x hx n hn => hI n hn x hx
  have hKN : Q.radical ≤ N := by
    intro x hx n _
    rw [radical_eq_ker_polarBilin, LinearMap.mem_ker] at hx
    change Q.polarBilin n x = 0
    rw [polarBilin_apply_apply, polar_comm, ← polarBilin_apply_apply, hx, LinearMap.zero_apply]
  have d₁ := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := Q.polarBilin) I
  rw [← radical_eq_ker_polarBilin, ← hN] at d₁
  have d₂ := Submodule.finrank_sup_add_finrank_inf_eq I Q.radical
  have d₃ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have d₄ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.restrict N)
  have d₅ : finrank ℝ ↥(I ⊔ Q.radical) ≤ finrank ℝ (Q.restrict N).radical := by
    rw [← Submodule.finrank_map_subtype_eq N (Q.restrict N).radical]
    apply Submodule.finrank_mono
    intro x hx
    refine ⟨⟨x, sup_le hIN hKN hx⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, radical_eq_ker_polarBilin, LinearMap.mem_ker]
    ext ⟨n, hn⟩
    obtain ⟨i, hi, k, hk, rfl⟩ := Submodule.mem_sup.1 hx
    rw [radical_eq_ker_polarBilin, LinearMap.mem_ker] at hk
    have h₁ : polar Q i n = 0 := hn i hi
    have h₂ : polar Q k n = 0 := by
      rw [← polarBilin_apply_apply, hk, LinearMap.zero_apply]
    change polar Q (i + k) n = 0
    rw [polar_add_left, h₁, h₂, add_zero]
  have d₆ := sigPos_add_finrank_le Q N
  have d₇ := sigNeg_add_finrank_le Q N
  unfold sig
  omega

/-- Pulling a form back along a linear map whose range is the orthogonal of a subspace on which
the polar form vanishes does not change the signature. -/
theorem sig_comp_of_range_eq_orthogonal [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ V) (I : Submodule ℝ V) (hI : ∀ x ∈ I, ∀ y ∈ I, polar Q x y = 0)
    (f : W →ₗ[ℝ] V) (hf : LinearMap.range f = LinearMap.BilinForm.orthogonal Q.polarBilin I) :
    sig (Q.comp f) = sig Q := by
  rw [← sig_restrict_orthogonal Q I hI]
  set N := LinearMap.BilinForm.orthogonal Q.polarBilin I with hN
  have hmem : ∀ w, f w ∈ N := fun w => hf ▸ LinearMap.mem_range_self f w
  have h : Q.comp f = (Q.restrict N).comp (f.codRestrict N hmem) := by
    ext w
    rfl
  rw [h]
  apply sig_comp_of_surjective
  rintro ⟨y, hy⟩
  have hy' := hy
  rw [← hf] at hy'
  obtain ⟨w, rfl⟩ := hy'
  exact ⟨w, rfl⟩

end Goeritz
