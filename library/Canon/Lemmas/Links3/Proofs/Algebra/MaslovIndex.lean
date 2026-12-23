import Canon.LinearAlgebra.MaslovIndex
import Canon.Other.Proofs.Algebra.Symplectic.MaslovIndex
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The Maslov index of three subspaces

For three subspaces `L₁`, `L₂`, `L₃` of a real vector space with a bilinear form `ω`, both
definitions of the Maslov index take the signature of a quadratic form on the pairs `(x₁, x₂)` in
`L₁ × L₂` with sum in `L₃`. The official form is `ω x₂ (x₁ + x₂)`, the form of the proofs is
`ω x₂ x₁`. So the two indices agree for alternating forms, and for no others.

## Main results

* `Published3.Links.maslovIndex_eq_maslovIndexB`: the indices agree for alternating forms.
* `Published3.Links.forall_maslovIndex_eq_iff_isAlt`: they agree for all triples of subspaces only
  if the form is alternating.
-/

namespace Published3.Links

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : LinearMap.BilinForm ℝ V)

/-- **Maslov index.** For an alternating form the two definitions of the Maslov index of three
subspaces agree. -/
theorem maslovIndex_eq_maslovIndexB (hω : ω.IsAlt) (L₁ L₂ L₃ : Submodule ℝ V) :
    Canon.maslovIndex ω L₁ L₂ L₃ = ω.maslovIndexB L₁ L₂ L₃ := by
  have h : Canon.maslovForm ω L₁ L₂ L₃ = ω.maslovForm L₁ L₂ L₃ := by
    refine QuadraticMap.ext fun x => ?_
    show ω x.1.2 x.1.1 = ω x.1.2 (x.1.1 + x.1.2)
    rw [map_add, hω x.1.2, add_zero]
  rw [Canon.maslovIndex, LinearMap.BilinForm.maslovIndexB, h]
  rfl

/-- A positive definite form on a non-zero space of finite dimension has positive signature. -/
private theorem sigNeg_lt_sigPos {M : Type*} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    [Nontrivial M] {Q : QuadraticForm ℝ M} (hQ : Q.PosDef) : sigNeg Q < sigPos Q := by
  have h₁ : Module.finrank ℝ (⊤ : Submodule ℝ M) ≤ sigPos Q :=
    le_sigPos_of_posDef Q fun x hx => hQ x fun h => hx (Subtype.ext h)
  have h₂ := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := (⊤ : Submodule ℝ M))
    fun x _ => by
      rw [neg_apply, neg_nonpos]
      exact hQ.nonneg x
  rw [sigPos_neg, finrank_top] at h₂
  rw [finrank_top] at h₁
  have := Module.finrank_pos (R := ℝ) (M := M)
  omega

/-- The two definitions of the Maslov index agree for all triples of subspaces exactly when the
form is alternating. -/
theorem forall_maslovIndex_eq_iff_isAlt :
    (∀ L₁ L₂ L₃ : Submodule ℝ V, Canon.maslovIndex ω L₁ L₂ L₃ = ω.maslovIndexB L₁ L₂ L₃) ↔
      ω.IsAlt := by
  refine ⟨fun h x => ?_, fun hω L₁ L₂ L₃ => maslovIndex_eq_maslovIndexB ω hω L₁ L₂ L₃⟩
  by_contra hx
  have h0 : x ≠ 0 := fun h0 => hx (by rw [h0, map_zero])
  let L : Submodule ℝ V := ℝ ∙ x
  have hfin : Module.Finite ℝ (LinearMap.BilinForm.maslovDomain ⊥ L L) :=
    have : Module.Finite ℝ ((⊥ : Submodule ℝ V).prod L) :=
      Module.Finite.iff_fg.2 (Submodule.FG.prod Submodule.fg_bot (Submodule.fg_span_singleton x))
    Submodule.finiteDimensional_of_le (S₂ := (⊥ : Submodule ℝ V).prod L) inf_le_left
  have hnt : Nontrivial (LinearMap.BilinForm.maslovDomain ⊥ L L) :=
    ⟨⟨(0, x), by simp [LinearMap.BilinForm.maslovDomain, L]⟩, 0, fun h =>
      h0 (congrArg (fun y => y.1.2) h)⟩
  have hQ : ∀ y : LinearMap.BilinForm.maslovDomain ⊥ L L, y ≠ 0 →
      ∃ t : ℝ, t ≠ 0 ∧ ω.maslovForm ⊥ L L y = t ^ 2 * ω x x := by
    intro y hy
    have ha : y.1.1 = 0 := y.2.1.1
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 y.2.1.2
    refine ⟨t, fun h => hy (Subtype.ext (Prod.ext ha ?_)), ?_⟩
    · rw [← ht, h, zero_smul]
      rfl
    · show ω y.1.2 (y.1.1 + y.1.2) = _
      rw [ha, zero_add, ← ht, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
  have hC : Canon.maslovIndex ω ⊥ L L = 0 := by
    have h₁ : -Canon.maslovForm ω ⊥ L L = Canon.maslovForm ω ⊥ L L := by
      refine QuadraticMap.ext fun y => ?_
      have : Canon.maslovForm ω ⊥ L L y = 0 := by
        show ω y.1.2 y.1.1 = 0
        rw [show y.1.1 = 0 from y.2.1.1, map_zero]
      rw [neg_apply, this, neg_zero]
    rw [Canon.maslovIndex, ← sigPos_neg, h₁, sub_self]
  have hB := h ⊥ L L
  rw [hC, LinearMap.BilinForm.maslovIndexB] at hB
  rcases lt_or_gt_of_ne hx with hx | hx
  · have := sigNeg_lt_sigPos (Q := -ω.maslovForm ⊥ L L) fun y hy => by
      obtain ⟨t, ht, h⟩ := hQ y hy
      rw [neg_apply, h, neg_pos]
      exact mul_neg_of_pos_of_neg (by positivity) hx
    rw [sigPos_neg, sigNeg_neg] at this
    omega
  · have := sigNeg_lt_sigPos (Q := ω.maslovForm ⊥ L L) fun y hy => by
      obtain ⟨t, ht, h⟩ := hQ y hy
      rw [h]
      positivity
    omega

end Published3.Links
