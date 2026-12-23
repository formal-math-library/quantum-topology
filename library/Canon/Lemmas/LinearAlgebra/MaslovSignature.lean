/-
The Maslov index is the signature of Turaev's form.
-/
import Canon.LinearAlgebra.MaslovIndex
import Canon.Lemmas.Goeritz.Signature

/-!
# The form of the Maslov index

Let `B` be an alternating form on a real vector space and let `L₁`, `L₂`, `L₃` be isotropic
subspaces, such as Lagrangian ones.  For `v` in `L₃ ∩ (L₁ + L₂)` one chooses `x₁ ∈ L₁` and `x₂ ∈ L₂`
with `v = x₁ + x₂` and puts `⟨v, w⟩ = B x₂ w`.  This is a well-defined symmetric bilinear form on
`L₃ ∩ (L₁ + L₂)`, and the Maslov index of the three subspaces is its signature.

## Main results

* `LinearMap.BilinForm.exists_isSymm_maslovIndexB_eq`: the form and its signature.
-/

open QuadraticMap

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **The Maslov index is the signature of the form `⟨v, w⟩ = B x₂ w`** on `L₃ ∩ (L₁ + L₂)`, where
`v = x₁ + x₂` with `x₁ ∈ L₁` and `x₂ ∈ L₂`: the value does not depend on the choice of `x₁` and
`x₂`, and the form is bilinear and symmetric. -/
theorem exists_isSymm_maslovIndexB_eq {B : LinearMap.BilinForm ℝ V} (hB : B.IsAlt)
    {L₁ L₂ L₃ : Submodule ℝ V} (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, B x y = 0)
    (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, B x y = 0) (h₃ : ∀ x ∈ L₃, ∀ y ∈ L₃, B x y = 0) :
    ∃ β : LinearMap.BilinForm ℝ ↥(L₃ ⊓ (L₁ ⊔ L₂)), β.IsSymm ∧
      (∀ v w : ↥(L₃ ⊓ (L₁ ⊔ L₂)), ∀ x₁ ∈ L₁, ∀ x₂ ∈ L₂, (v : V) = x₁ + x₂ → β v w = B x₂ w) ∧
        B.maslovIndexB L₁ L₂ L₃ = (sigPos β.toQuadraticMap : ℤ) - sigNeg β.toQuadraticMap := by
  have hmem : ∀ x : V × V, x ∈ maslovDomain L₁ L₂ L₃ ↔ x.1 ∈ L₁ ∧ x.2 ∈ L₂ ∧ x.1 + x.2 ∈ L₃ :=
    fun x => by simp [maslovDomain, and_assoc]
  let σ : maslovDomain L₁ L₂ L₃ →ₗ[ℝ] ↥(L₃ ⊓ (L₁ ⊔ L₂)) :=
    (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V).restrict fun x hx =>
      ⟨((hmem x).1 hx).2.2, Submodule.add_mem_sup ((hmem x).1 hx).1 ((hmem x).1 hx).2.1⟩
  have hσ : Function.Surjective σ := fun v => by
    obtain ⟨x₁, hx₁, x₂, hx₂, h⟩ := Submodule.mem_sup.1 v.2.2
    exact ⟨⟨(x₁, x₂), (hmem _).2 ⟨hx₁, hx₂, h ▸ v.2.1⟩⟩, Subtype.ext h⟩
  obtain ⟨s, hs⟩ := σ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hσ)
  let β : LinearMap.BilinForm ℝ ↥(L₃ ⊓ (L₁ ⊔ L₂)) :=
    B.compl₁₂ (LinearMap.snd ℝ V V ∘ₗ (maslovDomain L₁ L₂ L₃).subtype ∘ₗ s) (Submodule.subtype _)
  have hβ : ∀ v w : ↥(L₃ ⊓ (L₁ ⊔ L₂)), ∀ x₁ ∈ L₁, ∀ x₂ ∈ L₂, (v : V) = x₁ + x₂ →
      β v w = B x₂ w := by
    intro v w x₁ hx₁ x₂ hx₂ hv
    obtain ⟨hy₁, hy₂, -⟩ := (hmem _).1 (s v).2
    have h : (s v : V × V).1 + (s v : V × V).2 = x₁ + x₂ :=
      (congrArg Subtype.val (LinearMap.congr_fun hs v)).trans hv
    obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := Submodule.mem_sup.1 w.2.2
    have e : (s v : V × V).2 - x₂ = x₁ - (s v : V × V).1 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, h]
    refine sub_eq_zero.1 ?_
    change B (s v : V × V).2 w - B x₂ w = 0
    rw [← LinearMap.sub_apply, ← map_sub, ← hw, map_add,
      h₂ _ (L₂.sub_mem hy₂ hx₂) _ hw₂, e, h₁ _ (L₁.sub_mem hx₁ hy₁) _ hw₁, add_zero]
  refine ⟨β, ⟨fun v w => ?_⟩, hβ, ?_⟩
  · obtain ⟨x₁, hx₁, x₂, hx₂, hv⟩ := Submodule.mem_sup.1 v.2.2
    obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := Submodule.mem_sup.1 w.2.2
    have h := h₃ _ v.2.1 _ w.2.1
    rw [RingHom.id_apply, hβ v w x₁ hx₁ x₂ hx₂ hv.symm, hβ w v w₁ hw₁ w₂ hw₂ hw.symm, ← hv, ← hw]
    rw [← hv, ← hw] at h
    simp only [map_add, LinearMap.add_apply, h₁ _ hx₁ _ hw₁, h₂ _ hx₂ _ hw₂, h₂ _ hw₂ _ hx₂,
      add_zero, zero_add] at h ⊢
    rw [← hB.neg x₁ w₂]
    linarith
  · have e : maslovForm B L₁ L₂ L₃ = β.toQuadraticMap.comp σ := by
      ext x
      obtain ⟨hx₁, hx₂, -⟩ := (hmem _).1 x.2
      exact (hβ (σ x) (σ x) _ hx₁ _ hx₂ rfl).symm
    rw [maslovIndexB, e, Goeritz.sigPos_comp_of_surjective _ _ hσ,
      Goeritz.sigNeg_comp_of_surjective _ _ hσ]

end LinearMap.BilinForm
