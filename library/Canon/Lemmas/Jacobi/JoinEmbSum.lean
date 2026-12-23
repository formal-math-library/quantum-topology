import Canon.Lemmas.Jacobi.JoinEmb

/-!
# Summing over the ways of gluing two families of legs

A sum over the injections of `L₁ ⊕ L₂` into `M` is a sum over the injections `φ₂` of `L₂` and
then over the injections of `L₁` into the legs that `φ₂` leaves free.
-/

namespace Jacobi

namespace Diagram

section Bijective

variable {L₁ L₂ M : Type*} [Fintype L₂] [DecidableEq M]

/-- Every injection of `L₁ ⊕ L₂` into `M` is obtained exactly once by gluing `L₂` along an
injection and then `L₁` along an injection into the legs that stayed free. -/
theorem bijective_joinEmb :
    Function.Bijective fun p : (Σ φ₂ : L₂ ↪ M, L₁ ↪ {x : L₂ ⊕ M // matching φ₂ x = x}) =>
      joinEmb p.1 p.2 := by
  constructor
  · rintro ⟨φ₂, φ₁⟩ ⟨ψ₂, ψ₁⟩ h
    have h2 : φ₂ = ψ₂ := by
      ext l
      have := DFunLike.congr_fun h (Sum.inr l)
      simpa only [joinEmb_inr] using this
    subst h2
    have h1 : φ₁ = ψ₁ := by
      ext l
      have := DFunLike.congr_fun h (Sum.inl l)
      simp only [joinEmb_inl] at this
      exact congrArg Subtype.val (freeLeg_injective φ₂ this)
    subst h1
    rfl
  · intro φ
    refine ⟨⟨Function.Embedding.inr.trans φ,
      ⟨fun l => ⟨Sum.inr (φ (Sum.inl l)), matching_inr_of_not_exists _ ?_⟩, ?_⟩⟩, ?_⟩
    · rintro ⟨l₂, hl₂⟩
      exact Sum.inr_ne_inl (φ.injective hl₂)
    · intro a b hab
      have := Sum.inr_injective (congrArg Subtype.val hab)
      exact Sum.inl_injective (φ.injective this)
    · ext (l | l)
      · rfl
      · rfl

end Bijective

variable {L₁ L₂ M : Type*} [Fintype L₁] [Fintype L₂] [DecidableEq L₂] [Fintype M]
  [DecidableEq M]

/-- A sum over the ways of gluing the legs `L₁ ⊕ L₂` to distinct legs in `M` is the sum over the
ways of gluing `L₂` and then `L₁` to legs that stayed free. -/
theorem sum_joinEmb {A : Type*} [AddCommMonoid A] (F : (L₁ ⊕ L₂ ↪ M) → A) :
    ∑ φ : L₁ ⊕ L₂ ↪ M, F φ
      = ∑ φ₂ : L₂ ↪ M, ∑ φ₁ : L₁ ↪ {x : L₂ ⊕ M // matching φ₂ x = x}, F (joinEmb φ₂ φ₁) := by
  rw [← Fintype.sum_sigma
    (f := fun p : (Σ φ₂ : L₂ ↪ M, L₁ ↪ {x : L₂ ⊕ M // matching φ₂ x = x}) =>
      F (joinEmb p.1 p.2))]
  exact (Fintype.sum_bijective _ bijective_joinEmb _ _ fun _ => rfl).symm

end Diagram

end Jacobi
