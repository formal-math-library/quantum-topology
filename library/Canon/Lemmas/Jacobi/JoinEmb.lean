import Canon.Lemmas.Jacobi.GlueInto

/-!
# Gluing two families of legs one after the other

Gluing a family of legs `L₂` to legs of a graph along an injection `φ₂`, and then a family `L₁`
along an injection `φ₁` to legs that stayed free, is gluing the family `L₁ ⊕ L₂` at once along
the injection `Jacobi.Diagram.joinEmb φ₂ φ₁`. The legs left free by the two stages are the legs
left free by the gluing at once (`Jacobi.Diagram.stageLegEquiv`).
-/

namespace Jacobi

namespace Diagram

section freeLeg

variable {L M : Type*} [Fintype L] [DecidableEq M]

/-- A leg that the matching along `φ` does not move, as a leg of the second graph. -/
def freeLeg (φ : L ↪ M) (x : {x : L ⊕ M // matching φ x = x}) : M :=
  Sum.elim φ id x.1

/-- A leg that the matching does not move is a leg of the second graph. -/
theorem inr_freeLeg (φ : L ↪ M) (x : {x : L ⊕ M // matching φ x = x}) :
    Sum.inr (freeLeg φ x) = x.1 := by
  obtain ⟨y, hy, -⟩ := (matching_eq_self_iff φ x.1).mp x.2
  rw [freeLeg, hy]
  rfl

/-- Distinct legs that the matching does not move are distinct legs of the second graph. -/
theorem freeLeg_injective (φ : L ↪ M) : Function.Injective (freeLeg φ) := fun x y h =>
  Subtype.ext (by rw [← inr_freeLeg, ← inr_freeLeg, h])

/-- A leg that the matching does not move is not the image of a glued leg. -/
theorem freeLeg_ne (φ : L ↪ M) (x : {x : L ⊕ M // matching φ x = x}) (l : L) :
    φ l ≠ freeLeg φ x := by
  obtain ⟨y, hy, hy'⟩ := (matching_eq_self_iff φ x.1).mp x.2
  have : freeLeg φ x = y := by rw [freeLeg, hy]; rfl
  rw [this]
  exact fun h => hy' ⟨l, h⟩

end freeLeg

section joinEmb

variable {L₁ L₂ M : Type*} [Fintype L₂] [DecidableEq M]

/-- Gluing the legs `L₂` along `φ₂`, and then the legs `L₁` along `φ₁` to legs that stayed free,
glues the legs `L₁ ⊕ L₂` along this injection. -/
def joinEmb (φ₂ : L₂ ↪ M) (φ₁ : L₁ ↪ {x : L₂ ⊕ M // matching φ₂ x = x}) : L₁ ⊕ L₂ ↪ M where
  toFun := Sum.elim (fun l => freeLeg φ₂ (φ₁ l)) φ₂
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (φ₁.injective (freeLeg_injective φ₂ h))
    · exact absurd h.symm (freeLeg_ne φ₂ _ b)
    · exact absurd h (freeLeg_ne φ₂ _ a)
    · exact congrArg Sum.inr (φ₂.injective h)

/-- A leg of the family glued second goes where `φ₁` sends it. -/
theorem joinEmb_inl (φ₂ : L₂ ↪ M) (φ₁ : L₁ ↪ {x : L₂ ⊕ M // matching φ₂ x = x}) (l : L₁) :
    joinEmb φ₂ φ₁ (Sum.inl l) = freeLeg φ₂ (φ₁ l) :=
  rfl

/-- A leg of the family glued first goes where `φ₂` sends it. -/
theorem joinEmb_inr (φ₂ : L₂ ↪ M) (φ₁ : L₁ ↪ {x : L₂ ⊕ M // matching φ₂ x = x}) (l : L₂) :
    joinEmb φ₂ φ₁ (Sum.inr l) = φ₂ l :=
  rfl

variable [Fintype L₁] [DecidableEq L₂]

/-- The legs left free by the two stages are the legs left free by the gluing at once. -/
def stageLegEquiv (φ₂ : L₂ ↪ M) (φ₁ : L₁ ↪ {x : L₂ ⊕ M // matching φ₂ x = x}) :
    {y : L₁ ⊕ {x : L₂ ⊕ M // matching φ₂ x = x} // matching φ₁ y = y} ≃
      {x : (L₁ ⊕ L₂) ⊕ M // matching (joinEmb φ₂ φ₁) x = x} where
  toFun y := ⟨Sum.inr (freeLeg φ₂ (freeLeg φ₁ y)), matching_inr_of_not_exists _ (by
    rintro ⟨l | l, hl⟩
    · exact freeLeg_ne φ₁ y l (freeLeg_injective φ₂ hl)
    · exact freeLeg_ne φ₂ _ l hl)⟩
  invFun x := ⟨Sum.inr ⟨Sum.inr (freeLeg (joinEmb φ₂ φ₁) x), matching_inr_of_not_exists _
      fun ⟨l, hl⟩ => freeLeg_ne (joinEmb φ₂ φ₁) x (Sum.inr l) hl⟩,
    matching_inr_of_not_exists _ fun ⟨l, hl⟩ =>
      freeLeg_ne (joinEmb φ₂ φ₁) x (Sum.inl l) (by rw [joinEmb_inl, hl]; rfl)⟩
  left_inv y := by
    apply freeLeg_injective φ₁
    apply freeLeg_injective φ₂
    rfl
  right_inv x := by
    apply freeLeg_injective (joinEmb φ₂ φ₁)
    rfl

end joinEmb

end Diagram

end Jacobi
