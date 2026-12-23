/-
The ends of composites over orbifolds in the order of their parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LongNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReindexedForms

/-!
# The ends of composites over orbifolds

At a long neck in a composite the ends of the parts are listed in another order: those which are
joined come first.

## Main definitions

* `FurtherProofs.Orbifold.Bordism.leftOrder`,
  `FurtherProofs.Orbifold.Bordism.rightOrder`: the orders of the ends of the parts.

## Main results

* `FurtherProofs.Orbifold.Bordism.Model.isReindexed_leftEnds`,
  `FurtherProofs.Orbifold.Bordism.Model.isReindexed_rightEnds`,
  `FurtherProofs.Orbifold.Bordism.Model.isReindexed_outerEnds`
-/

open Function

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open SliceType

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type}

section Order

variable (ι₁ ι₂ κ₁ κ₂ η η') [IsEmpty η']

/-- The ends of the first part of a composite.  Those which are joined come first. -/
def leftOrder : η ⊕ ι₁ ⊕ κ₁ ≃ (ι₁ ⊕ η') ⊕ κ₁ ⊕ η where
  toFun := Sum.elim (fun k => .inr (.inr k)) (Sum.map .inl .inl)
  invFun := Sum.elim (Sum.elim (fun i => .inr (.inl i)) isEmptyElim)
    (Sum.elim (fun k => .inr (.inr k)) .inl)
  left_inv := by rintro (k | i | k) <;> rfl
  right_inv := by
    rintro ((i | k) | (k | k))
    exacts [rfl, isEmptyElim k, rfl, rfl]

/-- The ends of the second part of a composite.  Those which are joined come first. -/
def rightOrder : η ⊕ ι₂ ⊕ κ₂ ≃ (ι₂ ⊕ η) ⊕ κ₂ ⊕ η' where
  toFun := Sum.elim (fun k => .inl (.inr k)) (Sum.map .inl .inl)
  invFun := Sum.elim (Sum.elim (fun i => .inr (.inl i)) .inl)
    (Sum.elim (fun k => .inr (.inr k)) isEmptyElim)
  left_inv := by rintro (k | i | k) <;> rfl
  right_inv := by
    rintro ((i | k) | (k | k))
    exacts [rfl, rfl, rfl, isEmptyElim k]

end Order

variable {𝒮 : Type*} [SliceType 𝒮] {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮}
  {K : η → 𝒮} {K' : η' → 𝒮}

theorem Model.isReindexed_leftEnds [IsEmpty η'] {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
    (m : L.Model) : m.leftEnds.IsReindexed m.ends (leftOrder ι₁ κ₁ η η') where
  slice_eq := by rintro (k | i | k) <;> rfl
  sign_eq := by rintro (k | i | k) <;> rfl
  time_eq := rfl
  endAt_heq := by rintro (k | i | k) <;> rfl

theorem Model.isReindexed_rightEnds [IsEmpty η'] {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
    (m : R.Model) : m.rightEnds.IsReindexed m.ends (rightOrder ι₂ κ₂ η η') where
  slice_eq := by rintro (k | i | k) <;> rfl
  sign_eq := by rintro (k | i | k) <;> rfl
  time_eq := rfl
  endAt_heq := by rintro (k | i | k) <;> rfl

variable {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} (m : X.Model)

theorem Model.isReindexed_outerEnds :
    m.outerEnds.IsReindexed m.ends (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂) where
  slice_eq := by rintro ((i | k) | (i | k)) <;> rfl
  sign_eq := by rintro ((i | k) | (i | k)) <;> rfl
  time_eq := rfl
  endAt_heq := by rintro ((i | k) | (i | k)) <;> rfl

theorem Model.isReindexed_ends :
    m.ends.IsReindexed m.outerEnds (Equiv.sumSumSumComm ι₁ ι₂ κ₁ κ₂) where
  slice_eq := by rintro ((i | k) | (i | k)) <;> rfl
  sign_eq := by rintro ((i | k) | (i | k)) <;> rfl
  time_eq := rfl
  endAt_heq := by rintro ((i | k) | (i | k)) <;> rfl

end FurtherProofs.Orbifold.Bordism
