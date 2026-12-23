import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.SignedHandle
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.Basic

/-!
# Gluing patterns and the positions of their handles

The proofs describe a gluing pattern by a bijection from the pairs of a handle and a truth value,
which says whether an end is the second one, to the places on the boundary of the disc.  Officially
the ends form the sum of two copies of the handles.  The positions linked, nested and unlinked of
two handles, which the proofs state as relations, are the values of the official signed position:
the relation holds for two handles in the order of their numbers when the sign is positive, and in
the opposite order when it is negative.

## Main definitions

* `Published2.Links.FactorizationHomology.patternEquiv`: the gluing patterns correspond one to one.

## Main results

* `Published2.Links.FactorizationHomology.isLinked_iff`,
  `Published2.Links.FactorizationHomology.isNested_iff`,
  `Published2.Links.FactorizationHomology.isUnlinked_iff`: the three positions.
-/

namespace Published2.Links.FactorizationHomology

variable {n : ℕ}

/-- The gluing patterns of the proofs correspond one to one to the official ones, each end keeping
its place. -/
def patternEquiv : Canon.GluingPattern n ≃ GluingPattern n where
  toFun P :=
    { toEquiv := ((Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)).symm.trans P.place
      lt' := P.lt }
  invFun := _root_.FactorizationHomology.Bridge.ofPattern
  left_inv P := (Canon.GluingPattern.mk.injEq _ _ _ _).mpr
    (Equiv.ext fun ⟨_, b⟩ => by cases b <;> rfl)
  right_inv P := (Surface.GluingPattern.mk.injEq _ _ _ _).mpr
    (Equiv.ext fun x => by cases x <;> rfl)

/-- The six signed positions of two handles. -/
theorem signedHandlePosition_iff (P : Canon.GluingPattern n) {i j : Fin n} (h : i < j) :
    ((patternEquiv P).signedHandlePosition i j h = (.linked, 1) ↔ P.IsLinked i j) ∧
      ((patternEquiv P).signedHandlePosition i j h = (.linked, -1) ↔ P.IsLinked j i) ∧
      ((patternEquiv P).signedHandlePosition i j h = (.nested, 1) ↔ P.IsNested i j) ∧
      ((patternEquiv P).signedHandlePosition i j h = (.nested, -1) ↔ P.IsNested j i) ∧
      ((patternEquiv P).signedHandlePosition i j h = (.unlinked, 1) ↔ P.IsUnlinked i j) ∧
      ((patternEquiv P).signedHandlePosition i j h = (.unlinked, -1) ↔ P.IsUnlinked j i) := by
  have hi : P.fst i < P.snd i := P.lt i
  have hj : P.fst j < P.snd j := P.lt j
  have h₁ : P.fst i ≠ P.fst j := fun e => h.ne (congrArg Prod.fst (P.place.injective e))
  have h₂ : P.snd i ≠ P.snd j := fun e => h.ne (congrArg Prod.fst (P.place.injective e))
  have h₃ : P.fst i ≠ P.snd j := fun e => nomatch congrArg Prod.snd (P.place.injective e)
  have h₄ : P.snd i ≠ P.fst j := fun e => nomatch congrArg Prod.snd (P.place.injective e)
  have e₁ : ∀ k, (patternEquiv P).foot (.inl k) = P.fst k := fun _ => rfl
  have e₂ : ∀ k, (patternEquiv P).foot (.inr k) = P.snd k := fun _ => rfl
  simp only [GluingPattern.signedHandlePosition, GluingPattern.handlePosition, e₁, e₂,
    Canon.GluingPattern.IsLinked, Canon.GluingPattern.IsNested, Canon.GluingPattern.IsUnlinked,
    Prod.mk.injEq]
  rcases lt_or_gt_of_ne h₁ with hlt | hlt
  · simp only [if_pos hlt]
    split_ifs <;> simp <;> omega
  · simp only [if_neg hlt.not_gt]
    split_ifs <;> simp <;> omega

/-- **Linked handles.**  A handle is linked with another one and starts first, in the sense of the
proofs, exactly when the two are positively linked in this order of their numbers, or negatively in
the opposite order. -/
theorem isLinked_iff (P : Canon.GluingPattern n) (i j : Fin n) :
    P.IsLinked i j ↔
      (∃ h : i < j, (patternEquiv P).signedHandlePosition i j h = (.linked, 1)) ∨
        ∃ h : j < i, (patternEquiv P).signedHandlePosition j i h = (.linked, -1) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt, (signedHandlePosition_iff P h).1]
  · simp [Canon.GluingPattern.IsLinked]
  · simp [h, h.not_gt, (signedHandlePosition_iff P h).2.1]

/-- **Nested handles.**  A handle contains another one, in the sense of the proofs, exactly when the
two are positively nested in this order of their numbers, or negatively in the opposite order. -/
theorem isNested_iff (P : Canon.GluingPattern n) (i j : Fin n) :
    P.IsNested i j ↔
      (∃ h : i < j, (patternEquiv P).signedHandlePosition i j h = (.nested, 1)) ∨
        ∃ h : j < i, (patternEquiv P).signedHandlePosition j i h = (.nested, -1) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt, (signedHandlePosition_iff P h).2.2.1]
  · simp [Canon.GluingPattern.IsNested]
  · simp [h, h.not_gt, (signedHandlePosition_iff P h).2.2.2.1]

/-- **Unlinked handles.**  A handle lies before another one, in the sense of the proofs, exactly
when the two are positively unlinked in this order of their numbers, or negatively in the opposite
order. -/
theorem isUnlinked_iff (P : Canon.GluingPattern n) (i j : Fin n) :
    P.IsUnlinked i j ↔
      (∃ h : i < j, (patternEquiv P).signedHandlePosition i j h = (.unlinked, 1)) ∨
        ∃ h : j < i, (patternEquiv P).signedHandlePosition j i h = (.unlinked, -1) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt, (signedHandlePosition_iff P h).2.2.2.2.1]
  · simp [Canon.GluingPattern.IsUnlinked, (P.lt i).le]
  · simp [h, h.not_gt, (signedHandlePosition_iff P h).2.2.2.2.2]

end Published2.Links.FactorizationHomology
