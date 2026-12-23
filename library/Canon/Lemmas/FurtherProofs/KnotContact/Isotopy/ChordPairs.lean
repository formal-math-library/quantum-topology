/-
Cobordisms between links whose chords correspond up to pairs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.LocalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearTrivial
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Strip

/-!
# Small steps

The chords of two links near one limit correspond, up to pairs of chords near the degenerate chords
of the limit.  For regular data between them there is exactly one disc with a single letter for each
chord and for each pair, and all letters of the other discs are shorter.  The algebras are compared
with these properties alone.

## Main definitions

* `KnotContact.HasPairs J e`, `KnotContact.HasShortLetters J e w`: the discs of one link.
* `KnotContact.Cobordism.IsSmallStep C e₀ e₁ w₀ w₁`: the discs of a cobordism.
-/

noncomputable section

namespace KnotContact

/-- The name of a chord, one for both chords of a pair. -/
def pairName {X I Q : Type*} (e : I ⊕ (Q ⊕ Q) ≃ X) (c : X) : I ⊕ Q :=
  (e.symm c).map id (Sum.elim id id)

section Link

variable {K : SpaceKnot} {p : Space} (J : Phase → Phase →L[ℝ] Phase) {I Q : Type*}
  (e : I ⊕ (Q ⊕ Q) ≃ LinkChord K p)

/-- Some chords form pairs, with exactly one strip from the first chord of a pair to the second. -/
structure HasPairs : Prop where
  /-- The chords of a pair are of one kind. -/
  isPure_iff : ∀ q, (e (.inr (.inl q))).IsPure ↔ (e (.inr (.inr q))).IsPure
  /-- Their degrees differ by one. -/
  degree_eq : ∀ q, (e (.inr (.inl q))).degree = (e (.inr (.inr q))).degree + 1
  /-- There is a strip. -/
  exists_isStrip : ∀ q, ∃ D : LinkDisc K p J, D.IsStrip (e (.inr (.inl q))) (e (.inr (.inr q)))
  /-- Any two strips agree up to the symmetries. -/
  isMoved : ∀ q (D D' : LinkDisc K p J), D.IsStrip (e (.inr (.inl q))) (e (.inr (.inr q))) →
    D'.IsStrip (e (.inr (.inl q))) (e (.inr (.inr q))) →
      HalfMap.IsMoved (Units.posSubgroup ℝ) D.isDisc.halfMap D'.isDisc.halfMap

/-- The letters of a disc have smaller ranks than the chord at infinity, unless there is one letter
alone and it is this chord or belongs to its pair. -/
def HasShortLetters (w : I ⊕ Q → ℕ) : Prop :=
  ∀ D : LinkDisc K p J, D.IsDifferentialShape →
    (∀ i, w (pairName e (D.chord i)) < w (pairName e D.top)) ∨
      D.arity = 1 ∧ ∀ i, pairName e (D.chord i) = pairName e D.top

end Link

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- A regular cobordism that changes the data little.  The chords `e₁ (inl i)` and `e₀ (inl i)`
correspond, and the others form pairs. -/
structure IsSmallStep {I Q₀ Q₁ : Type*} (e₀ : I ⊕ (Q₀ ⊕ Q₀) ≃ LinkChord K₀ p₀)
    (e₁ : I ⊕ (Q₁ ⊕ Q₁) ≃ LinkChord K₁ p₁) (w₀ : I ⊕ Q₀ → ℕ) (w₁ : I ⊕ Q₁ → ℕ) : Prop where
  /-- The pairs below. -/
  lower : HasPairs J₀ e₀
  /-- The pairs above. -/
  upper : HasPairs J₁ e₁
  /-- The discs below. -/
  lower_short : HasShortLetters J₀ e₀ w₀
  /-- The discs above. -/
  upper_short : HasShortLetters J₁ e₁ w₁
  /-- The frames of the target are frames. -/
  isShort : C.IsShort
  /-- The diffeomorphism is near the identity. -/
  norm_fderiv_sub_le : ∀ q, ‖fderiv ℝ C.map q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4
  /-- The discs that are counted are regular, if short discs above are. -/
  isRegular : ∀ D : C.Disc, D.IsCountedShape → (∀ E : LinkDisc K₁ p₁ J₁, E.top = D.top →
    E.arity = 0 ∨ E.arity = 1 ∧ E.IsProductShape → E.IsRegular) → D.problem.IsRegular
  /-- Corresponding chords have equal ranks. -/
  rank_eq : ∀ i, w₀ (.inl i) = w₁ (.inl i)
  /-- They are of one kind. -/
  isPure_iff : ∀ i, (e₀ (.inl i)).IsPure ↔ (e₁ (.inl i)).IsPure
  /-- They have equal degrees. -/
  degree_eq : ∀ i, (e₀ (.inl i)).degree = (e₁ (.inl i)).degree
  /-- There is a strip between them. -/
  exists_isStrip : ∀ i, ∃ D : C.Disc, D.IsStrip (e₁ (.inl i)) (e₀ (.inl i))
  /-- Any two strips agree up to symmetries of the half plane. -/
  isMoved : ∀ i (D D' : C.Disc), D.IsStrip (e₁ (.inl i)) (e₀ (.inl i)) →
    D'.IsStrip (e₁ (.inl i)) (e₀ (.inl i)) →
      HalfMap.IsMoved ⊥ D.isDisc.halfMap D'.isDisc.halfMap
  /-- The letters of all other discs have smaller ranks than the chord at infinity. -/
  short : ∀ (D : C.Disc) (b : Fin D.arity → LinkChord K₀ p₀), (∀ i, D.chord i = .inl (b i)) →
    (∀ i, w₀ (pairName e₀ (b i)) < w₁ (pairName e₁ D.top)) ∨
      ∃ i, D.IsStrip (e₁ (.inl i)) (e₀ (.inl i))

end Cobordism

end KnotContact

end
