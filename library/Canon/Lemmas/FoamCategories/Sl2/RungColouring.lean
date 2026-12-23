/-
Colourings of thin and thick rungs, and of the moves that reduce closed ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.ColouringModel.Colouring
import Canon.Lemmas.FoamCategories.Sl2.PathsBetween
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card

/-!
# Colourings of rungs

A rung moves `r` of the two pigments across.  Only the two uprights at the rung change, so a
question about the colourings of short words in one rung is one about four bits for each region.
With given colourings of the two ends, the pairs of rungs removed or replaced by the moves of a
closed ladder have at most one colouring, except the circle, which has one for each pigment.

## Main definitions

* `FoamCat.Sl2.Colouring.rungStep`: the colourings on the two sides of a rung.

## Main results

* `FoamCat.Sl2.Colouring.twoRung_iff`: pairs of rungs at one place, read on their two uprights.
-/

namespace FoamCat.Sl2.Colouring

variable {m : ℕ}

/-- The bits of a region at the two uprights of a rung: pigment, then whether it is the second. -/
abbrev Local : Type := Bool → Bool → Bool

/-- The part of a colouring at the uprights of `i`. -/
def localPart (i : Fin (m - 1)) (R : Colouring m) : Local :=
  fun a h => R a (if h = true then hi i else lo i)

/-- Two colourings agree away from the uprights of `i`. -/
def AgreeAway (i : Fin (m - 1)) (L R : Colouring m) : Prop :=
  ∀ a s, s ≠ lo i → s ≠ hi i → L a s = R a s

/-- The colouring with the given bits at the uprights of `i` and those of `R` elsewhere. -/
def setLocal (i : Fin (m - 1)) (R : Colouring m) (p : Local) : Colouring m :=
  fun a s => if s = lo i then p a false else if s = hi i then p a true else R a s

/-- The number of pigments on one of the two uprights. -/
def localCount (p : Local) (h : Bool) : ℕ :=
  (p false h).toNat + (p true h).toNat

/-- The pigment `a` moves from the second to the first upright. -/
def LocalMoved (a : Bool) (L R : Local) : Prop :=
  L a false = true ∧ L a true = false ∧ R a false = false ∧ R a true = true

/-- The pigment `a` stays. -/
def LocalStays (a : Bool) (L R : Local) : Prop :=
  L a false = R a false ∧ L a true = R a true

/-- Whether a pigment moves is decided on the four bits. -/
instance (a : Bool) (L R : Local) : Decidable (LocalMoved a L R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Whether a pigment stays is decided on the four bits. -/
instance (a : Bool) (L R : Local) : Decidable (LocalStays a L R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Going from `R` to `L` raises exactly `r` pigments and moves nothing else. -/
def LocalRaise (r : ℕ) (L R : Local) : Prop :=
  (∀ a, LocalMoved a L R ∨ LocalStays a L R) ∧
    (if LocalMoved false L R then 1 else 0) + (if LocalMoved true L R then 1 else 0) = r

/-- Whether the bits raise a given number of pigments is decidable. -/
instance (r : ℕ) (L R : Local) : Decidable (LocalRaise r L R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The bits on the two sides of a rung. -/
def LocalRung (b : Bool) (r : ℕ) (L R : Local) : Prop :=
  if b = true then LocalRaise r L R else LocalRaise r R L

/-- Whether the bits are those of a rung is decidable. -/
instance (b : Bool) (r : ℕ) (L R : Local) : Decidable (LocalRung b r L R) :=
  if h : b = true then decidable_of_iff (LocalRaise r L R) (by simp [LocalRung, h])
  else decidable_of_iff (LocalRaise r R L) (by simp [LocalRung, h])

/-- The colourings `L` on the left and `R` on the right of a rung at `i` that raises `r` pigments,
or lowers them. -/
def rungStep (x : Fin (m - 1) × Bool × ℕ) (L R : Colouring m) : Prop :=
  AgreeAway x.1 L R ∧ LocalRung x.2.1 x.2.2 (localPart x.1 L) (localPart x.1 R)

variable {i : Fin (m - 1)} {L M R : Colouring m} {p : Local}

/-- The bits put in are the bits read off. -/
@[simp]
theorem localPart_setLocal : localPart i (setLocal i R p) = p := by
  funext a h
  cases h <;> simp [localPart, setLocal, (lo_ne_hi i).symm]

/-- Putting in bits changes nothing away from the rung. -/
theorem agreeAway_setLocal : AgreeAway i (setLocal i R p) R :=
  fun a s h₁ h₂ => by simp [setLocal, h₁, h₂]

/-- Agreement away from the rung is symmetric. -/
theorem AgreeAway.symm (h : AgreeAway i L R) : AgreeAway i R L :=
  fun a s h₁ h₂ => (h a s h₁ h₂).symm

/-- Agreement away from the rung is transitive. -/
theorem AgreeAway.trans (h : AgreeAway i L M) (h' : AgreeAway i M R) : AgreeAway i L R :=
  fun a s h₁ h₂ => (h a s h₁ h₂).trans (h' a s h₁ h₂)

/-- A colouring is its bits at the rung and the rest. -/
theorem AgreeAway.eq_setLocal (h : AgreeAway i L R) : L = setLocal i R (localPart i L) := by
  funext a s
  by_cases h₁ : s = lo i
  · subst h₁
    simp [setLocal, localPart]
  · by_cases h₂ : s = hi i
    · subst h₂
      simp [setLocal, localPart, h₁]
    · simp [setLocal, h₁, h₂, h a s h₁ h₂]

/-- The bits at an upright of the rung count its label. -/
theorem count_eq_localCount (h : Bool) (R : Colouring m) :
    count R (if h = true then hi i else lo i) = (localCount (localPart i R) h : ℤ) := by
  unfold count occ localCount localPart
  cases R false (if h = true then hi i else lo i) <;>
    cases R true (if h = true then hi i else lo i) <;> rfl

/-- Equal ends: equal bits and agreement away. -/
theorem eq_iff_localPart : L = R ↔ AgreeAway i L R ∧ localPart i L = localPart i R := by
  refine ⟨fun h => h ▸ ⟨fun _ _ _ _ => rfl, rfl⟩, fun h => ?_⟩
  rw [h.1.eq_setLocal, h.2]
  exact (AgreeAway.eq_setLocal (i := i) fun _ _ _ _ => rfl).symm

/-- **Two rungs at one place, read locally.** The colourings between two rungs at `i` with given
ends are the bits between them, and the ends agree away from `i`. -/
def twoRungEquiv (x y : Bool × ℕ) :
    {M // rungStep (i, x.1, x.2) L M ∧ rungStep (i, y.1, y.2) M R} ≃
      {q : Local // AgreeAway i L R ∧ LocalRung x.1 x.2 (localPart i L) q ∧
        LocalRung y.1 y.2 q (localPart i R)} where
  toFun M := ⟨localPart i M.1, M.2.1.1.trans M.2.2.1, M.2.1.2, M.2.2.2⟩
  invFun q := ⟨setLocal i R q.1, ⟨q.2.1.trans agreeAway_setLocal.symm, by simpa using q.2.2.1⟩,
    agreeAway_setLocal, by simpa using q.2.2.2⟩
  left_inv M := Subtype.ext M.2.2.1.eq_setLocal.symm
  right_inv q := Subtype.ext localPart_setLocal

/-- A question about two rungs at one place is one about their bits. -/
theorem twoRung_iff {x y : Bool × ℕ} :
    (∃ M, rungStep (i, x.1, x.2) L M ∧ rungStep (i, y.1, y.2) M R) ↔
      AgreeAway i L R ∧
        ∃ q, LocalRung x.1 x.2 (localPart i L) q ∧ LocalRung y.1 y.2 q (localPart i R) := by
  constructor
  · rintro ⟨M, h⟩
    exact ⟨(twoRungEquiv x y ⟨M, h⟩).2.1, _, (twoRungEquiv x y ⟨M, h⟩).2.2⟩
  · rintro ⟨h, q, hq⟩
    exact ⟨_, ((twoRungEquiv x y).symm ⟨q, h, hq⟩).2⟩

end FoamCat.Sl2.Colouring
