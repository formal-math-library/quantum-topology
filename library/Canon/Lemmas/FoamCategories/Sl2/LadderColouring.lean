/-
Colourings of ladder webs and their labels.
-/
import Canon.FoamCategories.Sl2.LadderWeb
import Canon.Bicategory.Presented.Diagram
import Canon.Lemmas.FoamCategories.Sl2.MoveColouring
import Canon.Lemmas.FoamCategories.Sl2.ExchangeColouring

/-!
# Colourings of ladder webs

A rung of a ladder web moves as many pigments as its label.  Its colourings are paths, the labels
of the regions follow the action of the rungs, and over a sequence of zeros and twos there is one
colouring of the ends.

## Main definitions

* `FoamCat.Sl2.Rung.colour`: a rung as a rung of colourings.
* `FoamCat.Sl2.HasLabels`: a colouring has the given labels.
* `FoamCat.Sl2.baseColouring`: the colouring of a sequence of zeros and twos.

## Main results

* `FoamCat.Sl2.hasLabels_of_between`: a path has the labels of its ladder.
-/

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A rung as a move of pigments: its node, whether it raises, and how many pigments move. -/
def Rung.colour (l : Rung m) : Fin (m - 1) × Bool × ℕ :=
  (l.step.2, decide (l.step.1 = 1), l.label)

/-- The colouring has the labels `ℓ`. -/
def HasLabels (R : Colouring m) (ℓ : Labels m) : Prop :=
  ∀ s, Colouring.count R s = (ℓ s : ℕ)

/-- The colouring with both pigments on the uprights labelled `2` and none elsewhere. -/
def baseColouring (ℓ : Labels m) : Colouring m :=
  fun _ s => decide (ℓ s = 2)

/-- The colouring of zeros and twos has their labels. -/
theorem hasLabels_baseColouring {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) :
    HasLabels (baseColouring ℓ) ℓ := fun s => by
  rcases h02 s with e | e <;> simp [Colouring.count, Colouring.occ, baseColouring, e]

/-- It is the only colouring with these labels. -/
theorem eq_baseColouring {ℓ : Labels m} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {R : Colouring m}
    (h : HasLabels R ℓ) : R = baseColouring ℓ := by
  funext a s
  have := h s
  rcases h02 s with e | e <;> cases a <;>
    cases h₀ : R false s <;> cases h₁ : R true s <;>
    simp_all [Colouring.count, Colouring.occ, baseColouring]

/-- A rung moves its number of pigments from the upright it leaves to the one it reaches. -/
theorem localRung_count : ∀ b L R (r : Fin 3), Colouring.LocalRung b r L R →
    Colouring.localCount L (!b) = Colouring.localCount R (!b) + r ∧
      Colouring.localCount L b + r = Colouring.localCount R b := by decide +kernel

/-- The labels of the two uprights of a rung, as counts of bits. -/
theorem localCount_eq {l : Rung m} {R : Colouring m} {μ : Labels m} (h : HasLabels R μ) :
    Colouring.localCount (Colouring.localPart l.step.2 R) (!decide (l.step.1 = 1)) =
        μ l.step.target ∧
      Colouring.localCount (Colouring.localPart l.step.2 R) (decide (l.step.1 = 1)) =
        μ l.step.source := by
  refine ⟨Colouring.localCount_of_count ?_, Colouring.localCount_of_count ?_⟩
  all_goals
    rw [h]
    rcases Int.units_eq_one_or l.step.1 with e | e <;>
      simp [Step.source, Step.target, Step.left, Step.right, lo, hi, e,
        show (-1 : ℤˣ) ≠ 1 by decide]

/-- The labels on the left of a rung follow its action. -/
theorem hasLabels_of_step {l : Rung m} {L R : Colouring m} {μ μ' : Labels m}
    (hs : Colouring.rungStep l.colour L R) (hR : HasLabels R μ)
    (hl : l.act (some μ) = some μ') : HasLabels L μ' := by
  obtain ⟨haway, hloc⟩ := hs
  have hr : l.label < 3 := by cases l <;> simp [Rung.label]
  obtain ⟨e₁, e₂⟩ := localRung_count _ _ _ ⟨l.label, hr⟩ hloc
  obtain ⟨t₁, t₂⟩ := localCount_eq (l := l) hR
  simp only [Rung.colour] at e₁ e₂ haway
  rw [t₁] at e₁
  rw [t₂] at e₂
  have hne := l.step.source_ne_target
  simp only [Rung.act] at hl
  split_ifs at hl with hc
  obtain rfl := Option.some.inj hl
  intro u
  by_cases ht : u = l.step.target
  · subst ht
    rw [Function.update_self]
    have hi' := Colouring.count_eq_localCount (i := l.step.2) (!decide (l.step.1 = 1)) L
    rw [show (if (!decide (l.step.1 = 1)) = true then hi l.step.2 else lo l.step.2) =
      l.step.target from ite_target l.step] at hi'
    rw [hi', e₁]
  · rw [Function.update_of_ne ht]
    by_cases hs : u = l.step.source
    · subst hs
      rw [Function.update_self]
      have lo' := Colouring.count_eq_localCount (i := l.step.2) (decide (l.step.1 = 1)) L
      rw [show (if decide (l.step.1 = 1) = true then hi l.step.2 else lo l.step.2) =
        l.step.source from ite_source l.step] at lo'
      rw [lo']
      show (Colouring.localCount _ _ : ℤ) = ((μ l.step.source - l.label : ℕ) : ℤ)
      rw [← e₂, Nat.add_sub_cancel]
    · rw [Function.update_of_ne hs, ← hR u]
      have hside : u ≠ lo l.step.2 ∧ u ≠ hi l.step.2 := by
        rcases Int.units_eq_one_or l.step.1 with e | e <;>
          simp [Step.source, Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide] at ht hs <;>
          exact ⟨by assumption, by assumption⟩
      unfold Colouring.count Colouring.occ
      rw [haway false u hside.1 hside.2, haway true u hside.1 hside.2]
where
  /-- The upright a rung reaches, in bits. -/
  ite_target (a : Step m) :
      (if (!decide (a.1 = 1)) = true then hi a.2 else lo a.2) = a.target := by
    rcases Int.units_eq_one_or a.1 with e | e <;>
      simp [Step.target, Step.left, Step.right, lo, hi, e, show (-1 : ℤˣ) ≠ 1 by decide]
  /-- The upright a rung leaves, in bits. -/
  ite_source (a : Step m) :
      (if decide (a.1 = 1) = true then hi a.2 else lo a.2) = a.source := by
    rcases Int.units_eq_one_or a.1 with e | e <;>
      simp [Step.source, Step.left, Step.right, lo, hi, e, show (-1 : ℤˣ) ≠ 1 by decide]

/-- A path of a ladder has the labels that the ladder gives. -/
theorem hasLabels_of_between : ∀ {w : List (Rung m)} {L R : Colouring m} {ℓ μ : Labels m},
    Between Colouring.rungStep (w.map Rung.colour) L R → HasLabels R ℓ →
      wordAct Rung.act w (some ℓ) = some μ → HasLabels L μ
  | [], L, R, ℓ, μ, s, hR, h => by
    obtain rfl := Option.some.inj h
    exact (Between.nilEquiv s).down ▸ hR
  | l :: w, L, R, ℓ, μ, s, hR, h => by
    rw [wordAct_cons] at h
    rcases hw : wordAct Rung.act w (some ℓ) with _ | ν
    · simp [hw] at h
    · rw [hw] at h
      let z := Between.appendEquiv Colouring.rungStep [l.colour] (w.map Rung.colour) L R s
      exact hasLabels_of_step (Between.oneEquiv z.2.1).down
        (hasLabels_of_between z.2.2 hR hw) h

end FoamCat.Sl2
