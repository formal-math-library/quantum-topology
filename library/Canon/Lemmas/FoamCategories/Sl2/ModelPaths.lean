/-
The colourings of the model of foams are the colourings of ladders by moved pigments.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Move
import Canon.Lemmas.FoamCategories.Sl2.LadderMoveColouring

/-!
# Paths of the model of foams

The model of foams moves one or both pigments along a rung; read on the two uprights of the rung
this is the raising or lowering of as many pigments.  So the paths of the model between two
colourings are the coloured paths of ladders, with the same lists of colourings.

## Main results

* `FoamCat.Sl2.rungStep_colour_iff`: the two descriptions of a rung agree.
* `FoamCat.Sl2.isChain_colour_iff`: so do the paths.
-/

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A pigment moves along a step, in bits. -/
theorem canMove_iff_local (a : Step m) (p : Bool) (R : Colouring m) :
    Colouring.CanMove a p R ↔
      Colouring.localPart a.2 R p (decide (a.1 = 1)) = true ∧
        Colouring.localPart a.2 R p (!decide (a.1 = 1)) = false := by
  rcases Int.units_eq_one_or a.1 with e | e <;>
    simp [Colouring.CanMove, Colouring.localPart, Step.source, Step.target, Step.left, Step.right,
      lo, hi, e, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The bits of the pigment that moved. -/
theorem localPart_move (a : Step m) (p c h : Bool) (R : Colouring m) :
    Colouring.localPart a.2 (Colouring.move a p R) c h =
      if c = p then decide (h = !decide (a.1 = 1)) else Colouring.localPart a.2 R c h := by
  rcases Int.units_eq_one_or a.1 with e | e <;> cases h <;> by_cases hc : c = p <;>
    simp [Colouring.move, Colouring.localPart, Step.source, Step.target, Step.left, Step.right,
      lo, hi, e, hc, Fin.ext_iff, show (-1 : ℤˣ) ≠ 1 by decide]

/-- A move changes nothing away from its node. -/
theorem agreeAway_move (a : Step m) (p : Bool) (R : Colouring m) :
    Colouring.AgreeAway a.2 (Colouring.move a p R) R := fun c s h₁ h₂ => by
  refine Colouring.move_of_site ?_ ?_ <;>
    rcases Int.units_eq_one_or a.1 with e | e <;>
    simp [Step.source, Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide] <;> assumption

set_option synthInstance.maxSize 1000 in
/-- A rung in bits is the move of one or both pigments, in bits. -/
theorem localRung_iff_moves : ∀ b L R,
    (Colouring.LocalRung b 1 L R ↔ ∃ p, (R p b = true ∧ R p (!b) = false) ∧
      ∀ c h, L c h = if c = p then decide (h = !b) else R c h) ∧
    (Colouring.LocalRung b 2 L R ↔
      (∀ p, R p b = true ∧ R p (!b) = false) ∧ ∀ c h, L c h = decide (h = !b)) := by
  decide +kernel

/-- The two descriptions of the colourings of a rung agree. -/
theorem rungStep_colour_iff (l : Rung m) (L R : Colouring m) :
    Colouring.rungStep l.colour L R ↔ Colouring.rungMove l L R := by
  cases l with
  | single a =>
    refine (and_congr_right fun _ => (localRung_iff_moves _ _ _).1).trans ⟨?_, ?_⟩
    · rintro ⟨haway, p, hp, hL⟩
      refine ⟨p, (canMove_iff_local a p R).2 hp, (Colouring.eq_iff_localPart (i := a.2)).2
        ⟨haway.trans (agreeAway_move a p R).symm, ?_⟩⟩
      funext c h
      rw [localPart_move]
      exact hL c h
    · rintro ⟨p, hp, rfl⟩
      exact ⟨agreeAway_move a p R, p, (canMove_iff_local a p R).1 hp,
        fun c h => localPart_move a p c h R⟩
  | double a =>
    refine (and_congr_right fun _ => (localRung_iff_moves _ _ _).2).trans ⟨?_, ?_⟩
    · rintro ⟨haway, hp, hL⟩
      refine ⟨false, (canMove_iff_local a _ R).2 (hp _), (canMove_iff_local a _ R).2 (hp _),
        (Colouring.eq_iff_localPart (i := a.2)).2
          ⟨haway.trans ((agreeAway_move a _ _).trans (agreeAway_move a _ R)).symm, ?_⟩⟩
      funext c h
      rw [localPart_move, localPart_move]
      have h' := hL c h
      cases c <;> simp [Rung.colour, Rung.step] at h' ⊢ <;>
        exact h'.trans (decide_eq_decide.2 Iff.rfl)
    · rintro ⟨p, hp, hp', rfl⟩
      refine ⟨(agreeAway_move a _ _).trans (agreeAway_move a _ R), fun q => ?_, fun c h => ?_⟩
      · rcases Bool.eq_or_eq_not q p with e | e <;> subst e
        · exact (canMove_iff_local a _ R).1 hp
        · exact (canMove_iff_local a _ R).1 hp'
      · show Colouring.localPart a.2 _ c h = _
        rw [localPart_move, localPart_move]
        rcases Bool.eq_or_eq_not c p with e | e <;> subst e <;>
          simp [Rung.colour, Rung.step] <;> exact decide_eq_decide.2 Iff.rfl

/-- The chains of the two descriptions agree. -/
theorem isChain_colour_iff : ∀ {w : List (Rung m)} {s : List (Colouring m)},
    PresentedBicategory.IsChain Colouring.rungStep (w.map Rung.colour) s ↔
      PresentedBicategory.IsChain Colouring.rungMove w s
  | [], _ => Iff.rfl
  | l :: w, s => by
    simp only [List.map_cons, PresentedBicategory.IsChain, rungStep_colour_iff, isChain_colour_iff (w := w)]

/-- The model's labels of a colouring are the given ones exactly when it has these labels. -/
theorem labels_eq_iff {R : Colouring m} {ℓ : Labels m} :
    Colouring.labels R = ℓ ↔ HasLabels R ℓ := by
  have key : ∀ s, Colouring.count R s = (Colouring.number R s : ℤ) := fun s => by
    unfold Colouring.count Colouring.occ Colouring.number
    cases R false s <;> cases R true s <;> rfl
  simp only [funext_iff, HasLabels, key, Fin.ext_iff, Colouring.labels_val, Nat.cast_inj]

end FoamCat.Sl2
