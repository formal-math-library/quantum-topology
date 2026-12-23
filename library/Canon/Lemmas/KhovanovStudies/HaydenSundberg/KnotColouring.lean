/-
The knot of Hayden and Sundberg is knotted.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Lemmas.Diagram.QuandleColouring
import Mathlib.GroupTheory.Perm.Sign

/-!
# The diagram of `J` is knotted

The diagram has a colouring by involutions in the alternating group of five letters that uses
more than one colour.  So it has more colourings by conjugation in the symmetric group than a
circle, and it is no diagram of the unknot.

## Main results

* `KhovanovStudies.HaydenSundberg.not_reidemeisterEquivalent_knotPD`: `J` is not the unknot.

This file contains lemmas and auxiliary definitions only.
-/

open Diagram Knot.HaydenSundberg Quandles

noncomputable section

namespace KhovanovStudies.HaydenSundberg

/-- The symmetric group of five letters, with conjugation. -/
abbrev FiveLetters : Type := Quandle.Conj (Equiv.Perm (Fin 5))

/-- Inversion, as the good involution of conjugation. -/
def fiveInversion : Quandle.GoodInvolution FiveLetters where
  inv x := (x : Equiv.Perm (Fin 5))⁻¹
  inv_inv x := inv_inv (x : Equiv.Perm (Fin 5))
  act_inv h x := (map_inv (MulAut.conj (h : Equiv.Perm (Fin 5))) x)
  inv_act h x := by
    show MulAut.conj (h⁻¹ : Equiv.Perm (Fin 5)) x = (MulAut.conj h).symm x
    simp [MulAut.conj_symm_apply]

/-- The colours of the arcs of `J`. -/
def knotPalette : Fin 10 → FiveLetters :=
  ![
    Equiv.swap 1 2 * Equiv.swap 3 4,
    Equiv.swap 0 1 * Equiv.swap 3 4,
    Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 2 * Equiv.swap 3 4,
    Equiv.swap 0 2 * Equiv.swap 1 4,
    Equiv.swap 0 3 * Equiv.swap 2 4,
    Equiv.swap 0 3 * Equiv.swap 1 2,
    Equiv.swap 0 3 * Equiv.swap 1 4,
    Equiv.swap 0 4 * Equiv.swap 2 3,
    Equiv.swap 0 4 * Equiv.swap 1 2]

/-- The colour at a dart of the diagram of `J`. -/
def knotColour (x : Fin 17 × ZMod 4) : FiveLetters :=
  knotPalette (Fin.ofNat 10 (([
      0, 0, 0, 0, 5, 2, 0, 2, 6, 7, 5, 7, 0, 9, 6, 9, 1, 9, 5, 9, 8, 0, 7, 0, 2, 7, 3, 7, 3, 9,
      7, 9, 4, 0, 2, 0, 7, 0, 8, 0, 5, 5, 5, 5, 0, 1, 3, 1, 3, 0, 1, 0, 5, 2, 0, 2, 7, 2, 9, 2,
      6, 1, 4, 1, 9, 0, 6, 0] : List ℕ).getD (PD.dartNumber x) 0))

/-- The colouring with one colour, read along the direction of the knot. -/
def constantColour (g : FiveLetters) (x : Fin 17 × ZMod 4) : FiveLetters :=
  if knotOut x.1 x.2 then g else fiveInversion.inv g

/-- The coloured diagram follows the rules, and its colour at one dart is not that at another
which leaves in the same direction. -/
theorem knotColour_spec :
    (∀ x : Fin 17 × ZMod 4,
      knotColour (knotArcs x.1 x.2) = fiveInversion.inv (knotColour x)) ∧
    (∀ x : Fin 17 × ZMod 4,
      (PD.overOfOdd (fun _ => true) x = true →
        knotColour (x.1, x.2 + 2) = fiveInversion.inv (knotColour x)) ∧
      (PD.overOfOdd (fun _ => true) x = false → knotColour (x.1, x.2 + 2) =
        fiveInversion.inv (knotColour (x.1, x.2 + 1) ◃ knotColour x))) ∧
    ∃ x y : Fin 17 × ZMod 4, knotOut x.1 x.2 = knotOut y.1 y.2 ∧ knotColour x ≠ knotColour y := by
  decide +kernel

/-- **The diagram of `J` is not equivalent to a diagram of one circle.** -/
theorem not_reidemeisterEquivalent_knotPD {D : PD} (hn : D.numCrossings = 0) (hl : D.loops = 1) :
    ¬ knotPD.ReidemeisterEquivalent D := by
  intro h
  have : Nonempty FiveLetters := ⟨(1 : Equiv.Perm (Fin 5))⟩
  have hcount := h.numQuandleColourings_eq fiveInversion
  obtain ⟨hedge, hrule, a, b, hab, hne⟩ := knotColour_spec
  set S := {κ : knotPD.Dart → FiveLetters //
    (∀ d, κ (knotPD.edge d) = fiveInversion.inv (κ d)) ∧
      ∀ d, knotPD.QuandleRule fiveInversion κ d}
  have hedgeOut : ∀ x : Fin 17 × ZMod 4,
      knotOut (knotArcs x.1 x.2).1 (knotArcs x.1 x.2).2 = !knotOut x.1 x.2 := by decide +kernel
  have hconst : ∀ g, (∀ d, constantColour g (knotPD.edge d) =
      fiveInversion.inv (constantColour g d)) ∧
      ∀ d, knotPD.QuandleRule fiveInversion (constantColour g) d := by
    intro g
    have hflip : ∀ x : Fin 17 × ZMod 4, ∀ y : Fin 17 × ZMod 4,
        knotOut y.1 y.2 = !knotOut x.1 x.2 →
          constantColour g y = fiveInversion.inv (constantColour g x) := fun x y hxy => by
      unfold constantColour
      rw [hxy]
      cases knotOut x.1 x.2 <;> simp [fiveInversion.inv_inv]
    refine ⟨fun d => hflip d _ (hedgeOut d), fun d =>
      ⟨fun _ => hflip d _ (knotOut_add_two d.1 d.2),
        fun _ => (hflip d _ (knotOut_add_two d.1 d.2)).trans (congrArg fiveInversion.inv ?_)⟩⟩
    unfold constantColour
    split_ifs <;>
      simp [fiveInversion, Quandle.fix]
  let first : S := ⟨knotColour, hedge, hrule⟩
  let f : Option FiveLetters → S := fun o =>
    o.elim first fun g => ⟨constantColour g, hconst g⟩
  have hf : Function.Injective f := by
    have hk : ∀ g, constantColour g ≠ knotColour := fun g hg => hne (by
      rw [← congrFun hg a, ← congrFun hg b]
      simp only [constantColour, hab])
    rintro (_ | g) (_ | g') hgg
    · rfl
    · exact absurd (congrArg Subtype.val hgg).symm (hk g')
    · exact absurd (congrArg Subtype.val hgg) (hk g)
    · have := congrFun (congrArg Subtype.val hgg) ((0 : Fin 17), (0 : ZMod 4))
      exact congrArg some (this : g = g')
  have hle : Nat.card (Option FiveLetters) ≤ Nat.card S := Nat.card_le_card_of_injective f hf
  rw [Finite.card_option] at hle
  have hempty : IsEmpty D.Dart := ⟨fun d => (Fin.cast hn d.1).elim0⟩
  have hD : D.numQuandleColourings fiveInversion = Nat.card FiveLetters := by
    have : Unique {κ : D.Dart → FiveLetters //
        (∀ d, κ (D.edge d) = fiveInversion.inv (κ d)) ∧
          ∀ d, D.QuandleRule fiveInversion κ d} :=
      { default := ⟨isEmptyElim, fun d => isEmptyElim d, fun d => isEmptyElim d⟩
        uniq := fun κ => Subtype.ext (funext fun d => isEmptyElim d) }
    rw [PD.numQuandleColourings, hl, pow_one, Nat.card_unique, one_mul]
  have hK : knotPD.numQuandleColourings fiveInversion = Nat.card S := by
    show Nat.card S * _ ^ 0 = _
    rw [pow_zero, mul_one]
  omega

end KhovanovStudies.HaydenSundberg
