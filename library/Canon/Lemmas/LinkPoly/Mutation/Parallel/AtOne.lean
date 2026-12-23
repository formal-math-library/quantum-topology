/-
The HOMFLY-PT value where the crossings cannot be seen.
-/
import Canon.Lemmas.LinkPoly.Mutation.Valley

/-!
# The value at `a = 1`, `z = 0`

A ring map that sends `a` to one and `z` to zero sends the value of a planar diagram to a power
of the image of `δ` that counts the components: there a switch of a crossing changes nothing, and
some switches lead to a stacked diagram.

## Main statements

* `LinkPoly.Descent.map_homflyValue`: the image of the value.
-/

namespace LinkPoly

namespace Descent

open Diagram
open KauffmanDescent (IsStacking target)

variable {R S : Type*} [CommRing R] [CommRing S] {a : Rˣ} {z δ : R}

/-- **The image of the value where `a = 1` and `z = 0`.** -/
theorem map_homflyValue (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (ε : R →+* S) (ha : ε a = 1)
    (hz : ε z = 0) (X : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar) :
    ε (homflyValue a z δ X) = ε δ ^ (X.1.numComponentsB - 1) := by
  classical
  obtain ⟨h, hh⟩ := KauffmanDescent.exists_isStacking X.1
  induction hn : (Finset.univ.filter fun c => X.1.oddOver c ≠ target X.1 h c).card
    generalizing X with
  | zero =>
    have hstd : ∀ c, X.1.oddOver c = target X.1 h c := fun c => by
      by_contra hne
      exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hn) c (by simp [hne])
    rw [homflyValue_of_isStacking hδ X hX hh hstd, map_pow]
  | succ n ih =>
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 <
      (Finset.univ.filter fun c => X.1.oddOver c ≠ target X.1 h c).card)
    have hodd : ∀ x, (switched X c).1.oddOver x =
        if x = c then !X.1.oddOver x else X.1.oddOver x := fun _ => rfl
    have hn' : (Finset.univ.filter fun x =>
        (switched X c).1.oddOver x ≠ target (switched X c).1 h x).card = n := by
      have : (Finset.univ.filter fun x =>
          (switched X c).1.oddOver x ≠ target (switched X c).1 h x) =
          (Finset.univ.filter fun x => X.1.oddOver x ≠ target X.1 h x).erase c := by
        ext x
        have ht : target (switched X c).1 h x = target X.1 h x := rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hodd, ht]
        by_cases hx : x = c
        · rw [hx]
          have := (Finset.mem_filter.1 hc).2
          simp only [if_true, ne_eq, not_true, false_and, iff_false, not_not]
          cases hb : X.1.oddOver c <;> cases ht' : target X.1 h c <;> simp_all
        · simp [hx]
      rw [this, Finset.card_erase_of_mem hc, hn]
      rfl
    have hsw := ih (switched X c) (isPlanar_switched hX c) h
      ⟨hh.opp, hh.injective, hh.unimodal, hh.separated⟩ hn'
    have ha' : ∀ k : ℤ, ε ((a ^ k : Rˣ) : R) = 1 := fun k => by
      have hu : Units.map ε.toMonoidHom a = 1 := Units.ext ha
      have := congrArg (fun u : Sˣ => (u : S)) (show Units.map ε.toMonoidHom (a ^ k) = 1 by
        rw [map_zpow, hu, one_zpow])
      exact this
    rw [(invariantUpTo hδ _).skein X hX le_rfl c, map_add, map_mul, map_mul, hsw]
    simp only [coeffSwitch, coeffSmooth, map_mul, ha', hz, mul_zero, zero_mul, add_zero, one_mul]
    rfl

end Descent

end LinkPoly
