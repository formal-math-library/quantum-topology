/-
A dotted cup before a symmetriser may be born at any place.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.StageMoves

/-!
# The place of a dotted cup

In front of a map that kills undotted cups, a dotted cup may be moved past a strand, by the
relation between the dots of neighbouring strands and a zigzag, and its dot to its other end.

## Main results

* `FoamCat.DottedTL.dottedCup_step`: moving past one strand.
* `FoamCat.dottedCupAt_comp_dottedSymmetrizer`: all places agree before a symmetriser.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace FoamCat

variable {k : Type}

namespace DottedTL

variable [CommRing k]

/-- A dotted cup to the left of a strand is the one to its right, up to terms that end in a cup. -/
theorem dottedCup_step {n M : ℕ} (a b : ℕ) (hn : a + (b + 1) = n) (hM : n + 2 = M) :
    gen (k := k) (n := n) (m := M) .cup a (b + 1) (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) ≫
        gen (m := M) .dot (a + 1) (b + 1) (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) +
      gen (k := k) (m := n) .dot a b (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) ≫
        gen .cup a (b + 1) (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) =
      ((gen (k := k) (n := n) (m := M) .cup a (b + 1) (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) ≫
        gen (m := M) .dot (a + 1) (b + 1) (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega)) ≫
        gen (m := n) .cap (a + 1) b (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega)) ≫
        gen .cup (a + 1) b (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) +
      gen (k := k) (n := n) (m := M) .cup (a + 1) b (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) ≫
        gen .dot (a + 2) b (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) := by
  have h := congrArg (gen (k := k) (n := n) (m := M) .cup a (b + 1)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) ≫ ·)
    (neck_cut (k := k) (n := M) (m := n) (a := a + 1) (b := b) (a₁ := a + 1) (b₁ := b + 1)
      (a₂ := a + 2) (b₂ := b) rfl rfl rfl rfl (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega))
  simp only [Preadditive.comp_add] at h
  rw [gen_interchange (k := k) (m' := n) .cup .dot 0 b (a := a) (b := b + 1) (a' := a + 2)
    (b' := b) (c := a) (d := b) (c' := a) (d' := b + 1) (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]) rfl (by simp [DottedTLGen.dom]) rfl rfl
    (by simp [DottedTLGen.cod]; omega) _ _ _ _ (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega)] at h
  rw [h, Category.assoc, Category.assoc]
  refine congrArg (_ + ·) ?_
  rw [← Category.assoc, cup_cap_left (k := k) rfl rfl, Category.id_comp]
  exact dot_slide_cup rfl rfl rfl rfl _ _ _ _ _ _

end DottedTL

open ShiftedDottedTL

variable [Field k] [CharZero k] {t s : ℤ}

/-- A dotted cup with `a` strands on its left and `b` on its right, the dot on its right end. -/
def dottedCupAt {N M : ℕ} (a b : ℕ) (h : t - s = 2) (hN : a + b = N) (hM : a + 2 + b = M) :
    ShiftedDottedTL.obj k t N ⟶ ShiftedDottedTL.obj k s M :=
  gen (t := t) (s := t) (m := M) .cup a b (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega) (sub_self t).symm ≫
    gen (s := s) .dot (a + 1) b (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.cod]; omega) h.symm

/-- **All places of a dotted cup agree before a symmetriser.** -/
theorem dottedCupAt_comp_dottedSymmetrizer (h : t - s = 2) (N : ℕ) :
    ∀ (b a : ℕ) (hN : a + b = N) (hM : a + 2 + b = N + 2),
      dottedCupAt (k := k) a b h hN hM ≫ dottedSymmetrizer k s (N + 2) =
        dottedCup N h ≫ dottedSymmetrizer k s (N + 2)
  | 0, a, hN, hM => by
    obtain rfl : a = N := by omega
    rfl
  | b + 1, a, hN, hM => by
    refine Eq.trans ?_ (dottedCupAt_comp_dottedSymmetrizer h N b (a + 1) (by omega) (by omega))
    have key : dottedCupAt (k := k) a (b + 1) h hN hM +
          gen (t := t) (s := s) (m := N) .dot a b (by simp [DottedTLGen.dom]; omega)
              (by simp [DottedTLGen.cod]; omega) h.symm ≫
            gen (t := s) (s := s) (m := N + 2) .cup a (b + 1) (by simp [DottedTLGen.dom]; omega)
              (by simp [DottedTLGen.cod]; omega) (sub_self s).symm =
        (dottedCupAt (k := k) a (b + 1) h hN hM ≫
            gen (t := s) (s := s) (m := N) .cap (a + 1) b (by simp [DottedTLGen.dom]; omega)
              (by simp [DottedTLGen.cod]; omega) (sub_self s).symm) ≫
            gen (t := s) (s := s) (m := N + 2) .cup (a + 1) b (by simp [DottedTLGen.dom]; omega)
              (by simp [DottedTLGen.cod]; omega) (sub_self s).symm +
          dottedCupAt (k := k) (a + 1) b h (by omega) (by omega) :=
      Subtype.ext (DottedTL.dottedCup_step a b hN rfl)
    have := congrArg (· ≫ dottedSymmetrizer k s (N + 2)) key
    simp only [Preadditive.add_comp, Category.assoc] at this
    rw [cup_comp_dottedSymmetrizer, cup_comp_dottedSymmetrizer] at this
    simpa only [comp_zero, add_zero, zero_add] using this

end FoamCat

end
