/-
Cutting a disc keeps the rims of a surface.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Cap
import Canon.Lemmas.FurtherNotions.CircleCap.NormalForm

/-!
# Cutting a disc keeps the rims

## Main results

* `FurtherNotions.CircleCap.HasRim.of_isSame`: other representatives of a surface.
* `FurtherNotions.CircleCap.hasRim_cut_iff`: surfaces in which a disc is cut in two.
-/

universe w u

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem List

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {l l' : CellList α β} {o : Fin β.numOpen} {s : ℕ}

/-- The slot with the interval is a slot. -/
theorem HasRim.mem_slots (h : HasRim l o s) : s ∈ l.slots :=
  h.isNodal.end_mem_slots h.openOut_mem (by simp [ends])

/-- Other representatives have the same rims. -/
theorem HasRim.of_isSame (h : HasRim l o s) (hl : IsSame K d l l') : HasRim l' o s where
  isNodal := hl.right
  isStable := hl.isStable_iff.1 h.isStable
  openOut_mem := (hl.openOut_mem_iff o s).1 h.openOut_mem
  isAlone := by rw [hl.next_eq, hl.opposite_eq]; exact h.isAlone

variable {p q : ℕ} {lp lq : Option L} {x x' y y' : ℕ × Option L} {A B : List (ℕ × Option L)}
  {R : CellList α β} (h : (joined p q lp lq (x :: x' :: A) (y :: y' :: B) R).IsNodal)

include h

/-- Cutting a disc with at least four slots keeps stability. -/
theorem isStable_cut_iff : (joined p q lp lq (x :: x' :: A) (y :: y' :: B) R).IsStable ↔
    CellList.IsStable (disc (x :: x' :: A ++ y :: y' :: B) :: R) := by
  have hs := slots_cut_perm (p := p) (q := q) (lp := lp) (lq := lq) (A := x :: x' :: A)
    (B := y :: y' :: B) (R := R)
  have hn := hs.nodup_iff.1 h.nodup_slots
  simp only [nodup_cons, mem_cons, not_or] at hn
  have hR {w : List (ℕ × Option L)} (hw : disc w ∈ R) {b : ℕ} (hb : b ∈ w.map Prod.fst) :
      b ≠ p ∧ b ≠ q := by
    have hb' : b ∈ CellList.slots (disc (x :: x' :: A ++ y :: y' :: B) :: R) :=
      CellList.mem_slots.2 ⟨disc w, by simp [hw], hb⟩
    exact ⟨fun e => hn.1.2 (e ▸ hb'), fun e => hn.2.1 (e ▸ hb')⟩
  constructor <;> intro hst w hw hwl a b he hb
  · have hw' : disc w ∈ R := by
      rcases mem_cons.1 hw with hw | hw
      · cases hw
        simp at hwl
        omega
      · exact hw
    refine (hst w (by simp [hw']) hwl a b ?_ hb).imp_right
      (And.imp_right fun ⟨c, r, t, h₁, h₂⟩ => ⟨c, r, t, by simpa using h₁, h₂⟩)
    have : edge a b ∈ R ∨ edge b a ∈ R := by simpa using he
    exact this.imp (by simp +contextual) (by simp +contextual)
  · have hw' : disc w ∈ R := by
      rcases mem_cons.1 hw with hw | hw
      · cases hw
      rcases mem_cons.1 hw with hw | hw
      · cases hw
        simp at hwl
        omega
      rcases mem_cons.1 hw with hw | hw
      · cases hw
        simp at hwl
        omega
      · exact hw
    refine (hst w (by simp [hw']) hwl a b ?_ hb).imp_right
      (And.imp_right fun ⟨c, r, t, h₁, h₂⟩ => ⟨c, r, t, by simpa using h₁, h₂⟩)
    obtain ⟨h₁, h₂⟩ := hR hw' hb
    simpa [h₁, h₂] using he

/-- **Cutting a disc keeps the rims.** -/
theorem hasRim_cut_iff : HasRim (joined p q lp lq (x :: x' :: A) (y :: y' :: B) R) o s ↔
    HasRim (disc (x :: x' :: A ++ y :: y' :: B) :: R) o s := by
  have hC := isChord_cut h
  have hs := slots_cut_perm (p := p) (q := q) (lp := lp) (lq := lq) (A := x :: x' :: A)
    (B := y :: y' :: B) (R := R)
  have hn := hs.nodup_iff.1 h.nodup_slots
  simp only [nodup_cons, mem_cons, not_or] at hn
  constructor <;> intro hr
  · exact ⟨isNodal_merge h, (isStable_cut_iff h).1 hr.isStable, by simpa using hr.openOut_mem,
      hC.isAlone_of (exists_next_pow_eq _) hr.isAlone⟩
  · refine ⟨h, (isStable_cut_iff h).2 hr.isStable, by simpa using hr.openOut_mem, hC.isAlone ?_ ?_
      hr.isAlone⟩
    · exact fun e => hn.1.2 (e ▸ hr.mem_slots)
    · exact fun e => hn.2.1 (e ▸ hr.mem_slots)

end FurtherNotions.CircleCap
