/-
Neighbouring copies at a grid of a cable.
-/
import Canon.Lemmas.Diagram.Cable
import Canon.Lemmas.Diagram.CableComponents
import Canon.Lemmas.Diagram.CableSide

/-!
# Neighbouring copies at a grid of a cable

Inside a grid of crossings of a cable an arc runs from one copy of a strand to the next copy, at
the same distance from the side; a crossing between two copies is moved through the grid along
these arcs.

## Main definitions

* `Diagram.PD.copyNumber`: the copy at a position of a side of a grid.

## Main statements

* `Diagram.PD.exists_edge_rot_of_cableCoord`: the arc between neighbouring copies in a grid.
-/

namespace Diagram

namespace PD

variable {D : PD} {m : D.Component → ℕ}

/-- The number of the copy at the position `p` of the side of the dart `d`, in the coordinates of
the darts of a cable. -/
def copyNumber (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ) : ℕ :=
  if D.isOver d then p else D.strandMult m d - 1 - p

/-- The dart of the cable at a position on a side has these coordinates. -/
theorem cableCoord_cableDart_cableEntry {d : D.Dart} {p : ℕ} (hd : D.InCable m d.1)
    (hp : p < D.strandMult m d) (h : D.CableValid m (D.cableEntry m d p).1) :
    D.cableCoord m (D.cableDart m (D.cableEntry m d p) h) = (d, D.copyNumber m d p, 0) := by
  rw [cableCoord, cableTriple_cableDart]
  exact D.cableCoordRaw_cableEntry m d p hd hp

/-- Inside a grid, an arc runs from the dart after a copy to the dart before the next copy, at the
same distance from the side. -/
theorem exists_edge_rot_of_cableCoord {d : D.Dart} {q s : ℕ} {u v : (D.cable m).Dart}
    (hq : q + 1 < D.strandMult m d) (hu : D.cableCoord m u = (d, D.copyNumber m d (q + 1), s))
    (hv : D.cableCoord m v = (d, D.copyNumber m d q, s)) :
    ∃ c, (D.cable m).rot c = u ∧ (D.cable m).edge ((D.cable m).rot v) = c ∧
      (D.cableCoord m ((D.cable m).rot v)).2.2 ≠ 0 ∧
      (D.cable m).isOver v ≠ (D.cable m).isOver c ∧ v.1 ≠ c.1 := by
  have hn : s < D.strandMult m (D.rot d) := by
    have := (D.cableCoord_lt m v).2
    rwa [hv] at this
  have hbase : ∀ x : (D.cable m).Dart,
      (D.cableCoord m ((D.cable m).rot x)).1 = D.rot (D.cableCoord m x).1 := fun _ => rfl
  have hrr : D.strandMult m (D.rot (D.rot d)) = D.strandMult m d := by
    rw [← D.strandMult_opp m d]
    exact congrArg _ (Prod.ext rfl (by change d.2 + 1 + 1 = d.2 + 2; ring))
  have h4 : ∀ i : ZMod 4, i + 1 + 2 + 1 = i := by decide
  have hd : D.rot (D.opp (D.rot d)) = d := Prod.ext rfl (h4 d.2)
  have hsm : ∀ e : D.Dart, D.strandMult m (D.smooth (fun _ => false) e) =
      D.strandMult m (D.rot e) := D.strandMult_smooth m _
  have hrot : ∀ (x : (D.cable m).Dart) (b : Bool), D.isOver (D.cableCoord m x).1 = b →
      (D.cable m).rot x = (D.cable m).smooth (fun _ => b) x := fun x b hb =>
    (if_pos ((D.cable_isOver_eq m x).trans hb)).symm
  have hne : u.1 ≠ v.1 := by
    intro e
    have h2 : u.2 = v.2 := (congrArg Prod.snd (congrArg Prod.fst hu)).trans
      (congrArg Prod.snd (congrArg Prod.fst hv)).symm
    obtain rfl : u = v := Prod.ext e h2
    rw [hu] at hv
    simp only [Prod.mk.injEq, copyNumber] at hv
    obtain ⟨-, h, -⟩ := hv
    split_ifs at h <;> omega
  have hb := congrArg (fun t : D.Dart × ℕ × ℕ => t.1) hv
  have hflip : D.isOver (D.opp (D.rot d)) = !D.isOver d := by
    have h1 := D.isOver_rot d.1 (d.2 + 1 + 2)
    rw [h4] at h1
    rw [show D.opp (D.rot d) = (d.1, d.2 + 1 + 2) from rfl]
    cases h : D.isOver (d.1, d.2 + 1 + 2) <;> simp [h] at h1 <;> simp [h1]
  -- the coordinates of the dart after the copy `q`
  have hdepth : (D.cableCoord m ((D.cable m).rot v)).2 =
      if D.isOver d then (D.strandMult m (D.rot d) - 1 - s, D.strandMult m d - 1 - q)
      else (s, D.strandMult m d - 1 - q) := by
    rw [hrot v _ rfl, hv]
    cases hov : D.isOver d
    · rw [cableCoord_smooth_false, hv]
      simp only [copyNumber, hov, Bool.false_eq_true, if_false]
    · rw [cableCoord_smooth_true, hv]
      simp only [hsm, copyNumber, hov, if_true]
  have hne0 : (D.cableCoord m ((D.cable m).rot v)).2.2 ≠ 0 := by
    rw [hdepth]
    split_ifs <;> simp only <;> omega
  have hedge := D.cableCoord_edge_of_ne_zero m _ hne0
  rw [show D.cableCoord m ((D.cable m).rot v) = (D.rot d, (D.cableCoord m ((D.cable m).rot v)).2)
    from Prod.ext (by rw [hbase, hb]) rfl, hdepth] at hedge
  simp only [hsm, hrr] at hedge
  have hcu : (D.cable m).rot ((D.cable m).edge ((D.cable m).rot v)) = u := by
    refine D.cableCoord_injective m (Prod.ext ?_ ?_)
    · rw [hbase, hedge, hd, hu]
    · rw [hrot _ (!D.isOver d) (by rw [hedge]; exact hflip), hu]
      cases hov : D.isOver d
      · rw [show (!false) = true from rfl, cableCoord_smooth_true, hedge]
        simp only [hsm, hd, D.strandMult_opp, copyNumber, hov, Bool.false_eq_true, if_false,
          Prod.mk.injEq]
        omega
      · rw [show (!true) = false from rfl, cableCoord_smooth_false, hedge]
        simp only [copyNumber, hov, if_true, Prod.mk.injEq]
        omega
  refine ⟨(D.cable m).edge ((D.cable m).rot v), hcu, rfl, hne0, ?_, fun e => hne ?_⟩
  · rw [D.cable_isOver_eq m v, D.cable_isOver_eq m, hv, hedge]
    change D.isOver d ≠ D.isOver (D.opp (D.rot d))
    rw [hflip]
    cases D.isOver d <;> simp
  · exact ((congrArg Prod.fst hcu).symm.trans e.symm)

end PD

end Diagram
