import Canon.Lemmas.AdditionalLemmas.PBordSegal.Stairs
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Vertical

/-!
# Cells as regions, with fat and with thin walls

The strand region of a cell is a region whose walls are the slabs of the last direction.  The
stratified space that the cell stands for has as walls the middle planes of these slabs, and it ends
at the first and the last one.  The height function that is constant on slabs collapses the one to
the other.

## Main definitions

* `HigherFusion.Cell.fatRegion`, `HigherFusion.Cell.region`: the two regions.
* `HigherFusion.Cell.collapse`: the height function that is constant on slabs.
-/

open Set
open scoped ContDiff Matrix

open AdditionalLemmas.PBordSegal CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex line)

namespace Cell

variable (J : Cell)

/-- The strand region of a cell, with the slabs of the last direction as fat walls and with open
collars at its ends. -/
def fatRegion : Region (simplex J.dim) where
  space := J.tubeSpace
  wall := {x | J.InSlab 2 x}
  box := boxFamily J.I

/-- The middle of an interval of the last direction. -/
def middle (j : Fin (J.len 2 + 1)) (s : ExtSimplex J.dim) : ℝ := ((J.I 2).a j s + (J.I 2).b j s) / 2

/-- The stratified space of a cell: the part of its strand region between the first and the last
wall, the walls being the middle planes of the slabs of the last direction. -/
def region : Region (simplex J.dim) where
  space := {x ∈ J.tubeSpace | J.middle 0 x.2 ≤ x.1 2 ∧ x.1 2 ≤ J.middle (Fin.last _) x.2}
  wall := {x | ∃ j, x.1 2 = J.middle j x.2}
  box := univ

/-- The height function that is constant on slabs and takes them to their middles. -/
def collapse (y : ℝ) (s : ExtSimplex J.dim) : ℝ :=
  stairs ((J.I 2).a · s) ((J.I 2).b · s) (J.middle · s) y

/-- The slope of the collapse. -/
def collapseSlope (y : ℝ) (s : ExtSimplex J.dim) : ℝ := deriv (fun y => J.collapse y s) y

/-- The middles of the slabs increase. -/
theorem strictMono_middle (s : ExtSimplex J.dim) : StrictMono (J.middle · s) := fun j j' h => by
  have h₀ := (J.I 2).lt j s
  have h₁ := (J.I 2).lt j' s
  have h₂ := J.separated 2 h s
  simp only [middle]
  linarith

/-- The collapse is smooth in the height and the parameter. -/
theorem contDiff_collapse :
    ContDiff ℝ ∞ fun v : ℝ × (Fin (J.dim + 1) → ℝ) => J.collapse v.1 (retractToSimplex v.2) := by
  have h : ∀ {g : ExtSimplex J.dim → ℝ}, ExtSimplex.IsSmooth g →
      ContDiff ℝ ∞ fun v : ℝ × (Fin (J.dim + 1) → ℝ) => g (retractToSimplex v.2) := by
    rintro g ⟨G, hG, hg⟩
    simp only [← hg]
    exact hG.comp ((contDiff_retractToSimplex _).comp contDiff_snd)
  have ha j := h ((J.I 2).smooth_a j)
  have hb j := h ((J.I 2).smooth_b j)
  exact contDiff_stairs ha hb (fun j => ((ha j).add (hb j)).div_const 2) contDiff_fst
    fun c v => (sub_pos.2 (J.separated 2 c.castSucc_lt_succ (retractToSimplex v.2))).ne'

/-- The collapse is constant on slabs. -/
theorem collapse_eq (j : Fin (J.len 2 + 1)) {y : ℝ} {s : ExtSimplex J.dim}
    (h : (J.I 2).a j s ≤ y ∧ y ≤ (J.I 2).b j s) : J.collapse y s = J.middle j s :=
  stairs_eq (fun j => ((J.I 2).lt j s).le) (fun j => J.separated 2 j.castSucc_lt_succ s) h

/-- The collapse lies between the first and the last wall. -/
theorem collapse_mem_Icc (y : ℝ) (s : ExtSimplex J.dim) :
    J.collapse y s ∈ Icc (J.middle 0 s) (J.middle (Fin.last _) s) :=
  stairs_mem_Icc (J.strictMono_middle s).monotone y

/-- The collapse does not decrease. -/
theorem collapseSlope_nonneg (y : ℝ) (s : ExtSimplex J.dim) : 0 ≤ J.collapseSlope y s :=
  deriv_stairs_nonneg (fun j => J.separated 2 j.castSucc_lt_succ s)
    (J.strictMono_middle s).monotone y

/-- In the box of the cell the collapse rests only on slabs. -/
theorem inSlab_of_collapseSlope_eq_zero {y : ℝ} {s : ExtSimplex J.dim}
    (hy : (J.I 2).a 0 s < y ∧ y < (J.I 2).b (Fin.last _) s) (h : J.collapseSlope y s = 0) :
    ∃ j, (J.I 2).a j s ≤ y ∧ y ≤ (J.I 2).b j s := by
  by_contra! hc
  obtain ⟨c, hc⟩ := exists_gap hy.1.le hy.2.le fun j hj => (hc j hj.1).not_ge hj.2
  exact (deriv_stairs_pos (fun j => J.separated 2 j.castSucc_lt_succ s)
    (J.strictMono_middle s) hc).ne' h

end Cell

end HigherFusion

end
