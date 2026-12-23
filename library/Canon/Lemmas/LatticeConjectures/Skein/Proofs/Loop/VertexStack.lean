/-
The coordinates of the layers at a vertex at the end of the move of a loop.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MovedBox
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MovedEnd

/-!
# The coordinates of the layers at a vertex

At the end of the move the part of a loop and a state at a vertex lies in the box of a stack
profile: its points lie between the sides, from the bottom to the top, near the plane of the
vertex. A point of the chart in the range of the profile has a place in the row, a height and a
place across the sheets in the cube, each given by one coordinate of the point alone.

## Main definitions

* `LatticeConjectures.Skein.StackProfile.stackBox`: the box of a vertex.
* `LatticeConjectures.Skein.StackProfile.rowAt`, `LatticeConjectures.Skein.StackProfile.heightAt`,
  `LatticeConjectures.Skein.StackProfile.depthAt`: the three coordinates in the cube.
* `LatticeConjectures.Skein.crossTime`: the time at which an end of a chord is at a height.
* `LatticeConjectures.Skein.LoopEnd`: the points of one loop at one vertex.

## Main results

* `LatticeConjectures.Skein.StackProfile.back_mk`: the inverse of the coordinates by its three
  coordinates.
* `LatticeConjectures.Skein.ThickGraph.slotEnd_mem_box`,
  `LatticeConjectures.Skein.ThickGraph.cornerSlot_mem_box`,
  `LatticeConjectures.Skein.bodySlot_mem_box`: the places of the layers lie in the box.
-/

open CombinatorialMapB Set RibbonGraphB Real
open LatticeConjectures.Modular (pointCurve)
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

namespace StackProfile

variable (K : StackProfile)

/-- The depths of the points of the box lie in the range of the depth. -/
theorem mem_range_depthPlace {z : ℝ} (hz : |z| ≤ 1 / 16) : z ∈ range depthPlace := by
  have hc : Continuous depthPlace :=
    ((contDiff_squash (n := 1)).continuous.comp (continuous_id.sub continuous_const)).div_const 4
  exact image_subset_range _ _ (intermediate_value_Icc zero_le_one hc.continuousOn
    ⟨by linarith [depthPlace_mem.1, (abs_le.1 hz).1],
      by linarith [depthPlace_mem.2, (abs_le.1 hz).2]⟩)

/-- The range is the product of the ranges of the profiles. -/
theorem mem_range_coords {x y z : ℝ} (hx : x ∈ range K.across) (hy : y ∈ range K.upright)
    (hz : z ∈ range depthPlace) : (x, y, z) ∈ range K.coords := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨h, rfl⟩ := hy
  obtain ⟨d, rfl⟩ := hz
  exact ⟨(d, r, h), rfl⟩

/-- The places of the cube along the row lie in the range of the row. -/
theorem mem_range_across {x : ℝ} (hx : x ∈ Icc (-(95 / 64) : ℝ) (11 / 8)) : x ∈ range K.across :=
  image_subset_range _ _ (intermediate_value_Icc zero_le_one
    K.contDiff_across.continuous.continuousOn (by rwa [K.across_zero, K.across_one]))

/-- The heights of the cube lie in the range of the height. -/
theorem mem_range_upright {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (K.upright 1)) : y ∈ range K.upright :=
  image_subset_range _ _ (intermediate_value_Icc zero_le_one
    K.contDiff_upright.continuous.continuousOn (by rwa [K.upright_zero]))

/-- The place in the row of a position. -/
def rowAt (x : ℝ) : ℝ :=
  (K.back (x, K.upright 0, depthPlace 0)).2.1

/-- The height in the cube of a height. -/
def heightAt (y : ℝ) : ℝ :=
  (K.back (K.across 0, y, depthPlace 0)).2.2

/-- The first coordinate in the cube of a height across the sheets. -/
def depthAt (z : ℝ) : ℝ :=
  (K.back (K.across 0, K.upright 0, z)).1

/-- The place in the row of a point of the row. -/
theorem rowAt_across (r : ℝ) : K.rowAt (K.across r) = r :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (K.back_coords (0, r, 0))

/-- The height of a height of the cube. -/
theorem heightAt_upright (h : ℝ) : K.heightAt (K.upright h) = h :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (K.back_coords (0, 0, h))

/-- The first coordinate of a height across the sheets of the cube. -/
theorem depthAt_depthPlace (d : ℝ) : K.depthAt (depthPlace d) = d :=
  congrArg (fun p : ℝ × ℝ × ℝ => p.1) (K.back_coords (d, 0, 0))

/-- The position of the place of a position. -/
theorem across_rowAt {x : ℝ} (hx : x ∈ range K.across) : K.across (K.rowAt x) = x := by
  obtain ⟨r, rfl⟩ := hx
  rw [rowAt_across]

/-- The height of the height in the cube of a height. -/
theorem upright_heightAt {y : ℝ} (hy : y ∈ range K.upright) : K.upright (K.heightAt y) = y := by
  obtain ⟨h, rfl⟩ := hy
  rw [heightAt_upright]

/-- The inverse of the coordinates by its three coordinates. -/
theorem back_mk {x y z : ℝ} (hx : x ∈ range K.across) (hy : y ∈ range K.upright)
    (hz : z ∈ range depthPlace) : K.back (x, y, z) = (K.depthAt z, K.rowAt x, K.heightAt y) := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨h, rfl⟩ := hy
  obtain ⟨d, rfl⟩ := hz
  rw [rowAt_across, heightAt_upright, depthAt_depthPlace]
  exact K.back_coords (d, r, h)

/-- The plane of the vertex is the middle of the cube. -/
theorem depthAt_zero : K.depthAt 0 = 1 / 2 := by
  rw [← depthPlace_half, depthAt_depthPlace]

/-- The place in the row keeps the order. -/
theorem rowAt_lt_rowAt {x x' : ℝ} (hx : x ∈ range K.across) (hx' : x' ∈ range K.across)
    (h : x < x') : K.rowAt x < K.rowAt x' := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨r', rfl⟩ := hx'
  simpa [rowAt_across] using (strictMono_of_deriv_pos K.deriv_across_pos).lt_iff_lt.1 h

/-- The first coordinate keeps the order. -/
theorem depthAt_lt_depthAt {z z' : ℝ} (hz : z ∈ range depthPlace) (hz' : z' ∈ range depthPlace)
    (h : z < z') : K.depthAt z < K.depthAt z' := by
  obtain ⟨d, rfl⟩ := hz
  obtain ⟨d', rfl⟩ := hz'
  have hd : Monotone depthPlace := fun a b hab =>
    div_le_div_of_nonneg_right (strictMono_squash.monotone (by linarith)) (by norm_num)
  simpa [depthAt_depthPlace] using hd.reflect_lt h

universe u

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ)

/-- The box of a vertex at the end of the move. -/
def stackBox (v : V) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  G.vertexMap v ∘ K.coords

/-- The box of a vertex lies in the core. -/
theorem stackBox_mem_core (v : V) (p : ℝ × ℝ × ℝ) : K.stackBox G v p ∈ G.core :=
  G.vertexMap_mem_core (K.coords_mem p)

/-- The box of a vertex is a positive map. -/
theorem isPositiveMap_stackBox (v : V) : IsPositiveMap (K.stackBox G v) univ where
  contDiffOn := (G.vertexMap_positive v).contDiffOn.comp K.contDiff_coords.contDiffOn
    fun p _ => vertexCoreDom_subset (K.coords_mem p)
  injOn := fun p hp q hq h => K.isPositiveMap_coords.injOn hp hq
    ((G.vertexMap_positive v).injOn (vertexCoreDom_subset (K.coords_mem p))
      (vertexCoreDom_subset (K.coords_mem q)) h)
  det_pos p hp := by
    have hm := ((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (vertexCoreDom_subset (K.coords_mem p)))).differentiableAt (by simp)
    rw [stackBox, fderiv_comp p hm (K.contDiff_coords.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos ((G.vertexMap_positive v).det_pos _ (vertexCoreDom_subset (K.coords_mem p)))
      (K.isPositiveMap_coords.det_pos p hp)

end StackProfile

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The time after the middle of a chord at which its end is at the height `Y`. -/
def crossTime (Y : ℝ) : ℝ :=
  √(2 + height (Y - 1))

/-- The end of a chord is at its height at its time, after the chord and before two. -/
theorem crossTime_spec {Y : ℝ} (hY : Y ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    legHeight (crossTime Y) = Y ∧ crossTime Y ∈ Ico (1 : ℝ) 2 := by
  have hr : Y - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hY.1], by linarith [hY.2]⟩
  have hs := squash_height hr
  have h1 : squash 1 = 1 / 2 := by rw [squash, arctan_one]; field_simp; norm_num
  have hlo : -1 ≤ height (Y - 1) := strictMono_squash.le_iff_le.1 (by
    rw [squash_neg, h1, hs]; linarith [hY.1])
  have hhi : height (Y - 1) < 2 := strictMono_squash.lt_iff_lt.1 (by
    rw [hs]; linarith [hY.2, strictMono_squash (show (1 : ℝ) < 2 by norm_num)])
  refine ⟨?_, Real.one_le_sqrt.2 (by linarith), (sqrt_lt' (by norm_num)).2 (by linarith)⟩
  rw [legHeight, crossTime, sq_sqrt (by linarith), add_sub_cancel_left, hs]
  ring

/-- The two ends of a chord rise alike. -/
theorem legHeight_le_iff {Y w : ℝ} (hY : Y ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    legHeight w ≤ Y ↔ |w| ≤ crossTime Y := by
  obtain ⟨e, h1, -⟩ := crossTime_spec hY
  conv_lhs => rw [← e]
  rw [legHeight, legHeight, add_le_add_iff_left, strictMono_squash.le_iff_le, sub_le_sub_iff_right,
    sq_le_sq, abs_of_nonneg (show 0 ≤ crossTime Y by linarith)]

/-- The points of the loop of a plaquette at a vertex. -/
abbrev LoopEnd (p : P) (v : V) : Type _ :=
  {q : Γ.SidePoint L.mid L.corner // pointCurve L q = p ∧ Γ.vert q.1 = v}

/-- The places of the body lie in the box, left of its middle. -/
theorem bodySlot_mem_box (top : Bool) {X : ℝ} (hX : X ∈ Ioo (-2 : ℝ) 2) :
    bodySlot top X ∈ Ioo (-(95 / 64) : ℝ) (-(39 / 32)) := by
  have h := bodySlot_mem top hX
  cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;>
    constructor <;> linarith [h.1, h.2]

namespace ThickGraph

variable {L} {G : ThickGraph Γ}

/-- The places round the corners lie in the box. -/
theorem cornerSlot_mem_box {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = true) {z : ℝ}
    (hz : |z| ≤ 1) : G.cornerSlot L q z ∈ Ioo (-(95 / 64) : ℝ) (11 / 8) := by
  have h := abs_cornerTilt_mul_le (G := G) q (z := z / 2) (by rw [abs_div, abs_two]; linarith)
  rw [← mul_div_assoc, abs_div, abs_two] at h
  obtain ⟨h₁, h₂⟩ := abs_le.1 (show |G.cornerTilt L q * z| ≤ G.collarGap L / 16 by linarith)
  have hg := (G.collarGap_spec L).2.1
  simp only [cornerSlot]
  rcases cornerBase_pointAcross_cases (G := G) hq with ⟨-, hc⟩ | ⟨hc₁, hc₂, hc⟩
  · constructor <;> linarith [hc.1, hc.2]
  · rw [hc]; constructor <;> linarith

/-- The places at the top lie in the box. -/
theorem slotEnd_mem_box (q : Γ.SidePoint L.mid L.corner) :
    G.slotEnd L q ∈ Ioo (-(95 / 64) : ℝ) (11 / 8) := by
  rcases Bool.eq_false_or_eq_true q.2.1 with hq | hq
  · simp only [slotEnd, hq, if_true]
    exact cornerSlot_mem_box hq (by rcases sheetSign_cases q with e | e <;> norm_num [e])
  · simp only [slotEnd, hq, Bool.false_eq_true, if_false]
    have a := abs_lt.1 (legSlot_mem (G := G) hq).2
    constructor <;> linarith [(legPosition_mem (Γ := Γ) G.base q.1).1,
      (legPosition_mem (Γ := Γ) G.base q.1).2]

end ThickGraph

end LatticeConjectures.Skein
