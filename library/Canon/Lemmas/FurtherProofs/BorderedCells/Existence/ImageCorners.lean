/-
The edge cover for the images of the corners of a cell.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.EdgeFamily
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.Reparametrisation

/-!
# The edge cover of a homeomorphism

A homeomorphism of the closed disc that fixes three points of the circle in their order takes the
corners of a cell, the first of which is at the angle zero, to points in the same order.  The edge
cover with these points for its corners depends continuously on the homeomorphism, and it is one for
the cell parametrised by the inverse.

## Main definitions

* `FurtherProofs.BorderedCells.imageCover`: the edge cover of a homeomorphism.

## Main results

* `FurtherProofs.BorderedCells.exists_cell_imageCover`: the cell with this edge cover.
* `FurtherProofs.BorderedCells.tendsto_imageCover`: the continuity.
-/

open Set Filter Metric HeegaardFloer BorderedFloer
open scoped Real Topology

noncomputable section

open FloerTheory.BorderedNice FloerTheory.BorderedNice.Cell

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}

/-- The edge cover depends on the corners of one turn only. -/
theorem edgeMap_congr {m : ℕ} (hm : m = 1 ∨ m = 2) {θ θ' : ℕ → ℝ} (h : ∀ i < 2 * m, θ i = θ' i) :
    edgeMap m θ = edgeMap m θ' := by
  have hw : edgeWeight m θ = edgeWeight m θ' := by
    funext j
    rcases hm with rfl | rfl
    · simp [edgeWeight]
    · simp only [edgeWeight, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  have hp : (EdgeCover.poleAt θ : Fin m → ℂ) = EdgeCover.poleAt θ' := by
    funext j
    exact congrArg circlePoint (h _ (by omega))
  have hc : edgeConst m θ = edgeConst m θ' := by
    simp only [edgeConst, hw]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h _ (by omega), h _ (by omega)]
  funext z
  rw [edgeMap, edgeMap, hw, hp, hc]

/-- The angles of the images of the corners, the first of which stays at zero. -/
def imageCorner (C : Cell H x y ρs n) (θ : ℂ → ℂ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else turnAngle (θ (circlePoint (C.corner i)))

/-- **The edge cover** with the images of the corners for its corners. -/
def imageCover (C : Cell H x y ρs n) (θ : ℂ → ℂ) : ℂ → ℂ :=
  edgeMap C.sides (imageCorner C θ)

/-- The other corners are inside the turn. -/
theorem corner_mem_Ioo {C : Cell H x y ρs n} (h0 : C.corner 0 = 0) {i : ℕ} (hi0 : i ≠ 0)
    (hi : i < 2 * C.sides) : C.corner i ∈ Ioo 0 (2 * π) := by
  have h1 := C.corner_lt 0 (by omega)
  have h2 := C.corner_mono (i := 0 + 1) (j := i) (by omega) hi.le
  have h3 := C.corner_lt i hi
  have h4 := C.corner_mono (i := i + 1) (j := 2 * C.sides) hi le_rfl
  rw [C.corner_last] at h4
  constructor <;> linarith

variable {C : Cell H x y ρs n} (h0 : C.corner 0 = 0) {θ η : ℂ → ℂ} (hθ : IsDiscHomeo θ η)
  (h1 : θ 1 = 1) (hI : θ Complex.I = Complex.I) (hn : θ (-1) = -1)
include h0 hθ h1 hI hn

/-- **The cell of a homeomorphism** with its edge cover. -/
theorem exists_cell_imageCover : ∃ C' : Cell H x y ρs n, C'.param = (fun z => C.param (η z)) ∧
    C'.sides = C.sides ∧ (∀ i < 2 * C.sides, C'.corner i = imageCorner C θ i) ∧
      EdgeCover.IsEdgeCover C'.sides C'.corner (imageCover C θ) := by
  obtain ⟨ψ, hψ, hψ0, hψt⟩ := exists_isReparametrisation h0 hθ h1 hI hn
  have hc : ∀ i < 2 * C.sides, hψ.cell.corner i = imageCorner C θ i := fun i hi => by
    show ψ (C.corner i) = _
    rw [imageCorner]
    split_ifs with h
    exacts [by rw [h, h0, hψ0], hψt _ (corner_mem_Ioo h0 h hi)]
  refine ⟨hψ.cell, rfl, rfl, hc, ?_⟩
  rw [imageCover, ← edgeMap_congr C.sides_eq hc]
  exact isEdgeCover_edgeMap C.sides_eq hψ.cell.corner_lt hψ.cell.corner_last

/-- **The edge cover depends continuously on the homeomorphism** and on the point. -/
theorem tendsto_imageCover {ι : Type*} {l : Filter ι} {u : ι → ℂ → ℂ} {ζ : ι → ℂ} {z : ℂ}
    (hu : ∀ w ∈ closedBall (0 : ℂ) 1, Tendsto (fun i => u i w) l (𝓝 (θ w)))
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : Tendsto ζ l (𝓝 z)) :
    Tendsto (fun i => imageCover C (u i) (ζ i)) l (𝓝 (imageCover C θ z)) := by
  obtain ⟨C', -, hs, hc, -⟩ := exists_cell_imageCover h0 hθ h1 hI hn
  have hlt : ∀ i < 2 * C.sides, C'.corner i < C'.corner (i + 1) := fun i hi =>
    C'.corner_lt i (hs ▸ hi)
  have hlast : C'.corner (2 * C.sides) = C'.corner 0 + 2 * π := hs ▸ C'.corner_last
  rw [imageCover, ← edgeMap_congr C.sides_eq hc]
  refine tendsto_edgeMap C.sides_eq hlt hlast hz (fun i hi => ?_) hζ
  rw [hc i hi]
  simp only [imageCorner]
  split_ifs with h
  · exact tendsto_const_nhds
  refine tendsto_const_nhds.add ((Complex.continuousAt_arg ?_).tendsto.comp
    (hu _ (circlePoint_mem _)).neg)
  -- the image is not the fixed point at the angle zero
  set c := circlePoint (C.corner i)
  have hcm : c ∈ closedBall (0 : ℂ) 1 := circlePoint_mem _
  have hnorm : ‖θ c‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 (hθ.mapsTo hcm)) (not_lt.1 fun hlt => ?_)
    have := (hθ.mem_ball_iff c hcm).1 (mem_ball_zero_iff.2 hlt)
    rw [mem_ball_zero_iff, norm_circlePoint] at this
    exact lt_irrefl _ this
  rw [Complex.mem_slitPlane_iff]
  by_contra! hcon
  simp only [Complex.neg_re, Complex.neg_im, neg_nonpos, neg_eq_zero] at hcon
  have h2 : θ c = 1 := by
    have e : θ c = ((θ c).re : ℂ) := Complex.ext rfl (by simp [hcon.2])
    rw [e, Complex.norm_real, Real.norm_of_nonneg hcon.1] at hnorm
    rw [e, hnorm, Complex.ofReal_one]
  have h3 : c = 1 := by
    have h1m : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    exact hθ.invOn.1.injOn hcm h1m (h2.trans h1.symm)
  have h4 : circlePoint (2 * π) = 1 := by
    rw [← zero_add (2 * π), circlePoint_add_two_pi]
    simp [circlePoint]
  have hci := corner_mem_Ioo h0 h hi
  have h5 := congrArg turnAngle (h3.trans h4.symm)
  rw [turnAngle_circlePoint (Ioo_subset_Ioc_self hci),
    turnAngle_circlePoint ⟨by positivity, le_rfl⟩] at h5
  exact hci.2.ne h5

end FurtherProofs.BorderedCells
