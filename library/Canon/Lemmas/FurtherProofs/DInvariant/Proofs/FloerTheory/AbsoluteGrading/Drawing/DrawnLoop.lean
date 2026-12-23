import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.CutDrawing
import Mathlib.Order.CompletePartialOrder

/-!
# Drawn loops

In a drawing of a cut surface a path that runs in the cut surface to a point of the circle `i`, and
arrives there from the left side, is drawn up to its end by the extension from that side.  With the
arc of the rim back to the end of the stem and the stem backwards it closes to a loop, and
`loopAngle` is the angle by which this goes round a point.

## Main definitions

* `FloerTheory.AbsoluteGrading.CutDrawing.sideDrawn C i`: the drawing extended to the circle `i`.
* `FloerTheory.AbsoluteGrading.CutDrawing.loopAngle C i γ u θ P`: the angle round `P`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.continuousOn_sideDrawn`: drawn
  paths are continuous.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.radius_lt_sideDrawn`: they stay
  off the other discs. -/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.Increment

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {z : S} {D : Set S}
  {a : Fin n → Circle → S} {σ : S → ℂ} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}

omit [ChartedSpace ℂ S] in
/-- The cut surface less the basepoint is open. -/
theorem isOpen_cutDomain [T2Space S] (ha : ∀ i, Continuous (a i)) : IsOpen (cutDomain z a) :=
  ((Set.finite_singleton z).isClosed.union
    (isClosed_iUnion_of_finite fun i => (isCompact_range (ha i)).isClosed)).isOpen_compl

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A point of a circle is not in the cut surface. -/
theorem notMem_cutDomain_of_mem_range {i : Fin n} {x : S} (hx : x ∈ range (a i)) :
    x ∉ cutDomain z a := fun h => h (Or.inr (mem_iUnion.2 ⟨i, hx⟩))

namespace CutDrawing

variable (C : CutDrawing z D a σ stem β) {i : Fin n} {x : S} {γ : ℝ → S} {u : ℝ}

open Classical in
/-- The drawing, extended to the circle `i` from its left side. -/
def sideDrawn (i : Fin n) (x : S) : ℂ :=
  if x ∈ range (a i) then C.sideMap (sideA i) x else C.draw x

/-- The angle by which the loop of the drawn path `γ` from `u`, the arc of the rim from `θ` back to
the end of the stem and the stem backwards goes round `P`. -/
def loopAngle (i : Fin n) (γ : ℝ → S) (u θ : ℝ) (P : ℂ) : ℝ :=
  (increment (fun t => C.sideDrawn i (γ t) - P) u 1).im +
    (increment (fun x => C.sideMap (sideA i) (a i (Circle.exp x)) - P) θ (β i)).im -
    (increment (fun t => C.sideDrawn i (C.track i t) - P) u 1).im

/-- Off the circle it is the drawing. -/
theorem sideDrawn_of_mem (hx : x ∈ cutDomain z a) : C.sideDrawn i x = C.draw x :=
  if_neg fun h => notMem_cutDomain_of_mem_range h hx

/-- On the circle it is the extension. -/
theorem sideDrawn_circle (t : Circle) : C.sideDrawn i (a i t) = C.sideMap (sideA i) (a i t) :=
  if_pos (mem_range_self t)

/-- On the left side it is the extension. -/
theorem sideDrawn_of_side (hx : x ∈ C.sideSet (sideA i))
    (h : C.radius (sideA i) < ‖C.sideMap (sideA i) x - C.centre (sideA i)‖) :
    C.sideDrawn i x = C.sideMap (sideA i) x := by
  obtain ⟨hd, he⟩ := C.sideMap_eq _ x hx h
  rw [C.sideDrawn_of_mem hd, he]

/-- The drawn rim is on its circle. -/
theorem norm_rim (i : Fin n) (t : Circle) :
    ‖C.sideMap (sideA i) (a i t) - C.centre (sideA i)‖ = C.radius (sideA i) :=
  (C.sideA_rim i _ (C.range_subset i (mem_range_self t)).1).2 (mem_range_self t)

/-- A drawn point is off the discs. -/
theorem radius_lt_draw (hx : x ∈ cutDomain z a) (q : Fin (n * 2)) :
    C.radius q < ‖C.draw x - C.centre q‖ :=
  C.image_eq.subset (mem_image_of_mem _ hx) q

/-- A point of a rim is off the other discs. -/
theorem radius_lt_of_rim {p q : Fin (n * 2)} (hpq : q ≠ p) {w : ℂ}
    (hw : ‖w - C.centre p‖ = C.radius p) : C.radius q < ‖w - C.centre q‖ := by
  have h := C.separated hpq
  have := norm_sub_le_norm_sub_add_norm_sub (C.centre q) w (C.centre p)
  rw [norm_sub_rev (C.centre q) w] at this
  linarith

/-- The extended drawing stays off the discs, up to the rim of its own. -/
theorem radius_lt_sideDrawn {q : Fin (n * 2)} (hq : q ≠ sideA i)
    (hx : x ∈ cutDomain z a ∨ x ∈ range (a i)) :
    C.radius q < ‖C.sideDrawn i x - C.centre q‖ := by
  rcases hx with hx | ⟨t, rfl⟩
  · rw [C.sideDrawn_of_mem hx]
    exact C.radius_lt_draw hx q
  · rw [C.sideDrawn_circle]
    exact C.radius_lt_of_rim hq (C.norm_rim i t)

/-- So it misses their centres. -/
theorem sideDrawn_sub_centre_ne_zero {q : Fin (n * 2)}
    (hx : x ∈ cutDomain z a ∨ x ∈ range (a i)) : C.sideDrawn i x - C.centre q ≠ 0 := by
  intro h
  rcases hx with hx | ⟨t, rfl⟩
  · rw [C.sideDrawn_of_mem hx] at h
    have := C.radius_lt_draw hx q
    rw [h, norm_zero] at this
    linarith [C.radius_pos q]
  · rw [C.sideDrawn_circle] at h
    rcases eq_or_ne q (sideA i) with rfl | hq
    · have := C.norm_rim i t
      rw [h, norm_zero] at this
      exact (C.radius_pos (sideA i)).not_ge this.ge
    · have := C.radius_lt_of_rim hq (C.norm_rim i t)
      rw [h, norm_zero] at this
      exact (C.radius_pos q).not_ge this.le

/-- The extended drawing along a path that arrives from the left is continuous at its end. -/
theorem continuousWithinAt_sideDrawn (hγ : Continuous γ) {t : Circle} (h1 : γ 1 = a i t)
    (hside : ∀ᶠ s in 𝓝[<] (1 : ℝ), γ s ∈ C.sideSet (sideA i) ∧
      C.radius (sideA i) < ‖C.sideMap (sideA i) (γ s) - C.centre (sideA i)‖) :
    ContinuousWithinAt (fun s => C.sideDrawn i (γ s)) (Iic 1) 1 := by
  have hmem : γ 1 ∈ C.sideSet (sideA i) := h1 ▸ (C.range_subset i (mem_range_self t)).1
  have hc : ContinuousAt (fun s => C.sideMap (sideA i) (γ s)) 1 :=
    ((C.sideMap_smooth _).continuousOn.continuousAt
      ((C.isOpen_sideSet _).mem_nhds hmem)).comp hγ.continuousAt
  refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [h1, C.sideDrawn_circle])
  rw [← Iio_insert, nhdsWithin_insert, EventuallyEq, eventually_sup]
  exact ⟨(Filter.eventually_pure.2 (by rw [h1, C.sideDrawn_circle])),
    hside.mono fun s hs => C.sideDrawn_of_side hs.1 hs.2⟩

/-- **The extended drawing along a path in the cut surface that arrives from the left** is
continuous up to its end. -/
theorem continuousOn_sideDrawn [T2Space S] (ha : ∀ i, Continuous (a i)) (hγ : Continuous γ)
    (hmem : ∀ s ∈ Ico u 1, γ s ∈ cutDomain z a) {t : Circle} (h1 : γ 1 = a i t)
    (hside : ∀ᶠ s in 𝓝[<] (1 : ℝ), γ s ∈ C.sideSet (sideA i) ∧
      C.radius (sideA i) < ‖C.sideMap (sideA i) (γ s) - C.centre (sideA i)‖) :
    ContinuousOn (fun s => C.sideDrawn i (γ s)) (Icc u 1) := fun s hs => by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · exact (C.continuousWithinAt_sideDrawn hγ h1 hside).mono fun y hy => hy.2
  · have hO := (isOpen_cutDomain (z := z) ha).mem_nhds (hmem s ⟨hs.1, hlt⟩)
    refine (((C.smooth.continuousOn.continuousAt hO).comp hγ.continuousAt).congr
      ?_).continuousWithinAt
    filter_upwards [hγ.continuousAt.preimage_mem_nhds hO] with y hy
    exact (C.sideDrawn_of_mem hy).symm

/-- The extended drawing along the stem is continuous up to its end. -/
theorem continuousOn_sideDrawn_track [T2Space S] (ha : ∀ i, Continuous (a i)) (i : Fin n)
    (hu : 0 < u) : ContinuousOn (fun s => C.sideDrawn i (C.track i s)) (Icc u 1) :=
  C.continuousOn_sideDrawn ha (C.track_smooth i).continuous
    (fun s hs => C.track_mem i s ⟨hu.trans_le hs.1, hs.2⟩) (C.track_one i) (C.track_side i)

end CutDrawing

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
