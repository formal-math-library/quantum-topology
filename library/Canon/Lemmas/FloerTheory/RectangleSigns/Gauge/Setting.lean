/-
Gauges along sections of chart families of rectangles.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.EdgeField
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.FramedQuadruple
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndCoord

/-!
# Gauges on rectangles

A gauge along a section of a chart family of a rectangle is a complex linear field that is, read
through the fibre derivative, the frame of a framed quadruple on each edge and tends in each end
with its derivatives of first order to the frame of the vertex rotated.  Only the speeds at the
last end are shifted.

## Main definitions

* `FloerTheory.RectangleSigns.IsRectangleEdge`: the four edges.
* `FloerTheory.RectangleSigns.IsRectangleGauge`: a gauge along a section.

## Main results

* `FloerTheory.RectangleSigns.FramedQuadruple.edgeFrame_spec`,
  `FloerTheory.RectangleSigns.FramedQuadruple.vertex_frames`: the frames on the edges and at the
  vertices.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ}

/-- The edge `i` of the rectangle: the right one, then the three parts of the left one from
below. -/
def IsRectangleEdge (h : ℝ) (i : Fin 4) (p : ℝ × ℝ) : Prop :=
  ![p.1 = 1, p.1 = 0 ∧ p.2 < 0, p.1 = 0 ∧ p.2 ∈ Ioo 0 h, p.1 = 0 ∧ h < p.2] i

/-- The edges lie in the strip of the rectangle and cover its boundary. -/
theorem IsRectangleEdge.mem {i : Fin 4} {p : ℝ × ℝ} (hh : 0 < h) (hp : IsRectangleEdge h i p) :
    p ∈ rectangleStrip h ∧ (p.1 = 0 ∨ p.1 = 1) := by
  obtain ⟨s, t⟩ := p
  rw [mem_rectangleStrip]
  fin_cases i <;> simp [IsRectangleEdge] at hp ⊢
  · simp [hp]
  · exact ⟨⟨by simp [hp.1], fun _ => ⟨hp.2.ne, by linarith⟩⟩, Or.inl hp.1⟩
  · exact ⟨⟨by simp [hp.1], fun _ => ⟨hp.2.1.ne', hp.2.2.ne⟩⟩, Or.inl hp.1⟩
  · exact ⟨⟨by simp [hp.1], fun _ => ⟨by linarith, hp.2.ne'⟩⟩, Or.inl hp.1⟩

/-- Each boundary point of the rectangle is on an edge. -/
theorem exists_isRectangleEdge {p : ℝ × ℝ} (hp : p ∈ rectangleStrip h) (he : p.1 = 0 ∨ p.1 = 1) :
    ∃ i, IsRectangleEdge h i p := by
  rcases he with he | he
  · obtain ⟨h0, hh⟩ := (mem_rectangleStrip.1 hp).2 he
    rcases lt_or_gt_of_ne h0 with ht | ht
    · exact ⟨1, he, ht⟩
    rcases lt_or_gt_of_ne hh with ht' | ht'
    exacts [⟨2, he, ht, ht'⟩, ⟨3, he, ht'⟩]
  · exact ⟨0, he⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A chart family sends real vectors over an edge to its subset. -/
theorem mem_of_isRectangleEdge {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    {i : Fin 4} {p : ℝ × ℝ} (hp : IsRectangleEdge h i p) {u : Fin d → ℂ}
    (hu : u ∈ ball (0 : Fin d → ℂ) ρ) (hr : u ∈ realVectors d) :
    Φ (p, u) ∈ ![Ta, Tb, Tc, Td] i := by
  obtain ⟨s, t⟩ := p
  fin_cases i <;> simp [IsRectangleEdge] at hp ⊢
  · exact hp ▸ (H.edge_one t u hu).2 hr
  · exact hp.1 ▸ (H.edge_lower t hp.2 u hu).2 hr
  · exact hp.1 ▸ (H.edge_middle t hp.2.1 hp.2.2 u hu).2 hr
  · exact hp.1 ▸ (H.edge_upper t hp.2 u hu).2 hr

namespace FramedQuadruple

variable (F : FramedQuadruple (d := d) Ta Tb Tc Td)

/-- The frame of an edge along its subset. -/
theorem edgeFrame_spec (i : Fin 4) :
    (∀ q ∈ ![Ta, Tb, Tc, Td] i, Function.Bijective (F.edgeFrame i q) ∧
      F.edgeFrame i q '' realVectors d = tangentVectors (![Ta, Tb, Tc, Td] i) q) ∧
      (F.ExtendsLocally → ExtendsLocallyAlong (![Ta, Tb, Tc, Td] i) (F.edgeFrame i)) := by
  fin_cases i
  · exact ⟨fun q hq => ⟨F.abc.ab.bijective_α q hq, F.abc.ab.image_α q hq⟩, fun hF => hF.1.1.1⟩
  · exact ⟨fun q hq => ⟨F.abc.ab.bijective_β q hq, F.abc.ab.image_β q hq⟩, fun hF => hF.1.1.2⟩
  · exact ⟨fun q hq => ⟨F.abc.ac.bijective_β q hq, F.abc.ac.image_β q hq⟩, fun hF => hF.1.2.2.2⟩
  · exact ⟨fun q hq => ⟨F.acd.ac.bijective_β q hq, F.acd.ac.image_β q hq⟩, fun hF => hF.2.1.2.2.2⟩

/-- At each vertex the two frames of the edges there are the frame of the vertex and that
rotated. -/
theorem vertex_frames {x y z v : X} (hx : x ∈ Ta ∩ Tb) (hy : y ∈ Tb ∩ Tc) (hz : z ∈ Tc ∩ Td)
    (hv : v ∈ Ta ∩ Td) :
    ((F.edgeFrame 1 x).restrictScalars ℝ = F.endFrames x y z v 0 ∧
      (F.edgeFrame 0 x).restrictScalars ℝ =
        F.endFrames x y z v 0 * TR.endRotation (F.abc.ab.angle x) 1) ∧
    ((F.edgeFrame 2 y).restrictScalars ℝ = F.endFrames x y z v 1 ∧
      (F.edgeFrame 1 y).restrictScalars ℝ =
        F.endFrames x y z v 1 * TR.endRotation (F.abc.bc.angle y) 1) ∧
    ((F.edgeFrame 3 z).restrictScalars ℝ = F.endFrames x y z v 2 ∧
      (F.edgeFrame 2 z).restrictScalars ℝ =
        F.endFrames x y z v 2 * TR.endRotation (F.acd.bc.angle z) 1) ∧
    ((F.edgeFrame 3 v).restrictScalars ℝ = F.endFrames x y z v 3 ∧
      (F.edgeFrame 0 v).restrictScalars ℝ =
        F.endFrames x y z v 3 * TR.endRotation (F.acd.ac.angle v) 1) := by
  have hrot : ∀ {A B : Set X} (G : FramedTori (d := d) A B) {q : X}, q ∈ A ∩ B →
      (G.frameα q).restrictScalars ℝ =
        (G.frameβ q).restrictScalars ℝ * TR.endRotation (G.angle q) 1 :=
    fun G q hq => ContinuousLinearMap.ext (G.rotation q hq)
  refine ⟨⟨rfl, hrot F.abc.ab hx⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl, ?_⟩
  · show _ = (F.abc.bc.frameβ y).restrictScalars ℝ
    rw [F.abc.frame_γ y hy.2]
    rfl
  · show _ = (F.abc.bc.frameβ y).restrictScalars ℝ * _
    rw [← hrot F.abc.bc hy, F.abc.frame_β y hy.1]
    rfl
  · show _ = (F.acd.bc.frameβ z).restrictScalars ℝ
    rw [F.acd.frame_γ z hz.2]
    rfl
  · show _ = (F.acd.bc.frameβ z).restrictScalars ℝ * _
    rw [← hrot F.acd.bc hz, F.acd.frame_β z hz.1, F.ac_eq]
    rfl
  · show _ = (F.acd.ac.frameβ v).restrictScalars ℝ * _
    rw [← hrot F.acd.ac hv, F.acd.frame_α v hv.1, F.ac_eq, F.abc.frame_α v hv.1]
    rfl

end FramedQuadruple

/-- The filter of the time at the four ends. -/
def rectangleEndFilter : Fin 4 → Filter ℝ :=
  ![atBot, atBot, atBot, atTop]

/-- The coordinates of the four ends with the time of the strip at the infinite ones. -/
def rectangleEndLine (h : ℝ) : Fin 4 → ℝ × ℝ → ℝ × ℝ :=
  ![id, holoMap (cornerInv 0), holoMap (cornerInv h), id]

/-- Near the abscissa `s` deep in the end `j`, in its coordinate. -/
def rectangleEndNhds (j : Fin 4) (s : ℝ) : Filter (ℝ × ℝ) :=
  (𝓝[Icc (0 : ℝ) 1] s) ×ˢ rectangleEndFilter j

/-- The field `G` carries `i` to the multiplication by `i` read along the section `f`, is the
frame of `F` on the four edges, and in each end, read at the vertex, tends with its derivative to
the frame of the vertex rotated, the first speed at the last end shifted by `k`. -/
structure IsRectangleGauge (F : FramedQuadruple (d := d) Ta Tb Tc Td) (h : ℝ)
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (x y z v : X) (k : ℤ) (f : ℝ × ℝ → Fin d → ℂ)
    (G : ℝ × ℝ → RealLinearMaps d) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G (rectangleStrip h)
  frame : ∀ p ∈ rectangleStrip h,
    IsUnit (G p) ∧ G p * Gauge.mulI d = chartI Φ (p, f p) * G p
  edge : ∀ i p, IsRectangleEdge h i p →
    fibreDeriv Φ (p, f p) * G p = (F.edgeFrame i (Φ (p, f p))).restrictScalars ℝ
  tendsto : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
    Tendsto (fun w => fibreDeriv Φ (rectangleEndLine h j w, 0) * G (rectangleEndLine h j w))
      (rectangleEndNhds j s)
      (𝓝 (F.endFrames x y z v j * TR.endRotation (F.angles x y z v k j) s)) ∧
    Tendsto (fderivWithin ℝ
        (fun w => fibreDeriv Φ (rectangleEndLine h j w, 0) * G (rectangleEndLine h j w)) strip)
      (rectangleEndNhds j s)
      (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (deriv (fun a => F.endFrames x y z v j * TR.endRotation (F.angles x y z v k j) a) s)))

end FloerTheory.RectangleSigns

end
