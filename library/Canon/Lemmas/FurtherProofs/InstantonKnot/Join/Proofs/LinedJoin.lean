/-
The join of the cylinder over closed three-manifolds, with a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.SliceCrossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TimedJoin

/-!
# Joins with a line

## Main definitions

* `FurtherProofs.InstantonKnot.SliceCrossing.early C`,
  `FurtherProofs.InstantonKnot.SliceCrossing.late C`: the ends of the cylinder over the slices.
* `FurtherProofs.InstantonKnot.SliceCrossing.Join C`: the join of this cylinder, with the line
  that belongs to the bundles.

## Main results

* `FurtherProofs.InstantonKnot.SliceCrossing.nonempty_join`: it exists.
* `FurtherProofs.InstantonKnot.SliceCrossing.Join.isTimed`: far out it is the cylinder.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceCrossing

open Join

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice}

/-- The incoming ends of the cylinder over the slices. -/
def early (C : SliceCrossing N N') (i : ι) (p : ℝ × (N i).Space) : ℝ × C.Source :=
  (p.1 - far, C.slice i p.2)

/-- The outgoing ends of the cylinder over the slices. -/
def late (C : SliceCrossing N N') (i : ι) (p : ℝ × (N i).Space) : ℝ × C.Source :=
  (p.1 + far, C.slice i p.2)

/-- The join of the cylinder over the slices `N`, with a metric and with the line. -/
structure Join (C : SliceCrossing N N') where
  /-- The four-manifold. -/
  Space : Type
  [topologicalSpace : TopologicalSpace Space]
  [chartedSpace : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Space]
  [isManifold : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Space]
  [t2Space : T2Space Space]
  [sigmaCompactSpace : SigmaCompactSpace Space]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Space
  /-- The complement of the slits. -/
  left : OpenPartialHomeomorph (ℝ × C.Source) Space
  /-- The double covering. -/
  right : OpenPartialHomeomorph (C.Surface × ℂ) Space
  /-- The time. -/
  time : Space → ℝ
  isCylinderJoin : IsCylinderJoin C.sourceOrientation orientation C.collar left right time
  /-- A metric. -/
  frame : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Space 4
  isOriented : frame.IsOriented orientation
  /-- The line. -/
  line : Space → Matrix (Fin 2) (Fin 2) ℂ
  isLineField : IsLineField (𝓘(ℝ, ℝ).prod (𝓡 3)) line
  line_left : ∀ q ∈ left.source, line (left q) = C.line q.2
  line_right (s : C.Surface) (w : ℂ) : w ≠ 0 → |(fold w).re| ≤ far →
    line (right (s, w)) = C.surfaceLine s

/-- **The join exists.** -/
theorem nonempty_join (C : SliceCrossing N N') : Nonempty C.Join := by
  obtain ⟨Z, _, _, _, _, _, oZ, i, r, t, h⟩ := C.isCrossing.exists_isCylinderJoin
  have : LocallyCompactSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) :=
    inferInstanceAs (LocallyCompactSpace (ℝ × EuclideanSpace ℝ (Fin 3)))
  have := ChartedSpace.locallyCompactSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z
  let g : C.Source → Fin 2 → Fin 2 → ℂ := C.line
  let p : C.Surface → Fin 2 → Fin 2 → ℂ := C.surfaceLine
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞ g :=
    contMDiff_pi_space.2 fun a => contMDiff_pi_space.2 fun b => C.isLineField.contMDiff a b
  obtain ⟨G, hG, hGi, hGr⟩ := h.exists_map C.isCrossing hg (p := p)
    fun s x hx => ⟨C.line_collar true s x hx, C.line_collar false s x hx⟩
  obtain ⟨T, hT⟩ := MetricFrame.exists_isOriented oZ (n := 4) (by simp) four_pos
  refine ⟨⟨Z, oZ, i, r, t, h, T, hT, G, ⟨fun a b => contMDiff_pi_space.1 (contMDiff_pi_space.1 hG a)
    b, fun z => ?_⟩, hGi, hGr⟩⟩
  by_cases hz : z ∈ i.target
  · rw [← i.right_inv hz, hGi _ (i.map_target hz)]
    exact C.isLineField.exists_projectsOnto _
  · obtain ⟨⟨s, w⟩, hw, rfl⟩ := h.compl_target.subset hz
    have hw : ‖w‖ = 1 := hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
    have h0 : |(0 : ℝ)| ≤ far := abs_zero.trans_le (Real.exp_pos _).le
    have h1 := C.isLineField.exists_projectsOnto (C.collar (copy true s, 0))
    rw [C.line_collar true s 0 h0] at h1
    rw [hGr s w hw0 (by rwa [((fold_mem_slit_iff hw0).2 hw).1])]
    exact h1

namespace Join

variable {C : SliceCrossing N N'} (J : C.Join)

instance : TopologicalSpace J.Space := J.topologicalSpace
instance : ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) J.Space := J.chartedSpace
instance : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ J.Space := J.isManifold
instance : T2Space J.Space := J.t2Space
instance : SigmaCompactSpace J.Space := J.sigmaCompactSpace

theorem one_lt_far : 1 < far := Real.one_lt_exp_iff.2 (by positivity)

/-- Far out the join is the cylinder. -/
theorem isTimed : IsTimed C.sourceOrientation J.orientation J.left J.time far :=
  J.isCylinderJoin.isTimed C.isCrossing one_lt_far.le

end Join

end FurtherProofs.InstantonKnot.SliceCrossing
