/-
A link with all crossings smoothed is a trivial link.
-/
import Canon.Lemmas.Diagram.LoopReversal
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Directed
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Turns

/-!
# Smoothed links are trivial

When all crossings of a link are smoothed, the vertical projection of the link that is left has no
crossings.  So this link is isotopic to the trivial link.

## Main result

* `FurtherProofs.SingularCube.IsColouredSystem.isotopicB_unlink`: smoothed links are trivial.
-/

open Set Topology Metric Diagram
open scoped Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- A smoothed crossing has no crossing in its projection. -/
theorem eq_of_mem_longArcs {j : ZMod 3} (hj : j ≠ 2) {p p' : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ longArcs) (hp' : p' ∈ longArcs)
    (h1 : Knot.saddleTurn j p 1 = Knot.saddleTurn j p' 1)
    (h2 : Knot.saddleTurn j p 2 = Knot.saddleTurn j p' 2) : p = p' := by
  obtain ⟨e, he, hpe⟩ := exists_eq_pictureArc hp
  obtain ⟨e', he', hpe'⟩ := exists_eq_pictureArc hp'
  have h3 := (pictureArc_mem he (p 2)).2
  have h4 := (pictureArc_mem he' (p' 2)).2
  rw [← hpe] at h3
  rw [← hpe'] at h4
  have h5 : p 0 = p' 0 ∧ (p 1 = p' 1 ∨ p 2 = p' 2) := by
    rcases eq_zero_or_eq_one hj with h0 | h0 <;> rw [h0] at h1 h2
    exacts [⟨h1, Or.inl h2⟩, ⟨h2, Or.inr h1⟩]
  have h6 : e = e' := by
    rw [h5.1] at h3
    rcases sq_eq_one_iff.1 he with rfl | rfl <;> rcases sq_eq_one_iff.1 he' with rfl | rfl <;>
      linarith
  have h7 : ∀ {p e}, p = pictureArc e (p 2) → p 1 = e * p 2 := fun hp =>
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hp
  have h8 : p 2 = p' 2 := by
    refine h5.2.elim (fun h8 => ?_) id
    rw [h7 hpe, h7 hpe', h6] at h8
    refine mul_left_cancel₀ (fun h9 => ?_) h8
    rw [h9] at he'
    norm_num at he'
  rw [hpe, hpe', h6, h8]

variable {n m : ℕ} {ι : Type*} {D : PlaneDiagram n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {c : EuclideanSpace ℝ (Fin 2) → Bool}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ} {v : ι → ZMod 3}

namespace IsColouredSystem

variable (h : IsColouredSystem D K c φ σ)
include h

/-- The points of a smoothing over a chart lie in the chart. -/
theorem mem_range_of_vertProj_eq {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ smoothing K φ v) {i : ι}
    {q : EuclideanSpace ℝ (Fin 3)} (he : vertProj y = vertProj (φ i q)) : y ∈ range (φ i) := by
  rcases hy with ⟨hy, -⟩ | hy
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
    have hi := h.isChartSystem.isCrossingChart i
    obtain ⟨q', -, -, hq'⟩ := hi.exists_mem_longArcs h.isProjectionOf (i := j) (t := t)
      (p := (q 1, q 2)) (by rw [h.isProjectionOf.1, he, hi.vertProj_apply])
    exact ⟨q', hq'.symm⟩
  · obtain ⟨j, q', -, rfl⟩ := mem_iUnion.1 hy
    rw [h.isChartSystem.eq_of_vertProj _ _ _ _ he]
    exact mem_range_self q'

variable (hv : ∀ i, v i ≠ 2)
include hv

/-- The vertical projection of a smoothing has no double points. -/
theorem eq_of_vertProj_eq {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ smoothing K φ v)
    (hy : y ∈ smoothing K φ v) (he : vertProj x = vertProj y) : x = y := by
  have hφ := h.isChartSystem
  by_cases hxi : ∃ i, x ∈ range (φ i)
  · obtain ⟨i, q, rfl⟩ := hxi
    obtain ⟨q', rfl⟩ := h.mem_range_of_vertProj_eq hy he.symm
    have hi := hφ.isCrossingChart i
    rw [hi.vertProj_apply, hi.vertProj_apply] at he
    have h1 := hi.injective_planeChart he
    rw [Prod.mk.injEq] at h1
    rw [hφ.mem_smoothing_iff] at hx hy
    rw [← (Knot.saddleTurn (v i)).apply_symm_apply q,
      ← (Knot.saddleTurn (v i)).apply_symm_apply q', eq_of_mem_longArcs (hv i) hx hy
        (by simpa using h1.1) (by simpa using h1.2)]
  · have hyi : ¬ ∃ i, y ∈ range (φ i) := fun ⟨i, q, hq⟩ =>
      hxi ⟨i, h.mem_range_of_vertProj_eq hx (he.trans (congrArg _ hq.symm))⟩
    have hK : ∀ {z}, z ∈ smoothing K φ v → (¬ ∃ i, z ∈ range (φ i)) → ∃ j t, K j t = z := by
      rintro z (⟨hz, -⟩ | hz) hzi
      · exact mem_iUnion.1 hz
      · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hz
        exact absurd ⟨i, mem_range_self q⟩ hzi
    obtain ⟨j, t, rfl⟩ := hK hx hxi
    obtain ⟨j', t', rfl⟩ := hK hy hyi
    by_contra hne
    rw [← h.isProjectionOf.1, ← h.isProjectionOf.1] at he
    obtain ⟨i, hi⟩ := h.exists_vertProj_eq _ (D.mem_crossings he fun hs =>
      hne (PlaneDiagram.link_apply_eq_of_sameParam K hs))
    refine hxi ⟨i, h.mem_range_of_vertProj_eq hx (q := 0) ?_⟩
    rw [hi, h.isProjectionOf.1]

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  (hL : L.carrier = smoothing K φ v)
include hL

/-- A smoothing has no vertical tangents. -/
theorem vertProj_deriv_ne_zero [Finite ι] (k : Fin m) (s : ℝ) : vertProj (deriv (L k) s) ≠ 0 := by
  by_cases hs : ∃ i, L k s ∈ range (φ i)
  · obtain ⟨i, hi⟩ := hs
    have hc := h.isChartSystem.isCrossingChart i
    obtain ⟨w, hw1, hw2, hw⟩ := h.isChartSystem.exists_deriv_chartCurve_eq hL hi
    obtain ⟨A, -, hA, -⟩ := hc.exists_hasStrictFDerivAt_planeChart
      (chartCurve (φ i) (L k) s 1, chartCurve (φ i) (L k) s 2)
    rw [← hc.fderiv_deriv_chartCurve (L.contDiff k) hi, hA _ _ rfl, hw]
    intro h0
    have h1 := (map_eq_zero_iff A A.injective).1 h0
    rw [Prod.mk_eq_zero] at h1
    rcases eq_zero_or_eq_one (hv i) with h2 | h2 <;> rw [h2] at h1
    exacts [hw1 h1.2, hw2 h1.1]
  · obtain ⟨d, hd, H⟩ := h.exists_deriv_eq hL (k := k) (s := s) fun h1 => by
      obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 h1
      exact hs ⟨i, q, hq⟩
    obtain ⟨i, t, a, ha, -, -, h3⟩ := H.self_of_nhds
    rw [h3]
    refine smul_ne_zero (mul_ne_zero ?_ ha.ne') (D.deriv_ne_zero i t)
    rcases hd with rfl | rfl <;> norm_num

/-- **Smoothed links are trivial.** -/
theorem isotopicB_unlink [Finite ι] : L.IsotopicB (Knot.unlink m) := by
  have hinj : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → SameParam i j s t :=
    fun i j s t he => L.injective (h.eq_of_vertProj_eq hv (hL ▸ mem_iUnion.2 ⟨i, mem_range_self s⟩)
      (hL ▸ mem_iUnion.2 ⟨j, mem_range_self t⟩) he)
  exact (PlaneDiagram.isDiagramOf_ofLinkInjective L (h.vertProj_deriv_ne_zero hv hL)
    hinj).isotopic_unlink_of_crossings_eq_empty (PlaneDiagram.crossings_ofLinkInjective L _ hinj)

end IsColouredSystem

end FurtherProofs.SingularCube
