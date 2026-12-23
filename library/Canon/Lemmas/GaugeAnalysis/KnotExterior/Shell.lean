/-
The exterior of a tube of a knot as an oriented manifold with boundary.
-/
import Canon.Lemmas.GaugeAnalysis.KnotExterior.TubeCoordinates
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.OutwardMinimum
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Manifold.Orientation.Pullback

/-!
# The exterior of a tube of a knot as a manifold with boundary

The exterior of a tube of a knot is the set where the level function is non-negative, so it is a
manifold with boundary the boundary torus, into which a map is smooth as soon as it is so into
the ambient manifold.  Its outward vectors point into the tube.

## Main definitions and results

* `GaugeAnalysis.KnotExterior.Shell`: the exterior as a manifold with boundary.
* `GaugeAnalysis.KnotExterior.Shell.mem_boundary_iff`, `GaugeAnalysis.KnotExterior.Shell.outward`: its
  boundary and its outward vectors.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotExterior

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The exterior of the tube, as the space that carries the manifold structure below. -/
def Shell : Type _ := ↥T.exterior

variable {T}

/-- The inclusion of the exterior. -/
def Shell.val (x : Shell T) : M := (x : ↥T.exterior).1

instance : TopologicalSpace (Shell T) := inferInstanceAs (TopologicalSpace ↥T.exterior)

instance : T2Space (Shell T) := inferInstanceAs (T2Space ↥T.exterior)

/-- Every point of the exterior has a flattening chart. -/
theorem Shell.exists_chart (x : Shell T) :
    ∃ c : Manifold.SubdomainChart 3 T.exterior, x.val ∈ c.toFlat.source := by
  rcases ((mem_exterior_iff T _).1 (x : ↥T.exterior).2).lt_or_eq with h | h
  · refine Manifold.SubdomainChart.exists_of_mem_interior (mem_interior.2
      ⟨{y | 0 < levelFn T y}, fun y hy => (mem_exterior_iff T y).2 (le_of_lt hy),
        isOpen_lt continuous_const (contMDiff_levelFn T).continuous, h⟩)
  · exact (Manifold.exists_subdomainChart_superlevel (m := 2) (contMDiff_levelFn T)
      (mem_exterior_iff T) (fun y => surjective_mfderiv_levelFn T) h.symm).imp fun c hc => hc.1

instance : ChartedSpace (EuclideanHalfSpace 3) (Shell T) :=
  Manifold.SubdomainChart.chartedSpace (fun x => Shell.exists_chart (T := T) x)

instance : IsManifold (𝓡∂ 3) ∞ (Shell T) :=
  Manifold.SubdomainChart.isManifold (fun x => Shell.exists_chart (T := T) x)

/-- The inclusion of the exterior is smooth. -/
theorem Shell.contMDiff_val : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Shell.val : Shell T → M) :=
  Manifold.SubdomainChart.contMDiff_val (fun x => Shell.exists_chart (T := T) x)

/-- The inclusion of the exterior has bijective differentials. -/
theorem Shell.bijective_mfderiv_val (x : Shell T) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3) (Shell.val : Shell T → M) x) :=
  Manifold.SubdomainChart.bijective_mfderiv_val (fun x => Shell.exists_chart (T := T) x) x

/-- A map into the exterior is smooth as soon as it is so into the ambient manifold. -/
theorem Shell.contMDiff_of_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] {f : X → Shell T}
    (hf : ContMDiff J (𝓡 3) ∞ (Shell.val ∘ f)) : ContMDiff J (𝓡∂ 3) ∞ f := fun x =>
  Manifold.SubdomainChart.contMDiffWithinAt_of_comp_val
    (fun x => Shell.exists_chart (T := T) x) (hf x)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The inclusion of the exterior is an embedding. -/
theorem Shell.isEmbedding_val : IsEmbedding (Shell.val : Shell T → M) := IsEmbedding.subtypeVal

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The inclusion has the exterior as image. -/
theorem Shell.range_val : range (Shell.val : Shell T → M) = T.exterior := Subtype.range_coe

instance [CompactSpace M] : CompactSpace (Shell T) :=
  isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The level function is non-negative on the exterior. -/
theorem Shell.levelFn_nonneg (x : Shell T) : 0 ≤ levelFn T x.val :=
  (mem_exterior_iff T _).1 (x : ↥T.exterior).2

/-- The boundary of the exterior is the boundary torus. -/
theorem Shell.mem_boundary_iff (x : Shell T) :
    x ∈ (𝓡∂ 3).boundary (Shell T) ↔ levelFn T x.val = 0 := by
  show (𝓡∂ 3).IsBoundaryPoint x ↔ _
  rcases (Shell.levelFn_nonneg x).lt_or_eq with h | h
  · refine iff_of_false (fun hb => ?_) h.ne'
    have hi : x.val ∈ interior T.exterior := mem_interior.2
      ⟨{y | 0 < levelFn T y}, fun y hy => (mem_exterior_iff T y).2 (le_of_lt hy),
        isOpen_lt continuous_const (contMDiff_levelFn T).continuous, h⟩
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1
      (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior
        (fun x => Shell.exists_chart (T := T) x) hi) hb
  · obtain ⟨c, hcx, hc0⟩ := Manifold.exists_subdomainChart_superlevel (m := 2)
      (contMDiff_levelFn T) (mem_exterior_iff T) (fun y => surjective_mfderiv_levelFn T) h.symm
    refine Iff.trans (Manifold.SubdomainChart.isBoundaryPoint_iff
      (fun x => Shell.exists_chart (T := T) x) c x hcx) ?_
    exact (congrArg (fun a : ℝ => a = 0) (hc0 _ hcx)).to_iff

/-- An outward vector at a point `T (t, w)` of the boundary goes into the tube: its preimage
`(a, b)` under the differential of the tube has `⟪w, b⟫ < 0`. -/
theorem Shell.outward {x : Shell T} {t : ℝ} {w : ℂ} (hw : ‖w‖ = 1) (hx : x.val = T 0 (t, w))
    {ν : TangentSpace (𝓡∂ 3) x} (hν : Manifold.IsOutwardPointing (𝓡∂ 3) x ν) {v : ℝ × ℂ}
    (hv : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, w) v =
      mfderiv (𝓡∂ 3) (𝓡 3) (Shell.val : Shell T → M) x ν) :
    w.re * v.2.re + w.im * v.2.im < 0 := by
  have hd := fun y => ((contMDiff_levelFn T) y).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (levelFn T ∘ Shell.val) x :=
    (hd _).comp x ((Shell.contMDiff_val x).mdifferentiableAt (by simp))
  have h0 : levelFn T x.val = 0 := (levelFn_eq_zero_iff T _).2 ⟨t, w, hw, hx.symm⟩
  have he : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (levelFn T ∘ Shell.val) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) x.val).comp
        (mfderiv (𝓡∂ 3) (𝓡 3) (Shell.val : Shell T → M) x) :=
    mfderiv_comp x (hd _) ((Shell.contMDiff_val x).mdifferentiableAt (by simp))
  have hne : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (levelFn T ∘ Shell.val) x ≠ 0 := fun h => by
    obtain ⟨u, hu⟩ := surjective_mfderiv_levelFn T h0 (1 : ℝ)
    obtain ⟨u', rfl⟩ := (Shell.bijective_mfderiv_val x).2 u
    rw [he] at h
    have := congrArg (fun L : TangentSpace (𝓡∂ 3) x →L[ℝ] ℝ => L u') h
    exact one_ne_zero (α := ℝ) (hu.symm.trans this)
  have hneg := hν.mfderiv_neg hf (fun y => h0.le.trans (Shell.levelFn_nonneg y)) hne
  have h2 := mfderiv_levelFn_comp T (t := t) hw v
  rw [mfderiv_comp (t, w) (hd _) ((T.contMDiff_self 0 _).mdifferentiableAt (by simp))] at h2
  have key : @id ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (levelFn T ∘ Shell.val) x ν) =
      2 * (w.re * v.2.re + w.im * v.2.im) := by
    refine Eq.trans ?_ h2
    rw [he]
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) x.val
        (mfderiv (𝓡∂ 3) (𝓡 3) (Shell.val : Shell T → M) x ν) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (levelFn T) (T 0 (t, w)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, w) v)
    rw [← hv, hx]
  linarith

end GaugeAnalysis.KnotExterior

end
