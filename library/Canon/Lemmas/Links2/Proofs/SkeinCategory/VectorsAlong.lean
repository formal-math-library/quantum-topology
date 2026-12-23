/-
Smooth vectors along maps into the product of a surface and the line.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Perturb
import Canon.Lemmas.RibbonGraph.Surface.OrientedChart
import Canon.Lemmas.RibbonGraph.Tail.Cross
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Vectors along maps into the product of a surface and the line

Tangent vectors of `M × ℝ`, for a surface `M`, are triples of numbers, read in the chart of `M` at
the point. Along a map into `M × ℝ` they are smooth when their coordinates in a fixed chart are.
Smooth vectors with convex conditions exist as soon as they exist near every point, so the normals
of a band can be prescribed on a closed set.

## Main definitions

* `Published2.Links.SkeinCategory.IsSmoothAlongAt`: smooth vectors along a map.

## Main results

* `Published2.Links.SkeinCategory.isSmoothAlongAt_iff`: smoothness in a chart.
* `Published2.Links.SkeinCategory.exists_isSmoothAlongAt_mem`: smooth vectors with convex
  conditions.
* `Published2.Links.SkeinCategory.exists_isSmoothAlongAt_det3_pos`: normals with prescribed values.
-/

open Set Filter Function TopologicalSpace Bundle RibbonGraphB FurtherNotions.SurfaceDeformation
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.SkeinCategory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vectors along a map into a surface are smooth exactly when their coordinates in a chart are. -/
theorem contMDiffWithinAt_tangent_iff {g : E → M} {v : E → ℝ × ℝ} {S : Set E} {z₀ : E} {x : M}
    (hx : g z₀ ∈ (chartAt (ℝ × ℝ) x).source) :
    ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun z => (⟨g z, v z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) S z₀ ↔
      ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ g S z₀ ∧
        ContDiffWithinAt ℝ ∞ (fun z => (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (chartAt (ℝ × ℝ) x) (g z)
          (v z) : ℝ × ℝ)) S z₀ := by
  rw [(trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x).contMDiffWithinAt_iff hx]
  refine and_congr_right fun hg => Iff.trans ?_ contMDiffWithinAt_iff_contDiffWithinAt
  have key : ∀ z, g z ∈ (chartAt (ℝ × ℝ) x).source →
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x
        (⟨g z, v z⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)).2 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (chartAt (ℝ × ℝ) x) (g z) (v z) := fun z hz => by
    rw [mfderiv_chartAt_eq_tangentCoordChange hz]
    rfl
  refine EventuallyEq.contMDiffWithinAt_iff ?_ (key z₀ hx)
  filter_upwards [hg.continuousWithinAt ((chartAt (ℝ × ℝ) x).open_source.mem_nhds hx)] with z hz
  exact key z hz

/-- The vectors `n` along the map `f` into `M × ℝ` are **smooth** at `z₀` within the set `S`. -/
def IsSmoothAlongAt (f : E → M × ℝ) (n : E → ℝ × ℝ × ℝ) (S : Set E) (z₀ : E) : Prop :=
  ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun z => (⟨(f z).1, ((n z).1, (n z).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) S z₀ ∧
    ContDiffWithinAt ℝ ∞ (fun z => (n z).2.2) S z₀

/-- Vectors along a map into `M × ℝ` are smooth exactly when their coordinates in a chart are. -/
theorem isSmoothAlongAt_iff {f : E → M × ℝ} {n : E → ℝ × ℝ × ℝ} {S : Set E} {z₀ : E} {x : M}
    (hf : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z => (f z).1) S z₀)
    (hx : (f z₀).1 ∈ (chartAt (ℝ × ℝ) x).source) :
    IsSmoothAlongAt f n S z₀ ↔
      ContDiffWithinAt ℝ ∞ (fun z => mapDeriv (chartAt (ℝ × ℝ) x) (f z).1 (n z)) S z₀ := by
  refine (and_congr_left' ((contMDiffWithinAt_tangent_iff (g := fun z => (f z).1) hx).trans
    (and_iff_right hf))).trans ?_
  exact ⟨fun h => h.1.fst.prodMk (h.1.snd.prodMk h.2),
    fun h => ⟨h.fst.prodMk h.snd.fst, h.snd.snd⟩⟩

/-- Over the domain of a chart there are vectors along a map with given coordinates in the chart,
which are smooth where the coordinates are. -/
theorem exists_isSmoothAlongAt_chart {f : E → M × ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ fun z => (f z).1) (x : M) (c : E → ℝ × ℝ × ℝ) :
    ∃ n : E → ℝ × ℝ × ℝ, ∀ z, (f z).1 ∈ (chartAt (ℝ × ℝ) x).source →
      mapDeriv (chartAt (ℝ × ℝ) x) (f z).1 (n z) = c z ∧
        (ContDiffAt ℝ ∞ c z → IsSmoothAlongAt f n univ z) := by
  have hs : ∀ z, ∃ w, (f z).1 ∈ (chartAt (ℝ × ℝ) x).source →
      mapDeriv (chartAt (ℝ × ℝ) x) (f z).1 w = c z := fun z => by
    by_cases hz : (f z).1 ∈ (chartAt (ℝ × ℝ) x).source
    · have hi : Injective (mapDeriv (chartAt (ℝ × ℝ) x) (f z).1 : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) :=
        mapDeriv_chart_injective hz
      obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hi (c z)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose n hn using hs
  refine ⟨n, fun z hz => ⟨hn z hz, fun hc => (isSmoothAlongAt_iff (hf z).contMDiffWithinAt hz).2
    (hc.congr_of_eventuallyEq ?_).contDiffWithinAt⟩⟩
  filter_upwards [hf.continuous.continuousAt ((chartAt (ℝ × ℝ) x).open_source.mem_nhds hz)]
    with y hy
  exact hn y hy

/-- **Smooth vectors along a map with prescribed convex conditions.** If smooth vectors along a map
that satisfy a convex condition at every point exist near every point, they exist everywhere. -/
theorem exists_isSmoothAlongAt_mem [FiniteDimensional ℝ E] {f : E → M × ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ fun z => (f z).1) {P : E → Set (ℝ × ℝ × ℝ)}
    (hP : ∀ z, Convex ℝ (P z))
    (hloc : ∀ z₀, ∃ n : E → ℝ × ℝ × ℝ, ∀ᶠ z in 𝓝 z₀, IsSmoothAlongAt f n univ z ∧ n z ∈ P z) :
    ∃ n : E → ℝ × ℝ × ℝ, ∀ z, IsSmoothAlongAt f n univ z ∧ n z ∈ P z := by
  choose n hn using hloc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    (isClosed_univ (X := E)) (fun j => interior {z | IsSmoothAlongAt f (n j) univ z ∧ n j z ∈ P z})
    (fun _ => isOpen_interior) fun z _ => mem_iUnion.2 ⟨z, mem_interior_iff_mem_nhds.2 (hn z)⟩
  have hmem : ∀ j, ∀ z ∈ tsupport (ρ j), IsSmoothAlongAt f (n j) univ z ∧ n j z ∈ P z :=
    fun j z hz =>
      interior_subset (s := {z | IsSmoothAlongAt f (n j) univ z ∧ n j z ∈ P z}) (hρ j hz)
  refine ⟨fun z => ∑ᶠ j, ρ j z • n j z, fun z₀ => ⟨?_, (hP z₀).finsum_mem (fun j => ρ.nonneg j z₀)
    (ρ.sum_eq_one (mem_univ z₀)) fun j hj => (hmem j z₀ (subset_tsupport _ hj)).2⟩⟩
  have hx := mem_chart_source (ℝ × ℝ) (f z₀).1
  refine (isSmoothAlongAt_iff (hf z₀).contMDiffWithinAt hx).2 ?_
  have e : ∀ z, mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f z).1 (∑ᶠ j, ρ j z • n j z) =
      ∑ᶠ j, ρ j z • mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f z).1 (n j z) := fun z => by
    have hfin : (support fun j => ρ j z • n j z).Finite :=
      (ρ.locallyFinite.point_finite z).subset fun j hj h => hj (by simp [h])
    refine ((mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f z).1 : ℝ × ℝ × ℝ →+ ℝ × ℝ × ℝ).map_finsum
      hfin).trans (finsum_congr fun j => ?_)
    exact map_smul (mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f z).1) _ _
  simp only [e]
  refine contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffWithinAt_finsum
    (ρ.locallyFinite.subset fun j z hz h => hz (by simp [h])) fun j => ?_)
  by_cases hj : z₀ ∈ tsupport (ρ j)
  · refine contMDiffWithinAt_iff_contDiffWithinAt.2 ?_
    exact (contMDiff_iff_contDiff.1 (ρ j).contMDiff).contDiffWithinAt.smul
      ((isSmoothAlongAt_iff (hf z₀).contMDiffWithinAt hx).1 (hmem j z₀ hj).1)
  · refine (contMDiffWithinAt_const (c := 0)).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds ?_) ?_
    · filter_upwards [(isClosed_tsupport (ρ j)).isOpen_compl.mem_nhds hj] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport hj, zero_smul]

/-- On an oriented surface a chart keeps the sign of the determinant of three vectors of
`M × ℝ`. -/
theorem det3_mapDeriv_chart_pos_iff [IsOrientedAtlas M] {x p : M}
    (hp : p ∈ (chartAt (ℝ × ℝ) x).source) (a b c : ℝ × ℝ × ℝ) :
    0 < det3 (mapDeriv (chartAt (ℝ × ℝ) x) p a) (mapDeriv (chartAt (ℝ × ℝ) x) p b)
        (mapDeriv (chartAt (ℝ × ℝ) x) p c) ↔ 0 < det3 a b c := by
  have h := det_fderiv_chartAt_symm_trans_pos (chart_mem_atlas (ℝ × ℝ) x) hp
  have e : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (chartAt (ℝ × ℝ) x) p : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      fderiv ℝ ((chartAt (ℝ × ℝ) p).symm ≫ₕ chartAt (ℝ × ℝ) x) (chartAt (ℝ × ℝ) p p) := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hp, tangentCoordChange_def,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  rw [det3_mapDeriv, e]
  exact mul_pos_iff_of_pos_left h

omit [NormedSpace ℝ E] in
/-- Vectors with a positive determinant at a point of a set have one near this point in the set. -/
theorem eventually_det3_pos [IsOrientedAtlas M] {f : E → M × ℝ} (hf : Continuous fun z => (f z).1)
    {S : Set E} {z₀ : E} {a b c : E → ℝ × ℝ × ℝ}
    (ha : ContinuousWithinAt
      (fun z => mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f z).1 (a z)) S z₀)
    (hb : ContinuousWithinAt
      (fun z => mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f z).1 (b z)) S z₀)
    (hc : ContinuousWithinAt
      (fun z => mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f z).1 (c z)) S z₀)
    (h : 0 < det3 (a z₀) (b z₀) (c z₀)) : ∀ᶠ z in 𝓝[S] z₀, 0 < det3 (a z) (b z) (c z) := by
  have hx := mem_chart_source (ℝ × ℝ) (f z₀).1
  have hdet : Continuous fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      det3 w.1 w.2.1 w.2.2 := by
    unfold det3
    fun_prop
  have h1 := hdet.continuousAt.comp_continuousWithinAt (ha.prodMk (hb.prodMk hc))
  have h2 := h1.eventually (lt_mem_nhds ((det3_mapDeriv_chart_pos_iff hx _ _ _).2 h))
  have h3 : ∀ᶠ z in 𝓝[S] z₀, (f z).1 ∈ (chartAt (ℝ × ℝ) (f z₀).1).source :=
    eventually_nhdsWithin_of_eventually_nhds
      (hf.continuousAt ((chartAt (ℝ × ℝ) (f z₀).1).open_source.mem_nhds hx))
  filter_upwards [h2, h3] with z hz hz'
  exact (det3_mapDeriv_chart_pos_iff hz' _ _ _).1 hz

/-- **Normals with prescribed values.** Let `a` and `b` be independent vectors along the map `f` on
the closed set `S`. Then there are smooth vectors `n` along `f` such that `a`, `b`, `n` are a
right-handed basis on `S`, and `n` can be prescribed on a closed set. -/
theorem exists_isSmoothAlongAt_det3_pos [FiniteDimensional ℝ E] [IsOrientedAtlas M] {f : E → M × ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ fun z => (f z).1) {S Z : Set E} (hS : IsClosed S)
    (hZ : IsClosed Z) {a b w : E → ℝ × ℝ × ℝ}
    (ha : ∀ z ∈ S, ContinuousWithinAt
      (fun y => mapDeriv (chartAt (ℝ × ℝ) (f z).1) (f y).1 (a y)) S z)
    (hb : ∀ z ∈ S, ContinuousWithinAt
      (fun y => mapDeriv (chartAt (ℝ × ℝ) (f z).1) (f y).1 (b y)) S z)
    (hab : ∀ z ∈ S, LinearIndependent ℝ ![a z, b z])
    (hw : ∀ z ∈ Z, ∃ n : E → ℝ × ℝ × ℝ, ∀ᶠ y in 𝓝 z, IsSmoothAlongAt f n univ y ∧
      (y ∈ Z → n y = w y))
    (hpos : ∀ z ∈ S ∩ Z, 0 < det3 (a z) (b z) (w z)) :
    ∃ n : E → ℝ × ℝ × ℝ, (∀ z, IsSmoothAlongAt f n univ z) ∧
      (∀ z ∈ S, 0 < det3 (a z) (b z) (n z)) ∧ ∀ z ∈ Z, n z = w z := by
  refine (exists_isSmoothAlongAt_mem hf
    (P := fun z => {x | (z ∈ S → 0 < det3 (a z) (b z) x) ∧ (z ∈ Z → x = w z)})
    (fun z x hx y hy s t hs ht hst => ⟨fun hz => ?_, fun hz => ?_⟩) fun z₀ => ?_).imp fun n hn =>
    ⟨fun z => (hn z).1, fun z hz => (hn z).2.1 hz, fun z hz => (hn z).2.2 hz⟩
  · have e : det3 (a z) (b z) (s • x + t • y) =
        s * det3 (a z) (b z) x + t * det3 (a z) (b z) y := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      simpa [hst] using hy.1 hz
    · exact add_pos_of_pos_of_nonneg (mul_pos hs (hx.1 hz)) (mul_nonneg ht (hy.1 hz).le)
  · rw [hx.2 hz, hy.2 hz, ← add_smul, hst, one_smul]
  have hx := mem_chart_source (ℝ × ℝ) (f z₀).1
  have key : ∀ n : E → ℝ × ℝ × ℝ, (∀ᶠ y in 𝓝 z₀, IsSmoothAlongAt f n univ y) →
      (z₀ ∈ S → 0 < det3 (a z₀) (b z₀) (n z₀)) →
      ∀ᶠ y in 𝓝 z₀, y ∈ S → 0 < det3 (a y) (b y) (n y) := fun n hn hp => by
    by_cases hz : z₀ ∈ S
    · have hc := ((isSmoothAlongAt_iff (hf z₀).contMDiffWithinAt hx).1
        hn.self_of_nhds).continuousWithinAt.mono (subset_univ S)
      exact eventually_nhdsWithin_iff.1
        (eventually_det3_pos hf.continuous (ha z₀ hz) (hb z₀ hz) hc (hp hz))
    · filter_upwards [hS.isOpen_compl.mem_nhds hz] with y hy hy'
      exact absurd hy' hy
  by_cases hz : z₀ ∈ Z
  · obtain ⟨n, hn⟩ := hw z₀ hz
    refine ⟨n, ?_⟩
    filter_upwards [hn, key n (hn.mono fun y hy => hy.1) fun hS =>
      hn.self_of_nhds.2 hz ▸ hpos z₀ ⟨hS, hz⟩] with y h1 h2
    exact ⟨h1.1, h2, h1.2⟩
  · obtain ⟨n, hn⟩ := exists_isSmoothAlongAt_chart hf (f z₀).1 fun _ =>
      mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f z₀).1 (cross3 (a z₀) (b z₀))
    have h0 : n z₀ = cross3 (a z₀) (b z₀) := mapDeriv_chart_injective hx (hn z₀ hx).1
    have h1 : ∀ᶠ y in 𝓝 z₀, (f y).1 ∈ (chartAt (ℝ × ℝ) (f z₀).1).source :=
      hf.continuous.continuousAt ((chartAt (ℝ × ℝ) (f z₀).1).open_source.mem_nhds hx)
    have hs := h1.mono fun y hy => (hn y hy).2 contDiffAt_const
    refine ⟨n, ?_⟩
    filter_upwards [hs, key n hs fun hS => h0 ▸ det3_cross3_pos (hab z₀ hS),
      hZ.isOpen_compl.mem_nhds hz] with y h1 h2 h3
    exact ⟨h1, h2, fun h => absurd h h3⟩

end Published2.Links.SkeinCategory
