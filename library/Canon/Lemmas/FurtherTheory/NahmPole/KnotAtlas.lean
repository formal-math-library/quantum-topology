/-
Atlases with a bump in a given chart, seen by that chart only.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Lemmas.Gauge.NahmPole.ChartCover
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Bumps in a given chart

An atlas of a compact manifold can be given one more chart, such as one straightening a link, and
the other cores be cut down, so that a bump at a point of that chart is seen by it alone.

## Main results

* `KapustinWitten.exists_atlas_bump`: the atlas and the bump.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-- **A bump in a given chart.**  For an oriented chart `χ` in a member of the cover, a point `x`
of it and a neighbourhood `V` of `x` there are an atlas with `χ` among its charts and a bump at
`x` supported over `V` that no other core sees. -/
theorem exists_atlas_bump [T2Space W] [CompactSpace W]
    {χ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} (hχ : IsOrientedChart o χ) {i : P.ι}
    (hi : χ.source ⊆ P.baseSet i) {x : W} (hx : x ∈ χ.source) {V : Set W} (hV : V ∈ 𝓝 x) :
    ∃ (𝒰 : Atlas P o) (c : Fin 𝒰.size) (b : Coord → ℝ) (U : Set Coord),
      𝒰.chart c = χ ∧ ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ∩ {z | 0 ≤ z 3} ⊆ domain χ ∩ param χ ⁻¹' V ∧
      tsupport b ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
      (∀ d, d ≠ c → ∀ z ∈ tsupport b, 0 < z 3 → param (𝒰.chart c) z ∉ 𝒰.core d) ∧
      IsOpen U ∧ coords χ x ∈ U ∧ U ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
      ∀ z ∈ U, z ∈ tsupport b ∧ b z = 1 ∧ fderiv ℝ b z = 0 := by
  obtain ⟨V', hV'V, hV', hxV⟩ := mem_nhds_iff.1 hV
  obtain ⟨Kc, hKc, hxKc, hKcV⟩ := exists_compact_subset (χ.open_source.inter hV') ⟨hx, hxV⟩
  have hcl : closure (interior Kc) ⊆ Kc := closure_minimal interior_subset hKc.isClosed
  set z₀ := coords χ x
  have hz₀ : z₀ ∈ domain χ := coords_mem_domain hx
  obtain ⟨D, hD, hDeq⟩ := exists_isOpen_domain_eq χ
  obtain ⟨S, hS, hzS, hSO⟩ := mem_nhdsWithin.1
    (((contMDiffOn_param hχ.1).continuousOn z₀ hz₀).preimage_mem_nhdsWithin
      (isOpen_interior.mem_nhds (by rwa [param_coords hx])))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hS.inter hD).mem_nhds ⟨hzS, (hDeq ▸ hz₀ : _).1⟩)
  let f : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hdom : tsupport f ∩ {z | 0 ≤ z 3} ⊆ domain χ ∩ param χ ⁻¹' interior Kc := fun z hz => by
    have hb : z ∈ S ∩ D := hball (Metric.closedBall_subset_ball (half_lt_self hr)
      (f.tsupport_eq ▸ hz.1))
    have hd : z ∈ domain χ := by
      rw [hDeq]
      exact ⟨hb.2, hz.2⟩
    exact ⟨hd, hSO ⟨hb.1, hd⟩⟩
  have hL : IsCompact (param χ '' (tsupport f ∩ {z | 0 ≤ z 3})) :=
    ((show IsCompact (tsupport f) from f.hasCompactSupport).inter_right
      (isClosed_le continuous_const (continuous_apply 3))).image_of_continuousOn
        ((contMDiffOn_param hχ.1).continuousOn.mono fun z hz => (hdom hz).1)
  have hU : ∀ z ∈ Metric.ball z₀ (r / 4), z ∈ tsupport f ∧ f z = 1 := fun z hz => by
    have h1 := f.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    exact ⟨subset_tsupport f (by simp [h1]), h1⟩
  set L := param χ '' (tsupport f ∩ {z | 0 ≤ z 3})
  choose φ j hφ hj O hO hxO hOc hOφ using fun y : W => exists_isOrientedChart_core P o y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    fun y _ => mem_iUnion.2 ⟨y, hxO y⟩
  let e := t.equivFin.symm
  refine ⟨{ size := t.card + 1
            chart := Fin.cons χ fun k => φ (e k)
            triv := Fin.cons i fun k => j (e k)
            core := Fin.cons (interior Kc) fun k => O (e k) \ L
            isOrientedChart := Fin.cases hχ fun k => hφ _
            source_subset := Fin.cases hi fun k => hj _
            isOpen_core := Fin.cases isOpen_interior fun k => (hO _).sdiff hL.isClosed
            isCompact_closure_core := Fin.cases
              (hKc.of_isClosed_subset isClosed_closure hcl) fun k =>
                (hOc _).of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
            closure_core_subset := Fin.cases (hcl.trans (hKcV.trans inter_subset_left)) fun k =>
              (closure_mono sdiff_subset).trans (hOφ _)
            exists_mem_core := fun y => ?_ },
    (0 : Fin (t.card + 1)), f, Metric.ball z₀ (r / 4), rfl, f.contDiff, f.hasCompactSupport,
    fun z hz => ⟨(hdom hz).1, hV'V (hKcV (interior_subset (hdom hz).2)).2⟩,
    fun z hz => ⟨hdom ⟨hz.1, (show 0 < z 3 from hz.2).le⟩, hz.2⟩, fun d hd z hz hzp => ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
    fun z hz => ⟨hdom ⟨(hU z hz.1).1, (show 0 < z 3 from hz.2).le⟩, hz.2⟩,
    fun z hz => ⟨(hU z hz).1, (hU z hz).2, ?_⟩⟩
  · by_cases hy : y ∈ L
    · obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨0, (hdom hz).2⟩
    · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 (ht (mem_univ y))
      exact ⟨(t.equivFin ⟨v, hv⟩).succ, by simpa [e] using And.intro hyv hy⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hd
    exact fun h => h.2 ⟨z, ⟨hz, hzp.le⟩, rfl⟩
  · have he : (f : Coord → ℝ) =ᶠ[𝓝 z] fun _ => 1 :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy => (hU y hy).2
    rw [he.fderiv_eq]
    simp

end KapustinWitten

end
