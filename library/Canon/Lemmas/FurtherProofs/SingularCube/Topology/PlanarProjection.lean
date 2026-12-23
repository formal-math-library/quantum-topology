/-
The projection of a link whose smoothings project to disjoint circles.
-/
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.PlanarCube
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SplitProjection

/-!
# The projection of the link of a planar cube

If a smoothing of a link in charts at its crossings has an embedded projection, then the projection
of the link is a plane diagram with crossings at the charts.

## Main results

* `FurtherProofs.SingularCube.IsChartSystem.exists_isProjectionOf`
* `FurtherProofs.SingularCube.PlanarCube.exists_isColouredSystem`
-/

open Set Filter Topology Diagram Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {n m : ℕ} {ι : Type*} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {v : ι → ZMod 3}

namespace IsChartSystem

variable (hφ : IsChartSystem K φ)
include hφ

/-- Two points of the link over the same point of the plane are those of a crossing. -/
private theorem exists_eq_apply_pictureArc (hL : L.carrier = smoothing K φ v)
    (hinj : InjOn vertProj L.carrier) {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ K.carrier)
    (hy : y ∈ K.carrier) (hxy : vertProj x = vertProj y) (hne : x ≠ y) :
    ∃ i e, e ^ 2 = 1 ∧ x = φ i (pictureArc e 0) ∧ y = φ i (pictureArc (-e) 0) := by
  by_cases h : ∃ i, x ∈ range (φ i)
  · obtain ⟨i, q, rfl⟩ := h
    have hi := hφ.isCrossingChart i
    obtain ⟨t, rfl⟩ := hi.toIsColumnChart.exists_apply_eq hxy
    obtain ⟨e, he, hq⟩ := exists_eq_pictureArc ((hi.mem_iff _).1 hx)
    obtain ⟨d, hd, hq'⟩ := exists_eq_pictureArc ((hi.mem_iff _).1 hy)
    set p := q + t • EuclideanSpace.single 0 1 with hp
    have h2 : p 2 = q 2 := by simp [hp]
    have h1 : p 1 = q 1 := by simp [hp]
    rw [h2] at hq'
    have hde : d = -e := by
      refine (sq_eq_sq_iff_eq_or_eq_neg.1 (hd.trans he.symm)).resolve_left fun h3 => hne ?_
      rw [hq', h3, ← hq]
    have h0 : q 2 = 0 := by
      have h3 : q 1 = e * q 2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hq
      have h4 : q 1 = d * q 2 :=
        h1.symm.trans (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hq')
      rw [hde] at h4
      have h5 : e * q 2 = 0 := by linarith
      exact (mul_eq_zero.1 h5).resolve_left fun h6 => by simp [h6] at he
    rw [h0] at hq hq'
    exact ⟨i, e, he, congrArg _ hq, by rw [hq', hde]⟩
  · push Not at h
    have h' (i) : y ∉ range (φ i) := by
      rintro ⟨q, rfl⟩
      obtain ⟨t, rfl⟩ := (hφ.isCrossingChart i).toIsColumnChart.exists_apply_eq hxy.symm
      exact h i (mem_range_self _)
    have hmem {z} (hz : z ∈ K.carrier) (h : ∀ i, z ∉ range (φ i)) : z ∈ L.carrier := by
      rw [hL, mem_smoothing_iff_of_notMem]
      · exact hz
      · exact fun h1 => (mem_iUnion.1 h1).elim fun i hi => h i (image_subset_range _ _ hi)
    exact (hne (hinj (hmem hx h) (hmem hy h') hxy)).elim

/-- In a chart the link runs along a diagonal of the plane. -/
private theorem exists_deriv {i : ι} {k : Fin n} {s : ℝ} (hs : K k s ∈ range (φ i)) :
    ∃ e, e ^ 2 = 1 ∧ 0 < e * chartCurve (φ i) (K k) s 0 ∧
      deriv (chartCurve (φ i) (K k)) s 1 = e * deriv (chartCurve (φ i) (K k)) s 2 ∧
        deriv (chartCurve (φ i) (K k)) s 2 ≠ 0 := by
  have hi := hφ.isCrossingChart i
  have hβ := ((hi.contDiffAt_chartCurve (K.contDiff k) hs).differentiableAt (by simp)).hasDerivAt
  have hdβ := hi.fderiv_deriv_chartCurve (K.contDiff k) hs
  set β := chartCurve (φ i) (K k)
  have hc (j) : HasDerivAt (fun u => β u j) (deriv β s j) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s hβ
  have hmem : ∀ᶠ u in 𝓝 s, β u ∈ longArcs := by
    filter_upwards [hi.eventually_mem_range (K.contDiff k) hs] with u hu
    rw [← hi.mem_iff, IsCrossingChart.apply_chartCurve hu]
    exact mem_iUnion.2 ⟨k, mem_range_self u⟩
  obtain ⟨e, he, hq⟩ := exists_eq_pictureArc hmem.self_of_nhds
  have h0 : 0 < e * β s 0 := by
    rw [hq]
    exact (pictureArc_mem he _).2
  have hw : deriv β s = deriv β s 2 • deriv (pictureArc e) (β s 2) := by
    refine hβ.unique ((((contDiff_pictureArc e).differentiable (by simp) _).hasDerivAt.scomp s
      (hc 2)).congr_of_eventuallyEq ?_)
    filter_upwards [hmem, ((hc 0).continuousAt.const_mul e).eventually_const_lt h0] with u hu hu'
      using eq_pictureArc hu he hu'
  refine ⟨e, he, h0, ?_, fun h2 => K.deriv_ne_zero k s ?_⟩
  · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hw
    simp only [PiLp.smul_apply, smul_eq_mul, (deriv_pictureArc e _).1] at h1
    rw [h1, mul_comm]
  · rw [← hdβ, hw, h2, zero_smul, map_zero]

/-- **The projection of a link** with charts at its crossings and an embedded smoothing. -/
theorem exists_isProjectionOf [Finite ι] (hL : L.carrier = smoothing K φ v)
    (hinj : InjOn vertProj L.carrier) (hd : ∀ j s, vertProj (deriv (L j) s) ≠ 0) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf K ∧ ∀ x ∈ D.crossings, ∃ i, vertProj (φ i 0) = x := by
  have hcross {k l s t} (h : vertProj (K k s) = vertProj (K l t)) (hne : ¬SameParam k l s t) :=
    hφ.exists_eq_apply_pictureArc hL hinj (mem_iUnion.2 ⟨k, mem_range_self s⟩)
      (mem_iUnion.2 ⟨l, mem_range_self t⟩) h fun h' => hne (K.injective h')
  refine ⟨_, PlaneDiagram.isProjectionOf_ofLink K (fun k s => ?_) (fun k l s t h hne => ?_)
    fun k l j s t u h h' => ?_, ?_⟩
  · by_cases hs : ∃ i, K k s ∈ range (φ i)
    · obtain ⟨i, hs⟩ := hs
      have hi := hφ.isCrossingChart i
      obtain ⟨e, -, -, -, h2⟩ := hφ.exists_deriv hs
      obtain ⟨A, -, hA, -⟩ := hi.exists_hasStrictFDerivAt_planeChart
        (chartCurve (φ i) (K k) s 1, chartCurve (φ i) (K k) s 2)
      rw [← hi.fderiv_deriv_chartCurve (K.contDiff k) hs, hA _ _ rfl]
      exact fun h0 => h2 (congrArg Prod.snd ((map_eq_zero_iff A A.injective).1 h0))
    · push Not at hs
      obtain ⟨j, σ, ρ, hσ, hρ, H⟩ := L.exists_deriv_eq_smul_of_carrier_diff_subset K
        (B := ⋃ i, φ i '' closedBall 0 1) (isClosed_iUnion_of_finite fun i =>
          ((isCompact_closedBall _ _).image
            (hφ.isCrossingChart i).isOrientedBall.1.continuous).isClosed)
        (fun x hx => by
          rw [hL, mem_smoothing_iff_of_notMem _ hx.2]
          exact hx.1)
        fun h => (mem_iUnion.1 h).elim fun i hi => hs i (image_subset_range _ _ hi)
      obtain ⟨t, c, hc0, -, hd'⟩ := H s (by rwa [sub_self, abs_zero])
      rw [hd', ← vertProjL_apply, map_smul]
      refine smul_ne_zero (mul_ne_zero ?_ hc0.ne') (hd j t)
      rcases hσ with rfl | rfl <;> norm_num
  · obtain ⟨i, e, he, h1, h2⟩ := hcross h hne
    have hi := hφ.isCrossingChart i
    obtain ⟨A, -, hA, κ, hκ, hdet⟩ := hi.exists_hasStrictFDerivAt_planeChart (0, 0)
    have key {e k s} (he : e ^ 2 = 1) (h : K k s = φ i (pictureArc e 0)) : ∃ c : ℝ, c ≠ 0 ∧
        vertProj (deriv (K k) s) = A (e * c, c) := by
      have hs : K k s ∈ range (φ i) := h ▸ mem_range_self _
      have hq : chartCurve (φ i) (K k) s = pictureArc e 0 :=
        hi.injective ((IsCrossingChart.apply_chartCurve hs).trans h)
      obtain ⟨d, hd, hd0, h3, h4⟩ := hφ.exists_deriv hs
      have hde : d = e := by
        rw [hq] at hd0
        have h5 := (pictureArc_mem he 0).2
        rcases sq_eq_one_iff.1 he with rfl | rfl <;> rcases sq_eq_one_iff.1 hd with rfl | rfl
        · rfl
        · linarith
        · linarith
        · rfl
      refine ⟨_, h4, ?_⟩
      rw [← hi.fderiv_deriv_chartCurve (K.contDiff k) hs, hA _ _ (by rw [hq]; simp [pictureArc]),
        h3, hde]
    obtain ⟨c, hc, h3⟩ := key he h1
    obtain ⟨d, hd, h4⟩ := key (by rwa [neg_sq]) h2
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [h3, h4, hdet]
    refine mul_ne_zero hκ.ne' ?_
    have h5 : e ≠ 0 := fun h => by simp [h] at he
    have h6 : e * c * d - c * (-e * d) = 2 * (e * c * d) := by ring
    rw [h6]
    positivity
  · by_contra! h3
    obtain ⟨i, e, he, h4, h5⟩ := hcross h h3.1
    obtain ⟨i', e', he', h6, h7⟩ := hcross h' h3.2.1
    obtain ⟨rfl, h8⟩ := hφ.eq_of_apply_eq (h5.symm.trans h6)
    have h9 : -e * pictureHeight 0 = e' * pictureHeight 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h8
    have h10 := mul_right_cancel₀ (pictureHeight_pos 0).ne' h9
    rw [← h10, neg_neg] at h7
    exact h3.2.2 (K.injective (h4.trans h7.symm))
  · rintro x ⟨k, l, s, t, rfl, h, hne⟩
    obtain ⟨i, e, -, h1, -⟩ := hcross h.symm hne
    refine ⟨i, ?_⟩
    change _ = vertProj (K k s)
    rw [h1, (hφ.isCrossingChart i).vertProj_apply, (hφ.isCrossingChart i).vertProj_apply]
    simp [pictureArc]

end IsChartSystem

/-- **The diagram of a planar cube** has a checkerboard colouring. -/
theorem PlanarCube.exists_isColouredSystem {P : PD} {p : P.mirror.Edge} (C : PlanarCube P p) :
    ∃ D c σ, IsColouredSystem D (C.link fun _ => 2) c C.chart σ := by
  obtain ⟨D, hD, h⟩ := C.isChartSystem.exists_isProjectionOf (C.carrier_eq fun _ => 0)
    (C.injOn_vertProj _ fun _ => by decide) (C.vertProj_deriv_ne_zero _ fun _ => by decide)
  exact ⟨D, C.isChartSystem.exists_isColouredSystem hD h⟩

end FurtherProofs.SingularCube
