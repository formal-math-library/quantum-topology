/-
Flat discs in vertical planes as crossing discs.
-/
import Canon.Lemmas.Diagram.CuspFree
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Diagram.VertDisc
import Canon.Lemmas.Knot.Isotopy
import Canon.Published2.CrossingDisc

/-!
# Flat crossing discs

A thin flat disc in a vertical plane is a crossing disc of a link exactly when it lies at a crossing
of the diagram, across both strands, and contains both of them.

## Main results

* `Published2.isCrossingDisc_vertDisc`: a disc at a crossing that contains both strands is a
  crossing disc.
* `Published2.eventually_isCrossingDisc_iff`: the flat discs that are crossing discs as soon as they
  are thin.
-/

open Diagram Filter Metric Set Topology
open scoped Manifold

namespace Published2

variable {p u : EuclideanSpace ℝ (Fin 2)} {c r : ℝ} {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A flat disc at a crossing is a crossing disc, if it lies across both strands and contains them,
and if no other part of the diagram meets it. -/
theorem isCrossingDisc_vertDisc (hD : D.IsProjectionOf L) (hp : p ∈ D.crossings) (hr : 0 < r)
    (h : ∀ i t, D i t = p → planeDet (deriv (D i) t) u ≠ 0 ∧ |L i t 2 - c| < r)
    (hthin : ∀ i t (a : ℝ), |a| ≤ 1 → D i t = p + a • u → a = 0) :
    IsCrossingDisc L (vertDisc p u c r) := by
  obtain ⟨i, j, s, t, hs, ht, hne⟩ := hp
  have hu : u ≠ 0 := fun h0 => (h i s hs).1 (by simp [h0, planeDet])
  have hz {k x z} (hz : ‖z‖ ≤ 1) (hx : L k x = vertDisc p u c r z) : z.re = 0 ∧ D k x = p := by
    have h1 : D k x = p + z.re • u := by rw [hD.1, hx, vertProj_vertDisc]
    have h2 := hthin k x _ ((Complex.abs_re_le_norm z).trans hz) h1
    exact ⟨h2, by rw [h1, h2, zero_smul, add_zero]⟩
  have hmem {k x} (hx : D k x = p) : L k x ∈ vertDisc p u c r '' closedBall 0 1 :=
    mem_image_vertDisc hr ((hD.1 k x).symm.trans hx) (h k x hx).2.le
  refine ⟨contDiff_vertDisc, (vertDisc_injective hu hr.ne').injOn, fun z _ => ?_, ?_, ?_, ?_⟩
  · rw [hasFDerivAt_vertDisc.fderiv]
    exact vertDiscL_injective hu hr.ne'
  · refine ncard_eq_two.2 ⟨L i s, L j t, fun h' => hne (L.injective h'), Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨hx, z, hz1, rfl⟩
      obtain ⟨k, x, hx⟩ := Knot.Link.mem_carrier.1 hx
      have hk := (hz (mem_closedBall_zero_iff.1 hz1) hx).2
      rw [← hx]
      rcases D.no_triple (hs.trans ht.symm) (ht.trans hk.symm) with h1 | h1 | h1
      · exact (hne h1).elim
      · exact .inr (PlaneDiagram.link_apply_eq_of_sameParam L h1).symm
      · exact .inl (PlaneDiagram.link_apply_eq_of_sameParam L h1).symm
    · exact pair_subset ⟨L.apply_mem_carrier i s, hmem hs⟩ ⟨L.apply_mem_carrier j t, hmem ht⟩
  · rintro k x ⟨z, hz1, hx⟩
    rw [mem_sphere_zero_iff_norm] at hz1
    obtain ⟨h1, h2⟩ := hz hz1.le hx.symm
    have h3 := (h k x h2).2
    rw [← hx, vertDisc_apply_two, add_sub_cancel_left, abs_mul, abs_of_pos hr,
      Complex.abs_im_eq_norm.2 h1, hz1, one_mul] at h3
    exact h3.false
  · rintro k x z hz1 hx ⟨w, hw⟩
    obtain ⟨-, h2⟩ := hz (mem_closedBall_zero_iff.1 hz1) hx
    rw [hasFDerivAt_vertDisc.fderiv] at hw
    refine (h k x h2).1 ?_
    rw [← hD.vertProj_deriv, ← hw, vertProj_vertDiscL]
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Near a point `p` a diagram meets a line through `p` in no other point, if its branches through
`p` are transverse to the line. -/
theorem eventually_eq_zero_of_eq_add_smul (D : PlaneDiagram n) (hu : u ≠ 0)
    (h : ∀ i t, D i t = p → planeDet (deriv (D i) t) u ≠ 0) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ i t, D i t = p + a • u → a = 0 := by
  have key : ∀ i, ∀ᶠ a : ℝ in 𝓝 0, ∀ t ∈ Icc 0 (2 * Real.pi), D i t = p + a • u → a = 0 := by
    refine fun i => isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_
    by_cases ht₀ : D i t₀ = p
    · let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
        u 1 • EuclideanSpace.proj 0 - u 0 • EuclideanSpace.proj 1
      have hf : HasDerivAt (fun t => f (D i t)) (f (deriv (D i) t₀)) t₀ :=
        f.hasFDerivAt.comp_hasDerivAt t₀
          ((D.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
      have h1 := eventually_nhdsWithin_iff.1 (hf.eventually_ne (c := f p) (by
        simpa [f, planeDet, mul_comm] using h i t₀ ht₀))
      filter_upwards [(continuous_snd.tendsto ((0 : ℝ), t₀)).eventually h1] with z hz hzt
      have hzt₀ : z.2 = t₀ := by
        by_contra hne
        refine hz hne ?_
        rw [hzt, map_add, map_smul, show f u = 0 by simp [f, mul_comm], smul_zero, add_zero]
      rw [hzt₀, ht₀, left_eq_add, smul_eq_zero] at hzt
      exact hzt.resolve_right hu
    · have hc : Continuous fun z : ℝ × ℝ => D i z.2 - (p + z.1 • u) :=
        ((D.contDiff i).continuous.comp continuous_snd).sub (by fun_prop)
      filter_upwards [hc.continuousAt.eventually_ne (x := ((0 : ℝ), t₀)) (y := 0)
        (by simpa [sub_eq_zero] using ht₀)] with z hz hzt
      exact (hz (sub_eq_zero.2 hzt)).elim
  filter_upwards [eventually_all.2 key] with a ha i t hat
  obtain ⟨t', ht', h'⟩ := (D.periodic i).exists_mem_Ico₀ Real.two_pi_pos t
  exact ha i t' (Ico_subset_Icc_self ht') (h' ▸ hat)

/-- The flat discs over a segment through `p` that are crossing discs as soon as they are thin: `p`
is a crossing, and they lie across both strands and contain them. -/
theorem eventually_isCrossingDisc_iff (hD : D.IsProjectionOf L) (hr : 0 < r) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCrossingDisc L (vertDisc p (ε • u) c r)) ↔
      p ∈ D.crossings ∧
        ∀ i t, D i t = p → planeDet (deriv (D i) t) u ≠ 0 ∧ |L i t 2 - c| < r := by
  constructor
  · intro h
    obtain ⟨ε, hε, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
    have hε1 : IsCrossingDisc L (vertDisc p (ε • u) c r) := h (right_mem_Ioc.2 hε)
    have hanti : ∀ ε' ∈ Ioc 0 ε, L.carrier ∩ vertDisc p (ε' • u) c r '' closedBall 0 1 =
        L.carrier ∩ vertDisc p (ε • u) c r '' closedBall 0 1 := fun ε' hε' => by
      refine eq_of_subset_of_ncard_le (inter_subset_inter_right _ ?_)
        (hε1.ncard_inter.trans (h hε').ncard_inter.symm).le
        (finite_of_ncard_ne_zero (by rw [hε1.ncard_inter]; exact two_ne_zero))
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨ε' / ε * z.re, z.im⟩, ?_, eq_of_vertProj_eq_of_apply_two_eq ?_ ?_⟩
      · rw [mem_closedBall_zero_iff] at hz ⊢
        refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_).trans hz
        have h1 : (ε' / ε) ^ 2 ≤ 1 := pow_le_one₀ (div_nonneg hε'.1.le hε.le)
          ((div_le_one hε).2 hε'.2)
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg z.re)]
      · rw [vertProj_vertDisc, vertProj_vertDisc, smul_smul, smul_smul, mul_right_comm,
          div_mul_cancel₀ _ hε.ne', mul_comm]
      · rw [vertDisc_apply_two, vertDisc_apply_two]
    have hproj : ∀ q ∈ L.carrier ∩ vertDisc p (ε • u) c r '' closedBall 0 1, vertProj q = p := by
      refine fun q hq => sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto
        (f := fun ε' => ε' * ‖u‖) (x := 𝓝[>] (0 : ℝ)) ?_ ?_))
      · exact ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT hε] with ε' hε'
        obtain ⟨-, z, hz, rfl⟩ := (hanti ε' hε').superset hq
        rw [vertProj_vertDisc, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hε'.1]
        exact mul_le_of_le_one_left (mul_nonneg hε'.1.le (norm_nonneg u))
          ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
    obtain ⟨x, y, hxy, hX⟩ := ncard_eq_two.1 hε1.ncard_inter
    have hx := hX.superset (mem_insert x _)
    have hy := hX.superset (mem_insert_of_mem x (mem_singleton y))
    obtain ⟨i, s, rfl⟩ := Knot.Link.mem_carrier.1 hx.1
    obtain ⟨j, t, rfl⟩ := Knot.Link.mem_carrier.1 hy.1
    have hs : D i s = p := (hD.1 i s).trans (hproj _ hx)
    have ht : D j t = p := (hD.1 j t).trans (hproj _ hy)
    have hne : ¬ SameParam i j s t := fun h' => hxy (PlaneDiagram.link_apply_eq_of_sameParam L h')
    refine ⟨⟨i, j, s, t, hs, ht, hne⟩, fun k w hw => ?_⟩
    have hk : L k w ∈ vertDisc p (ε • u) c r '' closedBall 0 1 := by
      rcases D.no_triple (hs.trans ht.symm) (ht.trans hw.symm) with h1 | h1 | h1
      · exact (hne h1).elim
      · exact PlaneDiagram.link_apply_eq_of_sameParam L h1 ▸ hy.2
      · exact PlaneDiagram.link_apply_eq_of_sameParam L h1 ▸ hx.2
    obtain ⟨z, hz, hzw⟩ := hk
    constructor
    · intro h0
      have hu : u ≠ 0 := by
        rintro rfl
        have h1 := hε1.injective_fderiv z hz
        rw [hasFDerivAt_vertDisc.fderiv] at h1
        exact one_ne_zero (h1 (a₁ := 1) (a₂ := 0) (by simp [vertDiscL]))
      have h1 := mt planeDet_ne_zero_of_linearIndependent (not_not.2 h0)
      rw [linearIndependent_fin2, not_and, not_forall] at h1
      obtain ⟨a, ha⟩ := h1 hu
      refine hε1.transverse k w z hz hzw.symm ⟨⟨a / ε, deriv (L k) w 2 / r⟩, ?_⟩
      rw [hasFDerivAt_vertDisc.fderiv]
      refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
      · rw [vertProj_vertDiscL, hD.vertProj_deriv, smul_smul, div_mul_cancel₀ _ hε.ne']
        exact not_not.1 ha
      · rw [vertDiscL_apply_two, div_mul_cancel₀ _ hr.ne']
    · have h1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 =>
        hε1.notMem_sphere k w ⟨z, mem_sphere_zero_iff_norm.2 h1, hzw⟩
      rw [← hzw, vertDisc_apply_two, add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact mul_lt_of_lt_one_left hr ((Complex.abs_im_le_norm z).trans_lt h1)
  · rintro ⟨hp, h⟩
    have hu : u ≠ 0 := by
      obtain ⟨i, -, s, -, hs, -⟩ := hp
      exact fun h0 => (h i s hs).1 (by simp [h0, planeDet])
    obtain ⟨ε₀, hε₀, h₀⟩ := Metric.eventually_nhds_iff.1
      (eventually_eq_zero_of_eq_add_smul D hu fun i t hit => (h i t hit).1)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    refine isCrossingDisc_vertDisc hD hp hr (fun i t hit => ⟨?_, (h i t hit).2⟩)
      fun i t a ha hit => ?_
    · rw [← one_smul ℝ (deriv (D i) t), PlaneDiagram.planeDet_smul_smul]
      exact mul_ne_zero (by simpa using hε.1.ne') (h i t hit).1
    · refine (mul_eq_zero.1 (h₀ (y := a * ε) ?_ i t (by rw [hit, mul_smul]))).resolve_right hε.1.ne'
      rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos hε.1]
      exact (mul_le_of_le_one_left hε.1.le ha).trans_lt hε.2

end Published2
