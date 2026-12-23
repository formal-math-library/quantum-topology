/-
Surfaces that cross closed curves transversely.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Surfaces that cross closed curves

A closed curve is the image of a link.  Links with the same image have proportional velocities, so
whether a map is transverse to a closed curve depends on no parametrisation.  A closed surface that
is transverse to a closed curve in a 3-manifold crosses it finitely often.

## Main results

* `FurtherNotions.CurveCrossing.exists_smul_velocity`: proportional velocities.
* `FurtherNotions.CurveCrossing.transverse_of_carrier_eq`: independence of the parametrisation.
* `FurtherNotions.CurveCrossing.finite_preimage_carrier`: finitely many crossings.
-/

open scoped Manifold ContDiff
open Set Module Topology Filter

noncomputable section

namespace FurtherNotions.CurveCrossing

section Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {n n' : ℕ}

/-- Near a point of a link all its points lie on one arc. -/
theorem eventually_exists_mem (L : Knot.Link I Y n) (k : Fin n) {t : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 t) : ∀ᶠ y in 𝓝 (L k t), y ∈ L.carrier → ∃ s ∈ U, L k s = y := by
  have := L.t2Space
  let K : Set (Fin n × ℝ) :=
    (univ ×ˢ Icc (t - Real.pi) (t - Real.pi + 2 * Real.pi)) \ ({k} ×ˢ interior U)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).diff
    ((isOpen_discrete _).prod isOpen_interior)
  have hc : Continuous fun q : Fin n × ℝ => L q.1 q.2 :=
    continuous_prod_of_discrete_left.2 fun i => (L.contMDiff i).continuous
  have ht : L k t ∉ (fun q : Fin n × ℝ => L q.1 q.2) '' K := by
    rintro ⟨⟨i, s⟩, ⟨⟨-, hs⟩, hn⟩, e⟩
    obtain ⟨rfl, m, hm⟩ := L.injective e
    have h1 : |(m : ℝ)| < 1 := by
      have h2 : |(m : ℝ)| * (2 * Real.pi) ≤ Real.pi := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hm, abs_le]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      nlinarith [Real.pi_pos]
    have h3 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [h3, Int.cast_zero, zero_mul, sub_eq_zero] at hm
    exact hn ⟨rfl, hm ▸ mem_interior_iff_mem_nhds.2 hU⟩
  filter_upwards [(hK.image hc).isClosed.isOpen_compl.mem_nhds ht] with y hy hyL
  obtain ⟨i, s', rfl⟩ := mem_iUnion.1 hyL
  obtain ⟨s, hs, e⟩ := (L.periodic i).exists_mem_Ico Real.two_pi_pos s' (t - Real.pi)
  by_contra hcon
  refine hy ⟨(i, s), ⟨⟨trivial, Ico_subset_Icc_self hs⟩, ?_⟩, e.symm⟩
  rintro ⟨rfl, h⟩
  exact hcon ⟨s, interior_subset h, e.symm⟩

/-- The velocity of a component of a link. -/
def velocity (L : Knot.Link I Y n) (k : Fin n) (t : ℝ) : E := mfderiv 𝓘(ℝ, ℝ) I (L k) t (1 : ℝ)

theorem velocity_ne_zero (L : Knot.Link I Y n) (k : Fin n) (t : ℝ) : velocity L k t ≠ 0 := fun h =>
  L.mfderiv_ne_zero k t (ContinuousLinearMap.ext_ring h)

theorem hasDerivAt_chart (L : Knot.Link I Y n) (k : Fin n) (t : ℝ) :
    HasDerivAt (extChartAt I (L k t) ∘ L k) (velocity L k t) t := by
  let A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I (L k) t
  have h : HasFDerivWithinAt (extChartAt I (L k t) ∘ L k) A (range 𝓘(ℝ, ℝ)) t :=
    (((L.contMDiff k).mdifferentiable (by simp)) t).hasMFDerivAt.2
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
  exact h.hasDerivAt

/-- Where two links with the same points meet, their velocities are proportional. -/
theorem exists_smul_velocity {L : Knot.Link I Y n} {L' : Knot.Link I Y n'}
    (hL : L'.carrier ⊆ L.carrier) {k : Fin n} {k' : Fin n'} {t t' : ℝ} (he : L k t = L' k' t') :
    ∃ a : ℝ, velocity L k t = a • velocity L' k' t' := by
  let A : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (velocity L k t) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (velocity L' k' t')
  have h1 := hasDerivAt_chart L k t
  have h2 := hasDerivAt_chart L' k' t'
  rw [← he] at h2
  have hD : HasFDerivAt (fun q : ℝ × ℝ => extChartAt I (L k t) (L k q.1) -
      extChartAt I (L k t) (L' k' q.2)) A (t, t') :=
    (HasFDerivAt.comp (f := Prod.fst) (t, t') h1.hasFDerivAt hasFDerivAt_fst).sub
      (HasFDerivAt.comp (f := Prod.snd) (t, t') h2.hasFDerivAt hasFDerivAt_snd)
  by_cases hA : LinearMap.ker (A : ℝ × ℝ →ₗ[ℝ] E) = ⊥
  · obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith _ hA
    have h3 := eventually_nhdsWithin_iff.1 (hD.eventually_ne (c := 0) ⟨C, hC⟩)
    rw [nhds_prod_eq] at h3
    obtain ⟨p, hp, q, hq, h4⟩ := eventually_prod_iff.1 h3
    have h5 : ∀ᶠ r in 𝓝 t', ∃ s ∈ {s | p s}, L k s = L' k' r := by
      have h6 := eventually_exists_mem L k hp
      rw [he] at h6
      filter_upwards [(L'.contMDiff k').continuous.continuousAt.eventually h6] with r hr
      exact hr (hL (mem_iUnion.2 ⟨k', r, rfl⟩))
    obtain ⟨r, ⟨⟨s, hs, e⟩, hr⟩, hne⟩ :=
      ((h5.and hq).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists (f := 𝓝[≠] t')
    exact absurd (sub_eq_zero.2 (congrArg _ e))
      (h4 hs hr fun h => hne (congrArg Prod.snd h))
  · obtain ⟨⟨a, b⟩, h0, hab⟩ := (Submodule.ne_bot_iff _).1 hA
    have h3 : a • velocity L k t = b • velocity L' k' t' := sub_eq_zero.1 h0
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_smul, eq_comm, smul_eq_zero, or_iff_left (velocity_ne_zero L' k' t')] at h3
      exact hab (by rw [h3]; rfl)
    exact ⟨a⁻¹ * b, by rw [mul_smul, ← h3, inv_smul_smul₀ ha]⟩

/-- Whether a map is transverse to a closed curve does not depend on the parametrisation. -/
theorem transverse_of_carrier_eq {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {g : F → Y} {L : Knot.Link I Y n}
    {L' : Knot.Link I Y n'} (hL : L.carrier = L'.carrier)
    (h : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I g (L k)) (k' : Fin n') :
    Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I g (L' k') := by
  intro x t' hx
  obtain ⟨k, t, e⟩ := mem_iUnion.1 (hL.superset (mem_iUnion.2 ⟨k', t', rfl⟩))
  obtain ⟨a, ha⟩ := exists_smul_velocity hL.superset e
  intro v
  obtain ⟨⟨u, r⟩, hv⟩ := h k x t (hx.trans e.symm) v
  refine ⟨(u, r * a), ?_⟩
  have h1 (M : ℝ →L[ℝ] E) (b : ℝ) : M b = b • M 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡 2) I g x
  let B : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I (L k) t
  let B' : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I (L' k') t'
  show D u + B' (r * a) = v
  rw [h1 B', mul_smul, show a • B' 1 = B 1 from ha.symm, ← h1 B]
  exact hv

end Link

/-- A closed surface that is transverse to a closed curve in a 3-manifold crosses it finitely
often. -/
theorem finite_preimage_carrier {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] {n : ℕ} {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [CompactSpace F] {g : F → Y}
    (hg : ContMDiff (𝓡 2) I ∞ g) {L : Knot.Link I Y n}
    (h : ∀ k, Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) I g (L k)) : (g ⁻¹' L.carrier).Finite := by
  have := L.t2Space
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + finrank ℝ ℝ =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hfin (k : Fin n) : ((univ ×ˢ Icc 0 (2 * Real.pi)) ∩
      {p : F × ℝ | g p.1 = L k p.2}).Finite := by
    have hk := L.contMDiff k
    choose! W hW hWe using fun (p : F × ℝ) (hp : g p.1 = L k p.2) =>
      (h k).exists_mem_nhds_forall_eq (hg.of_le (by simp)) (hk.of_le (by simp)) hdim hp
    obtain ⟨s, hs, hcov⟩ := ((isCompact_univ.prod isCompact_Icc).inter_right
      (isClosed_eq (hg.continuous.comp continuous_fst) (hk.continuous.comp continuous_snd)))
        |>.elim_nhds_subcover W fun p hp => hW p hp.2
    refine s.finite_toSet.subset fun q hq => ?_
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hcov hq)
    exact hWe p (hs p hp).2 q hqp hq.2 ▸ hp
  refine (finite_iUnion fun k => (hfin k).image Prod.fst).subset fun x hx => ?_
  obtain ⟨k, t, ht⟩ := mem_iUnion.1 hx
  obtain ⟨s, hs, e⟩ := (L.periodic k).exists_mem_Ico₀ Real.two_pi_pos t
  exact mem_iUnion.2 ⟨k, (x, s), ⟨⟨trivial, Ico_subset_Icc_self hs⟩, ht.symm.trans e⟩, rfl⟩

end FurtherNotions.CurveCrossing

end
