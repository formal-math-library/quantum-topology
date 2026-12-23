/-
Quadratic differentials on the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CurveDeformations
import Canon.Lemmas.GromovWitten.FixedMaps.SphereField

/-!
# Quadratic differentials on the sphere

There are none with at most simple poles at `0` and `∞`: the sphere with these two points has no
infinitesimal deformations.

## Main result

* `GromovWitten.FixedMaps.quadraticDifferentials_sphere`.
-/

open Filter Set Canon.Models.RiemannSphereOnePoint OnePoint RiemannSurface
open scoped Topology Manifold

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {S : Set (OnePoint ℂ)} {q : atlas ℂ (OnePoint ℂ) → ℂ → ℂ}

/-- The charts at the two points of the sphere. -/
theorem chartAt_symm_zero {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ atlas ℂ (OnePoint ℂ)) : chartAt ℂ (e.symm 0) = e ∧ e.target = univ ∧
      e (e.symm 0) = 0 := by
  rcases show e = chartZero ∨ e = chartInfty from he with rfl | rfl
  · exact ⟨rfl, chartZero_target, chartZero.right_inv (by simp [chartZero_target])⟩
  · refine ⟨?_, chartInfty_target, chartInfty.right_inv (by simp [chartInfty_target])⟩
    rw [chartInfty_symm_apply]
    simp
    rfl

/-- Off the origin of a chart there are neither `0` nor `∞`. -/
theorem symm_notMem_of_ne_zero (hS : S ⊆ {((0 : ℂ) : OnePoint ℂ), ∞})
    {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ} (he : e ∈ atlas ℂ (OnePoint ℂ)) {z : ℂ}
    (hz : z ≠ 0) : e.symm z ∉ S := fun h => by
  rcases show e = chartZero ∨ e = chartInfty from he with rfl | rfl
  · have := hS h
    simp [chartZero_symm_apply, hz] at this
  · have := hS h
    simp [chartInfty_symm_apply, sphereInv_coe_of_ne hz, hz] at this

/-- A quadratic differential with a simple pole at the origin of a chart, times the coordinate. -/
theorem exists_entire_mul (hS : S ⊆ {((0 : ℂ) : OnePoint ℂ), ∞}) (hq : q ∈ quadraticDifferentials S)
    (e : atlas ℂ (OnePoint ℂ)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z ≠ 0, F z = z * q e z := by
  obtain ⟨h1, h2, h3⟩ := chartAt_symm_zero e.2
  have hc : IsClosed S := ((toFinite _).subset hS).isClosed
  have hd (z : ℂ) (hz : e.1.symm z ∉ S) : DifferentiableAt ℂ (q e) z :=
    (hq.1 e e).1.differentiableAt ((e.1.symm.isOpen_inter_preimage hc.isOpen_compl).mem_nhds
      ⟨show z ∈ e.1.target from h2.symm ▸ mem_univ z, hz⟩)
  by_cases h : e.1.symm 0 ∈ S
  · obtain ⟨r, hr⟩ := hq.2 _ h
    have hr' : Tendsto (fun z => z * q e z) (𝓝[≠] 0) (𝓝 r) := by
      have h4 : (⟨chartAt ℂ (e.1.symm 0), chart_mem_atlas ℂ _⟩ : atlas ℂ (OnePoint ℂ)) = e :=
        Subtype.ext h1
      rw [HasSimpleResidue, h4, h1, h3] at hr
      simpa only [sub_zero] using hr
    refine ⟨Function.update (fun z => z * q e z) 0 r, fun z => ?_, fun z hz =>
      Function.update_of_ne hz ..⟩
    have h5 (z : ℂ) (hz : z ≠ 0) :
        DifferentiableAt ℂ (Function.update (fun z => z * q e z) 0 r) z :=
      (differentiableAt_id.mul (hd z (symm_notMem_of_ne_zero hS e.2 hz))).congr_of_eventuallyEq
        ((eventually_ne_nhds hz).mono fun w hw => Function.update_of_ne hw ..)
    rcases eq_or_ne z 0 with rfl | hz
    · exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (eventually_nhdsWithin_of_forall h5) (continuousAt_update_same.2 hr')).differentiableAt
    · exact h5 z hz
  · refine ⟨fun z => z * q e z, fun z => differentiableAt_id.mul (hd z ?_), fun _ _ => rfl⟩
    rcases eq_or_ne z 0 with rfl | hz
    · exact h
    · exact symm_notMem_of_ne_zero hS e.2 hz

/-- **There are no quadratic differentials on the sphere** with at most simple poles at `0` and
`∞`. -/
theorem quadraticDifferentials_sphere (hS : S ⊆ {((0 : ℂ) : OnePoint ℂ), ∞}) :
    quadraticDifferentials S = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun q hq => funext fun ⟨e, he⟩ => ?_
  obtain ⟨e', he', hee⟩ : ∃ e' ∈ atlas ℂ (OnePoint ℂ),
      e' = chartZero ∧ e = chartInfty ∨ e' = chartInfty ∧ e = chartZero := by
    rcases show e = chartZero ∨ e = chartInfty from he with rfl | rfl
    · exact ⟨chartInfty, Or.inr rfl, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨chartZero, Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨F, hF, hFq⟩ := exists_entire_mul hS hq ⟨e, he⟩
  obtain ⟨G, hG, hGq⟩ := exists_entire_mul hS hq ⟨e', he'⟩
  have h1 : F = 0 := by
    refine eq_zero_of_entire_pair (l := -2) (by norm_num) hF hG.continuous.continuousAt
      fun z hz => ?_
    have hs : z ∈ (e.symm.trans e').source := by
      rcases hee with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [chartInfty_target, chartZero_source, chartInfty_symm_apply, sphereInv_coe_of_ne hz]
      · simp [chartZero_target, chartInfty_source, chartZero_symm_apply, sphereInv_coe_of_ne hz]
    obtain ⟨-, h2, h3⟩ := sphere_transition hee hs
    have h4 := (hq.1 ⟨e', he'⟩ ⟨e, he⟩).2.2 z hs
    simp only [h2, h3] at h4
    rw [hFq z hz, hGq _ (inv_ne_zero hz), h4]
    field_simp
  have h2 (z : ℂ) (hz : z ≠ 0) : q ⟨e, he⟩ z = 0 := by
    have := hFq z hz
    rw [h1, Pi.zero_apply, eq_comm, mul_eq_zero] at this
    exact this.resolve_left hz
  obtain ⟨-, h3, -⟩ := chartAt_symm_zero he
  funext z
  rcases eq_or_ne z 0 with rfl | hz
  · by_cases h : e.symm 0 ∈ S
    · exact (hq.1 ⟨e, he⟩ ⟨e, he⟩).2.1 fun h' => h'.2 h
    · have hc : IsClosed S := ((toFinite _).subset hS).isClosed
      have h4 : ContinuousAt (q ⟨e, he⟩) 0 := ((hq.1 ⟨e, he⟩ ⟨e, he⟩).1.differentiableAt
        ((e.symm.isOpen_inter_preimage hc.isOpen_compl).mem_nhds
          ⟨show (0 : ℂ) ∈ e.target from h3.symm ▸ mem_univ _, h⟩)).continuousAt
      have h5 : Tendsto (q ⟨e, he⟩) (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun z hz => (h2 z hz).symm)
      exact tendsto_nhds_unique (h4.tendsto.mono_left nhdsWithin_le_nhds) h5
  · exact h2 z hz

end GromovWitten.FixedMaps
