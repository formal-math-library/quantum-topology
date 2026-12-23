/-
The tangent planes of a holomorphic curve in a symplectisation at its critical points.
-/
import Canon.Lemmas.EmbeddedContact.Local.Branches
import Canon.Lemmas.FloerApplications.Taubes.Frames.EndHeight
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalPlanes
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.TangentLines

/-!
# Tangent planes at critical points

Near each point the derivative of a holomorphic curve in a symplectisation is a power of the
coordinate times the complex multiples of a smooth section without zeros.  If the closed orbits are
nondegenerate, a curve has finitely many critical points.

## Main results

* `FarFloer.Taubes.exists_curveDeriv_eq`
* `FarFloer.Taubes.finite_diff_immersedPart`
-/

universe u

open EmbeddedContact Filter HeegaardFloer HolomorphicCurve Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

/-- The derivative of a map in charts at the image of a tangent vector. -/
theorem fderiv_inCharts_mfderiv {z z₀ : v.Domain} {x₀ : M} (hz : z ∈ (chartAt ℂ z₀).source)
    [IsManifold 𝓘(ℂ) ω v.Domain]
    (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source)
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z)
    (hf : DifferentiableAt ℝ (v.inCharts z₀ x₀) (chartAt ℂ z₀ z)) (a : ℂ) :
    fderiv ℝ (v.inCharts z₀ x₀) (chartAt ℂ z₀ z)
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z) a) =
      Prod.map id (tangentCoordChange (𝓡 3) (v.map z).2 x₀ (v.map z).2) (curveDeriv v z a) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (v.map z').1) z (v.heightDeriv z) :=
    (mdifferentiableAt_fst.comp z hv).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (v.map z').2) z (v.projDeriv z) :=
    (mdifferentiableAt_snd.comp z hv).hasMFDerivAt
  rw [extChartAt_source] at hx
  have h3 := hasMFDerivAt_extChartAt (I := 𝓡 3) hx
  rw [mfderiv_chartAt_eq_tangentCoordChange hx] at h3
  have h8 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (fun y => extChartAt (𝓡 3) x₀ (v.map y).2) z _ :=
    h3.comp z h2
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z _ :=
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ z₀) hz).hasMFDerivAt
  have h5 : ∀ᶠ y in 𝓝 z, v.inCharts z₀ x₀ (chartAt ℂ z₀ y) =
      ((v.map y).1, extChartAt (𝓡 3) x₀ (v.map y).2) := by
    filter_upwards [(chartAt ℂ z₀).open_source.mem_nhds hz] with y hy
    rw [Parametrisation.inCharts, (chartAt ℂ z₀).left_inv hy]
  have h6 := (hf.hasFDerivAt.fst.hasMFDerivAt.comp z h4).congr_of_eventuallyEq
    (h5.mono fun y hy => (congrArg Prod.fst hy).symm)
  have h7 := (hf.hasFDerivAt.snd.hasMFDerivAt.comp z h4).congr_of_eventuallyEq
    (h5.mono fun y hy => (congrArg Prod.snd hy).symm)
  exact Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L a) (hasMFDerivAt_unique h6 h1))
    (congrArg (fun L : ℂ →L[ℝ] Space => L a) (hasMFDerivAt_unique h7 h8))

/-- Vectors that are given in a chart by a smooth map are smooth along a map. -/
theorem contMDiffAt_along_of_chart {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {x₀ : M}
    {f : D → M} {w : D → Space} {z : D} (hf : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ f z)
    (hz : f z ∈ (chartAt Space x₀).source) (hw : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) ∞ w z) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞ (fun y =>
      (⟨f y, tangentCoordChange (𝓡 3) x₀ (f y) (f y) (w y)⟩ : TangentBundle (𝓡 3) M)) z := by
  let e := trivializationAt Space (TangentSpace (𝓡 3) : M → Type _) x₀
  have h1 : (f z, w z) ∈ e.target := e.mem_target.2 hz
  exact ((e.contMDiffOn_symm (n := ∞) (IB := 𝓡 3)).contMDiffAt (e.open_target.mem_nhds h1)).comp z
    (hf.prodMk hw)

/-- The derivative of a curve in charts is a power of the coordinate times the complex multiples of
a smooth map without zeros. -/
theorem exists_fderiv_inCharts_eq (hα : IsContactForm o α) (hv : v.IsCurve α J.1) {z₀ : v.Domain}
    (hz : z₀ ∈ v.interior) :
    let ζ₀ := chartAt ℂ z₀ z₀
    let f := v.inCharts z₀ (v.map z₀).2
    ∃ (m : ℕ) (t : ℂ → ℝ × Space), (∀ᶠ ζ in 𝓝 ζ₀, ContDiffAt ℝ ∞ t ζ) ∧ t ζ₀ ≠ 0 ∧
      ∀ᶠ ζ in 𝓝 ζ₀, ∀ a, fderiv ℝ f ζ a = ((ζ - ζ₀) ^ m * a).re • t ζ +
        ((ζ - ζ₀) ^ m * a).im • structureInChart α J.1 (v.map z₀).2 (f ζ).2 (t ζ) := by
  intro ζ₀ f
  have := hv.2.1
  have := hv.2.2.2.1
  have hΩ := hv.isOpen_chartDomain z₀ (v.map z₀).2
  have ha := Parametrisation.mem_chartDomain hz
  have hne : ¬∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ f ζ = 0 := fun h => by
    have h1 : ∀ᶠ z in 𝓝 z₀, curveDeriv v z = 0 := by
      refine Parametrisation.eventually_of_chartAt ?_
      filter_upwards [h, hΩ.mem_nhds ha] with ζ h1 h2
      exact (hv.fderiv_inCharts_eq_zero_iff h2).1 h1
    have := Parametrisation.neBot_nhdsNE z₀
    obtain ⟨y, h2, h3⟩ := ((eventually_nhdsWithin_of_eventually_nhds h1).and
      (hv.eventually_curveDeriv_ne_zero hα J.2 hz)).exists
    exact h3 h2
  obtain ⟨m, t, ht, ht0, hft⟩ := (hv.isHolomorphicOn hα J.2 z₀ (v.map z₀).2).exists_fderiv_eq
    (isOpen_univ.prod (isOpen_extChartAt_target (v.map z₀).2))
    ((contDiffOn_structureInChart hα J.2 _).comp contDiffOn_snd fun _ hp => hp.2)
    (fun _ hp => structureInChart_structureInChart hα J.2 hp.2) hΩ
    (Parametrisation.mapsTo_inCharts z₀ _) ha hne
  exact ⟨m, t, ht, ht0, hft⟩

/-- **The tangent planes at a point.**  The derivative of a curve is a power of the coordinate times
the complex multiples of a smooth section without zeros. -/
theorem exists_curveDeriv_eq (hα : IsContactForm o α) (hv : v.IsCurve α J.1) {z₀ : v.Domain}
    (hz : z₀ ∈ v.interior) :
    ∃ (t : v.Domain → ℝ × Space) (U : Set v.Domain) (m : ℕ), IsOpen U ∧ z₀ ∈ U ∧
      IsSmoothAlong v t U ∧ ∀ z ∈ U, t z ≠ 0 ∧ ∀ a : ℂ, curveDeriv v z a =
        complexLine α J.1 (v.map z).2 (t z) ((chartAt ℂ z₀ z - chartAt ℂ z₀ z₀) ^ m *
          (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z) a) := by
  have := hv.2.1
  have := hv.2.2.2.1
  have hf := hv.isHolomorphicOn hα J.2 z₀ (v.map z₀).2
  have hΩ := hv.isOpen_chartDomain z₀ (v.map z₀).2
  have ha := Parametrisation.mem_chartDomain hz
  obtain ⟨m, t, ht, ht0, hft⟩ := exists_fderiv_inCharts_eq hα hv hz
  set x₀ := (v.map z₀).2
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 ((hΩ.eventually_mem ha).and
    (ht.and ((ht.self_of_nhds.continuousAt.eventually_ne ht0).and hft)))
  have hmem {z : v.Domain} (h1 : z ∈ (chartAt ℂ z₀).source) (h2 : chartAt ℂ z₀ z ∈ V) :
      z ∈ v.interior ∧ (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source := by
    have h3 := (hV _ h2).1.2
    rwa [(chartAt ℂ z₀).left_inv h1] at h3
  have hsm {z : v.Domain} (h1 : z ∈ (chartAt ℂ z₀).source) (h2 : chartAt ℂ z₀ z ∈ V) :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) ∞ (fun z => t (chartAt ℂ z₀ z)) z :=
    (hV _ h2).2.1.contMDiffAt.comp z (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas z₀) h1)
  have hvz {z : v.Domain} (hz : z ∈ v.interior) :=
    hv.2.2.2.2.1.contMDiffAt (hv.isOpen_interior.mem_nhds hz)
  refine ⟨fun z => ((t (chartAt ℂ z₀ z)).1, tangentCoordChange (𝓡 3) x₀ (v.map z).2 (v.map z).2
    (t (chartAt ℂ z₀ z)).2), (chartAt ℂ z₀).source ∩ chartAt ℂ z₀ ⁻¹' V, m,
    (chartAt ℂ z₀).isOpen_inter_preimage hVo, ⟨mem_chart_source ℂ z₀, hzV⟩,
    ⟨fun z hz => ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · exact (contDiff_fst.contMDiff.contMDiffAt.comp z (hsm hz.1 hz.2)).contMDiffWithinAt
  · obtain ⟨h1, h2⟩ := hmem hz.1 hz.2
    rw [extChartAt_source] at h2
    exact (contMDiffAt_along_of_chart (contMDiffAt_snd.comp z (hvz h1)) h2
      (contDiff_snd.contMDiff.contMDiffAt.comp z (hsm hz.1 hz.2))).contMDiffWithinAt
  obtain ⟨h1, h2⟩ := hmem hz.1 hz.2
  obtain ⟨h3, -, h4, h5⟩ := hV _ hz.2
  let L : ℝ × Space →L[ℝ] ℝ × Space := (ContinuousLinearMap.id ℝ ℝ).prodMap
    (tangentCoordChange (𝓡 3) (v.map z).2 x₀ (v.map z).2)
  have hL : Function.Injective L := fun w w' h => Prod.ext (congrArg Prod.fst h :) (by
    rw [← tangentCoordChange_apply_apply h2 w.2, ← tangentCoordChange_apply_apply h2 w'.2]
    exact congrArg _ (congrArg Prod.snd h))
  have hLt : L ((t (chartAt ℂ z₀ z)).1, tangentCoordChange (𝓡 3) x₀ (v.map z).2 (v.map z).2
      (t (chartAt ℂ z₀ z)).2) = t (chartAt ℂ z₀ z) := Prod.ext rfl ((tangentCoordChange_comp
    ⟨⟨h2, mem_extChartAt_source _⟩, h2⟩).trans (tangentCoordChange_self h2))
  have hLc (w : ℝ × Space) (c : ℂ) : L (complexLine α J.1 (v.map z).2 w c) =
      c.re • L w + c.im • structureInChart α J.1 x₀ (extChartAt (𝓡 3) x₀ (v.map z).2) (L w) := by
    have h6 := congrArg L (complexLine_apply (α := α) (J := J.1) (v.map z).2 w c)
    rw [map_add, map_smul, map_smul] at h6
    exact h6.trans (congrArg (fun q : ℝ × Space => c.re • L w + c.im • q)
      (structureInChart_extChartAt h2 w).symm)
  refine ⟨fun h0 => h4 (hLt.symm.trans ((congrArg L h0).trans (map_zero L))), fun a => hL ?_⟩
  have h6 := fderiv_inCharts_mfderiv hz.1 h2 ((hvz h1).mdifferentiableAt (by simp))
    ((hf.1.contDiffAt (hΩ.mem_nhds h3)).differentiableAt (by simp)) a
  have h7 : (v.inCharts z₀ x₀ (chartAt ℂ z₀ z)).2 = extChartAt (𝓡 3) x₀ (v.map z).2 := by
    rw [Parametrisation.inCharts, (chartAt ℂ z₀).left_inv hz.1]
  rw [h5, h7] at h6
  refine h6.symm.trans ?_
  rw [hLc, hLt]

/-- A holomorphic curve is an immersion where its derivative is not zero. -/
theorem injective_curveDeriv (hα : IsContactForm o α) {z : v.Domain}
    (hz : v.IsHolomorphicAt α J.1 z) (h : curveDeriv v z ≠ 0) :
    Function.Injective (curveDeriv v z) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun ha0 =>
    h (ContinuousLinearMap.ext fun w => ?_)
  rw [← div_mul_cancel₀ w ha0, curveDeriv_eq_complexLine hα J.2 hz,
    ← complexLine_complexLine hα J.2, ← curveDeriv_eq_complexLine hα J.2 hz, ha]
  refine (complexLine_apply _ _ _).trans ?_
  rw [map_zero, smul_zero, smul_zero, add_zero]
  rfl

/-- Near a point of a curve the other points are not critical. -/
theorem eventually_mem_immersedPart_of_mem (hα : IsContactForm o α) (hv : v.IsCurve α J.1)
    {z₀ : v.Domain} (hz : z₀ ∈ v.interior) : ∀ᶠ z in 𝓝[≠] z₀, z ∈ immersedPart v := by
  filter_upwards [hv.eventually_curveDeriv_ne_zero hα J.2 hz,
    nhdsWithin_le_nhds (hv.isOpen_interior.mem_nhds hz)] with y hy hyi
  exact ⟨hyi, injective_curveDeriv hα (hv.2.2.2.2.2.1 y hyi) hy⟩

theorem isOpen_immersedPart (hα : IsContactForm o α) (hv : v.IsCurve α J.1) :
    IsOpen (immersedPart v) := isOpen_iff_eventually.2 fun z hz => by
  filter_upwards [eventually_nhdsWithin_iff.1
    (eventually_mem_immersedPart_of_mem hα hv hz.1)] with y hy
  exact (eq_or_ne y z).elim (fun h => h ▸ hz) hy

/-- **A curve has finitely many critical points.** -/
theorem finite_diff_immersedPart [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : v.IsCurve α J.1) :
    (v.interior \ immersedPart v).Finite := by
  have := hv.1
  by_contra h
  obtain ⟨z, hz⟩ := (show (v.interior \ immersedPart v).Infinite from h).exists_accPt_principal
  rw [accPt_iff_frequently_nhdsNE] at hz
  refine hz ?_
  by_cases hzi : z ∈ v.interior
  · exact (eventually_mem_immersedPart_of_mem hα hv hzi).mono fun y hy hy' => hy'.2 hy
  · exact (eventually_injective_curveDeriv hα J.2 hn hv (not_not.1 hzi)).mono
      fun y hy hy' => hy'.2 ⟨hy'.1, hy⟩

end FarFloer.Taubes
