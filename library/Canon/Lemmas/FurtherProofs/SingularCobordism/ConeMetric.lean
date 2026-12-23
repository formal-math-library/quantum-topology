/-
Orbifold metrics along surfaces in `ℝ × S³` and the local equations of the surfaces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverMetrics
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeManifold
import Canon.Lemmas.FurtherProofs.SingularCobordism.RootForm
import Canon.Lemmas.Riemannian.ChartMetric

/-!
# Metrics with cone angle `π` along a surface

A metric on `ℝ × S³` with cone angle `π` along a surface is smooth on the double covers which are
branched along local equations of the surface.  The metric determines these equations up to a factor
and complex conjugation.  So `ℝ × S³` is an orbifold on which the metric is smooth.

## Main definition

* `FurtherProofs.Orbifold.IsStructureOf`: the equations of the orbifold are those of the metric.

## Main results

* `FurtherProofs.Orbifold.IsCoverMetric.isConformalAt`: the metric determines the equations.
* `SingularInstanton.IsOrbifoldMetricAlong.exists_isStructureOf`: the orbifold of the metric.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Manifold SingularInstanton Module
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] fact_finrank_four

variable {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

section

variable {S U : Set (ℝ × ℍ[ℝ])} {ζ : ℝ → ℍ[ℝ] → ℂ} {T : Type*} [NormedAddCommGroup T]
  [NormedSpace ℝ T] [FiniteDimensional ℝ T] {t : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → T}
  {P : ℂ × T → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {G : Gram4}
  {Q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) → ℝ}

/-- The metric on the double cover in coordinates. -/
private theorem exists_metric (h : IsCoverMetric G U ζ Q) (hζ : IsSurfaceFunctionOn S U ζ)
    (hq : cylinderPoint q ∈ U) (h0 : onCylinder ζ q = 0)
    (ht : ∀ᶠ z in 𝓝 q, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, T) ∞ t z)
    (hP : IsCoverChart (𝓘(ℝ, ℝ).prod (𝓡 3)) (onCylinder ζ) t P q) :
    ∃ m : ℂ × T → ℂ × T →L[ℝ] ℂ × T →L[ℝ] ℝ, ∀ᶠ p in 𝓝 (0, t q),
      IsCoverMetricAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (frameLength G) P m p := by
  obtain ⟨B, hB, hBs, hBQ⟩ := exists_bilinear h.contDiff h.apply_smul
  set ψ : ℂ × T → ℝ × ℍ[ℝ] × ℂ := rootPoint P Prod.fst
  refine ⟨fun p => (B (ψ p)).bilinearComp (fderiv ℝ ψ p) (fderiv ℝ ψ p), ?_⟩
  have h2 : ∀ᶠ p in 𝓝 (0, t q), cylinderPoint (P p) ∈ U :=
    hP.contMDiffAt.self_of_nhds.continuousAt.eventually
      ((hP.apply_zero h0).symm ▸ eventually_cylinderPoint_mem hζ.1 hq)
  filter_upwards [hP.contMDiffAt.eventually_nhds, h2, hP.eq.eventually_nhds,
    hP.eventually_eq_zero h0 ht] with p h1 h2 h3 h4
  have h5 : IsRootAt 𝓘(ℝ, ℂ × T) (𝓘(ℝ, ℝ).prod (𝓡 3)) P (onCylinder ζ) Prod.fst p :=
    ⟨h1, .of_forall fun z => contDiff_fst.contMDiff.contMDiffAt, h3.mono fun z hz => hz.1.symm,
      fun v hv hv' => by
        rw [mfderiv_eq_fderiv, fderiv_fst] at hv'
        exact Prod.ext hv' (h4 v hv)⟩
  refine ⟨?_, fun u v => hBs _ _ _, fun {u} hu => ?_, fun u hp => ?_⟩
  · have h6 : ContDiffAt ℝ ∞ ψ p :=
      (contMDiffAt_rootPoint h1.self_of_nhds contDiff_fst.contMDiff.contMDiffAt).contDiffAt
    have h11 (u : ℂ × T) : ContDiffAt ℝ ∞ (fun p => fderiv ℝ ψ p u) p :=
      (h6.fderiv_right le_rfl).clm_apply contDiffAt_const
    exact Riemannian.contDiffAt_clm_apply fun u => Riemannian.contDiffAt_clm_apply fun v =>
      ((hB.contDiffAt.comp p h6).clm_apply (h11 u)).clm_apply (h11 v)
  · rw [ContinuousLinearMap.bilinearComp_apply, hBQ, ← mfderiv_eq_fderiv]
    exact h.apply_pos hζ h2 h5 hu
  · rw [ContinuousLinearMap.bilinearComp_apply, hBQ, ← mfderiv_eq_fderiv]
    exact h.apply_eq hζ h2 h5 hp

end

/-- **The metric determines the equation** up to a factor and conjugation. -/
theorem IsCoverMetric.isConformalAt {S U U' : Set (ℝ × ℍ[ℝ])} {G : Gram4} {ζ ζ' : ℝ → ℍ[ℝ] → ℂ}
    {Q Q' : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) → ℝ} (h : IsCoverMetric G U ζ Q)
    (h' : IsCoverMetric G U' ζ' Q') (hζ : IsSurfaceFunctionOn S U ζ)
    (hζ' : IsSurfaceFunctionOn S U' ζ') (hq : (q.1, toQuaternion q.2) ∈ U)
    (hq' : (q.1, toQuaternion q.2) ∈ U') :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (onCylinder ζ') (onCylinder ζ) q := by
  have h1 := (eventually_cylinderPoint_mem hζ.1 hq).mono fun z hz => contMDiffAt_onCylinder hζ hz
  have h2 := (eventually_cylinderPoint_mem hζ'.1 hq').mono fun z hz => contMDiffAt_onCylinder hζ' hz
  have h3 {z} (hz : cylinderPoint z ∈ U) : onCylinder ζ z = 0 ↔ cylinderPoint z ∈ S :=
    hζ.2.2.1 _ _ (norm_toQuaternion_coe z.2) hz
  have h4 {z} (hz : cylinderPoint z ∈ U') : onCylinder ζ' z = 0 ↔ cylinderPoint z ∈ S :=
    hζ'.2.2.1 _ _ (norm_toQuaternion_coe z.2) hz
  by_cases hS : cylinderPoint q ∈ S
  · have h5 : ∀ᶠ z in 𝓝 q, onCylinder ζ z = 0 ↔ onCylinder ζ' z = 0 := by
      filter_upwards [eventually_cylinderPoint_mem hζ.1 hq,
        eventually_cylinderPoint_mem hζ'.1 hq'] with z hz hz'
      rw [h3 hz, h4 hz']
    have h6 := surjective_mfderiv_onCylinder hζ hq hS
    have h7 := surjective_mfderiv_onCylinder hζ' hq' hS
    have hT : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) =
        finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 2 := by simp
    obtain ⟨t, ht, ht0⟩ := exists_coordinates hT h6
    obtain ⟨P, hP⟩ := exists_isCoverChart hT h1 ((h3 hq).2 hS) ht ht0
    obtain ⟨P', hP'⟩ := exists_isCoverChart hT h2 ((h4 hq').2 hS) ht fun v hv => ht0 v
      (mfderiv_eq_zero h2 ((h4 hq').2 hS) h7 h1 (h5.mono fun z hz => hz.2) hv)
    obtain ⟨m, hm⟩ := exists_metric h hζ hq ((h3 hq).2 hS) ht hP
    obtain ⟨m', hm'⟩ := exists_metric h' hζ' hq' ((h4 hq').2 hS) ht hP'
    exact isConformalAt_of_isCoverMetricAt hT h1 ((h3 hq).2 hS) h6 h2 ((h4 hq').2 hS) h7 h5 ht hP
      hP' hm hm'
  · exact .of_ne_zero h2 h1 (mt (h4 hq').1 hS) (mt (h3 hq).1 hS)

/-- The local equations of the orbifold are functions on whose double covers the metric with the
Gram matrices `G` is smooth. -/
structure IsStructureOf
    (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (S : Set (ℝ × ℍ[ℝ])) (G : Gram4) : Prop where
  mem_zeros_iff (q : _) : q ∈ D.zeros ↔ (q.1, toQuaternion q.2) ∈ S
  exists_isCoverMetric {k q : _} : q ∈ D.source k → ∃ U ζ Q,
    (q.1, toQuaternion q.2) ∈ U ∧ IsSurfaceFunctionOn S U ζ ∧ IsCoverMetric G U ζ Q ∧
      ∀ᶠ z in 𝓝 q, D.equation k z = onCylinder ζ z

/-- **The orbifold of a metric** with cone angle `π` along a surface. -/
theorem _root_.SingularInstanton.IsOrbifoldMetricAlong.exists_isStructureOf {S : Set (ℝ × ℍ[ℝ])}
    {G : Gram4} (h : IsOrbifoldMetricAlong S G) : ∃ D, IsStructureOf D S G := by
  choose U ζ Q hq hζ hQ h1 h2 h3 using fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    h.2 q.1 (toQuaternion q.2) (norm_toQuaternion_coe q.2)
  have h4 (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : IsCoverMetric G (U q) (ζ q) (Q q) :=
    ⟨hQ q, h1 q, fun {t x w} c hx hw => h2 q t x w hx hw c, fun {t x w c z} hx => h3 q t x w hx c z⟩
  let D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    { zeros := cylinderPoint ⁻¹' S
      Index := ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      source q := cylinderPoint ⁻¹' U q
      equation q := onCylinder (ζ q)
      isEquationSystem :=
        { isOpen q := (hζ q).1.preimage contMDiff_cylinderPoint.continuous
          contMDiffOn q := fun z hz => (contMDiffAt_onCylinder (hζ q) hz).contMDiffWithinAt
          eq_zero_iff {q z} hz := (hζ q).2.2.1 _ _ (norm_toQuaternion_coe z.2) hz
          surjective {q z} hz hS := surjective_mfderiv_onCylinder (hζ q) hz hS
          isConformalAt {q q' z} hz hz' := (h4 q').isConformalAt (h4 q) (hζ q') (hζ q) hz' hz }
      exists_mem_source q := ⟨q, hq q⟩ }
  exact ⟨D, fun q => Iff.rfl, fun {k q} hk =>
    ⟨U k, ζ k, Q k, hk, hζ k, h4 k, .of_forall fun z => rfl⟩⟩

end FurtherProofs.Orbifold
