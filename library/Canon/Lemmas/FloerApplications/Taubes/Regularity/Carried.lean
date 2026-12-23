/-
Reparametrised maps of punctured surfaces into a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Canon.Lemmas.GaugeAnalysis.NormalValues

/-!
# Reparametrised maps

If the map `w` of a punctured surface is the map `v`, composed with a map `φ` of the surfaces, then
the tangent planes of `w` are those of `v`.  So they are complex lines if `v` is holomorphic.

## Main results

* `FarFloer.Taubes.IsCarried.trans`, `IsCarried.shift`: compositions and translations.
* `FarFloer.Taubes.IsCarried.exists_eq_curveDeriv`: the tangent planes of a reparametrised
  holomorphic map are complex lines.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {u v w : Parametrisation M} {φ : w.Domain → v.Domain} {ψ : v.Domain → u.Domain}

theorem curveDeriv_shift (v : Parametrisation M) (c : ℝ) (z : v.Domain) :
    curveDeriv (v.shift c) z = curveDeriv v z :=
  congrArg (fun L : ℂ →L[ℝ] ℝ => L.prod (v.projDeriv z)) (heightDeriv_shift v c z)

theorem immersedPart_shift (v : Parametrisation M) (c : ℝ) :
    immersedPart (v.shift c) = immersedPart v :=
  Set.ext fun z => and_congr_right fun _ => iff_of_eq
    (congrArg (fun L : ℂ →L[ℝ] ℝ × Space => Function.Injective L) (curveDeriv_shift v c z))

/-- The derivative of a reparametrised map. -/
theorem IsCarried.curveDeriv_eq [T1Space w.Domain] [T1Space v.Domain] (h : IsCarried w v φ)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) {z : w.Domain}
    (hz : z ∈ immersedPart w) (a : ℂ) : curveDeriv w z a =
      curveDeriv v (φ z) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) a) := by
  have h0 : w.interior ∈ 𝓝 z := (w.punctures.finite_toSet.isClosed.isOpen_compl).mem_nhds hz.1
  have h1 : v.interior ∈ 𝓝 (φ z) :=
    (v.punctures.finite_toSet.isClosed.isOpen_compl).mem_nhds (h.mapsTo hz.1)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z :=
    (h.contMDiffAt z hz).mdifferentiableAt (by simp)
  have h3 := hv.contMDiffAt h1
  have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (v.map y).1) (φ z) :=
    h3.fst.mdifferentiableAt (by simp)
  have h5 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun y => (v.map y).2) (φ z) :=
    h3.snd.mdifferentiableAt (by simp)
  have h6 : w.heightDeriv z = (v.heightDeriv (φ z)).comp
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) := by
    have h7 : (fun y => (w.map y).1) =ᶠ[𝓝 z] (fun y => (v.map y).1) ∘ φ :=
      eventually_of_mem h0 fun y hy => congrArg Prod.fst (h.map_apply y hy).symm
    exact h7.mfderiv_eq.trans (mfderiv_comp z h4 h2)
  have h8 : w.projDeriv z = (v.projDeriv (φ z)).comp
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) := by
    have h9 : (fun y => (w.map y).2) =ᶠ[𝓝 z] (fun y => (v.map y).2) ∘ φ :=
      eventually_of_mem h0 fun y hy => congrArg Prod.snd (h.map_apply y hy).symm
    exact h9.mfderiv_eq.trans (mfderiv_comp z h5 h2)
  exact Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L a) h6)
    (congrArg (fun L : ℂ →L[ℝ] Space => L a) h8)

/-- Where the reparametrised map is an immersion, the reparametrisation is a local
diffeomorphism. -/
theorem IsCarried.surjective_mfderiv [T1Space w.Domain] [T1Space v.Domain] (h : IsCarried w v φ)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) {z : w.Domain}
    (hz : z ∈ immersedPart w) :
    Function.Surjective (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) :=
  LinearMap.surjective_of_injective (f := (show ℂ →L[ℝ] ℂ from
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z).toLinearMap) fun a b hab => hz.2 (by
      rw [h.curveDeriv_eq hv hz, h.curveDeriv_eq hv hz]
      exact congrArg (curveDeriv v (φ z)) hab)

/-- Translations of a reparametrised map. -/
theorem IsCarried.shift (h : IsCarried w v φ) (c : ℝ) : IsCarried (w.shift c) (v.shift c) φ where
  mapsTo := h.mapsTo
  contMDiffAt z hz := h.contMDiffAt z ((immersedPart_shift w c).subset hz)
  map_apply z hz := congrArg (fun p : ℝ × M => (p.1 + c, p.2)) (h.map_apply z hz)

/-- A map reparametrised twice. -/
theorem IsCarried.trans [T1Space w.Domain] [T1Space v.Domain] (h : IsCarried w v φ)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) (h' : IsCarried v u ψ) :
    IsCarried w u (ψ ∘ φ) where
  mapsTo := h'.mapsTo.comp h.mapsTo
  contMDiffAt z hz := by
    refine (h'.contMDiffAt (φ z) ⟨h.mapsTo hz.1, fun a b hab => ?_⟩).comp z (h.contMDiffAt z hz)
    obtain ⟨a, rfl⟩ := h.surjective_mfderiv hv hz a
    obtain ⟨b, rfl⟩ := h.surjective_mfderiv hv hz b
    rw [← h.curveDeriv_eq hv hz, ← h.curveDeriv_eq hv hz] at hab
    rw [hz.2 hab]
  map_apply z hz := (h'.map_apply (φ z) (h.mapsTo hz)).trans (h.map_apply z hz)

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The tangent planes of a reparametrised holomorphic map are complex lines.** -/
theorem IsCarried.exists_eq_curveDeriv [T1Space w.Domain] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (h : IsCarried w v φ) (hv : v.IsCurve α J) {z : w.Domain}
    (hz : z ∈ immersedPart w) (b : ℂ) :
    ∃ a, complexStructure α J (w.map z).2 (curveDeriv w z b) = curveDeriv w z a := by
  have := hv.2.1
  obtain ⟨a, ha⟩ := h.surjective_mfderiv hv.2.2.2.2.1 hz
    (I * (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) b)
  refine ⟨a, ?_⟩
  rw [h.curveDeriv_eq hv.2.2.2.2.1 hz, h.curveDeriv_eq hv.2.2.2.2.1 hz, ha, ← h.map_apply z hz.1]
  exact (GaugeAnalysis.curveDeriv_mul_I hα hJ (hv.2.2.2.2.2.1 _ (h.mapsTo hz.1)) _).symm

theorem IsCarried.isNearlyHolomorphic [T1Space w.Domain] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (h : IsCarried w v φ) (hv : v.IsCurve α J)
    (X : w.Domain → ℂ) : IsNearlyHolomorphic α J w X 0 := fun z hz => by
  obtain ⟨a, ha⟩ := h.exists_eq_curveDeriv hα hJ hv hz (X z)
  refine ⟨a, ?_⟩
  rw [ha, sub_self]
  simp [metricLength]

end FarFloer.Taubes
