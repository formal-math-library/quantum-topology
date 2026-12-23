/-
The normal operator of a holomorphic curve with critical points on functions.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.Potential
import Canon.Lemmas.FloerApplications.Taubes.Regularity.NormalField

/-!
# The normal operator on functions

A section along a holomorphic curve that is nowhere tangent to the curve makes functions out of the
sections of the normal bundle.  The normal operator becomes the operator with a potential that is
smooth over the critical points and converges at the punctures.

## Main result

* `FarFloer.Taubes.exists_isSurfacePotential_of_section`
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}

/-- **The normal operator in a frame** that is nowhere tangent to the curve: on functions it is
`f ↦ df(X) + i df(iX) + T f`, also over the critical points.  The limits at the punctures are the
potentials of the orbits. -/
theorem exists_isSurfacePotential_of_section [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : v.IsCurve α J.1) (he : IsSmoothAlong v e v.interior)
    (h0 : ∀ z ∈ immersedPart v, normalPart α J.1 v z (e z) ≠ 0)
    (hZ : ∀ z₀ ∈ v.interior \ immersedPart v, IsPullbackAt v e z₀ ∧
      ∃ c > 0, ∀ᶠ z in 𝓝[≠] z₀, c ≤ metricLength α J.1 (v.map z).2 (normalPart α J.1 v z (e z)))
    {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) {C : v.Domain → Set M} {m : v.Domain → ℕ}
    (hC : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (C p) (m p) ∧ IsFrameOn α ψ (C p) ∧
      ∀ y ∈ C p, Manifold.extDeriv (𝓡 3) α y ![ψ y, J.1 y (ψ y)] = 1) {k : v.Domain → ℤ}
    (hk : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, e z = complexLine α J.1 (v.map z).2
      (normalPart α J.1 v z (0, ψ (v.map z).2)) (endTurn v p (σ p) (k p) z))
    (hX : IsSurfaceField v σ l X) {φ : ℝ → M → M} (hφ : IsReebFlow α φ) {x : v.Domain → M}
    {τ θ : v.Domain → ℝ} (hx : ∀ p ∈ v.punctures, 0 < τ p ∧ φ (τ p) (x p) = x p ∧
      ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
        ((v.map (v.endPoint p (σ p) (r, t))).2, φ (τ p * (t + θ p)) (x p)) ∈ W) :
    ∃ T, IsSurfacePotential v σ l T (fun p => turnedLoop (k p) fun t =>
        asymptoticPotential α J.1 ψ φ (x p) (τ p) (t + θ p)) ∧
      ∀ f : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior → ∀ z ∈ immersedPart v,
        sectionVariation α J.1 v e X (frameSection α J.1 v e f ()) z =
          surfaceOperator v X T f z := by
  have hJ := J.2
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have hh := hv.2.2.2.2.2.1
  have ho : IsOpen v.interior := isOpen_punctured
  obtain ⟨Q, hQ, hQn⟩ := exists_isLineField hα hv
  have hn' : IsSmoothAlong v (fun z => Q z (e z)) v.interior := hQ.isSmoothAlong ho subset_rfl he
  have hne (z) (hz : z ∈ v.interior) : Q z (e z) ≠ 0 := by
    by_cases hi : z ∈ immersedPart v
    · exact hQn z hi ▸ h0 z hi
    obtain ⟨-, c, hc, hcz⟩ := hZ z ⟨hz, hi⟩
    intro h1
    have h2 := Real.continuous_sqrt.continuousAt.comp
      ((hn'.contMDiffOn_metricForm hα hJ ho hn').continuousOn.continuousAt (ho.mem_nhds hz))
    have h3 : Real.sqrt (metricForm α J.1 (v.map z).2 (Q z (e z)) (Q z (e z))) < c := by
      rw [h1, map_zero, Real.sqrt_zero]
      exact hc
    have := Parametrisation.neBot_nhdsNE z
    obtain ⟨y, ⟨h4, h5⟩, h6⟩ := (hcz.and (nhdsWithin_le_nhds (h2.eventually_lt_const h3))
      |>.and (eventually_nhdsNE_mem_immersedPart hα hn hv z)).exists
    rw [← hQn y h6] at h4
    exact h4.not_gt h5
  let q (η : v.Domain → ℝ × Space) (z : v.Domain) : ℂ :=
    quotientMap α J.1 (v.map z).2 (Q z (e z)) (Q z (linearisedEquation α J.1 v η z (X z)))
  let T (z : v.Domain) : ℂ →L[ℝ] ℂ := reCLM.smulRight (q e z) +
    imCLM.smulRight (q (fun y => complexStructure α J.1 (v.map y).2 (e y)) z)
  -- near the punctures the section is normal
  have hen (p) (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, normalPart α J.1 v z (e z) = e z := by
    filter_upwards [hk p hp, eventually_nhdsNE_mem_immersedPart hα hn hv p] with z h1 h2
    rw [h1, normalPart_complexLine hα hJ (hh z h2.1), normalPart_normalPart hα hJ (hh z h2.1)
      fun h => one_ne_zero (α := ℂ) (h2.2 (h.trans (map_zero _).symm))]
  have hT (p) (hp : p ∈ v.punctures) := tendsto_framePotential hα hn hJ hv hψ hψα he
    ((eventually_nhdsNE_mem_immersedPart hα hn hv p).mono fun z hz h =>
      h0 z hz (by rw [h, map_zero]))
    (hk p hp) hX hp hφ (hx p hp).1 (hx p hp).2.1 (fun t => (hC p hp).2.2 _
      (flow_mem_of_isEnd (hC p hp).1 (hx p hp).1 (hx p hp).2.2 t)) (hx p hp).2.2
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h1 {η : v.Domain → ℝ × Space} (hη : IsSmoothAlong v η v.interior) (L : ℂ →L[ℝ] ℝ) :
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ (fun z => L.smulRight (q η z)) v.interior :=
      (ContinuousLinearMap.smulRightL ℝ ℂ ℂ L).contDiff.contMDiff.comp_contMDiffOn
        (hn'.contMDiffOn_quotientMap hα hJ ho hne (hQ.isSmoothAlong ho subset_rfl
          (hη.linearisedEquation hα hJ hv.2.2.2.2.1 hh hX.contDiffOn)))
    exact (h1 he reCLM).add (h1 (he.complexStructure hα hJ ho) imCLM)
  · exact fun p hp => (hT p hp).1
  · refine fun p hp => (hT p hp).2.congr' ?_
    filter_upwards [eventually_nhdsNE_mem_immersedPart hα hn hv p, hen p hp] with z hz h1
    have h2 : framePotential α J.1 v e X z = T z := by
      have h3 (w : ℝ × Space) : quotientMap α J.1 (v.map z).2 (e z) w =
          quotientMap α J.1 (v.map z).2 (Q z (e z)) (Q z w) := by
        rw [hQn z hz, h1, quotientMap_normalPart hα hJ (hh z hz.1) (fun h => one_ne_zero (α := ℂ)
          (hz.2 (h.trans (map_zero _).symm))) h1]
      exact congrArg₂ (fun a b : ℂ => reCLM.smulRight a + imCLM.smulRight b) (h3 _) (h3 _)
    rw [h2]
  · intro f hf z hz
    have hU := ho.mem_nhds hz.1
    obtain ⟨L, hL, h1⟩ := surfaceOperator_of_mem (X := X) (T := T) (f := f) hz.1
    have h2 : linearisedEquation α J.1 v (frameSection α J.1 v e f ()) z (X z) = _ :=
      linearisedEquation_complexLine hα hJ ((hf.contMDiffAt hU).mdifferentiableAt (by simp))
        (he.isDifferentiableAlong hU) ((he.complexStructure hα hJ ho).isDifferentiableAlong hU)
          (X z)
    refine (quotientMap_apply (v.map z).2 (normalPart α J.1 v z (e z)) (normalPart α J.1 v z
      (linearisedEquation α J.1 v (frameSection α J.1 v e f ()) z (X z)))).symm.trans ?_
    rw [h2, map_add, map_add,
      normalPart_complexLine hα hJ (hh z hz.1), quotientMap_complexLine hα hJ,
      quotientMap_self hα hJ _ (h0 z hz), h1, hL, map_add, map_add, map_smul, map_smul, map_smul,
      map_smul, mul_one]
    simp only [T, q, hQn z hz]
    rfl

end FarFloer.Taubes
