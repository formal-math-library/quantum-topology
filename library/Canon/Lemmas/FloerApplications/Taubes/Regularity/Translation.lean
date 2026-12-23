/-
Translation along a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.VerticalCurves
import Canon.Lemmas.EmbeddedContact.Regular.Vertical
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Functions
import Canon.Lemmas.FloerApplications.Taubes.Regularity.NormalField
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TranslationFunction

/-!
# Translation along a curve

A vector at a point of a holomorphic curve is a complex multiple of a given transverse vector, up to
tangent vectors, and the multiple is zero for tangent vectors only.  For the translation the
multiples are a solution of the linearised equation.  It is zero only for cylinders over closed
orbits.  So for all other curves there is a density in a chart whose integral against this solution
is not zero.

## Main results

* `FarFloer.Taubes.normalQuotient_eq_zero_iff`: the multiple is zero for tangent vectors only.
* `FarFloer.Taubes.IsTransverseFrame.exists_chartPairing_ne_zero`: the density.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

section Quotient

variable {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {z : v.Domain}
  {w : ℝ × Space} (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hv : v.IsHolomorphicAt α J z)
include hα hJ hv

/-- The normal part of a vector as a multiple of that of a frame. -/
theorem complexLine_normalQuotient (h0 : curveDeriv v z 1 ≠ 0) {e : v.Domain → ℝ × Space}
    (he : normalPart α J v z (e z) ≠ 0) (w : ℝ × Space) :
    complexLine α J (v.map z).2 (normalPart α J v z (e z)) (normalQuotient α J v e z w) =
      normalPart α J v z w :=
  complexLine_complexQuotient hα hJ hv h0 he (normalPart_normalPart hα hJ hv h0 _)
    (normalPart_normalPart hα hJ hv h0 _)

/-- **The quotient is zero for tangent vectors only.** -/
theorem normalQuotient_eq_zero_iff (h0 : curveDeriv v z 1 ≠ 0) {e : v.Domain → ℝ × Space}
    (he : normalPart α J v z (e z) ≠ 0) :
    normalQuotient α J v e z w = 0 ↔ normalPart α J v z w = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← complexLine_normalQuotient hα hJ hv h0 he, h, map_zero]
  · rw [normalQuotient, h]
    exact Complex.ext (by simp [complexQuotient]) (by simp [complexQuotient])

end Quotient

variable {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {k : ℕ} {τ : Fin k → v.Domain → ℝ × Space}

/-- **Translation is somewhere transverse** to a curve that is not a cylinder over an orbit, also
away from the supports of the sections at its critical points. -/
theorem IsTransverseFrame.exists_chartPairing_ne_zero [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hτ : IsCriticalFamily α J.1 v e X τ)
    (h0 : ¬ IsOrbitCylinder α v) :
    ∃ (z₀ : v.Domain) (θ : ℂ → ℂ), ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' immersedPart v ∧
      (∀ i, ∀ w ∈ tsupport θ, τ i ((chartAt ℂ z₀).symm w) = 0) ∧
      chartPairing z₀ θ (fun z => normalQuotient α J.1 v e z (1, 0)) ≠ 0 := by
  have hvJ := hv.isCurve
  have hU : IsOpen (immersedPart v \ ⋃ i, tsupport (τ i)) := (isOpen_immersedPart hα hvJ).sdiff
    (isClosed_iUnion_of_finite fun i => isClosed_tsupport (τ i))
  obtain ⟨t, ht, -, ht1⟩ := hv.exists_translationFunction hα hn
  obtain ⟨z₁, hz₁⟩ : (immersedPart v \ ⋃ i, tsupport (τ i)).Nonempty := by
    obtain ⟨p, hp⟩ := punctures_nonempty hα J.2 hvJ
    have h1 : ∀ᶠ z in 𝓝 p, z ∉ ⋃ i, tsupport (τ i) :=
      (isClosed_iUnion_of_finite fun i => isClosed_tsupport (τ i)).isOpen_compl.mem_nhds fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hτ.tsupport_subset i hi hp
    have := Parametrisation.neBot_nhdsNE p
    exact ((eventually_nhdsNE_mem_immersedPart hα hn hvJ p).and
      (h1.filter_mono nhdsWithin_le_nhds)).exists
  have h1 (z : v.Domain) (hz : z ∈ immersedPart v) : curveDeriv v z 1 ≠ 0 := fun h =>
    one_ne_zero (hz.2 (h.trans (map_zero _).symm))
  obtain ⟨z₀, hz₀, h2⟩ : ∃ z ∈ immersedPart v \ ⋃ i, tsupport (τ i), t z ≠ 0 := by
    by_contra! h
    refine h0 (hvJ.isOrbitCylinder hα J.2 hz₁.1.1 ?_)
    filter_upwards [hU.mem_nhds hz₁] with z hz
    refine isVerticalAt_of_normalPart_eq_zero hα J.2 (hvJ.2.2.2.2.2.1 z hz.1.1) ?_
    rw [← normalQuotient_eq_zero_iff hα J.2 (hvJ.2.2.2.2.2.1 z hz.1.1) (h1 z hz.1)
      (hv.normalPart_ne_zero z hz.1), ← ht1 z hz.1, h z hz]
  obtain ⟨θ, hθ, hθc, hθs, h3⟩ := FarFloer.Taubes.exists_chartPairing_ne_zero hU hz₀
    (ht.2.1.continuousOn.mono fun _ hz => hz.1.1) h2
  have h4 := hθs.trans (inter_subset_inter_right _ (preimage_mono sdiff_subset))
  exact ⟨z₀, θ, hθ, hθc, h4, fun i w hw => image_eq_zero_of_notMem_tsupport fun h =>
    (hθs hw).2.2 (mem_iUnion_of_mem i h), by rwa [← chartPairing_congr h4 ht1]⟩

end FarFloer.Taubes
