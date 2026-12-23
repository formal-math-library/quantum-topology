/-
Integrals over solutions which belong to one family, up to a null set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ClosedStokes

/-!
# Integrals over one family of solutions

On a closed four-manifold let a positive family contain almost all solutions of an equation of
anti-self-duality, up to gauge equivalence.  Then the integral of a basic form over the solutions is
the integral of its pullback by this family.

## Main results

* `FurtherProofs.InstantonKnot.Family.volume_eq_zero_of_subset`: null sets of solutions.
* `FurtherProofs.InstantonKnot.Family.Signs.IsPositiveFamily.integral_eq`: the integral.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {k : ℕ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {K : Set (Λ × (M → FormSpace))}
  [(P.problem fun _ _ => ()).IsInvariant K] {S 𝒟 : Set (M → FormSpace)} {o : P.Signs S}
  (hcov : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ V γ,
    o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z)
  (hgap : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ D, F.HasGap z.field D)
include hcov hgap

/-- **Null sets of solutions**: the images of null sets under countably many families. -/
theorem volume_eq_zero_of_subset {ι : Type*} [Countable ι]
    {V A : ι → Set (EuclideanSpace ℝ (Fin k))}
    {γ : ι → EuclideanSpace ℝ (Fin k) → (P.problem fun _ _ => ()).SolutionSpace K}
    (hγ : ∀ i, IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) (V i) (γ i))
    (hV : ∀ i, A i ⊆ V i) (hA : ∀ i, volume (A i) = 0)
    {N : Set (OrbitSpace F.boundedGaugeGroup ((P.problem fun _ _ => ()).SolutionSpace K))}
    (hN : N ⊆ ⋃ i, (fun s => OrbitSpace.mk (γ i s)) '' A i) :
    (P.problem fun _ _ => ()).volume K k N = 0 := by
  refine measure_mono_null hN (measure_iUnion_null fun i => ?_)
  have h1 := (isVolume_volume hcov hgap).2 _ _ (hγ i)
  have h2 : A i ⊆ toMeasurable volume (A i) ∩ V i := subset_inter (subset_toMeasurable _ _) (hV i)
  refine measure_mono_null (image_mono h2) ?_
  rw [h1.measure_image ((measurableSet_toMeasurable _ _).inter h1.measurableSet) inter_subset_right]
  exact setLIntegral_measure_zero _ _
    (measure_mono_null inter_subset_left ((measure_toMeasurable _).trans (hA i)))

/-- **The integral over one family.**  A positive family which misses only a null set of solutions
gives the integral of each basic form. -/
theorem Signs.IsPositiveFamily.integral_eq (ho : o.IsInvariant)
    (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ S)
    {V : Set (EuclideanSpace ℝ (Fin k))}
    {γ : EuclideanSpace ℝ (Fin k) → (P.problem fun _ _ => ()).SolutionSpace K}
    (h : o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ)
    (h0 : (P.problem fun _ _ => ()).volume K k ((fun s => OrbitSpace.mk (γ s)) '' V)ᶜ = 0)
    {Ω : SectionForm M FormSpace k} (hΩ : F.IsBasic 𝒟 Ω)
    (h𝒟 : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ 𝒟) :
    (P.problem fun _ _ => ()).integral K o.sgn (Ω.onPairs Λ) =
      ∫ s in V, Ω.pullback (fun u => (γ u).field) s
        (EuclideanSpace.basisFun (Fin k) ℝ).toBasis := by
  have h1 := (isVolume_volume hcov hgap).2 _ _ h.isOrbitChart
  have h2 : ∀ᵐ q ∂(P.problem fun _ _ => ()).volume K k, q ∈ (fun s => OrbitSpace.mk (γ s)) '' V :=
    mem_ae_iff.2 h0
  unfold Problem.integral
  rw [← Measure.restrict_eq_self_of_ae_mem h2]
  rw [h1.setIntegral_image h1.measurableSet Subset.rfl]
  exact setIntegral_congr_fun h1.measurableSet fun s hs => (congrArg _
    (value_eq hcov hgap hS ho hΩ (h𝒟 _) (h𝒟 _) (OrbitSpace.exists_mk_eq _).choose_spec)).trans
      (h.density_mul_value hgap hS hΩ hs (h𝒟 _))

end FurtherProofs.InstantonKnot.Family
