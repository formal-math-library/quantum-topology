/-
Families of cobordisms with translated pieces over the orbifold of one of them.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Clocks
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere

/-!
# Families of cobordisms over an orbifold

The pieces of a cobordism are translated against each other in the time.  Over the orbifold of one
of the cobordisms the pieces stand still, and the time is another function for each parameter.  The
perturbations lie where nothing moves, and they are gradients of functions of the connections on the
slices.

## Main definitions

* `FurtherProofs.Orbifold.IsStaticSlab`: a part of the orbifold which is the cylinder over a
  slice.
* `FurtherProofs.Orbifold.IsStaticTerm`: the perturbations on such a part.
* `FurtherProofs.Orbifold.IsFamilyReading`: families of metrics and perturbations over the
  orbifold which belong to a family of cobordisms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter SingularInstanton TranslationFamily MeasureTheory
open FurtherProofs.InstantonKnot (formMap headForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {n : ℕ} {K : Finset (Fin n)}

/-- Near the time `t₀` the orbifold is the cylinder over the slice `N`, which is the three-sphere
with the complement `V`.  The frames agree, and over `V` the isomorphism `U` of the bundles is the
conjugation by the continuous function `u`. -/
structure IsStaticSlab (F : QuaternionBundle T) (r : X → ℝ × ℍ[ℝ]) (t₀ : ℝ) (N : SliceDatum (𝓡 3))
    (V : Set ℍ[ℝ]) (g : Gram) (M : Form) (R' : Gram) (ρ : N.Slice → ℍ[ℝ])
    (c : OpenPartialHomeomorph (ℝ × N.Slice) X) (u : ℝ × N.Slice → ℍ[ℝ])
    (U : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : ℝ × N.Slice → FormSpace) : Prop where
  compactSpace : CompactSpace (Cover (𝓡 3) N.Slice)
  isSphere : IsSphere V g M R' N.bundle ρ
  isBundleMap : N.bundle.cylinder.IsBundleMap F c U (fun _ => 1) b
  mem_source : ∀ᶠ t in 𝓝 t₀, ∀ y, (t, y) ∈ c.source
  apply_eq {p : ℝ × N.Slice} : p ∈ c.source → r (c p) = (p.1, ρ p.2)
  norm_eq_one (p : ℝ × N.Slice) : ‖u p‖ = 1
  continuousOn : ContinuousOn u {p ∈ c.source | ρ p.2 ∈ V}
  turn_eq {p : ℝ × N.Slice} : p ∈ c.source → ρ p.2 ∈ V → ∀ q, U p q = u p * q * (u p)⁻¹

variable (W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]) (G : (Fin n → ℝ) → Gram4)
  (P : (Fin n → ℝ) → ℝ → Form → Form) (χ : Fin n → ℍ[ℝ] → ℝ) (τ : parameterSpace K)
  (r : X → ℝ × ℍ[ℝ]) (e : parameterSpace K ≃L[ℝ] Λ) (Q : Family F Λ) (θ : Λ → X → ℝ)

/-- Near the parameter `τ` and the time `t₀` the perturbation `P` of a family of cobordisms at the
parameter and the time `z` is the gradient of the function `f z` of the connections on a slice, and
that of the family `Q` over the orbifold is the slice term `S z` of this function, at the times
`θ`. -/
structure IsStaticTerm (t₀ : ℝ) {N : SliceDatum (𝓡 3)} (V : Set ℍ[ℝ]) (g : Gram) (M : Form)
    (R' : Gram) (ρ : N.Slice → ℍ[ℝ]) (c : OpenPartialHomeomorph (ℝ × N.Slice) X)
    (U : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : ℝ × N.Slice → FormSpace)
    (f : parameterSpace K × ℝ → Form → ℝ) (S : parameterSpace K × ℝ → SliceTerm N.bundle) :
    Prop where
  slice_eq : ∀ᶠ z : parameterSpace K × ℝ in 𝓝 (τ, t₀), W z.1 z.2 = V
  isTermOf : ∀ᶠ z in 𝓝 (τ, t₀), IsTermOf V R' ρ g M (f z) (S z)
  exists_isVariation : ∀ᶠ z in 𝓝 (τ, t₀), ∀ B ∈ configurationSpace V g M,
    ∃ ν, IsVariation V (f z) B ν
  gaugeTransform_eq : ∀ᶠ z in 𝓝 (τ, t₀), ∀ B ∈ configurationSpace V g M, ∀ h ∈ gaugeGroup V,
    f z (gaugeTransform h B) = f z B
  term_eq : ∀ᶠ z : parameterSpace K × ℝ in 𝓝 (τ, t₀), ∀ B ∈ configurationSpace V g M,
    ∀ h ∈ gaugeGroup V, ∀ k, ∀ x ∈ V, P z.1 z.2 (gaugeTransform h B) k x =
      starTwo g (variation V (f z) (gaugeTransform h B)) k x
  differentiableAt {d : ℕ} {B : (Fin d → ℝ) → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    N.bundle.forms.IsSmoothFamily univ B → (∀ c, N.bundle.IsConnection (B c)) → ∀ y,
      DifferentiableAt ℝ (fun q : (Fin d → ℝ) × parameterSpace K × ℝ =>
        (S q.2).toFun (B q.1) y) (0, τ, t₀)
  time_eq : ∀ᶠ z : Λ × ℝ in 𝓝 (e τ, t₀), ∀ y y', θ z.1 (c (z.2, y)) = θ z.1 (c (z.2, y'))
  familyTerm_eq : ∀ᶠ z : Λ × ℝ in 𝓝 (e τ, t₀), ∀ a, F.IsConnection a → ∀ y,
    Q.term z.1 a (c (z.2, y)) = formMap 1 (U (z.2, y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (headForm 3 ℍ[ℝ]
      ((S (e.symm z.1, θ z.1 (c (z.2, y)))).toFun
        (timeSlice (fun p => formMap 1 (U p).symm (a (c p)) + b p) z.2) y))

/-- The family `Q` of metrics and perturbations over the orbifold of the cobordism at the parameter
`τ` is the family of cobordisms near this parameter.  At almost every point the pieces move along
with the functions `θ`, which are the times over the orbifold, or the metric does not depend on the
time; and at each time there are no perturbations, or the slices do not change. -/
structure IsFamilyReading : Prop where
  isTrivialisation : IsTrivialisation K W χ τ
  metric_translate {t : ℝ} {x : ℍ[ℝ]} : x ∈ W τ t → ∀ᶠ v : parameterSpace K in 𝓝 0,
    G (τ + v) (t + displacement χ v x) x = G τ t x
  time_eq (x : X) : θ (e τ) x = (r x).1
  contMDiff : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ fun z : Λ × Cover I X => θ z.1 (proj z.2)
  metric_eq_one (x : X) : (Q.metric (e τ)).toFun x = 1
  isClock : ∀ᶠ l in 𝓝 (e τ), T.IsClock (fun x => (r x).1) (θ l) (Q.metric l) univ
  ae_moves_or_static : ∀ᵐ x ∂T.volume,
    (∀ᶠ z : parameterSpace K × X in 𝓝 (τ, x), θ (e z.1) z.2 =
        (r z.2).1 + displacement χ (z.1 - τ : parameterSpace K) (r z.2).2 ∧
          ∀ i, χ i (r z.2).2 = χ i (r x).2) ∨
      ∃ g : Gram, ∀ᶠ y in 𝓝 x, (r y).2 ∈ W τ (r y).1 →
        G τ (r y).1 (r y).2 = productGram (g (r y).2)
  isStaticTerm (t₀ : ℝ) :
    ((∀ᶠ z : parameterSpace K × ℝ in 𝓝 (τ, t₀), ∀ B k, ∀ x ∈ W z.1 z.2, P z.1 z.2 B k x = 0) ∧
      ∀ᶠ z : Λ × ℝ in 𝓝 (e τ, t₀), ∀ a, F.IsConnection a → ∀ x, (r x).1 = z.2 →
        Q.term z.1 a x = 0) ∨
    ∃ (N : SliceDatum (𝓡 3)) (V : Set ℍ[ℝ]) (g : Gram) (M : Form) (R' : Gram) (ρ : N.Slice → ℍ[ℝ])
      (c : OpenPartialHomeomorph (ℝ × N.Slice) X) (u : ℝ × N.Slice → ℍ[ℝ])
      (U : ℝ × N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : ℝ × N.Slice → FormSpace)
      (f : parameterSpace K × ℝ → Form → ℝ) (S : parameterSpace K × ℝ → SliceTerm N.bundle),
      IsStaticSlab F r t₀ N V g M R' ρ c u U b ∧
        IsStaticTerm W P τ e Q θ t₀ V g M R' ρ c U b f S

end FurtherProofs.Orbifold
