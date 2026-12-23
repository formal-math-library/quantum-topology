/-
Numbers of solutions modulo automorphisms on two equivalent bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.CarriedDatum
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitComparison

/-!
# Regular data on two equivalent bundles over orbifolds

Two four-dimensional orbifolds with ends have equivalent bundles, by a homeomorphism which is the
identity on the ends.  Each bundle has a regular metric and perturbation.  If the one metric is the
given one and the one perturbation begins late on the ends, then the numbers of solutions modulo
automorphisms are homotopic.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq_of_isEquivalence`: **the sum of the
  numbers of solutions is a boundary**.
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁] [T2Space M₁]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {T₁ : MetricFrame I₁ M₁ 4}
  {F₁ : QuaternionBundle T₁} {j : OpenPartialHomeomorph M₁ M} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set M₁} [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace M₁] [BorelSpace M₁] {κ : Type}
  {N : κ → ModTwoSlice} {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ}
  {W : F.Ends (fun k => (N k).datum) ε} {W₁ : F₁.Ends (fun k => (N k).datum) ε} {C : Set M} {R : ℝ}

/-- **Regular data on two equivalent bundles are homotopic**: the sum of their numbers of solutions
modulo automorphisms is a boundary. -/
theorem exists_orbitBoundary_eq_of_isEquivalence [Fintype κ] [SigmaCompactSpace M₁] {ν : ℕ}
    (hM : HasIndexStep ν I₁ M₁) (hν : 1 < ν) (hS : OrbifoldSpace.IsSharp I₁ M₁)
    (hS' : ∀ x, j x ∉ C → HasSignChart 4 I₁ x)
    (hW : ∀ U : Set M₁, IsClopen U → U.Nonempty → ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧
      (N k).datum.IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W₁.endAt k).map p ∈ U)
    (hC : ∀ x, j x ∈ C → F₁.HasOuterExtension x) (hI : ∀ x : M₁, ¬IsClopenOnStrata I₁ {x})
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k)) (hN : ∀ k, IsSlight (𝓡 3)
      (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    {P : Family F Unit} {P₁ : Family F₁ Unit} (hP : IsRegularDatum P W G C)
    (hP₁ : IsRegularDatum P₁ W₁ G (j ⁻¹' C)) (e : F₁.IsEquivalence F j U K)
    (hj : ∀ k t y, 0 < ε k * t → j ((W₁.endAt k).map (t, y)) = (W.endAt k).map (t, y))
    (hK : ∀ x ∈ K, W₁.time x ≤ 0) (hR : 0 < R) (hPR : P.IsWithin {x | R ≤ W.time x})
    (hP1 : P.metric () = 1) (hPl : W.IsLate (P.term ()) R) :
    ∃ f, ∀ s, (F.orbitNumber (W.symmetries G) (P.problem fun _ _ => ())
          {z | z.2 ∈ W.withOrbits G s} 1 : ZMod 2) +
        F₁.orbitNumber (W₁.symmetries G) (P₁.problem fun _ _ => ())
          {z | z.2 ∈ W₁.withOrbits G s} 1 = orbitBoundary G ε f s := by
  have hC₀ : IsClosed {x | R ≤ W.time x} :=
    isClosed_le continuous_const W.isEndSystem.contMDiff.continuous
  have ht (x : M₁) : max 0 (W.time (j x)) = max 0 (W₁.time x) := e.max_time_eq hj le_rfl le_rfl x
  have hKC (x : M₁) (hx : x ∈ K) : j x ∉ {x | R ≤ W.time x} := fun h =>
    (hR.trans_le h).not_ge ((le_max_right _ _).trans_eq ((ht x).trans (max_eq_left (hK x hx))))
  obtain ⟨f, hf⟩ := exists_orbitBoundary_eq hM hν hS hW (fun x hx => hC x hx) hI
    (fun x hx => hS' x hx) hG hN (hP.carry hPR e hC₀ hKC hj hK hR hP1 hPl) hP₁
  refine ⟨f, fun s => ?_⟩
  rw [← hf s, Family.orbitNumber_carry (fun k => (hG k).innerAutomorphisms_le) e hj hKC hC₀ hPR
    (fun x => by rw [hP1]; exact Matrix.PosDef.one) hP.mem_commutingData s]

end FurtherProofs.Orbifold.ModTwoSlice
