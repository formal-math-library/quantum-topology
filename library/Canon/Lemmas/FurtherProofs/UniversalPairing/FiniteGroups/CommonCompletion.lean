/-
Manifolds with the same flat bundles have fundamental groups with a common profinite completion.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.BundleCount
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Complexity

/-!
# The profinite completion relative to the boundary

Two connected `S`-manifolds with the same masses of flat bundles, for all finite groups and all
restrictions to `S`, have fundamental groups with a common profinite completion, in which the
peripheral homomorphisms of every component of `S` are conjugate.

## Main results

* `UniversalPairing.boundaryMass_mul_card`: masses of flat bundles as numbers of extensions.
* `UniversalPairing.exists_isCompletionMap_of_boundaryMass_eq`: the common completion.
-/

open Function Set BordismB FiniteGauge FieldTheoryResults.UniversalPairing

open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- The fundamental group of a connected `S`-manifold is finitely generated. -/
theorem fg_fundamentalGroup (A : SigmaManifold S) [ConnectedSpace A.carrier] (a : A.carrier) :
    Group.FG (FundamentalGroup A.carrier a) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) A.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners
    (𝓡∂ (m + 1)) A.carrier).fundamentalGroup_fg a

/-- The mass of the flat bundles with a given restriction to the boundary is the number of the
extensions of its holonomies, divided by the order of the group. -/
theorem boundaryMass_mul_card [Nonempty S.carrier] (G : Type) [Group G] (A : SigmaManifold S)
    [ConnectedSpace A.carrier] {a : A.carrier}
    (g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)))
    (τ : PathTransport S.carrier G) :
    boundaryMass G A τ * Nat.card G =
      Nat.card (Extensions (fun c => peripheral (boundaryInclusion A) (g c))
        fun c => τ.holonomyHom (Quotient.out c)) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hone : boundaryMass G A τ = ∑ᶠ _ : Quotient (gaugeSetoid (range (boundaryInclusion A))
      {ρ : PathTransport A.carrier G | ρ.comap (boundaryInclusion A) = τ}), (1 : ℂ) :=
    finsum_congr fun c => by
      rw [card_stabilizer_eq_one c.out.1 (range_nonempty _), Nat.cast_one, div_one]
  rw [card_extensions_eq (boundaryInclusion A) g τ (fun c => Quotient.out_eq c)
    A.isBoundary_boundaryMap.2.1.injective, Nat.cast_mul, hone, finsum_one_eq_natCard]

/-- **Manifolds with the same flat bundles have fundamental groups with a common profinite
completion.**  The peripheral homomorphisms of each component of the boundary are conjugate there,
for any choice of the arcs. -/
theorem exists_isCompletionMap_of_boundaryMass_eq [Nonempty S.carrier] {A B : SigmaManifold S}
    [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    (h : ∀ (G : Type) [Group G] [Finite G], boundaryMass G A = boundaryMass G B) {a : A.carrier}
    {b : B.carrier}
    (g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)))
    (d : ∀ c : ConnectedComponents S.carrier, Path b (boundaryInclusion B (Quotient.out c))) :
    ∃ (j : FundamentalGroup B.carrier b →* permLimit (FundamentalGroup A.carrier a))
      (q : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier a)),
      IsCompletionMap j ∧ ∀ c l, j (peripheral (boundaryInclusion B) (d c) l) =
        q c * toPermLimit _ (peripheral (boundaryInclusion A) (g c) l) * (q c)⁻¹ := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  have : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
  have := fg_fundamentalGroup A a
  have := fg_fundamentalGroup B b
  refine exists_isCompletionMap fun G _ _ σ => ?_
  obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_holonomyHom_eq
    (fun c : ConnectedComponents S.carrier => Quotient.out c) (fun c => Quotient.out_eq c) σ
  obtain rfl : (fun c => τ.holonomyHom (Quotient.out c)) = σ := funext hτ
  have key := boundaryMass_mul_card G A g τ
  rw [h, boundaryMass_mul_card G B d τ] at key
  exact (Nat.cast_injective key).symm

end UniversalPairing
