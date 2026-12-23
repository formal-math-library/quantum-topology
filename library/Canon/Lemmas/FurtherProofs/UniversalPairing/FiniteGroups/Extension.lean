/-
Manifolds with the same flat bundles kill the same loops of their common boundary.
-/
import Canon.Lemmas.FiniteGauge.HolonomyExists
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Complexity
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Extension of bundles from the common boundary

The mass of the flat bundles on an `S`-manifold with a given restriction to `S` is non-zero
exactly when such a bundle exists.  So two `S`-manifolds with the same masses for all finite
groups have the same extensible bundles.  A loop of `S` which is contractible in one of them is
then trivial in every residually finite group to which the group of the other one maps.

## Main results

* `UniversalPairing.boundaryMass_ne_zero_iff`: when the mass is non-zero.
* `UniversalPairing.apply_map_eq_one_of_boundaryMass_eq`: contractible loops and residually finite
  groups.
-/

open Function Set BordismB FiniteGauge FieldTheoryResults.UniversalPairing

open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- The mass of the bundles with a given restriction to `S` is non-zero exactly when there is
one. -/
theorem boundaryMass_ne_zero_iff (G : Type) [Group G] [Finite G] (A : SigmaManifold S)
    (τ : PathTransport S.carrier G) :
    boundaryMass G A τ ≠ 0 ↔
      ∃ ρ : PathTransport A.carrier G, ρ.comap (boundaryInclusion A) = τ := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  set C : Set (PathTransport A.carrier G) := {ρ | ρ.comap (boundaryInclusion A) = τ} with hC
  have hfin : Finite (Quotient (gaugeSetoid (range (boundaryInclusion A)) C)) :=
    finite_quotient_gaugeSetoid
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (m + 1)) A.carrier)
      (boundaryInclusion A) τ C fun _ h => h
  let := Fintype.ofFinite (Quotient (gaugeSetoid (range (boundaryInclusion A)) C))
  have hpos : ∀ c : Quotient (gaugeSetoid (range (boundaryInclusion A)) C),
      (0 : ℝ) < Nat.card {k : A.carrier → G //
        (∀ x ∈ range (boundaryInclusion A), k x = 1) ∧ c.out.1.gauge k = c.out.1} := fun c => by
    have := finite_gauge_stabilizer (G := G) (range (boundaryInclusion A)) c.out.1
    have : Nonempty {k : A.carrier → G //
        (∀ x ∈ range (boundaryInclusion A), k x = 1) ∧ c.out.1.gauge k = c.out.1} :=
      ⟨⟨fun _ => 1, fun _ _ => rfl, c.out.1.gauge_one⟩⟩
    exact Nat.cast_pos.2 Nat.card_pos
  rw [boundaryMass, bundleIntegral, finsum_eq_sum_of_fintype]
  constructor
  · intro h
    by_contra hne
    have : IsEmpty (Quotient (gaugeSetoid (range (boundaryInclusion A)) C)) :=
      ⟨fun c => hne ⟨c.out.1, c.out.2⟩⟩
    exact h (Finset.sum_of_isEmpty _)
  · rintro ⟨ρ, hρ⟩ h
    have h' := congrArg Complex.re h
    rw [Complex.re_sum, Complex.zero_re] at h'
    refine (Finset.sum_pos (fun c _ => ?_) ⟨Quotient.mk _ ⟨ρ, hρ⟩, Finset.mem_univ _⟩).ne' h'
    rw [Complex.div_natCast_re, Complex.one_re]
    exact one_div_pos.2 (hpos c)

/-- The holonomy of a pulled back path transport. -/
theorem holonomyHom_comap {X Y : Type} {G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] (ρ : PathTransport Y G) (f : C(X, Y)) (x : X) (c : FundamentalGroup X x) :
    (ρ.comap f).holonomyHom x c = ρ.holonomyHom (f x) (FundamentalGroup.map f x c) := by
  induction c using Quotient.inductionOn with
  | _ p => rfl

/-- **Bundles see the loops which a residually finite group sees.**  If the same bundles extend to
`A` and `B`, then a loop of `S` which is contractible in `A` is trivial in every residually finite
group to which the group of `B` maps. -/
theorem apply_map_eq_one_of_boundaryMass_eq {A B : SigmaManifold S}
    (h : ∀ (G : Type) [Group G] [Finite G], boundaryMass G A = boundaryMass G B) {p : S.carrier}
    {H : Type} [Group H] [Group.ResiduallyFinite H]
    (φ : FundamentalGroup B.carrier (boundaryInclusion B p) →* H) {l : FundamentalGroup S.carrier p}
    (hl : FundamentalGroup.map (boundaryInclusion A) p l = 1) :
    φ (FundamentalGroup.map (boundaryInclusion B) p l) = 1 := by
  by_contra hne
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hne
  obtain ⟨ρ, hρ⟩ := PathTransport.exists_holonomyHom_eq_of_point (boundaryInclusion B p)
    ((QuotientGroup.mk' N.toSubgroup).comp φ)
  obtain ⟨σ, hσ⟩ := (boundaryMass_ne_zero_iff _ A (ρ.comap (boundaryInclusion B))).1 <| by
    rw [h]
    exact (boundaryMass_ne_zero_iff _ B _).2 ⟨ρ, rfl⟩
  refine hN ((QuotientGroup.eq_one_iff _).1 ?_)
  have h1 := congrArg (fun τ : PathTransport S.carrier _ => τ.holonomyHom p l) hσ
  simp only [holonomyHom_comap, hl, map_one, hρ] at h1
  exact h1.symm

end UniversalPairing
