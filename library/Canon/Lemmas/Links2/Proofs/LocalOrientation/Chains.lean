/-
Chains that represent the orientation: the notions of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Port
import Canon.Lemmas.Port.Manifold.FundamentalCycle.Existence
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Canon.Published2.LocalOrientation.Chains

/-!
# Chains that represent the orientation: the notions of the proofs and the official ones

The proofs say with `Canon.HasLocalOrientationClass` that a singular chain of an oriented manifold
has the local orientation class at a point, and with `Canon.HasLocalClassesOn` that it has these
classes at all points of a subset and its boundary misses the subset.  Their orientations are given
by positive frames and their chains belong to Mathlib's singular chain complex.  Officially these
are `Published2.LocalOrientation.Represents` and `Published2.LocalOrientation.RepresentsAlong`.
The notions agree under the bijection of orientations and the isomorphism of chain groups.

## Main results

* `Published2.Links.LocalOrientation.hasLocalOrientationClass_iff`
* `Published2.Links.LocalOrientation.hasLocalClassesOn_iff`
* `Published2.Links.LocalOrientation.hasLocalOrientationClass_port_iff`,
  `Published2.Links.LocalOrientation.hasLocalClassesOn_port_iff`: the same for the second copy of
  these notions.
-/

open Module Set AlgebraicTopology Published2.LocalOrientation
open scoped Manifold

noncomputable section

namespace Published2.Links.LocalOrientation

/-- A chain is a boundary up to a chain missing `A` in the sense of the proofs exactly when it is
the sum of an official boundary and an official chain outside `A`. -/
theorem isNullAway_iff {X : Type} [TopologicalSpace X] {n : ℕ} {A : Set X} (z : singularChain X n) :
    Canon.IsNullAway A (otherChainEquiv X n z) ↔
      z ∈ LinearMap.range (singularChainBoundary X (n + 1)) ⊔ singularChainsIn X Aᶜ n := by
  constructor
  · rintro ⟨w, hw⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨(otherChainEquiv X _).symm w, rfl⟩,
      _, (otherChainEquiv_symm_mem_iff _).2 hw, ?_⟩
    rw [← otherChainEquiv_symm_boundary, map_sub, AddEquiv.symm_apply_apply, add_sub_cancel]
  · intro h
    obtain ⟨_, ⟨w, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 h
    refine ⟨otherChainEquiv X _ w, ?_⟩
    have e := otherChainEquiv_boundary w
    rw [← e, ← map_sub]
    refine (otherChainEquiv_mem_chainsWithin_iff _).2 ?_
    rwa [add_sub_cancel_left]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The local orientation classes agree**: a chain has the local orientation class at a point of
an oriented manifold, with or without boundary, exactly when it represents the local orientation
there officially. -/
theorem hasLocalOrientationClass_iff (o : Manifold.Orientation I M) {n : ℕ} (z : singularChain M n)
    (x : M) :
    Canon.HasLocalOrientationClass (Manifold.Orientation.otherEquiv o) x (otherChainEquiv M n z) ↔
      Represents o z x := by
  classical
  constructor
  · rintro ⟨σ, s, ⟨hn, v, hv, ⟨t₀, ht₀, hp⟩, hσ, hs⟩, hw⟩
    subst hn
    obtain ⟨b, hb, hbo⟩ : ∃ b : Basis (Fin (finrank ℝ E)) ℝ E, ⇑b = (fun k => v k.succ - v 0) ∧
        (if b.orientation = o.toFun x then (1 : ℤ) else -1) = s := by
      rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
        obtain ⟨b, hb, hbo⟩ := Manifold.exists_basis_of_isPositiveFrame h
      · exact ⟨b, hb, if_pos hbo⟩
      · exact ⟨b, hb, if_neg (hbo ▸ (Module.Ray.ne_neg_self (o.toFun x)).symm)⟩
    refine ⟨rfl, v, b, t₀, SingularSimplex.ofMap σ, fun i => congrFun hb i, ht₀, hp, fun t =>
      ⟨(Manifold.convexHull_range_subset_iff v _).1 hv t,
        (DFunLike.congr_fun (SingularSimplex.toMap_ofMap σ) t).trans (hσ t)⟩,
      (isNullAway_iff _).1 ?_⟩
    subst hbo
    rwa [map_sub, otherChainEquiv_single_ofMap]
  · rintro ⟨rfl, a, b, t₀, τ, hb, ht₀, hp, hτ, hz⟩
    have hframe : (fun k => a (Fin.succ k) - a 0) = (b : Fin (finrank ℝ E) → E) :=
      funext fun k => (hb k).symm
    have hz' := (isNullAway_iff _).2 hz
    rw [map_sub, ← SingularSimplex.ofMap_toMap τ, otherChainEquiv_single_ofMap] at hz'
    refine ⟨SingularSimplex.toMap τ, _, ⟨rfl, a, (Manifold.convexHull_range_subset_iff a _).2
      fun t => (hτ t).1, ⟨t₀, ht₀, hp⟩, fun t => (hτ t).2, ?_⟩, hz'⟩
    by_cases h : b.orientation = o.toFun x
    · exact Or.inl ⟨if_pos h, hframe ▸ (Canon.isPositiveFrame_basis_iff (E := E) _ b).2 h.symm⟩
    · have h' : o.toFun x = -b.orientation := (b.orientation_ne_iff_eq_neg _).1 (Ne.symm h)
      exact Or.inr ⟨if_neg h, hframe ▸ (Canon.isPositiveFrame_basis_iff (E := E) _ b).2
        ((congrArg _ h').trans (neg_neg b.orientation))⟩

/-- The same for the second copy of the notion of the proofs. -/
theorem hasLocalOrientationClass_port_iff (o : Manifold.Orientation I M) {n : ℕ}
    (z : singularChain M n) (x : M) :
    Port.HasLocalOrientationClass (PortOrientation.equiv I M o) x (otherChainEquiv M n z) ↔
      Represents o z x :=
  hasLocalOrientationClass_iff o z x

end

section

variable {m : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) 1 M]

/-- **The chains with the local orientation classes along a subset agree**: the boundary of a chain
of top degree misses the subset `A` and the chain has the local orientation class at all points of
`A` exactly when it represents the orientation along `A` officially. -/
theorem hasLocalClassesOn_iff (o : Manifold.Orientation (𝓡 (m + 1)) M) (A : Set M)
    (z : singularChain M (m + 1)) :
    Canon.HasLocalClassesOn (Manifold.Orientation.otherEquiv o) A (otherChainEquiv M (m + 1) z) ↔
      RepresentsAlong o A z := by
  refine Iff.trans (and_congr ?_ (forall₂_congr fun x _ => hasLocalOrientationClass_iff o z x))
    (and_iff_right finrank_euclideanSpace_fin.symm).symm
  rw [Canon.IsCycleAway, ← otherChainEquiv_d]
  exact otherChainEquiv_mem_chainsWithin_iff _

/-- The same for the second copy of the notion of the proofs. -/
theorem hasLocalClassesOn_port_iff (o : Manifold.Orientation (𝓡 (m + 1)) M) (A : Set M)
    (z : singularChain M (m + 1)) :
    Port.HasLocalClassesOn (PortOrientation.equiv (𝓡 (m + 1)) M o) A
      (otherChainEquiv M (m + 1) z) ↔ RepresentsAlong o A z :=
  hasLocalClassesOn_iff o A z

end

end Published2.Links.LocalOrientation
