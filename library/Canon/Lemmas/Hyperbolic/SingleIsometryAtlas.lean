/-
Hyperbolic manifolds have atlases in which each change of charts is one isometry.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Geometry.GX.SingleTransitions
import Canon.Lemmas.Hyperbolic.BallGeometry
import Canon.Lemmas.Hyperbolic.HalfSpaceGeodesic
import Canon.Lemmas.Hyperbolic.HyperbolicSpace
import Canon.Lemmas.Hyperbolic.IsometryExtension

/-!
# Changes of charts of hyperbolic manifolds

The charts of a hyperbolic structure differ by an isometry of hyperbolic space near each point of
their overlap. Restricted to smaller domains they differ by one isometry on the whole overlap, so
that the changes of charts are elements of the group of isometries.

* `Hyperbolic.nonempty_hyperbolicStructure_iff_exists_atlas`: **hyperbolic structures on a
  3-manifold by changes of charts in the group of isometries.**
* `Hyperbolic.HyperbolicStructure.exists_restr_forall_eq`: the charts of a given structure.
* `Hyperbolic.ManifoldStructure.exists_subset_atlas_forall_eq`: the same in every dimension.
-/

open Set Topology Metric

namespace Hyperbolic

/-- The balls of the upper half-space are connected or empty. -/
theorem HalfSpaceModel.isPreconnected_ball {n : ℕ} (x : HalfSpaceModel n) (r : ℝ) :
    IsPreconnected (ball x r) := by
  refine isPreconnected_of_forall x fun y hy => ?_
  obtain ⟨γ, hγ⟩ := exists_path_eVariationOn_eq x y
  refine ⟨range γ, ?_, ⟨0, γ.source⟩, ⟨1, γ.target⟩, isPreconnected_range γ.continuous⟩
  rintro _ ⟨t, rfl⟩
  have h := eVariationOn.edist_le γ (mem_univ t) (mem_univ 0)
  rw [hγ, γ.source, edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
  exact h.trans_lt (mem_ball'.1 hy)

/-- The balls of hyperbolic space of every dimension are connected or empty. -/
theorem Space.isPreconnected_ball {d : ℕ} (x : Space d) (r : ℝ) : IsPreconnected (ball x r) := by
  cases d with
  | zero => exact (subsingleton_of_subsingleton (α := Space 0)).isPreconnected
  | succ n => exact HalfSpaceModel.isPreconnected_ball x r

variable {X : Type*} [TopologicalSpace X]

/-- The charts of a hyperbolic structure on a 3-manifold can be restricted to smaller domains, which
still cover the manifold, such that any two of them differ by one isometry of hyperbolic space on
their whole overlap. -/
theorem HyperbolicStructure.exists_restr_forall_eq (S : HyperbolicStructure X) :
    ∃ B : Set (OpenPartialHomeomorph X UpperHalfSpace), (∀ x, ∃ φ ∈ B, x ∈ φ.source) ∧
      (∀ φ ∈ B, ∃ ψ ∈ S.atlas, ∃ U, IsOpen U ∧ φ = ψ.restr U) ∧
      ∀ φ ∈ B, ∀ ψ ∈ B, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        ∀ y ∈ φ.source ∩ ψ.source, ψ y = g (φ y) := by
  have := S.t2Space
  have : IsIsometricSMul (UpperHalfSpace ≃ᵢ UpperHalfSpace) UpperHalfSpace := ⟨fun g => g.isometry⟩
  exact GX.IsAtlas.exists_restr_forall_smul (G := UpperHalfSpace ≃ᵢ UpperHalfSpace)
    UpperHalfSpace.isPreconnected_ball
    (fun g U hU hne h => UpperHalfSpace.isometryEquiv_eq_of_eqOn hU hne h)
    ⟨S.exists_mem_atlas, S.compatible⟩

/-- **Hyperbolic structures by changes of charts in the group of isometries**: a space has a
hyperbolic structure exactly if it is Hausdorff with a countable basis and is covered by charts in
hyperbolic 3-space any two of which differ, on their whole overlap, by an element of the group of
isometries. -/
theorem nonempty_hyperbolicStructure_iff_exists_atlas :
    Nonempty (HyperbolicStructure X) ↔ T2Space X ∧ SecondCountableTopology X ∧
      ∃ A : Set (OpenPartialHomeomorph X UpperHalfSpace), (∀ x, ∃ φ ∈ A, x ∈ φ.source) ∧
        ∀ φ ∈ A, ∀ ψ ∈ A, ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace,
          ∀ y ∈ φ.source ∩ ψ.source, ψ y = g (φ y) := by
  refine ⟨fun ⟨S⟩ => ?_, fun ⟨h, h', A, hA, hA'⟩ => ⟨⟨h, h', A, hA, fun φ hφ ψ hψ x hx => ?_⟩⟩⟩
  · obtain ⟨B, hB, -, hB'⟩ := S.exists_restr_forall_eq
    exact ⟨S.t2Space, S.secondCountableTopology, B, hB, hB'⟩
  · obtain ⟨g, hg⟩ := hA' φ hφ ψ hψ
    exact ⟨g, Filter.eventually_of_mem
      ((φ.open_source.inter ψ.open_source).mem_nhds hx) hg⟩

/-- **Changes of charts by one isometry in every dimension**: the charts of a hyperbolic manifold
include an atlas any two charts of which differ, on their whole overlap, by an element of the group
of isometries of hyperbolic space. -/
theorem ManifoldStructure.exists_subset_atlas_forall_eq {d : ℕ} (S : ManifoldStructure d X) :
    ∃ B ⊆ S.atlas, (∀ x, ∃ φ ∈ B, x ∈ φ.source) ∧ ∀ φ ∈ B, ∀ ψ ∈ B,
      ∃ g : Space d ≃ᵢ Space d, ∀ y ∈ φ.source ∩ ψ.source, ψ y = g (φ y) := by
  have := S.t2Space
  have : IsIsometricSMul (Space d ≃ᵢ Space d) (Space d) := ⟨fun g => g.isometry⟩
  obtain ⟨B, hB, hBS, hB'⟩ := GX.IsAtlas.exists_restr_forall_smul (G := Space d ≃ᵢ Space d)
    Space.isPreconnected_ball (fun g U hU hne h => Space.eq_of_eqOn_of_isOpen g 1 hU hne h)
    ⟨S.exists_mem_atlas, S.compatible⟩
  refine ⟨B, fun φ hφ => ?_, hB, hB'⟩
  obtain ⟨ψ, hψ, U, hU, rfl⟩ := hBS φ hφ
  refine S.maximal _ fun χ hχ x hx => S.compatible χ hχ ψ hψ x ⟨hx.2, ?_⟩
  exact (ψ.restr_source' U hU ▸ hx.1).1

end Hyperbolic
