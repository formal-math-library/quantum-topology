/-
Hyperbolic structures and the `(G, X)`-structures beneath them.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Lemmas.Geometry.GX.Atlas

/-!
# Hyperbolic structures on Hausdorff spaces with a countable basis

A hyperbolic structure of dimension `d` on `M` is a `(G, X)`-structure for hyperbolic space and
its group of isometries, on a space `M` that is Hausdorff and has a countable basis. This file
shows that hyperbolic space itself is such a space, that a hyperbolic structure is determined by
its charts, and that on such a space every `(G, X)`-structure for hyperbolic space, and so every
atlas whose changes of charts are isometries, gives a hyperbolic structure.

## Main definitions and results

* `Hyperbolic.Space.instSecondCountableTopology`: hyperbolic space has a countable basis.
* `Hyperbolic.ManifoldStructure.ofStructure`: the hyperbolic structure of a `(G, X)`-structure
  on a Hausdorff space with a countable basis.
* `Hyperbolic.ManifoldStructure.eq_of_atlas_subset_atlas`: two hyperbolic structures of which one
  contains the charts of the other are equal.
* `Hyperbolic.ManifoldStructure.existsUnique_subset_atlas_of_isAtlas`: an atlas whose changes of
  charts are isometries lies in exactly one hyperbolic structure.
-/

noncomputable section

namespace Hyperbolic

/-- The upper half-space has a countable basis, as a subset of `ℝⁿ⁺¹`. -/
instance HalfSpaceModel.instSecondCountableTopology (n : ℕ) :
    SecondCountableTopology (HalfSpaceModel n) :=
  inferInstanceAs (SecondCountableTopology
    {x : EuclideanSpace ℝ (Fin (n + 1)) // 0 < x (Fin.last n)})

/-- Hyperbolic space of every dimension has a countable basis. -/
instance Space.instSecondCountableTopology (d : ℕ) : SecondCountableTopology (Space d) := by
  cases d with
  | zero => exact inferInstanceAs (SecondCountableTopology Unit)
  | succ n => exact inferInstanceAs (SecondCountableTopology (HalfSpaceModel n))

namespace ManifoldStructure

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- The hyperbolic structure given by a `(G, X)`-structure, for hyperbolic space and its group of
isometries, on a Hausdorff space with a countable basis. -/
def ofStructure [T2Space M] [SecondCountableTopology M]
    (S : GX.Structure (Space d ≃ᵢ Space d) (Space d) M) : ManifoldStructure d M :=
  ⟨S, inferInstance, inferInstance⟩

/-- A hyperbolic structure is determined by its `(G, X)`-structure. -/
theorem toStructure_injective :
    Function.Injective (toStructure : ManifoldStructure d M → _) := by
  rintro ⟨S, _, _⟩ ⟨T, _, _⟩ h
  cases h
  rfl

/-- Two hyperbolic structures on `M` of which one contains the charts of the other are equal. -/
theorem eq_of_atlas_subset_atlas {S T : ManifoldStructure d M} (h : S.atlas ⊆ T.atlas) : S = T :=
  toStructure_injective (GX.Structure.eq_of_atlas_subset_atlas h)

/-- On a Hausdorff space with a countable basis, an atlas of charts in hyperbolic space whose
changes of charts are isometries lies in exactly one hyperbolic structure. -/
theorem existsUnique_subset_atlas_of_isAtlas [T2Space M] [SecondCountableTopology M]
    {A : Set (OpenPartialHomeomorph M (Space d))} (hA : GX.IsAtlas (Space d ≃ᵢ Space d) A) :
    ∃! S : ManifoldStructure d M, A ⊆ S.atlas := by
  obtain ⟨S, hS, hSu⟩ := GX.Structure.existsUnique_subset_atlas hA
  exact ⟨ofStructure S, hS, fun T hT => toStructure_injective (hSu T.toStructure hT)⟩

end ManifoldStructure

end Hyperbolic

end
