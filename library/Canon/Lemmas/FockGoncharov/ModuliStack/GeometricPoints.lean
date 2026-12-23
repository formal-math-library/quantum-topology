/-
Dense subsets of the geometric points of a functor on algebras.
-/
import Canon.Lemmas.ComplementaryLemmas.GeometricSpace.Points
import Mathlib.Topology.Bases

/-!
# Dense sets of geometric points

## Main results

* `ComplementaryLemmas.GeometricSpace.dense_geometricSet_iff`: a subfunctor is dense exactly when it meets
  every open subfunctor that has a point over a field.
-/

open CategoryTheory TopologicalSpace AlgebraicGeometry.FunctorOfPoints

universe t v u

namespace ComplementaryLemmas.GeometricSpace

variable {R : Type u} [CommRing R] {X : CommAlgCat.{v} R ⥤ Type t}

/-- The open subfunctors give a basis of the topology on the geometric points. -/
theorem isTopologicalBasis_geometricSet :
    IsTopologicalBasis {S : Set (GeometricPoint X) | ∃ U, IsOpenSub U ∧ S = geometricSet U} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => isOpen_generateFrom_of_mem h)
    fun P S hP hS => ?_
  obtain ⟨T, hT, rfl⟩ := isInducing_toSpace.isOpen_iff.1 hS
  rw [← geometricSet_subOf] at hP ⊢
  exact ⟨_, ⟨_, isOpenSub_subOf hT, rfl⟩, hP, subset_rfl⟩

/-- A subfunctor is **dense** exactly when it meets every open subfunctor that has a point over a
field. -/
theorem dense_geometricSet_iff {V : Subfunctor X} : Dense (geometricSet V) ↔
    ∀ U : Subfunctor X, IsOpenSub U → (∃ q : FieldPoint X, q.2 ∈ U.obj q.1.1) →
      ∃ q : FieldPoint X, q.2 ∈ U.obj q.1.1 ∧ q.2 ∈ V.obj q.1.1 := by
  rw [isTopologicalBasis_geometricSet.dense_iff]
  constructor
  · rintro h U hU ⟨q, hq⟩
    obtain ⟨_, hP, q', rfl, hq'⟩ := h _ ⟨U, hU, rfl⟩ ⟨_, q, rfl, hq⟩
    exact ⟨q', (mk_mem_geometricSet_iff hU q').1 hP, hq'⟩
  · rintro h _ ⟨U, hU, rfl⟩ ⟨_, q, rfl, hq⟩
    obtain ⟨q', hq', hV⟩ := h U hU ⟨q, hq⟩
    exact ⟨_, ⟨q', rfl, hq'⟩, q', rfl, hV⟩

end ComplementaryLemmas.GeometricSpace
