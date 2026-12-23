/-
Disjoint unions and reverses of cellular maps.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.TopCells

/-!
# Disjoint unions and reverses of cellular maps

The chain of the disjoint union of two cellular maps is the sum of their chains, and the chain of
a cellular map changes its sign with the orientation of the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace FurtherTheorems.StableTheory

namespace CellularMap

variable {X : Type} [TopologicalSpace X] {m : ℕ} {M N : ClosedOrientedManifold m}
  {f : C(M.carrier, X)} {g : C(N.carrier, X)}

open Classical in
/-- The disjoint union of two cellular maps. -/
def sum (D : CellularMap M f) (E : CellularMap N g) :
    CellularMap (M.sum N) (sumMap f g) where
  cells := D.cells ∪ E.cells
  isFaceClosed := fun τ hτ j φ hφ => (Finset.mem_union.1 hτ).elim
    (fun h => Finset.mem_union_left _ (D.isFaceClosed τ h j φ hφ))
    fun h => Finset.mem_union_right _ (E.isFaceClosed τ h j φ hφ)
  dim_le := fun τ hτ => (Finset.mem_union.1 hτ).elim (D.dim_le τ) (E.dim_le τ)
  map := ⟨Sum.elim D.map E.map, D.map.continuous.sumElim E.map.continuous⟩
  exists_coord := by
    rintro (x | x)
    · obtain ⟨τ, hτ, h⟩ := D.exists_coord x
      exact ⟨τ, Finset.mem_union_left _ hτ, h⟩
    · obtain ⟨τ, hτ, h⟩ := E.exists_coord x
      exact ⟨τ, Finset.mem_union_right _ hτ, h⟩
  ι := D.ι ⊕ E.ι
  fintype := inferInstance
  label := Sum.elim D.label E.label
  label_mem := by
    rintro (i | i)
    · exact Finset.mem_union_left _ (D.label_mem i)
    · exact Finset.mem_union_right _ (E.label_mem i)
  sign := Sum.elim D.sign E.sign
  tube := Sum.elim (fun i w => Sum.inl (D.tube i w)) fun i w => Sum.inr (E.tube i w)
  isLocalDiffeomorphAt_tube := by
    rintro (i | i) w hw
    · exact isLocalDiffeomorphAt_inl_comp_iff.2 (D.isLocalDiffeomorphAt_tube i w hw)
    · exact isLocalDiffeomorphAt_inr_comp_iff.2 (E.isLocalDiffeomorphAt_tube i w hw)
  preservesAt_tube := by
    rintro (i | i) w hw
    · have h := (Manifold.Orientation.preservesAt_inl_comp_iff
        (if D.sign i = 1 then M.orientation else -M.orientation)
        (if D.sign i = 1 then N.orientation else -N.orientation) (cubeOrientation m) (D.tube i) w).2
        (D.preservesAt_tube i w hw)
      show (cubeOrientation m).PreservesAt
        (if D.sign i = 1 then (M.sum N).orientation else -(M.sum N).orientation)
        (Sum.inl ∘ D.tube i) w
      split_ifs at h ⊢ with hs
      · exact h
      · exact (Manifold.Orientation.neg_sum M.orientation N.orientation).symm ▸ h
    · have h := (Manifold.Orientation.preservesAt_inr_comp_iff
        (if E.sign i = 1 then M.orientation else -M.orientation)
        (if E.sign i = 1 then N.orientation else -N.orientation) (cubeOrientation m) (E.tube i) w).2
        (E.preservesAt_tube i w hw)
      show (cubeOrientation m).PreservesAt
        (if E.sign i = 1 then (M.sum N).orientation else -(M.sum N).orientation)
        (Sum.inr ∘ E.tube i) w
      split_ifs at h ⊢ with hs
      · exact h
      · exact (Manifold.Orientation.neg_sum M.orientation N.orientation).symm ▸ h
  eq_of_tube_eq := by
    rintro (i | i) (j | j) w w' hw hw' h
    · exact congrArg Sum.inl (D.eq_of_tube_eq i j w w' hw hw' (Sum.inl_injective h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (E.eq_of_tube_eq i j w w' hw hw' (Sum.inr_injective h))
  map_tube := by
    rintro (i | i) w hw
    · exact D.map_tube i w hw
    · exact E.map_tube i w hw
  exists_tube := by
    rintro (x | x) τ h
    · obtain ⟨i, hi⟩ := D.exists_tube x τ h
      exact ⟨Sum.inl i, congrArg Sum.inl hi⟩
    · obtain ⟨i, hi⟩ := E.exists_tube x τ h
      exact ⟨Sum.inr i, congrArg Sum.inr hi⟩

/-- The chain of a disjoint union is the sum of the chains. -/
theorem chain_sum (D : CellularMap M f) (E : CellularMap N g) :
    (D.sum E).chain = D.chain + E.chain :=
  Fintype.sum_sum_type _

/-- A cellular map on the manifold with the opposite orientation. -/
def reverse (D : CellularMap M f) : CellularMap M.reverse f where
  __ := D
  sign i := -D.sign i
  preservesAt_tube i w hw := by
    have h := D.preservesAt_tube i w hw
    show (cubeOrientation m).PreservesAt
      (if -D.sign i = 1 then -M.orientation else - -M.orientation) _ w
    rcases Int.units_eq_one_or (D.sign i) with hs | hs
    · rw [if_pos hs] at h
      rwa [if_neg (by rw [hs]; decide), Manifold.Orientation.neg_neg]
    · rw [if_neg (by rw [hs]; decide)] at h
      rwa [if_pos (by rw [hs]; decide)]

/-- The chain changes its sign with the orientation of the manifold. -/
theorem chain_reverse (D : CellularMap M f) : D.reverse.chain = -D.chain := by
  have h : ∀ i, Finsupp.single (SingularSimplex.ofMap (D.label i)) ((-D.sign i : ℤˣ) : ℤ) =
      -Finsupp.single (SingularSimplex.ofMap (D.label i)) ((D.sign i : ℤˣ) : ℤ) := fun i => by
    rw [Units.val_neg, Finsupp.single_neg]
  exact (Finset.sum_congr rfl fun i _ => h i).trans (Finset.sum_neg_distrib _)

end CellularMap

end FurtherTheorems.StableTheory
