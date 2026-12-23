/-
Surgery on disjoint null claspers of any shape, by null Y-graphs.
-/
import Canon.Lemmas.FurtherNotions.NullFission.AlternatingSum
import Canon.Lemmas.FurtherNotions.NullFission.Proofs.Fission

/-!
# Surgery on null claspers of any shape

Disjoint null claspers of any shape split into disjoint null Y-graphs, and simultaneous surgery on
some of the claspers is surgery on the Y-graphs into which they split.  So a function of the knots
in integral homology spheres which vanishes on the alternating sums of `n` disjoint null Y-graphs
also vanishes on those of `n` disjoint null claspers.

## Main results

* `FurtherNotions.NullFission.exists_yGraphs`: the groups of Y-graphs.
* `FurtherNotions.NullFission.sum_eq_zero_of_isNullClasper`: the alternating sum.
-/

open Clasper FurtherTheory.NullMove
open scoped Manifold ContDiff

namespace FurtherNotions.NullFission

variable {Y : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) Y.carrier 1} {n : ℕ}
  {G : Fin n → GraphClasper Y.orientation K.carrier}

/-- **Groups of null Y-graphs.**  Disjoint null claspers of any shape for a knot with connected
complement give disjoint null Y-graphs, in one group for each clasper, such that simultaneous
surgery on some of the claspers is surgery on the Y-graphs in their groups. -/
theorem exists_yGraphs [PathConnectedSpace K.complement] (hG : ∀ i, (G i).IsNullClasper K)
    (hd : Pairwise fun i j => Disjoint (G i).carrier (G j).carrier) :
    ∃ (m : ℕ) (C : Fin m → GraphClasper Y.orientation K.carrier) (A : Fin n → Finset (Fin m)),
      (∀ k, (C k).IsYGraph ∧ (C k).IsNullClasper K) ∧
      (Pairwise fun k l => Disjoint (C k).carrier (C l).carrier) ∧ (∀ i, (A i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ (I : Finset (Fin n)) {P : Type} [TopologicalSpace P] [T2Space P]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
        {oP : Manifold.Orientation (𝓡 3) P} {L : Knot.Link (𝓡 3) P 1},
        IsNullSurgeryResult K G I oP L → IsNullSurgeryResult K C (I.biUnion A) oP L := by
  obtain ⟨U, κ, hκ, hU, hK⟩ := exists_systems (G := G) (I := Finset.univ)
    (fun i _ j _ hij => hd hij) fun i _ => disjoint_carrier (hG i).1.1
  choose S W θ h using fun i => exists_isNullFission (hG i) (hκ ⟨i, Finset.mem_univ i⟩)
  have : ∀ i, Nonempty (Fin (G i).numNodes) := fun i => ⟨⟨0, (hG i).2.1⟩⟩
  exact exists_yGraphs_of_isNullFission (fun i => hκ ⟨i, Finset.mem_univ i⟩)
    (fun i j hij => hU fun h => hij (Subtype.mk.inj h)) (fun i => hK _) h

/-- **Null claspers of any shape.**  A function of the knots in integral homology spheres which
vanishes on the alternating sums of `n` disjoint null Y-graphs vanishes on those of `n` disjoint
null claspers. -/
theorem sum_eq_zero_of_isNullClasper {V : Type*} [AddCommGroup V] {f : NullClaspers.SpherePair → V}
    (hf : NullClaspers.VanishesOnYGraphs n f)
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier) (hG : ∀ i, (G i).IsNullClasper K)
    (hd : Pairwise fun i j => Disjoint (G i).carrier (G j).carrier)
    {P : Finset (Fin n) → {M : BordismB.ClosedOrientedManifold 3 //
      Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier}}
    {L : ∀ I, Knot.Link (𝓡 3) (P I).1.carrier 1}
    (hL : ∀ I, IsNullSurgeryResult K G I (P I).1.orientation (L I)) :
    ∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • f ⟨P I, L I⟩ = 0 := by
  have := hY.2.2.2.2.1
  have : LocallyPathConnectedSpace Y.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y.carrier
  have : PathConnectedSpace Y.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨T⟩ := K.nonempty_tube_of_compactSpace Y.orientation
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  obtain ⟨m, C, A, hC, hdC, hA, hdA, h⟩ := exists_yGraphs hG hd
  exact hf.sum_biUnion_eq_zero hY hC hdC hA hdA fun I => h I (hL I)

end FurtherNotions.NullFission
