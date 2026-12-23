import Canon.Jacobi.TreeMap
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TreeValues

/-!
# Values of the map from tree diagrams to the free Lie algebra

The class of a tree goes to its tree tensor and the class of any other diagram to zero. The
chord between the colours `i` and `j` goes to `a_i ⊗ a_j + a_j ⊗ a_i`, the tripod whose legs
have the colours `a, b, c` in the cyclic order of its vertex to
`-(a_a ⊗ ⁅a_b, a_c⁆ + a_b ⊗ ⁅a_c, a_a⁆ + a_c ⊗ ⁅a_a, a_b⁆)`. The span of the diagrams with a
cycle lies in the kernel, so two elements that differ by diagrams with a cycle have the same
value.
-/

namespace Jacobi

open SmallDiagram TangleDiagram TangleSpace TensorProduct

variable (k : Type*) [CommRing k] (m : ℕ)

/-- The class of a tree goes to its tree tensor. -/
theorem treeMap_of_isTree {D : TangleDiagram (Fin m)} (h : D.IsTree) :
    treeMap k m (of k _ D) = D.treeTensor k := by
  rw [treeMap, lift_of, if_pos h]

/-- The class of a diagram that is not a tree goes to zero. -/
theorem treeMap_of_not_isTree {D : TangleDiagram (Fin m)} (h : ¬ D.IsTree) :
    treeMap k m (of k _ D) = 0 := by
  rw [treeMap, lift_of, if_neg h]

/-- The class of a diagram with a cycle goes to zero. -/
theorem treeMap_of_hasCycle {D : TangleDiagram (Fin m)} (h : D.graph.HasCycle) :
    treeMap k m (of k _ D) = 0 :=
  treeMap_of_not_isTree k m fun hD => hD.2 h

/-- The chord between the colours `i` and `j` goes to `a_i ⊗ a_j + a_j ⊗ a_i`. -/
theorem treeMap_strandChord (i j : Fin m) :
    treeMap k m (of k _ (strandChord i j)) =
      Finsupp.single i (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k j +
        Finsupp.single j (1 : k) ⊗ₜ[k] FreeLieAlgebra.of k i := by
  rw [treeMap_of_isTree k m (strandChord_isTree i j), strandChord_treeTensor]

/-- The tripod whose legs in the slots `0, 1, 2` of its vertex have the colours `a, b, c` goes to
`-(a_a ⊗ ⁅a_b, a_c⁆ + a_b ⊗ ⁅a_c, a_a⁆ + a_c ⊗ ⁅a_a, a_b⁆)`. -/
theorem treeMap_strandTripod (a b c : Fin m) :
    treeMap k m (of k _ (strandTripod a b c)) =
      -(Finsupp.single a (1 : k) ⊗ₜ[k] ⁅FreeLieAlgebra.of k b, FreeLieAlgebra.of k c⁆ +
        Finsupp.single b (1 : k) ⊗ₜ[k] ⁅FreeLieAlgebra.of k c, FreeLieAlgebra.of k a⁆ +
          Finsupp.single c (1 : k) ⊗ₜ[k] ⁅FreeLieAlgebra.of k a, FreeLieAlgebra.of k b⁆) := by
  rw [treeMap_of_isTree k m (strandTripod_isTree a b c), strandTripod_treeTensor,
    ← lie_skew (FreeLieAlgebra.of k c) (FreeLieAlgebra.of k b),
    ← lie_skew (FreeLieAlgebra.of k a) (FreeLieAlgebra.of k c),
    ← lie_skew (FreeLieAlgebra.of k b) (FreeLieAlgebra.of k a), tmul_neg, tmul_neg, tmul_neg]
  abel

/-- The span of the classes of the diagrams with a cycle lies in the kernel. -/
theorem cyclePart_le_ker_treeMap :
    cyclePart k (fun _ : Fin m => SiteKind.asterisk) ≤ LinearMap.ker (treeMap k m) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hD, rfl⟩
  exact treeMap_of_hasCycle k m hD

/-- Two elements that differ by a combination of diagrams with a cycle have the same value. -/
theorem treeMap_eq_of_sub_mem_cyclePart {x y : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (h : x - y ∈ cyclePart k (fun _ : Fin m => SiteKind.asterisk)) :
    treeMap k m x = treeMap k m y := by
  have h1 := cyclePart_le_ker_treeMap k m h
  rw [LinearMap.mem_ker, map_sub] at h1
  exact sub_eq_zero.mp h1

end Jacobi
