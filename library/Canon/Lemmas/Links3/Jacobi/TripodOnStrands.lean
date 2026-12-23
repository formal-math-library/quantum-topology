import Canon.Lemmas.Algebra.Lie.TensorBracket
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Jacobi.VertexFree

/-!
# Diagrams that survive when the diagrams with a cycle are set to zero

The class of a tripod with its feet on three different strands is no combination of diagrams with a
cycle, over a field of characteristic zero, and neither is the class of a chord diagram, over any
non-trivial ring.
-/

noncomputable section

namespace Published3

open Jacobi Jacobi.TangleSpace Jacobi.SmallDiagram

/-- The class of a diagram without trivalent vertices is no combination of classes of diagrams with
a cycle. -/
theorem of_notMem_cyclePart_of_isEmpty {k : Type*} [CommRing k] [Nontrivial k] {S : Type}
    (κ : S → SiteKind) (D : TangleDiagram S) [IsEmpty D.V] : of k κ D ∉ cyclePart k κ := by
  have hle : cyclePart k κ ≤ LinearMap.ker (vertexFree k κ (Fintype.card D.L)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
    rintro ⟨hV, -⟩
    have : IsEmpty E.V := Fintype.card_eq_zero_iff.mp hV
    exact Diagram.not_hasCycle_of_isEmpty E.graph hE
  intro h
  have h1 := hle h
  rw [LinearMap.mem_ker, vertexFree_of, if_pos ⟨Fintype.card_eq_zero, rfl⟩] at h1
  exact one_ne_zero h1

/-- The class of the tripod with its feet on three different strands is no combination of classes of
diagrams with a cycle. -/
theorem of_strandTripod_notMem_cyclePart {F : Type*} [Field F] [CharZero F] {m : ℕ} {a b c : Fin m}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    of F (fun _ : Fin m => SiteKind.interval) (strandTripod a b c) ∉ cyclePart F _ := by
  intro h
  have hlegs : ∀ s ∈ List.finRange m, (strandTripod a b c).numLegs s ≤ 1 := by
    intro s _
    change ((if s = a then [(0 : Fin 3)] else []) ++ ((if s = b then [1] else []) ++
      (if s = c then [2] else []))).length ≤ 1
    rw [List.length_append, List.length_append]
    split_ifs <;> simp_all
  have hs : symmetrization F (List.finRange m) (fun _ => SiteKind.asterisk)
      (fun _ => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) (of F _ (strandTripod a b c)) ∈
        cyclePart F (fun _ : Fin m => SiteKind.interval) := by
    have e : symmetrization F (List.finRange m) (fun _ => SiteKind.asterisk)
        (fun _ => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) (of F _ (strandTripod a b c)) =
          reorderingSum _ (List.finRange m) (fun n => (n.factorial : F)⁻¹) (strandTripod a b c) :=
      lift_of _ _ _ _ _ _ (strandTripod a b c)
    rw [e, reorderingSum_eq_smul _ _ (of F _ (strandTripod a b c)) fun E hE => by
      rw [TangleDiagram.reorderings_of_numLegs_le_one _ _ hlegs, List.mem_singleton] at hE
      rw [hE]]
    exact Submodule.smul_mem _ _ h
  rw [symmetrization_mem_cyclePart_iff _ _ _ (fun _ e => by cases e)] at hs
  have h1 := congrArg (FreeLieAlgebra.tensorCoord F (Fin m) a) (cyclePart_le_ker_treeMap F m hs)
  rw [treeMap_of_isTree F m (strandTripod_isTree a b c), strandTripod_treeTensor, map_add, map_add,
    FreeLieAlgebra.tensorCoord_single_tmul_self,
    FreeLieAlgebra.tensorCoord_single_tmul_of_ne hab.symm,
    FreeLieAlgebra.tensorCoord_single_tmul_of_ne hac.symm, add_zero, add_zero, map_zero] at h1
  exact FreeLieAlgebra.lie_of_of_ne_zero hbc.symm h1

end Published3

end
