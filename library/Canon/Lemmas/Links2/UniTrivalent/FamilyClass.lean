import Canon.Published2.UniTrivalent.FamilyClass

/-!
# Disjoint unions of classes of uni-trivalent graphs: the values

The disjoint union of the classes of a family of graphs is the class of their disjoint union.
-/

namespace Published2.UniTrivalent

open Jacobi

variable (R : Type*) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
  [∀ i, DecidableEq (L i)]

/-- The union of the classes of graphs on the vertices `0, …, n - 1` is the class of their disjoint
union. -/
theorem familyClass_of (n : ι → ℕ) (D : ∀ i, Diagram (Fin (n i)) (L i)) :
    familyClass R (fun i => Space.of R (n i) (D i)) = (familyUnion D).cls R := by
  refine (MultilinearMap.descend_apply (MultilinearMap.ofBasis R fun g : ∀ i, Gen (L i) =>
    (familyUnion fun i => (g i).2).cls R) (fun i => Space.mk R (L := L i))
      (fun _ => Space.mk_surjective R) (ofBasis_familyUnion_eq_zero R)
        fun i => Finsupp.single (⟨n i, D i⟩ : Gen (L i)) 1).trans ?_
  exact MultilinearMap.ofBasis_single _ fun i => (⟨n i, D i⟩ : Gen (L i))

/-- The union of the classes of graphs is the class of their disjoint union. -/
theorem familyClass_cls {V : ι → Type*} [∀ i, Fintype (V i)] (D : ∀ i, Diagram (V i) (L i)) :
    familyClass R (fun i => (D i).cls R) = (familyUnion D).cls R := by
  refine (familyClass_of R _ _).trans ?_
  have h := familyUnion_map D fun i => Diagram.vertexEquiv (L i) (Fintype.equivFin (V i))
  refine (congrArg (Diagram.cls R) h).trans ?_
  rw [← Diagram.cls_relabel (familyUnion D)
    (Equiv.sigmaCongrRight fun i => Fintype.equivFin (V i))]
  congr 2
  ext x : 1
  obtain ⟨⟨i, ⟨v, k⟩ | l⟩, rfl⟩ := (halfEdgeEquiv V L).surjective x <;> rfl

end Published2.UniTrivalent
