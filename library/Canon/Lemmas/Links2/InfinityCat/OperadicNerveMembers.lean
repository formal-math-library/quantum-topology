import Canon.Lemmas.InfinityCat.OperadicNerveSegal
import Canon.Lemmas.Links2.InfinityCat.FullSuboperad

/-!
# Full suboperads of an operadic nerve

The vertices of the operadic nerve of a topological category are the finite families of its
objects.  Those whose members have a given property `P` span a full suboperad.

## Main results

* `Published2.memberSubcomplex_le_fullSuboperad`: the families with members in `P` belong to the
  full suboperad spanned by `P`.
* `Published2.fullSuboperad_eq_memberSubcomplex`: there are no others if `P` is closed under
  equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
open SSet hiding fullSubcomplex

namespace Published2

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
  (P : C → Prop)

/-- The morphism from a family to its member of index `i` is coCartesian over `ρ^i`. -/
theorem isCoCartesianEdge_memberHom (X : Fam U hC) (i : Fin X.1) :
    IsCoCartesianEdge (proj U hC) (edge (Fam.memberHom X i)) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (Fam.indexFunctor U hC)
    (Fam.isConstantOnEdges_indexFunctor U hC) (proj U hC) (fun _ _ => rfl) _
    (Fam.isStrictlyCoCartesian_memberHom _ _)

/-- The colour of the operadic nerve that an object of the topological category is. -/
noncomputable def objectColor (M : C) : Color (proj U hC) :=
  ⟨pt U hC M, (vertex_mem_fibre_iff _ _ _).2 (proj_pt U hC M)⟩

/-- The morphisms from a family to its members exhibit it as the sum of the members. -/
theorem memberHom_spec (X : Fam U hC) (i : Fin X.1) :
    (OperadicNerve U hC).δ 1 (edge (Fam.memberHom X i)) = vertex X ∧
      (OperadicNerve U hC).δ 0 (edge (Fam.memberHom X i)) = (objectColor U hC (X.2 i)).1 ∧
      (proj U hC).app _ (edge (Fam.memberHom X i)) = (NFin.rho X.1 i).edge ∧
      IsCoCartesianEdge (proj U hC) (edge (Fam.memberHom X i)) :=
  ⟨δ_one_edge _, δ_zero_edge _, proj_app_memberHom X rfl i, isCoCartesianEdge_memberHom U hC X i⟩

/-- The families whose members have the property `P` belong to the full suboperad spanned by the
objects with this property. -/
theorem memberSubcomplex_le_fullSuboperad :
    memberSubcomplex U hC P ≤
      fullSuboperad (proj U hC) {c | ∀ i, P ((family c.1).2 i)} := by
  intro Δ x hx v
  rw [← vertex_family ((OperadicNerve U hC).map v.op x)]
  exact ⟨_, proj_app_vertex _, fun i => ⟨objectColor U hC _, fun _ => hx v i, _,
    memberHom_spec U hC _ i⟩⟩

/-- If `P` is closed under equivalence, the full suboperad spanned by the objects with the property
`P` consists of the families whose members have this property. -/
theorem fullSuboperad_eq_memberSubcomplex
    (hP : ∀ {c d : Color (proj U hC)} (g : Edge (X := (underlying (proj U hC) : SSet.{u + 1})) c d),
      IsInvertibleEdge g → (∀ i, P ((family d.1).2 i)) → ∀ i, P ((family c.1).2 i)) :
    fullSuboperad (proj U hC) {c | ∀ i, P ((family c.1).2 i)} = memberSubcomplex U hC P := by
  refine le_antisymm (fun Δ x hx v => ?_) (memberSubcomplex_le_fullSuboperad U hC P)
  have hx := (vertex_mem_fullSubcomplex_iff _).2 (hx v)
  rw [← vertex_family ((OperadicNerve U hC).map v.op x)] at hx
  exact fun i => (mem_fullSuboperad_iff_of_rho hP (proj_app_vertex _)
    (memberHom_spec U hC (family _))).1 hx i (0 : Fin 1)

end Published2
