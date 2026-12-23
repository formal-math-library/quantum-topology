import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.TerminalOverEquivalence
import Canon.Lemmas.LanglandsStatement.PointSheaves
import Canon.Lemmas.SSet.ConeSpaceInitial

/-!
# Values of right adjoints of identities and of maps to the point

Every object is a value at itself of a right adjoint of the identity, and a value at `d` is
equivalent to `d`.  For a map to a terminal simplicial set the values are the terminal objects.

## Main results

* `InfinityCat.isRightAdjointValueAt_id_self`, `exists_isInvertibleEdge_of_isRightAdjointValueAt_id`.
* `InfinityCat.isRightAdjointValueAt_iff_isHomTerminal`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D : SSet.{u}}

/-- An object is a value at itself of a right adjoint of the identity. -/
theorem isRightAdjointValueAt_id_self [Quasicategory D] (d : D _⦋0⦌) :
    IsRightAdjointValueAt (𝟙 D) d d :=
  ⟨_, overObjects.isHomTerminal_edgeOver_id d, overObjects.base_edgeOver (Edge.id d)⟩

/-- A value at `d` of a right adjoint of the identity has an invertible edge to `d`. -/
theorem exists_isInvertibleEdge_of_isRightAdjointValueAt_id [Quasicategory D] {c d : D _⦋0⦌}
    (h : IsRightAdjointValueAt (𝟙 D) d c) : ∃ e : Edge c d, IsInvertibleEdge e := by
  obtain ⟨v, hv, rfl⟩ := h
  have hinv := isInvertibleEdge_homotopy_of_isHomTerminal (isEquivalence_identity D) hv
  obtain ⟨a, δ, rfl, hδ, -⟩ := overObjects.exists_pointOfEdge_eq v
  exact ⟨δ, isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := δ) hδ.symm hinv⟩

/-- For a map to a terminal simplicial set the values of a right adjoint are the terminal
objects. -/
theorem isRightAdjointValueAt_iff_isHomTerminal (hD : IsTerminal D) (F : C ⟶ D) (d : D _⦋0⦌)
    (c : C _⦋0⦌) : IsRightAdjointValueAt F d c ↔ IsHomTerminal C c := by
  let s : C ⟶ overObjects F d :=
    overObjects.mk (𝟙 C) (fst C Δ[1] ≫ hD.from C) (hD.hom_ext _ _) (hD.hom_ext _ _)
  let e : C ≅ overObjects F d :=
    { hom := s
      inv := overObjects.base F d
      hom_inv_id := overObjects.mk_base _ _ _ _
      inv_hom_id := overObjects.hom_ext (by
          rw [Category.assoc, Category.id_comp, overObjects.mk_base, Category.comp_id])
        (hD.hom_ext _ _) }
  have hbase : ∀ x, (overObjects.base F d).app _ (e.hom.app (op ⦋0⦌) x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, rfl⟩ : ∃ x, e.hom.app (op ⦋0⦌) x = v :=
      ⟨(overObjects.base F d).app _ v,
        ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) v⟩
    rw [hbase]
    exact (isHomTerminal_iff_of_iso e x).1 hv
  · exact fun h => ⟨e.hom.app _ c, (isHomTerminal_iff_of_iso e c).2 h, hbase c⟩

end InfinityCat
