import Canon.Lemmas.HigherCat.Anodyne
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Simplicial sets without vertices

A simplicial set without vertices has no simplices at all; a map into it is an isomorphism, and
two maps out of it are equal. A map from a simplicial set without vertices to a simplicial set
with a vertex is not a weak homotopy equivalence: the empty simplicial set is a Kan complex that
receives a map from the source and none from the target.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- A simplicial set without vertices has no simplices at all. -/
theorem isEmpty_obj_of_isEmpty_vertices (B : SSet.{u}) [IsEmpty (B _⦋0⦌)]
    (m : SimplexCategoryᵒᵖ) : IsEmpty (B.obj m) :=
  ⟨fun x => isEmptyElim (B.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)⟩

/-- A map of simplicial sets into one without vertices is an isomorphism. -/
theorem isIso_of_isEmpty_vertices {A B : SSet.{u}} (f : A ⟶ B) [IsEmpty (B _⦋0⦌)] : IsIso f := by
  have : ∀ m, IsIso (f.app m) := fun m => by
    have hB := isEmpty_obj_of_isEmpty_vertices B m
    have hA : IsEmpty (A.obj m) := ⟨fun x => hB.false (f.app m x)⟩
    exact (isIso_iff_bijective _).2 ⟨fun x => hA.elim x, fun y => hB.elim y⟩
  exact NatIso.isIso_of_isIso_app f

/-- Two maps out of a simplicial set without vertices are equal. -/
theorem hom_ext_of_isEmpty_vertices {A B : SSet.{u}} [IsEmpty (A _⦋0⦌)] (f g : A ⟶ B) :
    f = g := by
  ext m x
  exact (isEmpty_obj_of_isEmpty_vertices A m).elim x

/-- A map from a simplicial set without vertices to a simplicial set with a vertex is not a weak
homotopy equivalence. -/
theorem not_isWeakEquivalence_of_isEmpty {W P : SSet.{u}} [IsEmpty (W _⦋0⦌)] (c : W ⟶ P)
    (p : P _⦋0⦌) : ¬ IsWeakEquivalence c := by
  intro hc
  have hempty : ∀ n, IsEmpty (W.obj n) := isEmpty_obj_of_isEmpty_vertices W
  let c₀ : W ⟶ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    { app := fun n => ↾fun t => (hempty n).elim t
      naturality := fun n m θ => by
        ext t
        exact (hempty n).elim t }
  have := kanComplex_of_isEmpty ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  obtain ⟨d, _⟩ := (hc ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).2 (HomotopyClass.mk c₀)
  obtain ⟨r, rfl⟩ := HomotopyClass.mk_surjective d
  exact isEmptyElim (r.app (op ⦋0⦌) p)

end HigherCat
