/-
The simplices of the boundary of a representable N-uple simplicial space.
-/
import Canon.Lemmas.HigherCat.CellBoundary

/-!
# The boundary of a representable consists of the arrows that are not surjective

In the category of multi-indices, a product of copies of the simplex category, the arrows that lower
the degree in the sense of Reedy categories are the families of surjective maps.  The boundary of
the representable of `a` consists of the other arrows into `a`.

## Main result

* `HigherCat.exists_equiv_representableBoundary`: the simplices of the boundary.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

/-- **The boundary of the representable of `a`** consists of the arrows into `a` one of whose
components is not surjective, in every simplicial degree. -/
theorem exists_equiv_representableBoundary {N : ℕ} (a : Fin N → SimplexCategory)
    (m : (Fin N → SimplexCategory)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    ∃ e : ((representableBoundary.{u} a).obj m).obj n ≃
        {f : m.unop ⟶ a // ∃ i, ¬ Function.Surjective (f i).toOrderHom},
      ∀ x, ((representableBoundaryι.{u} a).app m).app n x = ULift.up (e x).1 :=
  ⟨{ toFun := fun x => ⟨ULift.down (α := m.unop ⟶ a) x.1,
        (mem_representableBoundaryPresheaf_iff.{u} x.1).1 x.2⟩
     invFun := fun f => ⟨ULift.up f.1,
        (mem_representableBoundaryPresheaf_iff.{u} (ULift.up f.1)).2 f.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

end HigherCat
