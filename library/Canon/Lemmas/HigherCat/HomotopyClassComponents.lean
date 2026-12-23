import Canon.Lemmas.HigherCat.Discrete

/-!
# Homotopy classes and path components

Homotopic maps of simplicial sets agree on path components.

## Main results

* `HigherBord.π₀_mk_app_eq_of_mk_eq`
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits HigherCat

namespace HigherBord

/-- Maps with the same homotopy class send a vertex into the same path component. -/
theorem π₀_mk_app_eq_of_mk_eq {X Y : SSet.{0}} {f g : X ⟶ Y}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) (x : X _⦋0⦌) :
    SSet.π₀.mk (f.app (op ⦋0⦌) x) = SSet.π₀.mk (g.app (op ⦋0⦌) x) := by
  let φ : Y ⟶ discrete.obj (SSet.π₀ Y) := discreteHomEquiv.symm id
  have hφ : ∀ y, φ.app (op ⦋0⦌) y = SSet.π₀.mk y := fun y =>
    congrFun (discreteHomEquiv.apply_symm_apply id) (SSet.π₀.mk y)
  have h' : f ≫ φ = g ≫ φ :=
    eq_of_homotopyClass_mk_eq_discrete (HomotopyClass.mk_comp_congr_left h φ)
  rw [← hφ, ← hφ]
  exact congrArg (fun u => u.app (op ⦋0⦌) x) h'

end HigherBord
