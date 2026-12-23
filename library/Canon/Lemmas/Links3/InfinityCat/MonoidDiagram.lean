/-
The E_1-monoidal diagram of a monoid.
-/
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.MonoidNerve
import Canon.Lemmas.InfinityCat.PiLift
import Canon.Published3.InfinityCat.EnMonoidalDiagram

/-!
# The `E_1`-monoidal diagram of a monoid

A monoid `M` is a monoidal category with the elements of `M` as objects and only identity morphisms.
As a diagram on the opposite simplex category it is `[k] ↦ M^k`, with discrete values.

## Main definitions and results

* `Published3.monoidDiagram M`: the diagram.
* `Published3.monoidDiagram.family`, `Published3.monoidDiagram.object`: families of elements of `M`,
  and elements of `M`, as objects.
* `Published3.monoidDiagram.isEnMonoidalDiagram`: the Segal maps are equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat

namespace Published3

/-- The diagram `[k] ↦ M^k` of a monoid `M`, with discrete values. -/
def monoidDiagram (M : Type u) [Monoid M] : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{u} where
  obj I := HigherCat.discrete.obj (Fin (I.unop 0).len → M)
  map f := HigherCat.discrete.map (↾(MonoidNerve.barMap (f.unop 0).toOrderHom))
  map_id I := by
    ext k x
    exact MonoidNerve.barMap_id x
  map_comp f g := by
    ext k x
    exact MonoidNerve.barMap_comp (g.unop 0).toOrderHom (f.unop 0).toOrderHom x

namespace monoidDiagram

variable {M : Type u} [Monoid M]

/-- A family of `k` elements of `M` as an object of the value at `[k]`. -/
def family (I : Fin 1 → SimplexCategory) (v : Fin (I 0).len → M) :
    (Δ[0] : SSet.{u}) ⟶ (monoidDiagram M).obj (op I) where
  app _ := ↾fun _ => v
  naturality _ _ _ := rfl

/-- An element of `M` as an object of the underlying infinity-category. -/
abbrev object (x : M) : (Δ[0] : SSet.{u}) ⟶ (monoidDiagram M).obj (op fun _ => ⦋1⦌) :=
  family (fun _ => ⦋1⦌) fun _ => x

/-- Elements whose objects are equivalent are equal. -/
theorem eq_of_areNaturallyEquivalent {x y : M}
    (h : AreNaturallyEquivalent (object x) (object y)) : x = y :=
  congrFun (h.app_eq (fun _ => rfl) (SSet.yonedaEquiv (𝟙 Δ[0]))) (0 : Fin 1)

/-- The restriction of a family to a cell is its entry there. -/
theorem barMap_cell {k : ℕ} (v : Fin k → M) (i : Fin k) :
    MonoidNerve.barMap (SimplexCategory.mkOfSucc i).toOrderHom v = fun _ => v i := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact MonoidNerve.segProd_succ v i i.isLt

/-- The restriction of a family to the outer edge is the product of its entries. -/
theorem barMap_diag {k : ℕ} (v : Fin k → M) :
    MonoidNerve.barMap (SimplexCategory.diag k).toOrderHom v = fun _ => (List.ofFn v).prod := by
  funext j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  change MonoidNerve.segProd v 0 k = _
  rw [MonoidNerve.segProd]
  refine congrArg List.prod (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  have hi : i < k := by simpa using h₂
  simp [hi]

/-- The object of a family restricts to the cells as the objects of its entries. -/
theorem family_cell (I : Fin 1 → SimplexCategory) (v : Fin (I 0).len → M) (c : DeltaN.Cell I) :
    family I v ≫ (monoidDiagram M).map (Quiver.Hom.op fun k => SimplexCategory.mkOfSucc (c k)) =
      object (v (c 0)) :=
  congrArg (family fun _ => ⦋1⦌) (barMap_cell v (c 0))

/-- The object of a family restricts to the outer edge as the object of its product. -/
theorem family_diag (I : Fin 1 → SimplexCategory) (v : Fin (I 0).len → M) :
    family I v ≫ (monoidDiagram M).map (Quiver.Hom.op fun k => SimplexCategory.diag (I k).len) =
      object (List.ofFn v).prod :=
  congrArg (family fun _ => ⦋1⦌) (barMap_diag v)

/-- The Segal maps of the diagram of a monoid are equivalences. -/
instance isEnMonoidalDiagram : IsEnMonoidalDiagram (monoidDiagram M) where
  segal I := by
    have : IsIso (EnMonoidalDiagram.segalMap (monoidDiagram M) I) := by
      let e : DeltaN.Cell I ≃ Fin (I 0).len := Equiv.piUnique fun k => Fin (I k).len
      refine isIso_pi_lift_of_bijective _ _ (fun k x y h => funext fun i => ?_) fun k z => ?_
      · have hi := ((barMap_cell x (e.symm i 0)).symm.trans (h (e.symm i))).trans
          (barMap_cell y (e.symm i 0))
        have he : e.symm i 0 = i := e.apply_symm_apply i
        rw [he] at hi
        exact congrFun hi (0 : Fin 1)
      · refine ⟨fun i => z (e.symm i) (0 : Fin 1), fun c => ?_⟩
        change MonoidNerve.barMap (SimplexCategory.mkOfSucc (c 0)).toOrderHom
          (fun i => z (e.symm i) (0 : Fin 1)) = z c
        refine (barMap_cell _ (c 0)).trans (funext fun j => ?_)
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact congrArg (fun d => z d (0 : Fin 1)) (e.symm_apply_apply c)
    have : SSet.Quasicategory ((monoidDiagram M).obj (op I)) :=
      inferInstanceAs (SSet.Quasicategory (HigherCat.discrete.obj (Fin (I 0).len → M)))
    exact isEquivalence_of_isIso _

end monoidDiagram

end Published3
