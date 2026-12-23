/-
Words of free modules over algebroids with one element as multiplications with objects on the left.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleKernels

/-!
# Cores of words of free modules

The words of free modules over algebroids with one element have the values of these modules,
multiplied by an object on the left.

## Main definitions

* `Algebroid.IsCore U c`: the values of the word `U` are products with `c`.

## Main results

* `Algebroid.exists_isCore`: every word has a core.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.Algebroid

open Cells (tensorLeft)
open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type} {G : ι → Type u}
  [∀ i, Unique (G i)] {A : ∀ i, Algebroid D (G i)} {hA : ∀ i, (A i).IsCoherent} {i j : ι}

/-- The values of the strict 2-functor `U` are those of the free modules, multiplied by `c` on the
left. -/
structure IsCore (U : (moduleFamily hA).Fun i j) (c : D.hom 0 0) : Prop where
  /-- The values at 1-morphisms. -/
  arr_app {X Y : (moduleFamily hA).hom j} (p : X ⟶ Y) :
    arr (ModuleHom.app (U.arrow p) default) = leftArr D c (arr (ModuleHom.app p default))
  /-- The values at 2-morphisms. -/
  cell_component {X Y : (moduleFamily hA).hom j} {p q : X ⟶ Y} (κ : p ⟶ q) :
    Cells.cell (component ((U.fn.map X Y).map κ) default) =
      tensorLeft D c (Cells.cell (component κ default))

/-- Every word has a core. -/
theorem exists_isCore {U : (moduleFamily hA).Fun i j} (hU : IsWord hA U) : ∃ c, IsCore U c := by
  cases hU with
  | one =>
    exact ⟨D.unit 0, fun _ => (leftArr_unit D _).symm, fun _ => (Cells.tensorLeft_unit D _).symm⟩
  | word g r h =>
    obtain rfl := Unique.eq_default g
    obtain rfl := Unique.eq_default h
    exact ⟨D.tensor ((A i).obj default default) r, fun p =>
      leftArr_leftArr D ((A i).obj default default) r (arr (ModuleHom.app p default)), fun κ =>
        (Cells.tensorLeft_tensor D ((A i).obj default default) r
          (Cells.cell (component κ default))).symm⟩

/-- The value of a word, as a product. -/
theorem IsCore.value_eq {U : (moduleFamily hA).Fun i j} {c : D.hom 0 0} (hc : IsCore U c)
    (X : (moduleFamily hA).hom j) :
    (A i).value (U.obj X) default = D.tensor c ((A j).value X default) :=
  congrArg Quiver.Total.left (hc.arr_app (𝟙 X))

end FurtherProofs.MultifusionClassification.Algebroid
