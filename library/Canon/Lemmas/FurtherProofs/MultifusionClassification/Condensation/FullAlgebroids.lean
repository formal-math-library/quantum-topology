/-
2-morphisms of free modules over a split algebra.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Bilinear

/-!
# The algebroid of a split algebra is full

2-morphisms between the values of homomorphisms of free modules over a split algebra are maps of
modules, and the unit on the right is a free section of the evaluation.

## Main results

* `SplitAlgebra.Product.isFull_algebroid`: the algebroid of a split algebra is full.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.SplitAlgebra.Product

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {S : SplitAlgebra D}
  (P : S.Product)

variable (S) in
/-- Whiskering with the products of an object with the free 1-morphism is faithful. -/
theorem whiskerLeft_injective_of_arr {c x y t : D.hom 0 0} {p : x ⟶ y}
    (h : arr p = leftArr D c (arr S.free)) {f g : y ⟶ t} {θ κ : f ⟶ g} (e : p ◁ θ = p ◁ κ) :
    θ = κ := by
  replace h := h.trans (S.arr_freeAfter c).symm
  obtain rfl : x = c := congrArg Quiver.Total.left h
  obtain rfl : y = D.tensor x S.obj := congrArg Quiver.Total.right h
  obtain rfl := eq_of_arr h
  exact S.reverse.freeAt_faithful θ κ e

/-- **The algebroid of a split algebra is full.** -/
theorem isFull_algebroid : P.algebroid.IsFull P.isCoherent_algebroid where
  exists_component κ := exists_component κ
  exists_section := by
    let η : D.unit 0 ⟶ P.algebroid.value (⟨⟩, D.unit 0) ⟨⟩ :=
      castArr S.free rfl (D.tensor_unit S.obj).symm
    have hη : leftArr D S.obj (arr η) = arr (S.freeAfter S.obj) :=
      (congrArg (leftArr D S.obj) (arr_castArr _ _ _)).trans (S.arr_freeAfter S.obj).symm
    obtain ⟨ρ, -⟩ := P.exists_rightUnit
    refine ⟨η, ?_, fun {c x y a p} h f g θ κ e => ?_⟩
    · let X : PUnit.{u + 1} × D.hom 0 0 := (⟨⟩, D.unit 0)
      let p : P.algebroid.ModuleHom X X := (P.algebroid.freeHom ⟨⟩ η).comp
        (Algebroid.evaluation P.isCoherent_algebroid X ⟨⟩)
      have h₁ : arr (S.freeAfter S.obj ≫ P.prod) = arr (arrow p) := by
        refine (arr_comp_eq _ _).trans (Eq.trans (congrArg₂ hcomp hη.symm ?_)
          (arr_comp_eq _ _).symm)
        exact ((P.arr_action X ⟨⟩ ⟨⟩).trans P.arr_mulAt_unit).symm
      have h₂ : arr (𝟙 S.obj) = arr (arrow (P := P) (Algebroid.ModuleHom.id X)) :=
        congrArg idArr (D.tensor_unit S.obj).symm
      obtain ⟨e, -⟩ := exists_iso (castIso ρ h₁ h₂)
      exact ⟨e⟩
    · refine whiskerLeft_injective_of_arr S (c := D.tensor c S.obj) (h.trans ?_) e
      exact (congrArg (leftArr D c) (hη.trans (S.arr_freeAfter S.obj))).trans
        (leftArr_leftArr D c S.obj (arr S.free))

end FurtherProofs.MultifusionClassification.SplitAlgebra.Product
