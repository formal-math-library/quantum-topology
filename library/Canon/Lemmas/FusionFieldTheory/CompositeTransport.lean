/-
A composite followed by an equivalence of bimodule categories is a composite.
-/
import Canon.TensorCat.TC.Composite
import Canon.TensorCat.BimoduleFunctorCategory
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# Composites followed by equivalences

* `TensorCat.FinBimodCat.nonempty_composite_of_isEquivalence`: when `c` presents `P` as a
  composite of `M` and `N` and a bimodule functor `H : P ⟶ P'` is an equivalence of categories,
  `P'` is a composite of `M` and `N`.
-/

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- A composite followed by an equivalence of bimodule categories is a composite. -/
theorem nonempty_composite_of_isEquivalence (c : Composite M N P)
    (H : BimoduleFunctor k A.carrier C.carrier P.carrier P'.carrier)
    [H.toFunctor.IsEquivalence] : Nonempty (Composite M N P') := by
  let T := c.functor.postcomp H.toFunctor H.isRightExactLinear
  let l : ∀ n : N.carrier, (T.functor.flip.obj n).LeftLinear A.carrier := fun n =>
    leftLinearComp (C := A.carrier) (c.functor.functor.flip.obj n) H.toFunctor
  let r : ∀ m : M.carrier, (T.functor.obj m).RightLinear C.carrier := fun m =>
    rightLinearComp (C := C.carrier) (c.functor.functor.obj m) H.toFunctor
  refine ⟨⟨T, c.isRelativeDeligneProduct.postcomp_of_isEquivalence _ H.isRightExactLinear,
    l, r, ?_⟩⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := c.isBimoduleBalanced
  refine ⟨fun a m n n' g => ?_, fun {m m'} f n x => ?_, fun a m n x => ?_, fun a m β n => ?_,
    fun m β n x => ?_⟩
  · change H.toFunctor.map ((c.functor.functor.obj (a ⊙ₗ m)).map g) ≫
      (H.toFunctor.map (δₗ (c.functor.functor.flip.obj n') a m) ≫ δₗ H.toFunctor a _) =
      (H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫ δₗ H.toFunctor a _) ≫
        a ⊴ₗ H.toFunctor.map ((c.functor.functor.obj m).map g)
    rw [← Functor.map_comp_assoc, h₁ a m g, Functor.map_comp, Category.assoc, Category.assoc]
    dsimp only [Functor.flip_obj_obj]
    rw [δₗ_naturality_right]
  · change H.toFunctor.map ((c.functor.functor.map f).app (n ⊙ᵣ x)) ≫
      (H.toFunctor.map (δᵣ (c.functor.functor.obj m') n x) ≫ δᵣ H.toFunctor _ x) =
      (H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫ δᵣ H.toFunctor _ x) ≫
        H.toFunctor.map ((c.functor.functor.map f).app n) ⊵ᵣ x
    rw [← Functor.map_comp_assoc, h₂ f n x, Functor.map_comp, Category.assoc, Category.assoc,
      δᵣ_naturality_left]
  · change (H.toFunctor.map (δₗ (c.functor.functor.flip.obj (n ⊙ᵣ x)) a m) ≫
        δₗ H.toFunctor a _) ≫
          a ⊴ₗ (H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫ δᵣ H.toFunctor _ x) =
      (H.toFunctor.map (δᵣ (c.functor.functor.obj (a ⊙ₗ m)) n x) ≫ δᵣ H.toFunctor _ x) ≫
        (H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫ δₗ H.toFunctor a _) ⊵ᵣ x ≫
          (BimoduleCategory.middleAssocIso a
            (H.toFunctor.obj ((c.functor.functor.obj m).obj n)) x).hom
    rw [MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
    simp only [Category.assoc, Functor.flip_obj_obj]
    rw [← δᵣ_naturality_left_assoc, ← H.middle, ← δₗ_naturality_right_assoc,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h₃ a m n x]
    simp
  · change H.toFunctor.map (c.functor.balancing (a ⊙ₗ m) β n).hom ≫
        (H.toFunctor.map (δₗ (c.functor.functor.flip.obj (β ⊙ₗ n)) a m) ≫ δₗ H.toFunctor a _) =
      H.toFunctor.map
          ((c.functor.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n) ≫
        (H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a (m ⊙ᵣ β)) ≫
            δₗ H.toFunctor a _) ≫
          a ⊴ₗ H.toFunctor.map (c.functor.balancing m β n).hom
    rw [← Functor.map_comp_assoc, h₄ a m β n]
    simp only [Functor.map_comp, Category.assoc, Functor.flip_obj_obj]
    rw [δₗ_naturality_right]
  · change H.toFunctor.map (c.functor.balancing m β (n ⊙ᵣ x)).hom ≫
        H.toFunctor.map ((c.functor.functor.obj m).map
          (BimoduleCategory.middleAssocIso β n x).inv) ≫
          (H.toFunctor.map (δᵣ (c.functor.functor.obj m) (β ⊙ₗ n) x) ≫ δᵣ H.toFunctor _ x) =
      (H.toFunctor.map (δᵣ (c.functor.functor.obj (m ⊙ᵣ β)) n x) ≫ δᵣ H.toFunctor _ x) ≫
        H.toFunctor.map (c.functor.balancing m β n).hom ⊵ᵣ x
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, h₅ m β n x]
    simp only [Functor.map_comp, Category.assoc]
    rw [δᵣ_naturality_left]

end TensorCat.FinBimodCat
