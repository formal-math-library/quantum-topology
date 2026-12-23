import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Brackets

/-!
# Moving brackets is a strict 2-functor

## Main definitions

* `assocTwoFun X D D' i j`: the strict 2-functor that moves the brackets of a relative tensor
  product of three factors.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)

section

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D D' : CentralCat.{w, u} k ι E} {i j l : ι}

omit [IsAlgClosed k] in
theorem castHom_add {B : LinearTwoCat.{w, u} k} {a b : B} {f f' g g' : a ⟶ b} (hf : f' = f)
    (η θ : f ⟶ g) (hg : g = g') : castHom hf (η + θ) hg = castHom hf η hg + castHom hf θ hg := by
  rw [castHom, Preadditive.add_comp, Preadditive.comp_add, castHom, castHom]

omit [IsAlgClosed k] in
theorem castHom_smul {B : LinearTwoCat.{w, u} k} {a b : B} {f f' g g' : a ⟶ b} (hf : f' = f)
    (c : k) (η : f ⟶ g) (hg : g = g') : castHom hf (c • η) hg = c • castHom hf η hg := by
  rw [castHom, Linear.smul_comp, Linear.comp_smul, castHom]

section

variable {P Q : (leftProduct X D D').hom i j} {p q : P ⟶ Q}

theorem assocMap_add (u v : p ⟶ q) : assocMap (u + v) = assocMap u + assocMap v :=
  (congrArg (fun a => (PureTensor.mk (p := assocHom p) (q := assocHom q) (outerCoeff p q) a
    (evalTwo p q)).toHom) (castHom_add _ (assocFst u) (assocFst v) _)).trans
      (PureTensor.toHom_add _ _ _ _)

theorem assocMap_smul (c : k) (u : p ⟶ q) : assocMap (c • u) = c • assocMap u :=
  (congrArg (fun a => (PureTensor.mk (p := assocHom p) (q := assocHom q) (outerCoeff p q) a
    (evalTwo p q)).toHom) (castHom_smul _ c (assocFst u) _)).trans
      (PureTensor.toHom_smul _ _ _ _)

end

/-- The functor of 1-morphisms and 2-morphisms that moves the brackets. -/
noncomputable abbrev assocFunctor (P Q : (leftProduct X D D').hom i j) :
    (P ⟶ Q) ⥤ (assocObj i j P ⟶ assocObj i j Q) where
  obj := assocHom
  map := assocMap
  map_id := assocMap_id
  map_comp := assocMap_comp

section

variable {O P Q R : (leftProduct X D D').hom i j} {p q : P ⟶ Q}

theorem assocMap_whiskerLeft_heq (o : O ⟶ P) (u : p ⟶ q) :
    assocMap (o ◁ u) ≍ assocHom o ◁ assocMap u := heq_of_eq (assocMap_whiskerLeft o u)

theorem assocMap_whiskerRight_heq (u : p ⟶ q) (o : Q ⟶ R) :
    assocMap (u ▷ o) ≍ assocMap u ▷ assocHom o := heq_of_eq (assocMap_whiskerRight u o)

end

variable (X D D' i j) in
/-- The strict 2-functor that moves the brackets. -/
noncomputable def assocTwoFun :
    LinearTwoFun ((leftProduct X D D').hom i j) ((rightProduct X D D').hom i j) (assocObj i j) :=
  GrayCategories.mkTwoFun (B := (leftProduct X D D').hom i j) (C := (rightProduct X D D').hom i j)
    (assocObj i j) assocFunctor (fun P Q => ⟨⟨assocMap_add _ _⟩, ⟨fun _ _ => assocMap_smul _ _⟩⟩)
    assocHom_id assocHom_comp (fun o _ _ u => by
      with_reducible exact assocMap_whiskerLeft_heq o u)
    (fun u o => by with_reducible exact assocMap_whiskerRight_heq u o)

end

end FurtherProofs.RelativeProduct
