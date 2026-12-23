/-
Small complex multifusion categories and bimodule categories with large centres and many
endofunctors.
-/
import Canon.Lemmas.DefectTQFT.Walls.IndecomposableCriterion
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.CentreVect
import Canon.Lemmas.FurtherNotions.TwoSimples.Indecomposable
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.Picard.ModuleDirectSum
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.TensorCat.BimoduleEndBimodule

/-!
# Centres and categories of endofunctors that are not fusion categories or not trivial

Two copies of a finite tensor category `C` are a bimodule category over `C`, and a tensor category
with the componentwise tensor product.

* `FurtherTheorems.CentreMonoidality.squareBimod C`, `FurtherTheorems.CentreMonoidality.squareTensor C`:
  these two structures on pairs of objects of `C`.
* `FurtherTheorems.CentreMonoidality.exists_not_isBraidedEquivalent_center`: a small indecomposable
  multifusion category whose centre is not the category of vector spaces.
* `FurtherTheorems.CentreMonoidality.exists_not_isFusion_endBimodule`: a small semisimple bimodule
  category whose endofunctors do not form a fusion category.
* `FurtherTheorems.CentreMonoidality.exists_not_isFusion_center`: a small multifusion category whose
  centre is not a fusion category.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat groupCohomology

universe w v u

namespace FurtherTheorems.CentreMonoidality

section Square

attribute [local instance] Square.preadditive Square.linear Square.leftAction Square.rightAction
  Square.bimodule

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)

/-- Two copies of a finite tensor category as a bimodule category over it. -/
@[reducible]
def squareBimod : FinBimodCat k C C where
  carrier := C.carrier × C.carrier
  isFiniteAbelian := Square.isFiniteAbelian (k := k) (M := C.carrier)
  leftAction_bilinear :=
    Square.isRightExactBilinear_leftAction k C.carrier C.carrier C.tensor_bilinear
  rightAction_bilinear := Square.isRightExactBilinear_rightAction k C.carrier C.carrier
    ⟨C.tensor_bilinear.2, C.tensor_bilinear.1⟩

/-- The identity of the first of two copies of a finite tensor category, extended by zero. -/
def squareProj : 𝟙 (squareBimod C) ⟶ 𝟙 (squareBimod C) :=
  ⟨{ app := fun X => (𝟙 X.1, 0)
     naturality := fun _ _ f => Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
      (comp_zero.trans zero_comp.symm) }, by
    refine ⟨fun c m => ?_, fun m c => ?_⟩ <;>
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    · exact Prod.ext (MonoidalCategory.whiskerLeft_id _ _) MonoidalPreadditive.whiskerLeft_zero
    · exact Prod.ext (MonoidalCategory.id_whiskerRight _ _) MonoidalPreadditive.zero_whiskerRight⟩

/-- The endofunctors of two copies of a nonzero tensor category do not form a fusion category. -/
theorem not_isFusion_endBimodule_squareBimod (hC : 𝟙 (𝟙_ C.carrier) ≠ 0) :
    ¬ IsFusion k (squareBimod C).endBimodule.carrier := fun h => by
  obtain ⟨c, hc⟩ := h.unit_end.2 (Quiver.Hom.mop (squareProj C))
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have h1 (X : C.carrier × C.carrier) : c • 𝟙 X = (𝟙 X.1, 0) :=
    congrArg (fun f => ((FinBimodCat.endCat.toHom (squareBimod C)).map f).1.app X) hc
  exact hC ((congrArg Prod.fst (h1 (𝟙_ C.carrier, 𝟙_ C.carrier))).symm.trans
    (congrArg Prod.snd (h1 (𝟙_ C.carrier, 𝟙_ C.carrier))))

/-- Two copies of a finite tensor category, with the componentwise tensor product. -/
def squareTensor : FinTensorCat k where
  carrier := C.carrier × C.carrier
  isFiniteAbelian := Square.isFiniteAbelian (k := k) (M := C.carrier)
  tensor_bilinear :=
    ⟨fun X => Square.isRightExactLinear_prod'
        (Square.isRightExactLinear_map (C.tensor_bilinear.1 X.1)).1
        (Square.isRightExactLinear_map (C.tensor_bilinear.1 X.2)).2,
      fun X => Square.isRightExactLinear_prod'
        (Square.isRightExactLinear_map (C.tensor_bilinear.2 X.1)).1
        (Square.isRightExactLinear_map (C.tensor_bilinear.2 X.2)).2⟩
  rigid := by
    obtain ⟨_⟩ := C.rigid
    exact ⟨{
      rightDual := fun p => { rightDual := _, exact := prodExactPairing p.1 p.1ᘁ p.2 p.2ᘁ }
      leftDual := fun p => { leftDual := _, exact := prodExactPairing (ᘁp.1) p.1 (ᘁp.2) p.2 } }⟩

/-- Two copies of a semisimple tensor category form a multifusion category. -/
theorem isMultifusion_squareTensor [IsSemisimple C.carrier] :
    IsMultifusion k (squareTensor C).carrier :=
  have hf := (squareTensor C).isFiniteAbelian
  have hs := (SemisimpleModuleCat.self C).isSemisimple_square
  { toIsLocallyFinite := hf.toIsLocallyFinite
    rigid := (squareTensor C).rigid
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance
    isSemisimpleObject := hs.isSemisimpleObject
    enoughProjectives := hf.enoughProjectives
    finite_simples := hf.finite_simples }

/-- The centre of two copies of a nonzero semisimple tensor category is not a fusion category. -/
theorem not_isFusion_center_squareTensor [IsSemisimple C.carrier] (hC : 𝟙 (𝟙_ C.carrier) ≠ 0) :
    ¬ IsFusion k (DrinfeldCenter.linearMonoidalCat k (squareTensor C).carrier) := fun h => by
  have := isMultifusion_squareTensor C
  have : IsFusion k (DrinfeldCenter (squareTensor C).carrier) := h
  have hi := FurtherNotions.isIndecomposable_of_isFusion_drinfeldCenter k (squareTensor C).carrier
  have h0 : ¬ ∀ X : C.carrier, IsZero X := fun h' => hC ((h' _).eq_of_src _ _)
  exact (hi.2 C.carrier C.carrier
    ⟨show MonoidalEquivalence (C.carrier × C.carrier) (C.carrier × C.carrier) from
      ⟨.refl, inferInstance⟩⟩).elim h0 h0

end Square

/-- A fusion category is an indecomposable multifusion category. -/
theorem isIndecomposableMultifusion_of_isFusion (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [h : IsFusion k C] :
    IsIndecomposableMultifusion k C := by
  have := IsFusion.simple_unit k C
  have h0 := id_nonzero (𝟙_ C)
  refine DefectTQFT.Walls.isIndecomposableMultifusion_of_central k inferInstance h0
    fun t htt _ => ?_
  obtain ⟨c, hc⟩ := h.unit_end.2 t
  rw [Algebra.algebraMap_eq_smul_one] at hc
  obtain rfl : c • 𝟙 (𝟙_ C) = t := hc
  have hcc : c * c = c := smul_left_injective k h0 (by simpa [smul_smul] using htt)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with rfl | rfl
  · exact Or.inl (zero_smul _ _)
  · exact Or.inr (one_smul _ _)

/-- The vector spaces graded by the group of order two have a small model. -/
theorem exists_small_graded : ∃ C : FinTensorCat.{0, 0, 0} ℂ, IsFusion ℂ C.carrier ∧
    IsTensorEquivalent ℂ C.carrier
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))) := by
  have := VecG.isFusion (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))
  obtain ⟨C, _, _, _, _, hC, e⟩ := exists_small_isFusion_isTensorEquivalent.{0, 0, 0} ℂ
    (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)))
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hr := IsMultitensor.rigid (k := ℂ) (C := C)
  exact ⟨{  carrier := C
            isFiniteAbelian := inferInstance
            tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid ℂ C hr
            rigid := hr }, hC, e⟩

/-- There is a small indecomposable multifusion category whose centre is not the category of vector
spaces. -/
theorem exists_not_isBraidedEquivalent_center : ∃ C : FinTensorCat.{0, 0, 0} ℂ,
    IsIndecomposableMultifusion ℂ C.carrier ∧
      ¬ IsBraidedEquivalent ℂ (DrinfeldCenter.linearMonoidalCat ℂ C.carrier)
        (FGModuleCat.{0} ℂ) := by
  obtain ⟨C, _, e⟩ := exists_small_graded
  refine ⟨C, isIndecomposableMultifusion_of_isFusion ℂ C.carrier, fun h => ?_⟩
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))
  let _ : BraidedCategory D := VecG.braidedCategory (VecG.sVecCocycle ℂ)
  have hZ := (DrinfeldCenter.isBraidedEquivalent_of_isTensorEquivalent
    (DrinfeldCenter.isInherited ℂ C.carrier) (DrinfeldCenter.isInherited ℂ D) e).symm.trans h
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let X : D := VecG.single ℂ _ g
  let Z : DrinfeldCenter D := (Center.ofBraided D).obj X
  obtain ⟨n, p, i, hs⟩ := exists_sum_through_unit hZ.isTensorEquivalent Z
  have hp (a : Fin n) : p a = 0 := DrinfeldCenter.hom_ext
    (VecG.single_hom_eq_zero (show g ≠ 1 by decide) ((DrinfeldCenter.forget D).map (p a)))
  refine VecG.id_single_ne_zero (k := ℂ) g (congrArg (DrinfeldCenter.forget D).map
    (show 𝟙 Z = 0 from hs.symm.trans (Finset.sum_eq_zero fun a _ => ?_)))
  rw [hp, zero_comp]

/-- There is a small nonzero semisimple bimodule category between indecomposable multifusion
categories whose endofunctors do not form a fusion category. -/
theorem exists_not_isFusion_endBimodule : ∃ (C D : FinTensorCat.{0, 0, 0} ℂ)
    (M : FinBimodCat ℂ C D), (IsIndecomposableMultifusion ℂ C.carrier ∧
      IsIndecomposableMultifusion ℂ D.carrier ∧ IsSemisimple M.carrier ∧
        ∃ m : M.carrier, ¬ IsZero m) ∧ ¬ IsFusion ℂ M.endBimodule.carrier := by
  obtain ⟨C, _, -⟩ := exists_small_graded
  have hi := isIndecomposableMultifusion_of_isFusion ℂ C.carrier
  have hs : IsSemisimple C.carrier := IsMultifusion.toIsSemisimple (k := ℂ)
  have := IsFusion.simple_unit ℂ C.carrier
  have h0 := id_nonzero (𝟙_ C.carrier)
  exact ⟨C, C, squareBimod C, ⟨hi, hi, (SemisimpleModuleCat.self C).isSemisimple_square,
    (𝟙_ C.carrier, 𝟙_ C.carrier), fun h => h0 (congrArg Prod.fst (h.eq_of_src (𝟙 _) 0))⟩,
    not_isFusion_endBimodule_squareBimod C h0⟩

/-- There is a small multifusion category whose centre is not a fusion category. -/
theorem exists_not_isFusion_center : ∃ C : FinTensorCat.{0, 0, 0} ℂ, IsMultifusion ℂ C.carrier ∧
    ¬ IsFusion ℂ (DrinfeldCenter.linearMonoidalCat ℂ C.carrier) := by
  obtain ⟨C, _, -⟩ := exists_small_graded
  have hs : IsSemisimple C.carrier := IsMultifusion.toIsSemisimple (k := ℂ)
  have := IsFusion.simple_unit ℂ C.carrier
  exact ⟨squareTensor C, isMultifusion_squareTensor C,
    not_isFusion_center_squareTensor C (id_nonzero _)⟩

end FurtherTheorems.CentreMonoidality

end
