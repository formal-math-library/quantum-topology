/-
The universal grading of a semisimple tensor category.
-/
import Canon.Lemmas.FurtherNotions.UpperCentral.Functor
import Canon.Lemmas.FurtherNotions.UpperCentral.SerreSubcategory
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleDual
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The universal grading of a semisimple tensor category

Let `C` be a semisimple abelian monoidal category with duals and simple unit object; it may have
infinitely many simple objects. Its adjoint subcategory is the component of degree `1` of a faithful
grading of `C`. The degrees are the classes of the non-zero objects `P`, such as the simple objects,
for which `P ⊗ Pᘁ` lies in the adjoint subcategory. Two such objects `P` and `Q` have the same
degree when `P ⊗ Qᘁ` lies in the adjoint subcategory.

* `FurtherNotions.UpperCentral.universalGrading`, `FurtherNotions.UpperCentral.universalGrading_isFaithful`
* `FurtherNotions.UpperCentral.universalGrading_component_one`
-/

namespace FurtherNotions.UpperCentral

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe v u

section Exact

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C)

/-- Tensoring on the left with an object that has a right dual preserves finite limits. -/
theorem preservesFiniteLimits_tensorLeft [HasRightDual X] :
    PreservesFiniteLimits (tensorLeft X) := by
  have := (tensorLeftAdjunction X Xᘁ).rightAdjoint_preservesLimits
  infer_instance

/-- Tensoring on the left with an object that has a left dual preserves finite colimits. -/
theorem preservesFiniteColimits_tensorLeft [HasLeftDual X] :
    PreservesFiniteColimits (tensorLeft X) := by
  have := (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
  infer_instance

/-- Tensoring on the right with an object that has a left dual preserves finite limits. -/
theorem preservesFiniteLimits_tensorRight [HasLeftDual X] :
    PreservesFiniteLimits (tensorRight X) := by
  have := (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
  infer_instance

/-- Tensoring on the right with an object that has a right dual preserves finite colimits. -/
theorem preservesFiniteColimits_tensorRight [HasRightDual X] :
    PreservesFiniteColimits (tensorRight X) := by
  have := (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
  infer_instance

end Exact

attribute [local instance] preservesFiniteLimits_tensorLeft preservesFiniteColimits_tensorLeft
  preservesFiniteLimits_tensorRight preservesFiniteColimits_tensorRight

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] [MonoidalPreadditive C] [Simple (𝟙_ C)]

omit [RightRigidCategory C] [LeftRigidCategory C] [Simple (𝟙_ C)] in
/-- A right dual of a zero object is a zero object. -/
theorem isZero_of_exactPairing (X Y : C) [ExactPairing X Y] (h : IsZero X) : IsZero Y := by
  have hε : ε_ X Y = 0 := ((tensorLeft Y).map_isZero h).eq_of_src _ _
  have h1 := ExactPairing.coevaluation_evaluation X Y
  rw [hε, MonoidalPreadditive.zero_whiskerRight, comp_zero, comp_zero] at h1
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (λ_ Y).inv, ← cancel_epi (ρ_ Y).hom]
  simpa using h1.symm

section Contraction

variable (P P' : C) [ExactPairing P P'] (hP : ¬ IsZero P)

include hP

omit [RightRigidCategory C] [LeftRigidCategory C] in
/-- The coevaluation of a non-zero object is a monomorphism, because the unit object is simple. -/
theorem mono_coevaluation : Mono (η_ P P') :=
  mono_of_nonzero_from_simple fun h => hP ((IsZero.iff_id_eq_zero _).2 (by
    have h1 := ExactPairing.evaluation_coevaluation P P'
    rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h1
    rw [← cancel_mono (ρ_ P).inv, ← cancel_epi (λ_ P).hom]
    simpa using h1.symm))

omit [RightRigidCategory C] [LeftRigidCategory C] in
/-- The evaluation of a non-zero object is an epimorphism, because the unit object is simple. -/
theorem epi_evaluation : Epi (ε_ P P') :=
  epi_of_nonzero_to_simple fun h => hP ((IsZero.iff_id_eq_zero _).2 (by
    have h1 := ExactPairing.evaluation_coevaluation P P'
    rw [h, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at h1
    rw [← cancel_mono (ρ_ P).inv, ← cancel_epi (λ_ P).hom]
    simpa using h1.symm))

variable {A : ObjectProperty C} (hA : A.IsSerreTensorSubcategory) {X Y : C}

include hA

/-- Contraction of two dual objects in the middle of a product: if a tensor Serre subcategory
contains `X ⊗ P` and `P' ⊗ Y`, where `P'` is a right dual of the non-zero object `P`, then it
contains `X ⊗ Y`. -/
theorem prop_tensor_of_coevaluation (hX : A (X ⊗ P)) (hY : A (P' ⊗ Y)) : A (X ⊗ Y) := by
  have := hA.1
  have := hA.2.1
  have := mono_coevaluation P P' hP
  have : Mono (η_ P P' ▷ Y) := (tensorRight Y).map_mono _
  have : Mono (X ◁ ((λ_ Y).inv ≫ η_ P P' ▷ Y ≫ (α_ P P' Y).hom)) := (tensorLeft X).map_mono _
  exact A.prop_of_mono
    (X ◁ ((λ_ Y).inv ≫ η_ P P' ▷ Y ≫ (α_ P P' Y).hom) ≫ (α_ X P (P' ⊗ Y)).inv)
    (A.prop_tensor hX hY)

/-- Contraction of two dual objects in the middle of a product: if a tensor Serre subcategory
contains `X ⊗ P'` and `P ⊗ Y`, where `P'` is a right dual of the non-zero object `P`, then it
contains `X ⊗ Y`. -/
theorem prop_tensor_of_evaluation (hX : A (X ⊗ P')) (hY : A (P ⊗ Y)) : A (X ⊗ Y) := by
  have := hA.1
  have := hA.2.1
  have := epi_evaluation P P' hP
  have : Epi (ε_ P P' ▷ Y) := (tensorRight Y).map_epi _
  have : Epi (X ◁ ((α_ P' P Y).inv ≫ ε_ P P' ▷ Y ≫ (λ_ Y).hom)) := (tensorLeft X).map_epi _
  exact A.prop_of_epi
    ((α_ X P' (P ⊗ Y)).hom ≫ X ◁ ((α_ P' P Y).inv ≫ ε_ P P' ▷ Y ≫ (λ_ Y).hom))
    (A.prop_tensor hX hY)

end Contraction

omit [MonoidalPreadditive C] [Simple (𝟙_ C)] in
/-- A tensor Serre subcategory that contains `X ⊗ Yᘁ` contains its left dual `Y ⊗ ᘁX`. -/
theorem prop_tensor_leftDual {A : ObjectProperty C} (hA : A.IsSerreTensorSubcategory) {X Y : C}
    (h : A (X ⊗ Yᘁ)) : A (Y ⊗ ᘁX) :=
  prop_of_exactPairing_right hA (Y ⊗ ᘁX) (X ⊗ Yᘁ) h

variable [IsSemisimple C]

/-- If a tensor Serre subcategory `A` contains `S ⊗ Sᘁ` for every simple object `S`, then it
contains `Q ⊗ Qᘁ` for `Q = P ⊗ X` with `X` simple and `A (P ⊗ Pᘁ)`. -/
theorem prop_tensor_tensor_simple {A : ObjectProperty C} (hA : A.IsSerreTensorSubcategory)
    (hs : ∀ S : C, Simple S → A (S ⊗ Sᘁ)) {P X : C} (hP : A (P ⊗ Pᘁ)) (hX : Simple X) :
    A ((P ⊗ X) ⊗ (P ⊗ X)ᘁ) := by
  have := hA.1
  have := hA.2.1
  by_cases h0 : IsZero (P ⊗ X)
  · exact A.prop_of_isZero ((tensorRight (P ⊗ X)ᘁ).map_isZero h0)
  obtain ⟨Z, hZ, i, p, hip⟩ :=
    (IsSemisimple.isSemisimpleObject (P ⊗ X)).exists_simple_retract h0
  let g : Pᘁ ⊗ Z ⟶ X := (tensorLeftHomEquiv Z P Pᘁ X).symm i
  have hg : g ≠ 0 := fun h => id_nonzero Z (by
    rw [← hip, ← (tensorLeftHomEquiv Z P Pᘁ X).apply_symm_apply i]
    change tensorLeftHomEquiv Z P Pᘁ X g ≫ p = 0
    rw [h]
    simp [tensorLeftHomEquiv])
  have : Epi g := epi_of_nonzero_to_simple hg
  have : Epi (P ◁ g) := (tensorLeft P).map_epi g
  have : Epi ((P ◁ g) ▷ Zᘁ) := (tensorRight Zᘁ).map_epi (P ◁ g)
  have h1 : A ((P ⊗ X) ⊗ Zᘁ) := A.prop_of_epi ((P ◁ g) ▷ Zᘁ) (A.prop_of_iso
    ((α_ (P ⊗ Pᘁ) Z Zᘁ).symm ≪≫ whiskerRightIso (α_ P Pᘁ Z) Zᘁ) (A.prop_tensor hP (hs Z hZ)))
  exact prop_of_exactPairing_left hA ((P ⊗ X) ⊗ ᘁ(P ⊗ X)) ((P ⊗ X) ⊗ (P ⊗ X)ᘁ)
    (prop_tensor_of_evaluation Z Zᘁ (Simple.not_isZero Z) hA h1 (prop_tensor_leftDual hA h1))

/-- If the adjoint subcategory contains `P ⊗ Pᘁ` for a non-zero object `P`, then it contains
`P ⊗ V ⊗ Pᘁ` for each of its objects `V`. -/
theorem adjointSeries_one_conj {P V : C} (hP0 : ¬ IsZero P) (hP : adjointSeries C 1 (P ⊗ Pᘁ))
    (hV : adjointSeries C 1 V) : adjointSeries C 1 ((P ⊗ V) ⊗ Pᘁ) := by
  have hA := isSerreTensorSubcategory_adjointSeries (C := C) 1
  have := hA.1
  have := hA.2.1
  have := comp_preservesFiniteLimits (tensorLeft P) (tensorRight Pᘁ)
  have := comp_preservesFiniteColimits (tensorLeft P) (tensorRight Pᘁ)
  refine hV ((adjointSeries C 1).inverseImage (tensorLeft P ⋙ tensorRight Pᘁ))
    ⟨inferInstance, ?_, fun W hW => ⟨?_, ?_⟩⟩ fun X hX _ => ?_
  · exact
      { prop_unit := (adjointSeries C 1).prop_of_iso (whiskerRightIso (ρ_ P).symm Pᘁ) hP
        prop_tensor := fun V W hV hW => (adjointSeries C 1).prop_of_iso
          ((α_ (P ⊗ V) W Pᘁ).symm ≪≫ whiskerRightIso (α_ P V W) Pᘁ)
          (prop_tensor_of_evaluation P Pᘁ hP0 hA hV
            ((adjointSeries C 1).prop_of_iso (α_ P W Pᘁ) hW)) }
  · have h1 : adjointSeries C 1 ((P ⊗ W) ⊗ ᘁP) :=
      prop_tensor_of_evaluation P Pᘁ hP0 hA hW (prop_tensor_leftDual hA hP)
    exact (adjointSeries C 1).prop_of_iso (α_ P Wᘁ Pᘁ).symm
      (prop_of_exactPairing_left hA ((P ⊗ W) ⊗ ᘁP) (P ⊗ (Wᘁ ⊗ Pᘁ)) h1)
  · have h1 : adjointSeries C 1 (P ⊗ ((ᘁW : C) ⊗ (ᘁP : C))) :=
      prop_of_exactPairing_right hA _ ((P ⊗ W) ⊗ Pᘁ) hW
    exact prop_tensor_of_coevaluation (ᘁP) P (fun h => hP0 (isZero_of_exactPairing (ᘁP) P h)) hA
      ((adjointSeries C 1).prop_of_iso (α_ P (ᘁW) (ᘁP)).symm h1) hP
  · exact (adjointSeries C 1).prop_of_iso
      (whiskerLeftIso (P ⊗ X) (rightDualIso (inferInstance : ExactPairing (P ⊗ X) (P ⊗ X)ᘁ)
        (inferInstance : ExactPairing (P ⊗ X) (Xᘁ ⊗ Pᘁ))) ≪≫
          (α_ (P ⊗ X) Xᘁ Pᘁ).symm ≪≫ whiskerRightIso (α_ P X Xᘁ) Pᘁ)
      (prop_tensor_tensor_simple hA
        (fun S hS => adjointSeries_succ_tensor 0 S Sᘁ hS trivial) hP hX)

/-- If the adjoint subcategory contains `P ⊗ Pᘁ`, `P ⊗ P'ᘁ` and `Q ⊗ Q'ᘁ`, with `P` not zero, then
it contains `P ⊗ Q ⊗ (P' ⊗ Q')ᘁ`. -/
theorem adjointSeries_one_tensor_tensor {P P' Q Q' : C} (hP0 : ¬ IsZero P)
    (hP : adjointSeries C 1 (P ⊗ Pᘁ)) (hPP' : adjointSeries C 1 (P ⊗ P'ᘁ))
    (hQQ' : adjointSeries C 1 (Q ⊗ Q'ᘁ)) : adjointSeries C 1 ((P ⊗ Q) ⊗ (P' ⊗ Q')ᘁ) := by
  have hA := isSerreTensorSubcategory_adjointSeries (C := C) 1
  have := hA.1
  exact (adjointSeries C 1).prop_of_iso
    (whiskerRightIso (α_ P Q Q'ᘁ).symm P'ᘁ ≪≫ α_ (P ⊗ Q) Q'ᘁ P'ᘁ ≪≫
      whiskerLeftIso (P ⊗ Q) (rightDualIso
        (inferInstance : ExactPairing (P' ⊗ Q') (Q'ᘁ ⊗ P'ᘁ))
        (inferInstance : ExactPairing (P' ⊗ Q') (P' ⊗ Q')ᘁ)))
    (prop_tensor_of_evaluation P Pᘁ hP0 hA (adjointSeries_one_conj hP0 hP hQQ') hPP')

omit [IsSemisimple C] in
/-- The tensor product of two non-zero objects is not zero. -/
theorem not_isZero_tensor {P Q : C} (hP : ¬ IsZero P) (hQ : ¬ IsZero Q) : ¬ IsZero (P ⊗ Q) :=
  fun h => hQ <| by
    have := epi_evaluation P Pᘁ hP
    have : Epi (ε_ P Pᘁ ▷ Q) := (tensorRight Q).map_epi _
    exact (IsZero.of_epi ((α_ Pᘁ P Q).inv ≫ ε_ P Pᘁ ▷ Q)
      ((tensorLeft Pᘁ).map_isZero h)).of_iso (λ_ Q).symm

variable (C) in
/-- Two non-zero objects `P` and `Q` for which `P ⊗ Pᘁ` and `Q ⊗ Qᘁ` lie in the adjoint subcategory
are equivalent when `P ⊗ Qᘁ` lies in the adjoint subcategory. -/
def adjointSetoid : Setoid {P : C // ¬ IsZero P ∧ adjointSeries C 1 (P ⊗ Pᘁ)} where
  r P Q := adjointSeries C 1 (P.1 ⊗ Q.1ᘁ)
  iseqv :=
    have hA := isSerreTensorSubcategory_adjointSeries (C := C) 1
    { refl := fun P => P.2.2
      symm := fun {P _} h => prop_tensor_of_coevaluation (ᘁP.1) P.1
        (fun h0 => P.2.1 (isZero_of_exactPairing (ᘁP.1) P.1 h0)) hA (prop_tensor_leftDual hA h)
        P.2.2
      trans := fun {_ Q _} h h' => prop_tensor_of_evaluation Q.1 Q.1ᘁ Q.2.1 hA h h' }

variable (C) in
/-- The group of the universal grading: the classes of the non-zero objects `P` for which `P ⊗ Pᘁ`
lies in the adjoint subcategory. -/
abbrev UniversalGroup : Type u := Quotient (adjointSetoid C)

/-- The classes of objects are multiplied by the tensor product. -/
instance : Mul (UniversalGroup C) where
  mul := Quotient.map₂ (fun P Q => ⟨P.1 ⊗ Q.1, not_isZero_tensor P.2.1 Q.2.1,
      adjointSeries_one_tensor_tensor P.2.1 P.2.2 P.2.2 Q.2.2⟩)
    fun P _ h _ _ h' => adjointSeries_one_tensor_tensor P.2.1 P.2.2 h h'

/-- The class of the unit object. -/
instance : One (UniversalGroup C) where
  one := ⟦⟨𝟙_ C, Simple.not_isZero _, adjointSeries_succ_tensor 0 _ _ inferInstance trivial⟩⟧

/-- Every class contains a simple object. -/
theorem exists_simple_mk_eq (a : UniversalGroup C) :
    ∃ (S : C) (hS : Simple S), ⟦⟨S, Simple.not_isZero S,
      adjointSeries_succ_tensor 0 S Sᘁ hS trivial⟩⟧ = a := by
  obtain ⟨P, hP0, hP⟩ := a
  have := (isSerreTensorSubcategory_adjointSeries (C := C) 1).1
  obtain ⟨S, hS, i, p, hip⟩ := (IsSemisimple.isSemisimpleObject P).exists_simple_retract hP0
  have : Mono i := SplitMono.mono ⟨p, hip⟩
  have : Mono (i ▷ Pᘁ) := (tensorRight Pᘁ).map_mono i
  exact ⟨S, hS, Quotient.sound ((adjointSeries C 1).prop_of_mono (i ▷ Pᘁ) hP)⟩

omit [MonoidalPreadditive C] [Simple (𝟙_ C)] [IsSemisimple C] in
/-- An object lies in the adjoint subcategory exactly when its product with a right dual of the unit
object does. -/
theorem adjointSeries_one_tensor_iff (Z Y : C) [ExactPairing (𝟙_ C) Y] :
    adjointSeries C 1 (Z ⊗ Y) ↔ adjointSeries C 1 Z :=
  have := (isSerreTensorSubcategory_adjointSeries (C := C) 1).1
  (adjointSeries C 1).prop_iff_of_iso
    (whiskerLeftIso Z (rightDualIso (X := 𝟙_ C) inferInstance exactPairingUnit) ≪≫ ρ_ Z)

/-- Every class has a left inverse, the class of a left dual of a simple object in it. -/
theorem exists_mul_eq_one (a : UniversalGroup C) : ∃ b : UniversalGroup C, b * a = 1 := by
  obtain ⟨S, hS, rfl⟩ := exists_simple_mk_eq a
  have h : Simple (ᘁS : C) := simple_of_simple_rightDual (ᘁS) S (fun Z => ⟨Zᘁ, ⟨inferInstance⟩⟩)
    fun Z => ⟨ᘁZ, ⟨inferInstance⟩⟩
  refine ⟨⟦⟨(ᘁS : C), Simple.not_isZero _, adjointSeries_succ_tensor 0 (ᘁS) _ h trivial⟩⟧,
    Quotient.sound ?_⟩
  exact (adjointSeries_one_tensor_iff _ _).2 (adjointSeries_succ_tensor 0 (ᘁS : C) S h trivial)

/-- The classes of objects form a group under the tensor product. -/
noncomputable instance : Group (UniversalGroup C) :=
  let _ : Inv (UniversalGroup C) := ⟨fun a => (exists_mul_eq_one a).choose⟩
  have hiso {P Q : {P : C // ¬ IsZero P ∧ adjointSeries C 1 (P ⊗ Pᘁ)}} (e : P.1 ≅ Q.1) :
      (⟦P⟧ : UniversalGroup C) = ⟦Q⟧ :=
    have := (isSerreTensorSubcategory_adjointSeries (C := C) 1).1
    Quotient.sound ((adjointSeries C 1).prop_of_iso (whiskerRightIso e.symm Q.1ᘁ) Q.2.2)
  .ofLeftAxioms (Quotient.ind fun P => Quotient.ind fun Q => Quotient.ind fun R =>
      hiso (α_ P.1 Q.1 R.1))
    (Quotient.ind fun P => hiso (λ_ P.1)) fun a => (exists_mul_eq_one a).choose_spec

variable (C) in
/-- The components of the universal grading: the objects `Z` for which `Z ⊗ Pᘁ` lies in the adjoint
subcategory, for any `P` in the class. -/
def universalComponent : UniversalGroup C → ObjectProperty C :=
  Quotient.lift (fun P Z => adjointSeries C 1 (Z ⊗ P.1ᘁ)) fun P Q h => by
    have hA := isSerreTensorSubcategory_adjointSeries (C := C) 1
    ext Z
    exact ⟨fun hZ => prop_tensor_of_evaluation P.1 P.1ᘁ P.2.1 hA hZ h,
      fun hZ => prop_tensor_of_evaluation Q.1 Q.1ᘁ Q.2.1 hA hZ ((adjointSetoid C).symm h)⟩

omit [IsSemisimple C] in
/-- Each component of the universal grading is a Serre class. -/
theorem isSerreClass_universalComponent (a : UniversalGroup C) :
    (universalComponent C a).IsSerreClass := by
  obtain ⟨P⟩ := a
  have := (isSerreTensorSubcategory_adjointSeries (C := C) 1).1
  exact inferInstanceAs ((adjointSeries C 1).inverseImage (tensorRight P.1ᘁ)).IsSerreClass

variable (C) in
/-- **The universal grading of a semisimple tensor category.** -/
noncomputable def universalGrading : Grading (UniversalGroup C) C :=
  .ofTensorAdditive (universalComponent C)
    (fun {a b} => by
      obtain ⟨P⟩ := a
      obtain ⟨Q⟩ := b
      intro X Y hX hY
      have hA := isSerreTensorSubcategory_adjointSeries (C := C) 1
      have := hA.1
      exact (adjointSeries C 1).prop_of_iso
        (whiskerLeftIso X (α_ Y Q.1ᘁ P.1ᘁ) ≪≫ (α_ X Y (Q.1ᘁ ⊗ P.1ᘁ)).symm ≪≫
          whiskerLeftIso (X ⊗ Y) (rightDualIso
            (inferInstance : ExactPairing (P.1 ⊗ Q.1) (Q.1ᘁ ⊗ P.1ᘁ))
            (inferInstance : ExactPairing (P.1 ⊗ Q.1) (P.1 ⊗ Q.1)ᘁ)))
        (prop_tensor_of_evaluation P.1 P.1ᘁ P.2.1 hA hX ((adjointSeries C 1).prop_of_iso
          (α_ P.1 (Y ⊗ Q.1ᘁ) P.1ᘁ) (adjointSeries_one_conj P.2.1 P.2.2 hY))))
    (fun {a b} => by
      obtain ⟨P⟩ := a
      obtain ⟨Q⟩ := b
      intro hne X Y hX hY f
      have hA := isSerreTensorSubcategory_adjointSeries (C := C) 1
      have := hA.1
      by_contra hf
      have h1 : Epi (factorThruImage f ▷ P.1ᘁ) := (tensorRight P.1ᘁ).map_epi _
      have h2 : Mono (image.ι f ▷ Q.1ᘁ) := (tensorRight Q.1ᘁ).map_mono _
      exact hne (Quotient.sound (prop_tensor_of_coevaluation (ᘁ(image f)) (image f)
        (fun h => hf (by
          rw [← image.fac f, (isZero_of_exactPairing (ᘁ(image f)) (image f) h).eq_of_src
            (image.ι f) 0, comp_zero])) hA
        (prop_tensor_leftDual hA ((adjointSeries C 1).prop_of_epi (factorThruImage f ▷ P.1ᘁ) hX))
        ((adjointSeries C 1).prop_of_mono (image.ι f ▷ Q.1ᘁ) hY))))
    (fun X => by
      obtain ⟨n, S, b, hS, hb, e⟩ := IsSemisimple.isSemisimpleObject X
      exact ⟨n, fun i => ⟦⟨S i, Simple.not_isZero _,
        adjointSeries_succ_tensor 0 (S i) _ (hS i) trivial⟩⟧, S, b,
        fun i => adjointSeries_succ_tensor 0 (S i) _ (hS i) trivial, hb, e⟩)
    fun a n Y b hb h => by
      have := isSerreClass_universalComponent a
      have := isClosedUnderFiniteProducts (universalComponent C a)
      exact (universalComponent C a).prop_of_isLimit_fan hb.isLimit h

/-- Every component of the universal grading has a non-zero object. -/
theorem universalGrading_isFaithful : (universalGrading C).IsFaithful := by
  rintro ⟨P⟩
  exact ⟨P.1, P.2.2, P.2.1⟩

/-- The component of degree `1` of the universal grading is the adjoint subcategory. -/
theorem universalGrading_component_one : (universalGrading C).component 1 = adjointSeries C 1 := by
  ext Z
  exact adjointSeries_one_tensor_iff Z _

end FurtherNotions.UpperCentral
