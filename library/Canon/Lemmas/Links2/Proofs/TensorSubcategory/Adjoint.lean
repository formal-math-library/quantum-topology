import Canon.CategoryTheory.Monoidal.Fusion.FrobeniusPerron
import Canon.Other.Proofs.Lemmas.Category.Grading.AdjointSubcategory

/-!
# The adjoint subcategory of a tensor subcategory

The adjoint subcategory of a semisimple rigid category is the smallest class of objects that
contains the unit and the products `X ⊗ Xᘁ` of the simple objects with their duals and is closed
under the operations of the category.  The official notion asks for closure under the duals `Xᘁ`
only, and describes the adjoint subcategory of a whole category; the other notion asks for closure
under both duals, and describes that of any tensor subcategory.  They agree.

## Main results

* `adjoint_prop_iff`: the objects of `Canon.TensorSubcategory.adjoint S` are those of the official
  `MonoidalCategory.adjointSubcategory` of the category `S`, for every tensor subcategory `S`.
* `adjoint_top_prop`: the special case of the whole category.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing ObjectProperty
open scoped ZeroObject

namespace Published2.Links.TensorSubcategory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A class of objects of an abelian category that contains an object and is closed under
subobjects and direct sums of two objects is closed under finite products. -/
theorem isClosedUnderFiniteProducts {P : ObjectProperty C} {U : C} (hU : P U)
    (hs : ∀ {Y Z : C} (f : Y ⟶ Z) [Mono f], P Z → P Y) (hb : ∀ {Y Z : C}, P Y → P Z → P (Y ⊞ Z)) :
    P.IsClosedUnderFiniteProducts := by
  have h₁ : P.IsClosedUnderIsomorphisms := ⟨fun e h => hs e.inv h⟩
  have h₂ : P.ContainsZero := ⟨0, isZero_zero C, hs (0 : (0 : C) ⟶ U) hU⟩
  have h₃ : P.IsClosedUnderBinaryProducts := ⟨fun X ⟨p⟩ => by
    let e : p.diag ≅ pair (p.diag.obj ⟨.left⟩) (p.diag.obj ⟨.right⟩) := diagramIsoPair _
    exact P.prop_of_iso (IsLimit.conePointsIsoOfNatIso (BinaryBiproduct.isLimit _ _) p.isLimit
      e.symm) (hb (p.prop_diag_obj _) (p.prop_diag_obj _))⟩
  exact .mk'

variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [Canon.IsSemisimpleCategory C]

/-- A simple object of a semisimple rigid category is isomorphic to its double dual. -/
theorem nonempty_doubleDual_iso (X : C) [Simple X] : Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) := by
  have := Canon.SimpleDuals.simple_rightDual X
  have := Canon.SimpleDuals.simple_rightDual (Xᘁ : C)
  obtain ⟨S, _, r, hr⟩ := Canon.exists_simple_retract_comp_ne_zero
    (Canon.SimpleDuals.coevaluation_ne_zero (X := X) (Y := (Xᘁ : C)) (id_nonzero X))
  obtain ⟨q, hq⟩ := Canon.exists_hom_back _ hr
  let E := tensorRightHomEquiv X (Xᘁ : C) ((Xᘁ : C)ᘁ : C) (𝟙_ C)
  have hE : E (q ≫ r.i) ≫ (λ_ _).hom ≠ 0 := fun h => hq <| by
    have h0 : E (q ≫ r.i) = E 0 := by
      rw [← cancel_mono (λ_ ((Xᘁ : C)ᘁ : C)).hom, h]
      simp [E, tensorRightHomEquiv]
    rw [← Category.comp_id q, ← r.retract, ← Category.assoc, E.injective h0, zero_comp]
  have := isIso_of_hom_simple hE
  exact ⟨asIso (E (q ≫ r.i) ≫ (λ_ _).hom)⟩

/-- A class of objects of a semisimple rigid category that contains the unit and is closed under
tensor products, the duals `Xᘁ`, subobjects, quotients and direct sums of two objects is closed
under the duals `ᘁX` as well, so it is a tensor subcategory. -/
def ofRightDuals (P : ObjectProperty C) (h₁ : P (𝟙_ C))
    (h₂ : ∀ {Y Z : C}, P Y → P Z → P (Y ⊗ Z)) (h₃ : ∀ {Y : C}, P Y → P Yᘁ)
    (h₄ : ∀ {Y Z : C} (f : Y ⟶ Z) [Mono f], P Z → P Y)
    (h₅ : ∀ {Y Z : C} (f : Y ⟶ Z) [Epi f], P Y → P Z)
    (h₆ : ∀ {Y Z : C}, P Y → P Z → P (Y ⊞ Z)) : Canon.TensorSubcategory C where
  prop := P
  prop_unit := h₁
  prop_tensor _ _ := h₂
  prop_rightDual _ := h₃
  prop_leftDual X hX := by
    have := isClosedUnderFiniteProducts h₁ h₄ h₆
    have := CategoryTheory.Abelian.hasFiniteBiproducts (C := C)
    obtain ⟨n, Z, p, s, hZ, hsp, htot⟩ :=
      (Canon.IsSemisimpleCategory.isSemisimpleObject (ᘁX : C)).exists_total
    have hmem (i : Fin n) : P (Z i) := by
      have := hZ i
      obtain ⟨e⟩ := nonempty_doubleDual_iso (Z i)
      have r := (Canon.SimpleDuals.retractRightDual (⟨s i, p i, hsp i⟩ : Retract (Z i) _)).trans
        (.ofIso (rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact HasLeftDual.exact))
      exact h₄ e.hom (h₃ (h₄ r.i hX))
    have r : Retract (ᘁX : C) (⨁ Z) :=
      ⟨biproduct.lift p, biproduct.desc s, by rw [biproduct.lift_desc, htot]⟩
    exact h₄ r.i (P.prop_of_isLimit (biproduct.isLimit Z) fun j => hmem j.as)
  isClosedUnderSubobjects := ⟨fun f _ h => h₄ f h⟩
  isClosedUnderQuotients := ⟨fun f _ h => h₅ f h⟩
  isClosedUnderFiniteProducts := isClosedUnderFiniteProducts h₁ h₄ h₆

omit [Canon.IsSemisimpleCategory C] in
/-- A tensor subcategory is closed under direct sums of two objects. -/
theorem prop_biprod (T : Canon.TensorSubcategory C) {Y Z : C} (hY : T.prop Y) (hZ : T.prop Z) :
    T.prop (Y ⊞ Z) :=
  T.prop.prop_of_isLimit (BinaryBiproduct.isLimit _ _) (by rintro ⟨_ | _⟩ <;> assumption)

variable (C) in
/-- The adjoint subcategory of a semisimple rigid category, taken as a tensor subcategory of
itself, is the official adjoint subcategory. -/
theorem adjoint_top_prop :
    (⊤ : Canon.TensorSubcategory C).adjoint.prop = adjointSubcategory C := by
  refine funext fun X => propext ⟨fun h P h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_, fun h T hT => ?_⟩
  · exact h (ofRightDuals P h₁ h₂ h₃ h₄ h₅ h₆) fun Y hY _ => h₇ Y hY
  · exact h T.prop T.prop_unit (T.prop_tensor _ _) (T.prop_rightDual _)
      (fun f _ => T.prop.prop_of_mono f) (fun f _ => T.prop.prop_of_epi f) (prop_biprod T)
      fun Y hY => hT Y trivial

/-- The adjoint subcategory of a tensor subcategory `S` of a semisimple rigid category consists of
the objects of the official adjoint subcategory of the category `S`. -/
theorem adjoint_prop_iff (S : Canon.TensorSubcategory C) (X : C) :
    S.adjoint.prop X ↔ ∃ hX : S.prop X, adjointSubcategory S.prop.FullSubcategory ⟨X, hX⟩ := by
  constructor
  · intro h
    refine ⟨S.adjoint_le_self X h, ?_⟩
    rw [← adjoint_top_prop]
    intro T hT
    let P : ObjectProperty C := fun Y => ∃ hY : S.prop Y, T.prop ⟨Y, hY⟩
    have hP : P X := h (ofRightDuals P ⟨S.prop_unit, T.prop_unit⟩
      (fun ⟨hY, hY'⟩ ⟨hZ, hZ'⟩ => ⟨S.prop_tensor _ _ hY hZ, T.prop_tensor _ _ hY' hZ'⟩)
      (fun ⟨hY, hY'⟩ => ⟨S.prop_rightDual _ hY, T.prop_rightDual _ hY'⟩)
      (fun {Y Z} f hf ⟨hZ, hZ'⟩ => ⟨S.prop.prop_of_mono f hZ, by
        let g : (⟨Y, S.prop.prop_of_mono f hZ⟩ : S.prop.FullSubcategory) ⟶ ⟨Z, hZ⟩ := homMk f
        have : Mono g := S.prop.ι.mono_of_mono_map hf
        exact T.prop.prop_of_mono g hZ'⟩)
      (fun {Y Z} f hf ⟨hY, hY'⟩ => ⟨S.prop.prop_of_epi f hY, by
        let g : (⟨Y, hY⟩ : S.prop.FullSubcategory) ⟶ ⟨Z, S.prop.prop_of_epi f hY⟩ := homMk f
        have : Epi g := S.prop.ι.epi_of_epi_map hf
        exact T.prop.prop_of_epi g hY'⟩)
      fun {Y Z} ⟨hY, hY'⟩ ⟨hZ, hZ'⟩ => by
        have hYZ : S.prop (Y ⊞ Z) := prop_biprod S hY hZ
        refine ⟨hYZ, T.prop.prop_of_retract (?_ : Retract (⟨Y ⊞ Z, hYZ⟩ : S.prop.FullSubcategory)
          (⟨Y, hY⟩ ⊞ ⟨Z, hZ⟩)) (prop_biprod T hY' hZ')⟩
        exact ⟨biprod.lift (homMk biprod.fst) (homMk biprod.snd),
          biprod.desc (homMk biprod.inl) (homMk biprod.inr), by
            rw [biprod.lift_desc]; exact hom_ext _ biprod.total⟩)
      fun Y hY' hY => ⟨_, @hT ⟨Y, hY⟩ (S.simple_iff.2 hY') trivial⟩
    exact hP.2
  · rintro ⟨hX, h⟩ T hT
    refine h (fun Y => T.prop Y.obj) T.prop_unit (T.prop_tensor _ _) (T.prop_rightDual _)
      (fun f _ hZ => ?_) (fun f _ hY => ?_) (fun {Y Z} hY hZ => ?_) fun Y hY => ?_
    · exact T.prop.prop_of_retract ((Canon.exists_retract_of_mono f).choose.map S.prop.ι) hZ
    · exact T.prop.prop_of_retract ((Canon.exists_retract_of_epi f).choose.map S.prop.ι) hY
    · exact T.prop.prop_of_retract ⟨biprod.lift (biprod.fst : Y ⊞ Z ⟶ Y).hom
        (biprod.snd : Y ⊞ Z ⟶ Z).hom, biprod.desc (biprod.inl : Y ⟶ Y ⊞ Z).hom
        (biprod.inr : Z ⟶ Y ⊞ Z).hom, by
          rw [biprod.lift_desc]
          exact congrArg (fun f => f.hom) (biprod.total (X := Y) (Y := Z))⟩ (prop_biprod T hY hZ)
    · have := S.simple_iff.1 hY
      exact hT Y.obj Y.property

end Published2.Links.TensorSubcategory
