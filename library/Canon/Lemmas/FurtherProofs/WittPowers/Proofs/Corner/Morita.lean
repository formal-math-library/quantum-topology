/-
The column of a simple direct summand of the unit as a Morita equivalence.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Units
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Inverse
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Sides
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Corner.Column
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Corner.Generator
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Corner.Multiples
import Canon.Lemmas.FurtherProofs.WittPowers.SubBimodule
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.Centring

/-!
# The column of a direct summand of the unit as a Morita equivalence

The objects of a multifusion category `C` that absorb a simple direct summand `U` of the unit form a
module category, with `U` as a generator.  If `U` is the only simple object `x` with
`x = U ⊗ x = x ⊗ U` and the central endomorphisms of the unit are scalars, this module category
makes `C` finitely equivalent to the vector spaces.

## Main definitions

* `FurtherProofs.WittPowers.columnBimod`: the column as a bimodule category.

## Main results

* `FurtherProofs.WittPowers.areFiniteEquivalent_regular_of_corner`: the equivalence.
-/

universe u

open CategoryTheory Limits MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells BraidedDualizability.Objects
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace FurtherProofs.WittPowers

section Absorbing

variable {C : Type*} [Category* C] [MonoidalCategory C] {U : C} (r : Retract U (𝟙_ C))

/-- The idempotent of a direct summand of the unit is the identity on it. -/
theorem whiskerRight_summand : (r.r ≫ r.i) ▷ U = 𝟙 _ := by
  have : IsSplitMono (𝟙_ C ◁ r.i) := ⟨⟨⟨𝟙_ C ◁ r.r, by
    rw [← MonoidalCategory.whiskerLeft_comp, r.retract, MonoidalCategory.whiskerLeft_id]⟩⟩⟩
  rw [← cancel_mono (𝟙_ C ◁ r.i), ← whisker_exchange]
  simp [← unitors_equal, ← unitors_inv_equal]

variable {r} in
/-- An object fixed from the left is its product with the direct summand. -/
theorem nonempty_iso_of_whiskerRight {X : C} (h : (r.r ≫ r.i) ▷ X = 𝟙 _) :
    Nonempty (X ≅ U ⊗ X) :=
  ⟨(λ_ X).symm ≪≫ ⟨r.r ▷ X, r.i ▷ X, by rw [← comp_whiskerRight, h],
    by rw [← comp_whiskerRight, r.retract, id_whiskerRight]⟩⟩

/-- An absorbing object is its product with the direct summand. -/
@[simps]
def absorbIso {X : C} (hX : absorbing r.r X) : X ⊗ U ≅ X where
  hom := X ◁ r.i ≫ (ρ_ X).hom
  inv := (ρ_ X).inv ≫ X ◁ r.r
  hom_inv_id := comp_eq_id r X
  inv_hom_id := comp_eq_id_of_absorbing r hX

end Absorbing

section Fixed

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] {e : 𝟙_ C ⟶ 𝟙_ C}

/-- A module functor keeps the objects on which an endomorphism of the unit acts trivially. -/
theorem actionHomLeft_obj_eq_id (F : M ⥤ N) [F.LeftLinear C] {g : M} (h : e ⊵ₗ g = 𝟙 _) :
    e ⊵ₗ F.obj g = 𝟙 _ := by
  rw [← cancel_mono (Functor.LeftLinear.μₗIso F (𝟙_ C) g).hom, Category.id_comp]
  refine (Functor.LaxLeftLinear.μₗ_naturality_left F e g).trans ?_
  rw [h, CategoryTheory.Functor.map_id, Category.comp_id]

/-- So does passing to a direct summand. -/
theorem actionHomLeft_eq_id_of_retract {x y : M} (r : Retract x y) (h : e ⊵ₗ y = 𝟙 _) :
    e ⊵ₗ x = 𝟙 _ := by
  have h' := (𝟙_ C ⊴ₗ r.i) ≫= h =≫ (𝟙_ C ⊴ₗ r.r)
  rw [Category.id_comp, ← MonoidalLeftAction.actionHomRight_comp, r.retract,
    MonoidalLeftAction.actionHomRight_id, MonoidalLeftAction.action_exchange_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, r.retract, MonoidalLeftAction.actionHomRight_id,
    Category.comp_id] at h'
  exact h'

end Fixed

attribute [local instance] PrTensor.sectLMonoidal

variable {k : Type u} [Field k] (C : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k))

/-- The functor from the vector spaces to an algebra over them. -/
def scalarFunctor : (BrTensCat.vect k).toTensCat.carrier ⥤ C.toTensCat.carrier :=
  C.left ⋙ Center.forget C.carrier

instance : (scalarFunctor C).Monoidal :=
  (inferInstance : (C.left ⋙ Center.forget C.carrier).Monoidal)

/-- It is cocontinuous linear. -/
theorem isCocontinuousLinear_scalarFunctor : IsCocontinuousLinear k (scalarFunctor C) :=
  PrTensorLemmas.isCocontinuousLinear_left_forget C

variable {C} {U : C.carrier} (r : Retract U (𝟙_ C.carrier))

/-- The column of a direct summand of the unit, a bimodule category to the vector spaces. -/
def columnBimod [PreservesColimitsOfSize.{u, u} (absorbing r.r).ι]
    (h : IsLocallyPresentable.{u} (absorbing r.r).FullSubcategory) :
    BimodCatB C.toTensCat (BrTensCat.vect k).toTensCat :=
  subBimod (BraidedDualizability.TensBridge.restrictRight (scalarFunctor C)
      (isCocontinuousLinear_scalarFunctor C) (BimodCatB.regular C.toTensCat))
    (absorbing r.r) (fun c _ hm => absorbing_tensor r.r c hm)
    (fun _ d hm => absorbing_tensor_center r.r hm (C.left.obj d)) h

include r in
/-- If the corner of a simple direct summand of the unit is trivial and the unit has only scalar
central endomorphisms, the algebra is finitely equivalent to the vector spaces, by the column. -/
theorem areFiniteEquivalent_regular_of_corner [CharZero k] (hC : (alg C).IsMultifusion)
    (hU : Simple U) (hend : ∀ f : U ⟶ U, ∃ a : k, a • 𝟙 U = f)
    (hcorner : ∀ x : C.carrier, Simple x → Nonempty (x ≅ U ⊗ x) → Nonempty (x ≅ x ⊗ U) →
      Nonempty (x ≅ U))
    (hunit : ∀ e : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier, (∀ X, leftScalar e X = rightScalar e X) →
      ∃ a : k, a • 𝟙 (𝟙_ C.carrier) = e) :
    AreFiniteEquivalent (alg C) (alg (CentralAlg.regular (BrTensCat.vect k))) := by
  obtain ⟨iC, hC'⟩ := _root_.id hC
  let _ := iC.abelian
  have : MonoidalPreadditive C.carrier := C.toTensCat.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k C.carrier := C.toTensCat.isPrTensor.monoidalLinear
  have := preservesColimits_ι_absorbing.{u} r
  let M₀ := columnBimod r (isLocallyPresentable_absorbing (k := k) r)
  let M : Canon.CenteredBimodule (alg C) (alg (CentralAlg.regular (BrTensCat.vect k))) :=
    BraidedDualizability.centered (BraidedDualizability.AdjointOne.centre (C := C)
      (D := CentralAlg.regular (BrTensCat.vect k)) M₀)
  obtain ⟨iM, hM⟩ := exists_isIndFiniteSemisimple_absorbing (k := k) r
  have hV : (br (BrTensCat.vect k)).IsBraidedFusion :=
    (BraidedDualizability.Closure.isObj_iff _).1 BraidedDualizability.Closure.isObj_vect
  let g : M.carrier := ⟨U, absorbing_summand r⟩
  have hg0 : ¬ IsZero g := fun h => Simple.not_isZero U
    ((IsZero.iff_id_eq_zero _).2 (congrArg (fun t => t.hom) ((IsZero.iff_id_eq_zero _).1 h)))
  have hgend : ∀ f : g ⟶ g, ∃ a : k, a • 𝟙 g = f := fun f => by
    obtain ⟨a, ha⟩ := hend f.hom
    exact ⟨a, ObjectProperty.hom_ext _ ha⟩
  let iM' : Canon.IsAbelianCategory M.carrier := iM
  have hg : Simple g := by
    let _ := iM'.abelian
    have : Canon.IsIndFiniteSemisimple k M.carrier := hM
    exact Canon.IsIndFiniteSemisimple.simple_of_scalarEnd (k := k) hg0 hgend
  let J : M.carrier ⥤ (alg C).carrier := (absorbing r.r).ι
  let _ : J.LeftLinear (alg C).carrier := Canon.leftLinearOfIso (fun c m => Iso.refl _)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c c' m => by
      change 𝟙 _ ≫ (α_ c c' m.obj).hom = (α_ c c' m.obj).hom ≫ c ◁ 𝟙 _ ≫ 𝟙 _
      simp)
    (fun m => (Category.id_comp _).symm)
  let s : ∀ m : M.carrier, J.obj m ⊙ₗ g ≅ m := fun m =>
    (absorbing r.r).isoMk (absorbIso r m.property)
  refine areFiniteEquivalent_of_generator M hC hV.id_isMultifusion ⟨iM, hM⟩ J hg0 s ?_ ?_ ?_ ?_
    hunit
  · intro m m' f
    exact ObjectProperty.hom_ext _ (whiskerRight_comp_whiskerLeft_i r f.hom)
  · intro c m
    refine ObjectProperty.hom_ext _ ?_
    change 𝟙 (c ⊗ m.obj) ▷ U ≫ (c ⊗ m.obj) ◁ r.i ≫ (ρ_ (c ⊗ m.obj)).hom =
      (α_ c m.obj U).hom ≫ c ◁ (m.obj ◁ r.i ≫ (ρ_ m.obj).hom)
    simp
  · intro d d' hd hd'
    let _ := iM'.abelian
    let _ : MonoidalRightAction (ModuleCat.{u} k) M.carrier := M.rightAction
    have : Canon.IsIndFiniteSemisimple k M.carrier := hM
    exact bijective_actionHomRight_of_scalar (M := M.carrier) M.isCocontinuousLinear_right' hg hgend
      hd hd'
  · intro F hF
    let _ := iM'.abelian
    let _ : MonoidalRightAction (ModuleCat.{u} k) M.carrier := M.rightAction
    have : Canon.IsIndFiniteSemisimple k M.carrier := hM
    refine exists_iso_multiple (M := M.carrier) M.isCocontinuousLinear_right'
      (hF g (Canon.IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) g hg))
      fun S hS hf => ?_
    obtain ⟨f, hf⟩ := hf
    have := mono_of_nonzero_from_simple hf
    obtain ⟨t, ht⟩ := Canon.IsIndFiniteSemisimple.exists_retraction_of_mono k f
    have he : (r.r ≫ r.i : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier) ⊵ₗ g = 𝟙 _ :=
      ObjectProperty.hom_ext _ (whiskerRight_summand r)
    have hl : (r.r ≫ r.i) ▷ S.obj = 𝟙 _ := congrArg (fun t => t.hom)
      (actionHomLeft_eq_id_of_retract ⟨f, t, ht⟩ (actionHomLeft_obj_eq_id F.obj.functor he))
    have hS' : Simple S.obj := by
      refine simple_of_forall_idempotent k (fun h => id_nonzero S (ObjectProperty.hom_ext _ h))
        fun q hq => ?_
      let q' : S ⟶ S := ObjectProperty.homMk q
      have hq' : q' ≫ q' = q' := ObjectProperty.hom_ext _ hq
      by_cases h0 : q' = 0
      · exact .inl (congrArg (fun t => t.hom) h0)
      · have := isIso_of_hom_simple h0
        have h1 : q' = 𝟙 S := by rw [← cancel_epi q', hq', Category.comp_id]
        exact .inr (congrArg (fun t => t.hom) h1)
    obtain ⟨i⟩ := hcorner S.obj hS' (nonempty_iso_of_whiskerRight hl)
      ⟨(absorbIso r S.property).symm⟩
    exact ⟨(absorbing r.r).isoMk i⟩

end FurtherProofs.WittPowers
