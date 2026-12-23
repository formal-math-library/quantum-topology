import Canon.HigherFusion.FusionTwo.IsSuspension
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.FurtherTheory.FusionTwo.RetractionLift
import Canon.Lemmas.HigherFusion.Suspension.Inclusion
import Canon.Lemmas.FurtherNotions.FusionTwo.CentrePoints
import Canon.Lemmas.FurtherNotions.ReverseBraiding

/-!
# The endomorphisms of the unit of the centre of a suspension

For a braided fusion category `B` the endomorphisms of the unit of the Drinfeld centre of the
suspension `ΣB` are the transparent objects of `B`.

## Main results

* `HigherFusion.exists_unitEnd_centre`: `Ω Z(ΣB)` is the Müger centre of `B`.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory MonoidalCategory Bicategory TensorCat
open Functor.LaxMonoidal (μ)
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopIsMultifusion

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {B : Type (max u v)} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B]
  [MonoidalLinear k B] [IsFusion k B]
  {D : Type u₁} [Bicategory.{w₁, v₁} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

/-- Every object of a suspension is a retract of the unit. -/
theorem nonempty_pointRetraction_of_isSuspension (h : IsSuspension k B MD) (X : D) :
    Nonempty (PointRetraction MD.tensorUnit.unit X) := by
  obtain ⟨M, -, d, -, ⟨H, hH⟩, -⟩ := h
  have := (Pseudofunctor.IsEquivalence.isBiequivalence hH.isEquivalence).2
  obtain ⟨r, -, -⟩ := Reduction.exists_pointRetraction_regular.{w, v, u} k Bᴹᵒᵖ (H.obj X)
  obtain ⟨g, ⟨-⟩, ⟨ε⟩⟩ := (IsEquivalence.comp ⟨H.ι.hom, ⟨H.ι.counit.symm⟩, ⟨H.ι.unit.symm⟩⟩
    (IsEquivalence.comp ⟨d.extension.ι.inv, ⟨d.extension.ι.unit⟩, ⟨d.extension.ι.counit⟩⟩
      (isEquivalence_app d.extensionIso (MonoidalSingleObj.star B)).1) :
        Bicategory.IsEquivalence (H.ι.inv ≫ d.extension.ι.hom ≫ d.extensionIso.hom.app _))
  obtain ⟨r'⟩ := Reduction.nonempty_pointRetraction_of_retract (Retract.ofIso ε.symm)
  obtain ⟨r''⟩ := Reduction.nonempty_pointRetraction_trans r' r
  exact FurtherTheory.nonempty_pointRetraction_of_map H.toPseudofunctor r''

/-- The categories of 1-morphisms of a suspension are idempotent complete. -/
theorem isIdempotentComplete_hom_of_isSuspension (h : IsSuspension k B MD) (a b : D) :
    IsIdempotentComplete (a ⟶ b) := by
  obtain ⟨M, -, -, -, ⟨H, hH⟩, -⟩ := h
  have := (Pseudofunctor.IsEquivalence.isBiequivalence hH.isEquivalence).2 a b
  have := SemisimpleModuleCat.locallyLinear.{v, max u v} (k := k) (A := Bᴹᵒᵖ)
  have := ((SemisimpleModuleCat.isFiniteSemisimpleTwoCategory.{w, v, u} k
    Bᴹᵒᵖ).isFiniteSemisimple (H.obj a) (H.obj b)).1
  exact (Idempotents.isIdempotentComplete_iff_of_equivalence
    (H.mapFunctor a b).asEquivalence).2 inferInstance

variable {Z : Type u₂} [Bicategory.{w₂, v₂} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}

open FurtherNotions.FusionTwo in
omit [Preadditive B] [∀ a b : D, Preadditive (a ⟶ b)] in
/-- A monoidal 2-category whose unit has `B` as endomorphisms, with the braiding as interchange, and
every object as a retract: the endomorphisms of the unit of the centre are the transparent objects
of `B`. -/
theorem exists_unitEnd_centre_of_equivalence (r : ∀ X, PointRetraction MD.tensorUnit.unit X)
    (hid : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) (hK : K.IsDrinfeldCentre)
    {Φ : EndMonoidal MD.tensorUnit.unit ⥤ B} [Φ.Monoidal] [Φ.IsEquivalence]
    (hβ : ∀ (θ : MD.tensorUnit.lApp MD.tensorUnit.unit ≅ MD.tensorUnit.rApp MD.tensorUnit.unit)
      (f g : EndMonoidal MD.tensorUnit.unit),
      μ Φ f g ≫ Φ.map (MD.tensorUnit.endSwap θ f g).hom =
        (β_ (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f) :
    ∃ (Φ : EndMonoidal MZ.tensorUnit.unit ⥤ B) (_ : Φ.Monoidal), Φ.Full ∧ Φ.Faithful ∧
      Φ.essImage = mugerCenter B ∧
        ∀ (θ : MZ.tensorUnit.lApp MZ.tensorUnit.unit ≅ MZ.tensorUnit.rApp MZ.tensorUnit.unit)
          (f g : EndMonoidal MZ.tensorUnit.unit),
          μ Φ f g ≫ Φ.map (MZ.tensorUnit.endSwap θ f g).hom =
            (β_ (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f := by
  obtain ⟨θ⟩ := nonempty_unitorsIso MD
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ
  let _ : Φ.Braided := { toMonoidal := ‹_›, braided := hβ θ }
  let F := unitFunctor K.toMonoidalHomomorphism
  let _ : F.Monoidal := inferInstanceAs
    (K.toPseudofunctor.endFunctor MZ.tensorUnit.unit ⋙ K.ι.endFunctor).Monoidal
  obtain ⟨_, _⟩ := full_faithful_unitFunctor r hK
  have hF : F.essImage = mugerCenter _ := essImage_unitFunctor r hK hid θ
  refine ⟨F ⋙ Φ, inferInstance, inferInstance, inferInstance, ?_, fun θ' f g => ?_⟩
  · ext b
    constructor
    · rintro ⟨f, ⟨e⟩⟩
      exact (mugerCenter B).prop_of_iso e (mugerCenter_map_of_essSurj Φ (hF ▸ F.obj_mem_essImage f))
    · intro hb
      have hp : mugerCenter _ (Φ.objPreimage b) := mugerCenter_of_map Φ
        ((mugerCenter B).prop_of_iso (Φ.objObjPreimageIso b).symm hb)
      obtain ⟨f, ⟨e⟩⟩ := hF.symm ▸ hp
      exact ⟨f, ⟨Φ.mapIso e ≪≫ Φ.objObjPreimageIso b⟩⟩
  · have h₁ : μ F f g ≫ F.map (MZ.tensorUnit.endSwap θ' f g).hom =
        (MD.tensorUnit.endSwap θ (F.obj f) (F.obj g)).hom ≫ μ F g f :=
      UnitBraiding.map_endSwap K.toMonoidalHomomorphism θ f g
    rw [Functor.comp_map, Functor.LaxMonoidal.comp_μ, Category.assoc, ← Φ.map_comp, h₁,
      Φ.map_comp, reassoc_of% hβ θ (F.obj f) (F.obj g), Functor.LaxMonoidal.comp_μ]
    rfl

/-- **The endomorphisms of the unit of the centre of a suspension are the transparent objects**: a
braided full embedding takes the endomorphisms of the unit of `Z(ΣB)` onto the Müger centre of
`B`. -/
theorem exists_unitEnd_centre (h : IsSuspension k B MD) (hK : K.IsDrinfeldCentre) :
    ∃ (Φ : EndMonoidal MZ.tensorUnit.unit ⥤ B) (_ : Φ.Monoidal), Φ.Full ∧ Φ.Faithful ∧
      Φ.essImage = mugerCenter B ∧
        ∀ (θ : MZ.tensorUnit.lApp MZ.tensorUnit.unit ≅ MZ.tensorUnit.rApp MZ.tensorUnit.unit)
          (f g : EndMonoidal MZ.tensorUnit.unit),
          μ Φ f g ≫ Φ.map (MZ.tensorUnit.endSwap θ f g).hom =
            (β_ (Φ.obj f) (Φ.obj g)).hom ≫ μ Φ g f := by
  have r X := (nonempty_pointRetraction_of_isSuspension h X).some
  have hid := isIdempotentComplete_hom_of_isSuspension h
  obtain ⟨M, -, ⟨E, i⟩, -, ⟨H, hH⟩, -⟩ := h
  have hom := (Pseudofunctor.IsEquivalence.isBiequivalence hH.isEquivalence).2
  let o := MonoidalSingleObj.star B
  have := Suspension.inclusion_mapFunctor_isEquivalence k B o o
  have hE := FurtherTheory.isEquivalence_mapFunctor_of_equivalence
    (show Bicategory.Equivalence _ (Suspension.inclusion k B) from i) o o
  obtain ⟨Φ, _, _, hβ⟩ := @exists_braided_unitEnd_equivalence B _ _ (reverseBraiding B) _ _ M _ _ MD
    E H hE (hom _ _)
  obtain ⟨Ψ, _, h₁, h₂, h₃, h₄⟩ := @exists_unitEnd_centre_of_equivalence B _ _ (reverseBraiding B)
    _ _ MD _ _ MZ _ K r hid hK Φ _ _ hβ
  have hΨ := h₃.trans FurtherNotions.ReverseBraiding.mugerCenter_reverse
  refine ⟨Ψ, ‹_›, h₁, h₂, hΨ, fun θ f g => (h₄ θ f g).trans (congrArg (· ≫ μ Ψ g f) ?_)⟩
  exact ((Iso.comp_hom_eq_id _).1 ((hΨ ▸ Ψ.obj_mem_essImage f : mugerCenter B (Ψ.obj f)) _
    trivial)).symm

end HigherFusion

end
