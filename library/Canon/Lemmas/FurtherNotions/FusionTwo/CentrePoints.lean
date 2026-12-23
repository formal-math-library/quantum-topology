import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ConnectedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.LinearHomomorphism
import Canon.Lemmas.TensorCat.CentralizerFunctor

/-!
# Point particles of the centre of a connected fusion 2-category

The endomorphisms of the unit of the Drinfeld centre of a connected fusion 2-category are the
transparent endomorphisms of the unit below.  So the centre has the same point particles when
these are the representations of a finite supergroup.

## Main results

* `FurtherNotions.FusionTwo.essImage_unitFunctor`: the transparent endomorphisms.
* `FurtherNotions.FusionTwo.isBraidedEquivalent_mugerCenter`: the equivalence with the Müger centre.
* `FurtherNotions.FusionTwo.hasPointParticles_of_unitFunctor`: point particles along homomorphisms.
* `FurtherNotions.FusionTwo.hasPointParticles_centre`: the point particles of the centre.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits TensorCat
open FurtherProofs.EmergentFermions
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}

/-- A monoidal homomorphism on the endomorphisms of the unit. -/
abbrev unitFunctor (H : MonoidalHomomorphism MZ C) :
    EndMonoidal MZ.tensorUnit.unit ⥤ EndMonoidal C.tensorUnit.unit :=
  H.toPseudofunctor.endFunctor MZ.tensorUnit.unit ⋙ H.ι.endFunctor

section Centre

variable {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br C}
  (r : ∀ x : M, PointRetraction C.tensorUnit.unit x) (hK : K.IsDrinfeldCentre)

include r hK

/-- **The endomorphisms of the unit of the centre are the transparent ones below**, when every
object is a retract of the unit. -/
theorem essImage_unitFunctor (hid : ∀ a b : M, IsIdempotentComplete (a ⟶ b))
    (θ : C.tensorUnit.lApp C.tensorUnit.unit ≅ C.tensorUnit.rApp C.tensorUnit.unit) :
    letI := UnitBraiding.endSwapBraided C.tensorUnit θ
    (unitFunctor K.toMonoidalHomomorphism).essImage = centralizer ⊤ := by
  let _ := UnitBraiding.endSwapBraided C.tensorUnit θ
  let J := MZ.tensorUnit.unit
  obtain ⟨u, hu, -⟩ := exists_unitBraiding r hid K
  have h₁ := nonempty_app_lApp_iso u
  have h₂ := nonempty_app_lApp_iso (K.halfBraiding J)
  have hu' := hu.of_adjunction h₁ h₂ K.ι.homAdj
  ext p
  rw [← commutesWith_unit_iff θ u p]
  constructor
  · rintro ⟨f, ⟨e⟩⟩
    exact (hu.comp ((CommutesWith.of_cellNatural (K.cell_natural f)).comp hu')).of_retract h₁ h₁
      (.ofIso e.symm)
  · intro hp
    obtain ⟨γ, hγ⟩ := hu'.comp (hp.comp hu)
    obtain ⟨F, hF⟩ := exists_hom_of_unit_cell r (K.halfBraiding J) (K.halfBraiding J) _ γ
      fun g => hγ g trivial
    have := hK.isEquivalence_lift J J
    let e := (K.lift J J).objObjPreimageIso F
    let e' : K.map ((K.lift J J).objPreimage F) ≅ F.hom :=
      ⟨e.hom.1, e.inv.1, congrArg Subtype.val e.hom_inv_id, congrArg Subtype.val e.inv_hom_id⟩
    exact ⟨(K.lift J J).objPreimage F, ⟨whiskerLeftIso K.ι.hom
      (whiskerRightIso (e' ≪≫ eqToIso hF) K.ι.inv ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso K.ι.inv (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso K.ι.unit.symm _ ≪≫ λ_ _ ≪≫ whiskerLeftIso p K.ι.unit.symm ≪≫ ρ_ p⟩⟩

/-- The endomorphisms of the unit of the centre have the same 2-morphisms as below. -/
theorem full_faithful_unitFunctor : (unitFunctor K.toMonoidalHomomorphism).Full ∧
    (unitFunctor K.toMonoidalHomomorphism).Faithful := by
  let J := MZ.tensorUnit.unit
  have := hK.isEquivalence_lift J J
  have hη {f g : J ⟶ J} (η : K.map f ⟶ K.map g) : CellCompatible (K.cell f) (K.cell g) η :=
    cellCompatible_of_retraction (F := (K.lift J J).obj f) (H := (K.lift J J).obj g) r η
  have : (K.toPseudofunctor.endFunctor J).Full := ⟨fun {f g} η =>
    ⟨(K.lift J J).preimage (X := f) (Y := g) ⟨η, hη η⟩,
      congrArg Subtype.val ((K.lift J J).map_preimage (X := f) (Y := g) ⟨η, hη η⟩)⟩⟩
  have : (K.toPseudofunctor.endFunctor J).Faithful :=
    ⟨fun h => (K.lift J J).map_injective (Subtype.ext h)⟩
  have : K.ι.endFunctor.IsEquivalence := endFunctor_isEquivalence K.ι
  exact ⟨inferInstance, inferInstance⟩

end Centre

variable {k : Type w} [Field k] [CharZero k] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear k (a ⟶ b)] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

omit [CharZero k] in
/-- **The endomorphisms of the unit of the centre** of a connected fusion 2-category are braided
equivalent to the Müger centre of those below. -/
theorem isBraidedEquivalent_mugerCenter [IsAlgClosed k] {Br : BraidedMonoidalBicategory
      MZ.toTensorAssociator MZ.pentagonator MZ.associahedron MZ.tensorUnit MZ.twoUnitors}
    (hC : IsFusionTwoCategory k C)
    (hconn : ∀ d : M, ¬ IsZero (𝟙 d) → ∃ f : C.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (h : IsLinearDrinfeldCentre Br k C)
    (θ : MZ.tensorUnit.lApp MZ.tensorUnit.unit ≅ MZ.tensorUnit.rApp MZ.tensorUnit.unit)
    (θ' : C.tensorUnit.lApp C.tensorUnit.unit ≅ C.tensorUnit.rApp C.tensorUnit.unit) :
    letI := UnitBraiding.endSwapBraided MZ.tensorUnit θ
    letI := UnitBraiding.endSwapBraided C.tensorUnit θ'
    IsBraidedEquivalent k (EndMonoidal MZ.tensorUnit.unit)
      (mugerCenter (EndMonoidal C.tensorUnit.unit)).FullSubcategory := by
  obtain ⟨-, -, K, hK, hl⟩ := h
  have := hC.isLinear.toLocallyLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  choose r _ _ using Reduction.exists_pointRetraction_of_connected hM C.tensorUnit.unit hconn
  have hid (a b : M) : IsIdempotentComplete (a ⟶ b) := by
    have := (hM.isFiniteSemisimple a b).1
    infer_instance
  let _ := UnitBraiding.endSwapBraided MZ.tensorUnit θ
  let _ := UnitBraiding.endSwapBraided C.tensorUnit θ'
  obtain ⟨_, _⟩ := full_faithful_unitFunctor r hK
  let Φ := unitFunctor K.toMonoidalHomomorphism
  let _ : Φ.Monoidal := inferInstanceAs (K.endFunctor MZ.tensorUnit.unit ⋙ K.ι.endFunctor).Monoidal
  let _ : Φ.Braided := ⟨UnitBraiding.map_endSwap K.toMonoidalHomomorphism θ'⟩
  have := (additive_and_linear_endFunctor K.toMonoidalHomomorphism hl).1
  have := (additive_and_linear_endFunctor K.toMonoidalHomomorphism hl).2
  exact isBraidedEquivalent_mugerCenter_of_essImage k Φ (essImage_unitFunctor r hK hid θ')

/-- A linear monoidal homomorphism that is an equivalence on the endomorphisms of the unit keeps
the point particles. -/
theorem hasPointParticles_of_unitFunctor [LocallyLinear k M] (H : MonoidalHomomorphism MZ C)
    (hl : H.toPseudofunctor.IsLinear k) (hH : (unitFunctor H).IsEquivalence)
    {S : FiniteSupergroup.{w}} (hS : HasPointParticles k C S) : HasPointParticles k MZ S := by
  obtain ⟨θ', e₂, _, hlin, hswap⟩ := hS
  obtain ⟨θ⟩ := nonempty_unitorsIso MZ
  let J := MZ.tensorUnit.unit
  let Φ := unitFunctor H
  let _ : Φ.Monoidal := inferInstanceAs (H.toPseudofunctor.endFunctor J ⋙ H.ι.endFunctor).Monoidal
  refine ⟨θ, Φ.asEquivalence.trans e₂, inferInstanceAs (Φ ⋙ e₂.functor).Monoidal,
    ⟨fun {f g} η t => ?_⟩, fun f g => ?_⟩
  · have := hl.additive J J
    have h₀ := hl.linear J J
    change e₂.functor.map (H.ι.hom ◁ (H.toPseudofunctor.mapFunctor J J).map (t • η) ▷ H.ι.inv) =
      t • e₂.functor.map (H.ι.hom ◁ (H.toPseudofunctor.mapFunctor J J).map η ▷ H.ι.inv)
    rw [h₀.map_smul, LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul]
    exact hlin.map_smul _ _
  · have h₁ : Functor.LaxMonoidal.μ Φ f g ≫ Φ.map (MZ.tensorUnit.endSwap θ f g).hom =
        (C.tensorUnit.endSwap θ' (Φ.obj f) (Φ.obj g)).hom ≫ Functor.LaxMonoidal.μ Φ g f :=
      UnitBraiding.map_endSwap H θ' f g
    change (Functor.LaxMonoidal.μ e₂.functor (Φ.obj f) (Φ.obj g) ≫
        e₂.functor.map (Functor.LaxMonoidal.μ Φ f g)) ≫
      e₂.functor.map (Φ.map (MZ.tensorUnit.endSwap θ f g).hom) = _ ≫
        Functor.LaxMonoidal.μ e₂.functor (Φ.obj g) (Φ.obj f) ≫
          e₂.functor.map (Functor.LaxMonoidal.μ Φ g f)
    rw [Category.assoc, ← e₂.functor.map_comp, h₁, e₂.functor.map_comp,
      reassoc_of% hswap (Φ.obj f) (Φ.obj g)]
    rfl

/-- **The centre of a connected fusion 2-category has the same point particles**, when these are
the representations of a finite supergroup. -/
theorem hasPointParticles_centre [IsAlgClosed k] {Br : BraidedMonoidalBicategory
      MZ.toTensorAssociator MZ.pentagonator MZ.associahedron MZ.tensorUnit MZ.twoUnitors}
    (hC : IsFusionTwoCategory k C)
    (hconn : ∀ d : M, ¬ IsZero (𝟙 d) → ∃ f : C.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (h : IsLinearDrinfeldCentre Br k C) {S : FiniteSupergroup.{w}}
    (hS : HasPointParticles k C S) : HasPointParticles k MZ S := by
  obtain ⟨-, -, K, hK, hl⟩ := h
  have := hC.isLinear.toLocallyLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  choose r _ _ using Reduction.exists_pointRetraction_of_connected hM C.tensorUnit.unit hconn
  have hid (a b : M) : IsIdempotentComplete (a ⟶ b) := by
    have := (hM.isFiniteSemisimple a b).1
    infer_instance
  obtain ⟨_, _⟩ := full_faithful_unitFunctor r hK
  refine hasPointParticles_of_unitFunctor K.toMonoidalHomomorphism hl
    { essSurj := ⟨fun p => ?_⟩ } hS
  obtain ⟨θ', e₂, _, -, hswap⟩ := hS
  let _ := UnitBraiding.endSwapBraided C.tensorUnit θ'
  have : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.parity_mem_center⟩
  have : Fact (S.parity ^ 2 = 1) := ⟨(pow_two _).trans S.parity_mul_self⟩
  let E : EndMonoidal C.tensorUnit.unit ⥤ FDRep.Super k S.carrier S.parity := e₂.functor
  let _ : E.Braided := { toMonoidal := ‹_›, braided := hswap }
  have : E.Faithful := inferInstanceAs e₂.functor.Faithful
  have hp : centralizer ⊤ p := fun q _ => Centralize.of_map E (SymmetricCategory.symmetry _ _)
  rwa [← essImage_unitFunctor r hK hid θ'] at hp

end FurtherNotions.FusionTwo

end
