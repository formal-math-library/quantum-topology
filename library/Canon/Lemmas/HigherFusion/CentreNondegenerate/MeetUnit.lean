/-
The unit of a Drinfeld centre meets the objects of its sylleptic centre.
-/
import Canon.Lemmas.HigherFusion.CentreNondegenerate.SumsInCentre
import Canon.Lemmas.HigherFusion.CentreNondegenerate.TrivialisationBelow
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Lift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.TransparentHom

/-!
# The unit meets the sylleptic centre

Let `a` be an object of the sylleptic centre of the Drinfeld centre of a fusion 2-category. We read
it over a connected dual of this 2-category. The double half-braidings of the unit with the image of
`a` are trivial, so that every summand of the identity of `a` is met by a 1-morphism from the unit.

## Main result

* `HigherFusion.CentreNondegenerate.exists_hom_of_syllepticCentre`
-/

universe w₁ w₂ w v₁ v₂ v u₁ u₂ u

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open FurtherProofs.EmergentFermions CentralHomomorphism
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- A trivialisation of `f ≫ g` gives one of `g ≫ f` that passes the same squares, if `f` is an
equivalence. -/
theorem exists_iso_comp_swap {f : a ⟶ b} {g : b ⟶ a} (hf : IsEquivalence f) (t : f ≫ g ≅ 𝟙 a) :
    ∃ t' : g ≫ f ≅ 𝟙 b, ∀ {u : a ⟶ a} {v : b ⟶ b} (n : u ≫ f ≅ f ≫ v) (m : v ≫ g ≅ g ≫ u),
      SquareComm (pasteNat n m) (idNat u) t.hom t.hom →
        SquareComm (pasteNat m n) (idNat v) t'.hom t'.hom := by
  obtain ⟨r, ⟨i⟩, ⟨j⟩⟩ := id hf
  let K : f ≫ g ≫ f ≅ f ≫ 𝟙 b := (α_ f g f).symm ≪≫ whiskerRightIso t f ≪≫ λ_ f ≪≫ (ρ_ f).symm
  let t' := (whiskerLeftIsoEquiv i j _ _).symm K
  have ht' : f ◁ t'.hom = K.hom :=
    congrArg Iso.hom ((whiskerLeftIsoEquiv i j _ _).apply_symm_apply K)
  refine ⟨t', fun n m h => ?_⟩
  have h₁ : SquareComm (pasteNat n (pasteNat m n)) (pasteNat n (idNat _)) K.hom K.hom :=
    (SquareComm.associator_inv n m n).comp <| (h.whiskerRight n).comp <|
      (SquareComm.leftUnitor_hom n).comp (SquareComm.rightUnitor_inv n)
  rw [← ht'] at h₁
  exact h₁.cancel_left (hf.whiskerLeft_injective) n

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {θ θ' : F ⟶ F'} {x y : M}

/-- A 2-isomorphism of the components at `x` gives one at every object equivalent to `x`, which
commutes with an endomorphism if the first one commutes with the conjugate endomorphism of `x`. -/
theorem exists_appIso_of_isEquivalence {e : x ⟶ y} (he : Bicategory.IsEquivalence e)
    (A : θ.app x ≅ θ'.app x) : ∃ B : θ.app y ≅ θ'.app y, ∀ {p : x ⟶ x} {q : y ⟶ y}
      (_ : p ≫ e ≅ e ≫ q),
      F.map p ◁ A.hom ≫ (θ'.naturality p).hom = (θ.naturality p).hom ≫ A.hom ▷ F'.map p →
        F.map q ◁ B.hom ≫ (θ'.naturality q).hom = (θ.naturality q).hom ≫ B.hom ▷ F'.map q := by
  obtain ⟨e', ⟨η⟩, ⟨ε⟩⟩ := _root_.id he
  obtain ⟨B, h⟩ := exists_appIso_of_point ⟨e, e', ε.inv, ε.hom, ε.inv_hom_id⟩ A
    (commutes_of_iso η (commutes_id A.hom))
  exact ⟨B, fun {p q} i hA => commutes_of_comp he q h (commutes_of_iso i (commutes_comp p e hA h))⟩

end CategoryTheory.Pseudofunctor.StrongTrans

namespace HigherFusion.CentreNondegenerate

section Transparent

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- An endomorphism of the unit is transparent at `b` if a trivialisation below commutes with it. -/
theorem isTransparentAt_of_squareComm {L : CentreLaws MC} {f : L.unitObj ⟶ L.unitObj}
    {b : HalfBraided MC} (r : ∀ x, PointRetraction MC.tensorUnit.unit x)
    {t : L.unitObj.braiding.app b.obj ≫ b.braiding.app L.unitObj.obj ≅ 𝟙 _}
    (ht : SquareComm (doubleSquare f b) (idNat _) t.hom t.hom) :
    IsTransparentAt L.braided f b := by
  let F := L.braidApp L.unitObj b ≫ L.braidApp b L.unitObj
  let H := 𝟙 (L.tensor.obj (L.unitObj, b))
  refine ⟨HalfBraided.isoMk (f := F) (g := H) t
    (cellCompatible_of_retraction (F := F) (H := H) r t.hom),
    (commutesWith_iff_squareComm _).2 (Subtype.ext ?_)⟩
  have h₁ : crossSquare L.unitObj.braiding.squares (TwoHalfBraiding.Hom.cell f) (𝟙 b.obj) =
    TwoHalfBraiding.Hom.cell f b.obj := crossSquare_id _ _
  have h₂ : crossSquare b.braiding.squares (TwoHalfBraiding.Hom.cell (𝟙 b))
      (TwoHalfBraiding.Hom.hom f) = b.braiding.squares (TwoHalfBraiding.Hom.hom f) :=
    crossSquare_idCell _
  exact ht.trans (congrArg (· ≫ t.hom ▷ MC.tensorHom (TwoHalfBraiding.Hom.hom f) (𝟙 b.obj))
    (congrArg₂ (fun x y => (pasteNat x y).hom) h₁ h₂).symm)

end Transparent

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}

/-- The endomorphisms of the unit are transparent at the image of an object of the sylleptic
centre. -/
theorem exists_squareComm_unit {K : CentralHomomorphism Br C} (L : CentreLaws C)
    (hK : K.IsDrinfeldCentre) (a : SyllepticCentre Br) :
    ∃ t : L.unitObj.braiding.app (K.obj a.obj) ≫ (K.halfBraiding a.obj).app L.unitObj.obj ≅ 𝟙 _,
      ∀ f : L.unitObj ⟶ L.unitObj,
        SquareComm (doubleSquare f ((toHalfBraided K).obj a.obj)) (idNat _) t.hom t.hom := by
  let I := MZ.tensorUnit.unit
  let W := (toHalfBraided K).obj a.obj
  obtain ⟨t, ht⟩ := exists_iso_comp_swap
    (FurtherProofs.EmergentFermions.isEquivalence_app (K.halfBraiding a.obj) (K.obj I))
    (trivialisationBelow K a I)
  obtain ⟨p, p', ⟨i⟩, ⟨j⟩⟩ := L.exists_isEquivalence_unit K hK
  obtain ⟨B, hB⟩ := Pseudofunctor.StrongTrans.exists_appIso_of_isEquivalence
    (θ := braidingAt C W.obj ≫ braidingBack W) (θ' := 𝟙 _) (x := (toHalfBraided K).obj I)
    (y := L.unitObj) (e := p') ⟨p, ⟨j.symm⟩, ⟨i.symm⟩⟩ t
  refine ⟨B, fun f => hB (p := p' ≫ f ≫ p) (α_ _ _ _ ≪≫ whiskerLeftIso p' (α_ _ _ _ ≪≫
    whiskerLeftIso f i.symm ≪≫ ρ_ f)) ?_⟩
  have := hK.isEquivalence_lift I I
  refine Pseudofunctor.StrongTrans.commutes_of_iso ((K.lift I I).objObjPreimageIso _) ?_
  let g := (K.lift I I).objPreimage (p' ≫ f ≫ p)
  refine ht ((K.halfBraiding a.obj).squares (K.map g)) (K.cell g (K.obj a.obj)) ?_
  unfold SquareComm
  rw [idNat, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
  exact (trivialisationBelow_natural K a g).symm

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear k (a ⟶ b)] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- **The unit meets the objects of the sylleptic centre** of the Drinfeld centre of a fusion
2-category: a summand of the identity of such an object is met by a 1-morphism from the unit. -/
theorem exists_hom_of_syllepticCentre (hC : IsFusionTwoCategory k C)
    (h : IsLinearDrinfeldCentre Br k C) (a : SyllepticCentre Br) (e : a.obj ⟶ a.obj)
    (he : ¬ IsZero e) (r : Nonempty (Retract e (𝟙 a.obj))) :
    ∃ w : MZ.tensorUnit.unit ⟶ a.obj, ¬ IsZero (w ≫ e) := by
  obtain ⟨r⟩ := r
  obtain ⟨N, _, _, _, _, A, _, hM, hA, ⟨F⟩, _, hE, hconn⟩ :=
    Reduction.exists_connected_dual_of_freeRetraction hC
  obtain ⟨m, hm⟩ := hA.1
  obtain ⟨-, -, K, hK, hl⟩ := (isLinearDrinfeldCentre_dual_iff hC hE hM F hm).1 h
  have := hE.isLinear.toLocallyLinear
  let L := centreLaws_of_connected hE hconn
  let G := toHalfBraided K
  choose q _ using fun c => Reduction.exists_pointRetraction_of_connected
    hE.isFiniteSemisimpleTwoCategory _ hconn c
  have (b b' : Z) : (K.lift b b').IsEquivalence := hK.isEquivalence_lift b b'
  obtain ⟨t, ht⟩ := exists_squareComm_unit L hK a
  let R : Retract (G.map e) (𝟙 (G.obj a.obj)) :=
    (r.map (K.lift _ _)).trans (.ofIso (G.mapId a.obj))
  obtain ⟨w, hw⟩ := exists_hom_of_transparent hE hconn L (G.map e) R
    (fun hz => he ((IsZero.iff_id_eq_zero e).2 ((K.lift _ _).map_injective
      (Subtype.ext (hz.eq_of_src _ _))))) fun f => by
        obtain ⟨η, hη⟩ := isTransparentAt_of_squareComm q (ht f)
        exact ⟨η, commutesWith_of_retract
          ⟨𝟙 f ×ₘ R.i, 𝟙 f ×ₘ R.r, Prod.ext (Category.comp_id _) R.retract⟩ hη⟩
  obtain ⟨p, p', ⟨i⟩, -⟩ := L.exists_isEquivalence_unit K hK
  refine ⟨(K.lift _ _).objPreimage (p' ≫ w), fun hz => hw ?_⟩
  have := hl.additive MZ.tensorUnit.unit a.obj
  let E : w ≫ G.map e ≅ p ≫ G.map ((K.lift _ _).objPreimage (p' ≫ w) ≫ e) :=
    (λ_ _).symm ≪≫ whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso p ((α_ _ _ _).symm ≪≫
      whiskerRightIso ((K.lift _ _).objObjPreimageIso (p' ≫ w)).symm _ ≪≫ (G.mapComp _ _).symm)
  exact (isZero_comp_right k (TwoHalfBraiding.Hom.hom p)
    ((K.toPseudofunctor.mapFunctor _ _).map_isZero hz)).of_iso (isoVal E)

end HigherFusion.CentreNondegenerate
