/-
Compatible endomorphisms of the unit of the sylleptic centre of a Drinfeld centre.
-/
import Canon.Lemmas.HigherFusion.CentreNondegenerate.MeetUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.Nondegenerate

/-!
# Compatible endomorphisms of the unit

In the Drinfeld centre of a fusion 2-category, an endomorphism of the unit that is compatible with
the trivialisations of an object of the sylleptic centre is transparent at all objects. So it is a
sum of copies of the identity.

## Main results

* `FurtherProofs.EmergentFermions.IsTransparentAt.of_isEquivalence`: transparency at equivalent
  objects.
* `HigherFusion.CentreNondegenerate.exists_ne_zero_of_isCompatible`: a compatible endomorphism of
  the unit that is not zero receives a 2-morphism from the identity that is not zero.
-/

universe w₁ w₂ w v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open FurtherProofs.EmergentFermions CentralHomomorphism
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- An endomorphism of the unit that is transparent at an object is transparent at the objects
equivalent to it. -/
theorem FurtherProofs.EmergentFermions.IsTransparentAt.of_isEquivalence
    {f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} {b b' : Z} (h : IsTransparentAt Br f b)
    {e : b ⟶ b'} (he : Bicategory.IsEquivalence e) : IsTransparentAt Br f b' := by
  obtain ⟨e', ⟨i⟩, ⟨j⟩⟩ := he
  obtain ⟨η, hη⟩ := h
  obtain ⟨B, hB⟩ := Pseudofunctor.StrongTrans.exists_appIso_of_isEquivalence
    (θ := doubleBraiding Br.braiding) (θ' := 𝟙 MZ.tensor) (x := (MZ.tensorUnit.unit, b))
    (y := (MZ.tensorUnit.unit, b')) (e := 𝟙 _ ×ₘ e)
    ⟨𝟙 _ ×ₘ e', ⟨Iso.prod (λ_ _).symm i⟩, ⟨Iso.prod (λ_ _) j⟩⟩ η
  exact ⟨B, (commutesWith_iff_squareComm _).2 (hB (p := f ×ₘ 𝟙 b)
    (Iso.prod (ρ_ f ≪≫ (λ_ f).symm) (λ_ e ≪≫ (ρ_ e).symm)) ((commutesWith_iff_squareComm _).1 hη))⟩

namespace HigherFusion.CentreNondegenerate

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}

/-- The image of a compatible endomorphism of the unit is transparent. -/
theorem isTransparentAt_of_isCompatible {K : CentralHomomorphism Br C} (L : CentreLaws C)
    (hK : K.IsDrinfeldCentre) (r : ∀ x, PointRetraction C.tensorUnit.unit x)
    {a : SyllepticCentre Br} {f : a.obj ⟶ a.obj} (hf : SyllepticCentre.IsCompatible a a f)
    {e : (toHalfBraided K).obj a.obj ⟶ L.unitObj} (he : Bicategory.IsEquivalence e)
    {q : L.unitObj ⟶ L.unitObj} (i : (toHalfBraided K).map f ≫ e ≅ e ≫ q) (b : HalfBraided C) :
    IsTransparentAt L.braided q b := by
  have := hK.isEquivalence_lift
  obtain ⟨c, g, E, hE⟩ := hK.exists_equivalence b.obj b.braiding
  refine IsTransparentAt.of_isEquivalence (b := (toHalfBraided K).obj c) ?_ (e := g)
    (isEquivalence_of_below _ (hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩))
  obtain ⟨B, hB⟩ := Pseudofunctor.StrongTrans.exists_appIso_of_isEquivalence
    (θ := braidingAt C (K.obj c) ≫ braidingBack ((toHalfBraided K).obj c)) (θ' := 𝟙 _) he
    (trivialisationBelow K a c)
  have h : SquareComm (doubleSquare ((toHalfBraided K).map f) ((toHalfBraided K).obj c)) (idNat _)
      (trivialisationBelow K a c).hom (trivialisationBelow K a c).hom := by
    unfold SquareComm
    rw [idNat, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
    exact ((isCompatible_iff_below K f).1 hf c).symm
  exact isTransparentAt_of_squareComm r (hB i h)

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]

/-- Over the Drinfeld centre of a fusion 2-category, a compatible endomorphism of the unit of the
sylleptic centre that is not zero receives a nonzero 2-morphism from the identity. -/
theorem exists_ne_zero_of_isCompatible (hC : IsFusionTwoCategory k C)
    (h : IsLinearDrinfeldCentre Br k C) {a : SyllepticCentre Br} (ha : a.obj = MZ.tensorUnit.unit)
    {f : a.obj ⟶ a.obj} (hf : SyllepticCentre.IsCompatible a a f) (hf' : ¬ IsZero f) :
    ∃ η : 𝟙 a.obj ⟶ f, η ≠ 0 := by
  obtain ⟨N, _, _, _, _, A, _, hM, hA, ⟨F⟩, _, hE, hconn⟩ :=
    Reduction.exists_connected_dual_of_freeRetraction hC
  obtain ⟨m, hm⟩ := hA.1
  obtain ⟨-, -, K, hK, hl⟩ := (isLinearDrinfeldCentre_dual_iff hC hE hM F hm).1 h
  have := hE.isLinear.toLocallyLinear
  let L := centreLaws_of_connected hE hconn
  let G := toHalfBraided K
  choose r _ using fun c => Reduction.exists_pointRetraction_of_connected
    hE.isFiniteSemisimpleTwoCategory _ hconn c
  obtain ⟨p, p', ⟨i⟩, ⟨j⟩⟩ : ∃ p : L.unitObj ⟶ G.obj a.obj, Bicategory.IsEquivalence p :=
    ha ▸ L.exists_isEquivalence_unit K hK
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit i j
  let Ψ : (G.obj a.obj ⟶ G.obj a.obj) ⥤ (L.unitObj ⟶ L.unitObj) := e.endFunctor
  have : Ψ.IsEquivalence := endFunctor_isEquivalence e
  let Λ : (a.obj ⟶ a.obj) ⥤ (G.obj a.obj ⟶ G.obj a.obj) := K.lift a.obj a.obj
  have : Λ.IsEquivalence := hK.isEquivalence_lift a.obj a.obj
  let Φ : (a.obj ⟶ a.obj) ⥤ (L.unitObj ⟶ L.unitObj) := Λ ⋙ Ψ
  obtain ⟨n, ι, π, hιπ⟩ := exists_unit_sum_of_isTransparentAt hE hconn L (f := Φ.obj f)
    (isTransparentAt_of_isCompatible L hK r hf (e := p') ⟨p, ⟨j.symm⟩, ⟨i.symm⟩⟩
      ((λ_ _).symm ≪≫ whiskerRightIso j.symm _ ≪≫ α_ _ _ _))
  by_contra! h₀
  let E : Φ.obj (𝟙 a.obj) ≅ 𝟙 L.unitObj :=
    Ψ.mapIso (G.mapId a.obj) ≪≫ whiskerLeftIso e.hom (λ_ _) ≪≫ e.unit.symm
  have h₁ (θ θ' : 𝟙 L.unitObj ⟶ Φ.obj f) : θ = θ' := by
    rw [← cancel_epi E.hom, ← Φ.map_preimage (E.hom ≫ θ), ← Φ.map_preimage (E.hom ≫ θ'),
      h₀ (Φ.preimage (E.hom ≫ θ)), h₀ (Φ.preimage (E.hom ≫ θ'))]
  let _ := preadditiveHalfBraided hE.isLinear
  have hz : IsZero (TwoHalfBraiding.Hom.hom (Φ.obj f)) := (IsZero.iff_id_eq_zero _).2
    (hιπ.symm.trans (Finset.sum_eq_zero fun i _ =>
      (congrArg ((π i).1 ≫ ·) (congrArg Subtype.val (h₁ (ι i) 0))).trans comp_zero))
  exact hf' ((IsZero.iff_id_eq_zero f).2 (Φ.map_injective (Subtype.ext (hz.eq_of_src _ _))))

end HigherFusion.CentreNondegenerate

end
