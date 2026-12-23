/-
Compatible 1-morphisms from the unit, over a fusion 2-category with a fermion.
-/
import Canon.Lemmas.HigherFusion.CentreNondegenerate.CompatibleLifts
import Canon.Lemmas.HigherFusion.CentreNondegenerate.MeetUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentreOfPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.DenseImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.NeutralSigns

/-!
# Fermionic boundaries

Let the simple objects of a fusion 2-category form a finite group and let a fermion be the only
nontrivial simple endomorphism of the unit. The images of its Drinfeld centre are dense among the
marked objects. So a 1-morphism between images of objects of the sylleptic centre is one of the
centre of the marked objects. If it is simple, it commutes or anticommutes with the odd pair, and it
comes from a compatible 1-morphism when it commutes. The fermion anticommutes, as it is not the
image of an endomorphism of the unit of the sylleptic centre. So the unit meets every object of the
sylleptic centre by compatible 1-morphisms.

## Main results

* `HigherFusion.CentreNondegenerate.exists_cover_marked`: the images cover the marked objects.
* `HigherFusion.CentreNondegenerate.exists_isCompatible_of_isMarkedCentre`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits FarTopology.Fusion FurtherProofs.EmergentFermions
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.CentreNondegenerate

/-- Simple 1-morphisms tensored with the unit on the right are simple. -/
theorem simple_tensorHom_unit_right {B : Type*} [Bicategory B] (MB : MonoidalBicategory B)
    [∀ a b : B, Preadditive (a ⟶ b)] {a b : B} {f : a ⟶ b} (hf : Simple f) :
    Simple (MB.tensorHom f (𝟙 MB.tensorUnit.unit)) := by
  obtain ⟨r, ⟨i⟩, ⟨j⟩⟩ := FurtherNotions.UnitUnique.isEquivalence_rApp MB.tensorUnit a
  obtain ⟨r', ⟨i'⟩, ⟨j'⟩⟩ := FurtherNotions.UnitUnique.isEquivalence_rApp MB.tensorUnit b
  have : Simple (MB.tensorUnit.rApp a ≫ f) := simple_obj (precompEquivalenceOfIso i j b).functor f
  exact (simple_obj_iff (postcompEquivalenceOfIso i' j' _).functor _).1
    (Simple.of_iso (MB.tensorUnit.rNat f))

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)]
  {K : CentralHomomorphism Br MD} {Γ : Type} [Group Γ] {R : Γ → D}
  {p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  {m : ∀ z, (marked μ).Mark (K.obj z)} (h : IsMarkedCentre K p μ m)
include h

/-- The images of the centre cover the marked objects. -/
theorem exists_cover_marked (z : (marked μ).Obj) :
    ∃ c : ObjectCover h.lifts.central.obj z, ∑ i, c.part i = 𝟙 (𝟙 z) := by
  have hP := h.isFusionTwoCategory_marked
  have := hP.isLinear.toLocallyLinear
  have := h.finite
  have := h.simple
  exact exists_cover_of_meets hP.isFiniteSemisimpleTwoCategory
    (R := fun y : {y : (marked μ).Obj // Simple (𝟙 y)} => y.1)
    (exists_cover_of_simple hP.isFiniteSemisimpleTwoCategory fun y hy => ⟨⟨y, hy⟩, ⟨.id y⟩⟩)
    (fun y => y.2) (fun y => exists_hom_to_marked_image h.isFusion h.isDrinfeldCentre h.simple_id
      h.exists_equivalence h.exists_unit p h.isEquivalence h.isEmpty_iso h.iso_of_simple h.lifts
      h.isMarkOf y.2) z

/-- **The unit meets the objects of the sylleptic centre** by compatible 1-morphisms, if its
compatible endomorphisms receive 2-morphisms from the identity. -/
theorem exists_isCompatible_of_isMarkedCentre (hB : IsLinearDrinfeldCentre Br ℂ MD)
    {S : FiniteSupergroup.{0}} (hS : S.IsFermionic) (hZ : HasPointParticles ℂ MZ S)
    {a₀ : SyllepticCentre Br} (ha₀ : a₀.obj = MZ.tensorUnit.unit)
    (h₁ : ∀ f : a₀.obj ⟶ a₀.obj, SyllepticCentre.IsCompatible a₀ a₀ f → ¬ IsZero f →
      ∃ η : 𝟙 a₀.obj ⟶ f, η ≠ 0) (a : SyllepticCentre Br) (e : a.obj ⟶ a.obj) (he : ¬ IsZero e)
    (r : Nonempty (Retract e (𝟙 a.obj))) :
    ∃ w : a₀.obj ⟶ a.obj, SyllepticCentre.IsCompatible a₀ a w ∧ ¬ IsZero (w ≫ e) := by
  have := h.finite
  have := h.simple
  have hP := h.isFusionTwoCategory_marked
  have := hP.isLinear.toLocallyLinear
  have hf := hP.isFiniteSemisimpleTwoCategory
  obtain ⟨t, -, ht⟩ := h.exists_isCentralizer (centreLaws_of_isFusionTwoCategory hP).toTensorLaws
  let H := h.lifts.central
  have hl : H.toPseudofunctor.IsLinear ℂ := h.lifts.isLinear_central h.isLinear
  have (b b' : Z) : (H.lift b b').Faithful := ⟨fun {f g _ _} h' => (ht.bijective_map₂ f g).1 h'⟩
  -- 1-morphisms between images lift to the centre of the marked objects
  have hex {b b' : SyllepticCentre Br} (q : H.obj b.obj ⟶ H.obj b'.obj) :=
    (centralizesBy_trivialisationBelow H b).exists_hom hP.isLinear (exists_cover_marked h)
      (exists_retract_map_marked hS hZ h.isFusion h.isDrinfeldCentre h.isLinear h.simple_id
        h.exists_equivalence h.exists_unit p h.isEquivalence h.isEmpty_iso h.iso_of_simple h.lifts
        h.isMarkOf) (centralizesBy_trivialisationBelow H b') q
  have hsg {b b' : Z} (N : (toHalfBraided H).obj b ⟶ (toHalfBraided H).obj b')
      (hN : Simple (TwoHalfBraiding.Hom.hom N)) :=
    OddPair.Neutral.commutes_or_anticommutes hP (t.neutral b) (t.neutral b') N
      ((simple_marked_iff h.isFusion _).2
        (simple_tensorHom_unit_right MD ((simple_marked_iff h.isFusion _).1 hN)))
      ((simple_marked_iff h.isFusion _).2
        (simple_tensorHom_unit_right MD ((simple_marked_iff h.isFusion _).1 hN)))
  have key {b b' : SyllepticCentre Br}
      (N : (toHalfBraided H).obj b.obj ⟶ (toHalfBraided H).obj b'.obj)
      (hN : ∀ c : Z, SquareComm (doubleSquare N ((toHalfBraided H).obj c)) (idNat _)
        (trivialisationBelow H b c).hom (trivialisationBelow H b' c).hom)
      (hN' : (t.neutral b.obj).Commutes (t.neutral b'.obj) N) :
      ∃ w : b.obj ⟶ b'.obj, SyllepticCentre.IsCompatible b b' w ∧
        Nonempty (H.map w ≅ TwoHalfBraiding.Hom.hom N) := by
    obtain ⟨f, ⟨i⟩⟩ := ht.exists_iso N hN'
    exact ⟨f, isCompatible_of_iso i.symm hN, ⟨isoVal i⟩⟩
  have hinj {b b' : Z} {f g : b ⟶ b'} {η θ : f ⟶ g} (h' : H.map₂ η = H.map₂ θ) : η = θ :=
    (ht.bijective_map₂ f g).1 (Subtype.ext h')
  have hz {b b' : Z} {f : b ⟶ b'} (h' : IsZero f) : IsZero (H.map f) :=
    have := hl.additive b b'
    (H.mapFunctor b b').map_isZero h'
  have hze {f : a₀.obj ⟶ a.obj} : IsZero (f ≫ e) ↔ IsZero (H.map f ≫ H.map e) :=
    ⟨fun h' => (hz h').of_iso (H.mapComp f e).symm, fun h' => (IsZero.iff_id_eq_zero _).2
      (hinj ((h'.of_iso (H.mapComp f e)).eq_of_src _ _))⟩
  -- a simple 1-morphism that meets the summand
  obtain ⟨w₀, hw₀⟩ : ∃ w : a₀.obj ⟶ a.obj, ¬ IsZero (w ≫ e) :=
    ha₀ ▸ exists_hom_of_syllepticCentre h.isFusion hB a e he r
  have := postcomp_additive ℂ (H.obj a₀.obj) (H.map e)
  have := (hf.isFiniteSemisimple (H.obj a₀.obj) (H.obj a.obj)).1
  obtain ⟨n, hn, -, hne⟩ := exists_simple_retract_obj (postcomp (H.obj a₀.obj) (H.map e))
    (X := H.map w₀) (hze.not.1 hw₀)
  obtain ⟨N, rfl, hN⟩ := hex n
  rcases hsg N hn with hc | hc
  · obtain ⟨w, hw, ⟨i⟩⟩ := key N hN hc
    exact ⟨w, hw, fun h' => hne ((hze.1 h').of_iso (whiskerRightIso i.symm (H.map e)))⟩
  -- if it anticommutes, its composite with the fermion commutes
  obtain ⟨q, hq, hq', hq''⟩ : ∃ q : H.obj a₀.obj ⟶ H.obj a₀.obj, Simple q ∧ IsEmpty (q ≅ 𝟙 _) ∧
      Bicategory.IsEquivalence q := by
    rw [ha₀]
    let q : (marked μ).unitObj ⟶ (marked μ).unitObj := ⟨s, mem_unitMark μ h.endSwap⟩
    let E : Bicategory.Equivalence (H.obj MZ.tensorUnit.unit) (marked μ).unitObj :=
      .mkOfAdjointifyCounit H.ι.counit.symm H.ι.unit.symm
    refine ⟨E.hom ≫ q ≫ E.inv, (simple_conj E).1.2 ((simple_marked_iff h.isFusion _).2 h.simple),
      ⟨fun i => ?_⟩, .comp ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩ (.comp
        ⟨q, ⟨Restriction.iso μ.symm⟩, ⟨Restriction.iso μ⟩⟩ ⟨E.hom, ⟨E.counit.symm⟩, ⟨E.unit.symm⟩⟩)⟩
    obtain ⟨i⟩ := (simple_conj E).2 (𝟙 _) ⟨i ≪≫ E.unit ≪≫ whiskerLeftIso E.hom (λ_ _).symm⟩
    exact h.isEmpty_iso.false (Restriction.isoBelow i)
  obtain ⟨T, rfl, hT⟩ := hex q
  rcases hsg T hq with hc' | hc'
  · obtain ⟨w, hw, ⟨i⟩⟩ := key T hT hc'
    obtain ⟨η, hη⟩ := h₁ w hw fun h' => @Simple.not_isZero _ _ _ _ hq ((hz h').of_iso i.symm)
    have : Simple (𝟙 (H.obj a₀.obj)) := by
      have := hP.simple_unit
      rw [ha₀]
      exact Reduction.simple_id_of_equivalent
        ⟨H.ι.inv, H.ι.hom, ⟨H.ι.counit.symm⟩, ⟨H.ι.unit.symm⟩⟩
    have := hl.additive a₀.obj a₀.obj
    let θ : 𝟙 (H.obj a₀.obj) ⟶ TwoHalfBraiding.Hom.hom T := (H.mapId _).inv ≫ H.map₂ η ≫ i.hom
    have hθ : θ ≠ 0 := fun h' => hη (hinj ((zero_of_comp_mono i.hom
      (zero_of_epi_comp (H.mapId a₀.obj).inv h')).trans
        ((H.mapFunctor a₀.obj a₀.obj).map_zero _ _).symm))
    have := (hf.isFiniteSemisimple _ _).isIso_of_ne_zero hθ
    exact (hq'.false (asIso θ).symm).elim
  · obtain ⟨w, hw, ⟨i⟩⟩ := key (T ≫ N) (fun c => Pseudofunctor.StrongTrans.commutes_comp
      (θ := braidingAt _ ((toHalfBraided H).obj c).obj ≫ braidingBack ((toHalfBraided H).obj c))
      (θ' := 𝟙 _) T N (hT c) (hN c)) (hc'.comp hP hc)
    exact ⟨w, hw, fun h' => hne (isZero_of_isEquivalence_comp ℂ hq'' ((hze.1 h').of_iso
      ((α_ _ _ _).symm ≪≫ whiskerRightIso i.symm (H.map e))))⟩

end HigherFusion.CentreNondegenerate
