/-
Drinfeld centres of fusion 2-categories without nontrivial lines.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.IsDrinfeldCentre
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedDual
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.CentreEquivalence
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.DoubleCommutant
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EndofunctorLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Unique
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingGenerator
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LocallyLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.ConnectedCentre
import Canon.Lemmas.TensorCat.MugerCenterSimple

/-!
# Drinfeld centres without nontrivial lines

If the simple objects of the Drinfeld centre of a fusion 2-category have only trivial simple
endomorphisms, one of them has nonzero 1-morphisms to all objects that are not zero. The fusion
2-category may be replaced by a connected dual, which has the same Drinfeld centre. There it is the
unit with a half-braiding, as transparent endomorphisms of the unit are endomorphisms in the centre.

* `FurtherNotions.FusionTwo.exists_hom_of_trivialLines`: connected fusion 2-categories.
* `FurtherNotions.FusionTwo.exists_generator_of_trivialLines`: all fusion 2-categories.
-/

universe w₀ w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits TensorCat
open FurtherProofs.EmergentFermions

noncomputable section

namespace FurtherNotions.FusionTwo

section Biequivalence

variable {B : Type*} [Bicategory B] {B' : Type*} [Bicategory B']
  [∀ a b : B, HasZeroMorphisms (a ⟶ b)] [∀ a b : B', HasZeroMorphisms (a ⟶ b)] {F : B ⥤ᵖ B'}

/-- Equivalences keep the objects with simple identity. -/
theorem simple_id_obj (hF : F.IsBiequivalence) {b : B} (hb : Simple (𝟙 b)) :
    Simple (𝟙 (F.obj b)) :=
  have := hF.2 b b
  have : Simple (F.map (𝟙 b)) := simple_obj (F.mapFunctor b b) (𝟙 b)
  .of_iso (F.mapId b).symm

/-- An object has only trivial simple endomorphisms if its image under an equivalence does. -/
theorem nonempty_iso_id_of_isBiequivalence (hF : F.IsBiequivalence) {b : B}
    (h : ∀ f : F.obj b ⟶ F.obj b, Simple f → Nonempty (f ≅ 𝟙 _)) (f : b ⟶ b) (hf : Simple f) :
    Nonempty (f ≅ 𝟙 b) := by
  have := hF.2 b b
  obtain ⟨e⟩ := h _ (simple_obj (F.mapFunctor b b) f)
  exact ⟨(F.mapFunctor b b).preimageIso (e ≪≫ (F.mapId b).symm)⟩

/-- Equivalences keep the objects with nonzero 1-morphisms to all objects that are not zero. -/
theorem exists_hom_of_isBiequivalence (hF : F.IsBiequivalence) {b : B}
    (h : ∀ c : B, ¬ IsZero (𝟙 c) → ∃ f : b ⟶ c, ¬ IsZero f) (c' : B') (hc : ¬ IsZero (𝟙 c')) :
    ∃ f : F.obj b ⟶ c', ¬ IsZero f := by
  obtain ⟨c, ⟨e⟩⟩ := hF.1 c'
  have := hF.2 c c
  have := hF.2 b c
  obtain ⟨f, hf⟩ := h c fun h0 => hc <|
    IsZero.of_full_of_faithful_of_isZero (e.precompEquivalence c').functor _ <|
      ((e.postcompEquivalence _).functor.map_isZero
        (((F.mapFunctor c c).map_isZero h0).of_iso (F.mapId c).symm)).of_iso (ρ_ _ ≪≫ (λ_ _).symm)
  exact ⟨F.map f ≫ e.hom, fun h0 => hf (IsZero.of_full_of_faithful_of_isZero (F.mapFunctor b c) _
    (IsZero.of_full_of_faithful_of_isZero (e.postcompEquivalence (F.obj b)).functor _ h0))⟩

end Biequivalence

variable {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k] {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {MD : MonoidalBicategory D}

/-- Let the unit of a connected fusion 2-category be half-braided. If it has only trivial simple
endomorphisms in the Drinfeld centre, it has nonzero 1-morphisms to all half-braided objects that
are not zero. -/
theorem exists_hom_of_trivialLines (hD : IsFusionTwoCategory k MD)
    (hconn : ∀ d : D, ¬ IsZero (𝟙 d) → ∃ f : MD.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (x : HalfBraided MD) (hx : x.obj = MD.tensorUnit.unit)
    (h : letI := preadditiveHalfBraided hD.isLinear
      Simple (𝟙 x) → ∀ f : x ⟶ x, Simple f → Nonempty (f ≅ 𝟙 x)) :
    letI := preadditiveHalfBraided hD.isLinear
    Simple (𝟙 x) ∧ ∀ X : HalfBraided MD, ¬ IsZero (𝟙 X) → ∃ f : x ⟶ X, ¬ IsZero f := by
  let _ := preadditiveHalfBraided hD.isLinear
  obtain ⟨_, u⟩ := x
  dsimp only at hx
  subst hx
  let I := MD.tensorUnit.unit
  let x : HalfBraided MD := ⟨I, u⟩
  have := hD.isLinear.toLocallyLinear
  have hM := hD.isFiniteSemisimpleTwoCategory
  have := (hM.isFiniteSemisimple I I).1
  have : IsIdempotentComplete (x.obj ⟶ x.obj) := inferInstanceAs (IsIdempotentComplete (I ⟶ I))
  have := HalfBraided.isIdempotentComplete x x
  choose r _ _ using Reduction.exists_pointRetraction_of_connected hM I hconn
  let Φ : (x ⟶ x) ⥤ (I ⟶ I) := (HalfBraided.forget MD).mapFunctor x x
  have : Φ.Full := ⟨fun {f g} η => ⟨⟨η, cellCompatible_of_retraction (F := f) (H := g) r η⟩, rfl⟩⟩
  have : Φ.Faithful := ⟨fun h => Subtype.ext h⟩
  have : Φ.Additive := ⟨fun {_ _ _ _} => rfl⟩
  have hs (f : x ⟶ x) (hf : Simple (Φ.obj f)) : Simple f :=
    (Reduction.simple_iff_of_closed Φ (fun X _ q =>
      (isStableUnderRetracts_essImage Φ).of_retract q (Φ.obj_mem_essImage X)) f).1 hf
  have h1 : Simple (𝟙 x) := hs _ hD.simple_unit
  obtain ⟨θ⟩ := nonempty_unitorsIso MD
  let _ := UnitBraiding.endSwapBraided MD.tensorUnit θ
  have := isFusion_endUnit hD
  have : MonoidalPreadditive (EndMonoidal I) := monoidalPreadditive_end k _
  let N : ObjectProperty (EndMonoidal I) := ⊤
  have : IsFusionSubcategory k N := IsThickMonoidal.isFusionSubcategory k _
  have : IsFusion k N.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k N
  have := IsFusion.simple_unit k N.FullSubcategory
  have hN : HasTrivialMugerCenter N.FullSubcategory := by
    refine (hasTrivialMugerCenter_iff_forall_simple k).2 fun P hP hT => ?_
    have hp : Simple P.obj := (Reduction.simple_iff_of_closed N.ι
      (fun _ Y _ => ⟨⟨Y, trivial⟩, ⟨Iso.refl _⟩⟩) P).2 hP
    obtain ⟨γ, hγ⟩ := (commutesWith_unit_iff θ u P.obj).2
      fun q hq => congrArg N.ι.map (hT ⟨q, hq⟩ trivial)
    obtain ⟨F, hF⟩ := exists_hom_of_unit_cell r u u P.obj γ fun g => hγ g trivial
    obtain ⟨e⟩ := h h1 F (hs F (by rwa [show Φ.obj F = P.obj from hF]))
    exact ⟨N.ι.preimageIso (eqToIso hF.symm ≪≫ Φ.mapIso e)⟩
  refine ⟨h1, fun X hX => ?_⟩
  obtain ⟨g, s, adj, t, ht, ⟨γ, hγ⟩, -⟩ := exists_commuting_generator hD hconn θ N hN u X.braiding
  obtain ⟨F, hF⟩ := exists_hom_of_unit_cell r u X.braiding g γ fun g => hγ g trivial
  refine ⟨F, fun h0 => hX ((IsZero.iff_id_eq_zero _).2 (Subtype.ext ?_))⟩
  have h2 : IsZero g := hF ▸ (IsZero.iff_id_eq_zero _).2
    (congrArg Subtype.val ((IsZero.iff_id_eq_zero _).1 h0))
  exact ht.symm.trans (by rw [(isZero_comp_right k s h2).eq_zero_of_tgt t]; exact zero_comp)

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **The Drinfeld centre of a fusion 2-category is connected if its lines are trivial**: if its
simple objects have only trivial simple endomorphisms, one of them has nonzero 1-morphisms to all
objects that are not zero. -/
theorem exists_generator_of_trivialLines (hD : IsFusionTwoCategory k MD)
    (hZ : IsLinearDrinfeldCentre Br k MD)
    (h : ∀ b : Z, Simple (𝟙 b) → ∀ f : b ⟶ b, Simple f → Nonempty (f ≅ 𝟙 b)) :
    ∃ b : Z, Simple (𝟙 b) ∧ ∀ c : Z, ¬ IsZero (𝟙 c) → ∃ f : b ⟶ c, ¬ IsZero f := by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨M, _, _, _, _, A, _, hM, hA, ⟨R⟩, _, hE, hconn⟩ :=
    Reduction.exists_connected_dual_of_freeRetraction hD
  obtain ⟨m, hm⟩ := hA.1
  have hid (a b : M) : IsIdempotentComplete (a ⟶ b) := by
    have := (hM.isFiniteSemisimple a b).1
    infer_instance
  have hc := isEquivalence_comm hD R hm
  have := isLinear_evalModule k A
  have hl := isLinear_comm k A
  have := locallyLinear_linearEnd_of_isBiequivalence hc.isBiequivalence hl
  obtain ⟨-, -, K, hK, -⟩ := isLinearDrinfeldCentre_of_areMonoidallyEquivalent k
    (areMonoidallyEquivalent_symm k ⟨commHomomorphism k A, ⟨hl, hc⟩⟩) hZ
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends (isBiequivalence_toHalfBraided hK)
    (sharpHalfBraided k A)
  have := (isBiequivalence_toHalfBraided hK).2
  have hQ := E.isBiequivalence_lift (isBiequivalence_sharpHalfBraided k A hc.isBiequivalence)
  let _ := preadditiveHalfBraided hE.isLinear
  obtain ⟨h₁, h₂⟩ := exists_hom_of_trivialLines hE hconn
    (centreLaws_of_connected hE hconn).unitObj rfl fun h₁ =>
      nonempty_iso_id_of_isBiequivalence hQ (h _ (simple_id_obj hQ h₁))
  exact ⟨_, simple_id_obj hQ h₁, exists_hom_of_isBiequivalence hQ h₂⟩

end FurtherNotions.FusionTwo

end
