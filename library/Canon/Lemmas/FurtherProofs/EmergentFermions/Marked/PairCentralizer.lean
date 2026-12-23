/-
The Drinfeld centre as the centralizer of the odd pair among the marked objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.LinearCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.NeutralHoms
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Parity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.FullCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.RestrictedExtension

/-!
# The centralizer of the odd pair

Let every object of a linear monoidal bicategory have a mark. Its Drinfeld centre is the centralizer
of the odd pair in that of the marked objects. Conversely every centralizer of the odd pair is the
Drinfeld centre of the marked objects with all 1-morphisms.

## Main results

* `FurtherProofs.EmergentFermions.isCentralizer_of_joins`
* `FurtherProofs.EmergentFermions.isLinearDrinfeldCentre_full_of_isCentralizer`
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)

noncomputable section

namespace FurtherProofs.EmergentFermions

open Restriction (Cell evenHom fullBraided fullHom iso isoBelow)

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  {hD : MD.IsLinear k} {hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)}
  {L : TensorLaws (marked μ).monoidal}

/-- The mark of the odd object is opposite to that of the unit. -/
theorem opposite_oddObject (hD : MD.IsLinear k) (h2 : (2 : k) ≠ 0)
    (hi : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) :
    (markedParity μ hD h2 hi).Opposite (marked μ).unitMark (oddObject μ hD).mark :=
  rfl

/-- The half-braiding of a neutral object extends to all 1-morphisms. -/
theorem OddPair.Neutral.exists_joins {W : HalfBraided (marked μ).monoidal} (h2 : (2 : k) ≠ 0)
    (hi : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) (t : (markedPair μ hD hs L).Neutral W) :
    ∃ q : (MarkedBraiding.ofHalfBraiding W.braiding).Extension,
      q.Joins (h₀ := admits_unitBraiding μ) (h₁ := admits_oddObject μ hD) t.unit t.odd :=
  MarkedBraiding.exists_joins hD (opposite_oddObject hD h2 hi) t.central_unit t.central_odd t.act
    t.mul

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}
  {m : ∀ z, (marked μ).Mark (K.obj z)} {hK : (marked μ).Lifts K m}
  {t : (markedPair μ hD hs L).NeutralHomomorphism hK.central} (h2 : (2 : k) ≠ 0)
  (hi : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) (L' : TensorLaws (marked μ).full.monoidal)
  (hc : K.IsDrinfeldCentre) (hm : ∀ y, Nonempty ((marked μ).Mark y))
  (ht : ∀ b, (MarkedBraiding.restrictedExtension (hK.admits b)).Joins
    (X := (toHalfBraided hK.central).obj b) (h₀ := admits_unitBraiding μ)
    (h₁ := admits_oddObject μ hD) (t.unit.iso b) (t.odd.iso b))
include h2 hi L' hc hm ht

/-- **The Drinfeld centre is the centralizer of the odd pair** among the marked objects. -/
theorem isCentralizer_of_joins : t.IsCentralizer where
  exists_equivalence {W} t' := by
    obtain ⟨q, hq⟩ := t'.exists_joins h2 hi
    obtain ⟨b, g, e, he⟩ := (Restriction.isDrinfeldCentre_full hc hm m).exists_equivalence _
      (fullBraided q).braiding
    let g' : fullBraided (X := (toHalfBraided hK.central).obj b)
      (MarkedBraiding.restrictedExtension (hK.admits b)) ⟶ fullBraided q := g
    obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ : Bicategory.IsEquivalence g' :=
      isEquivalence_of_below _ (he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
    exact ⟨b, evenHom g' (mem_of_neutral (t.neutral b) t' g'), isEquivalence_of_below _
      ⟨⟨_, mem_of_neutral t' (t.neutral b) r⟩,
      ⟨iso (R := marked μ) (isoBelow (R := (marked μ).full) ((HalfBraided.forget _).map₂Iso η))⟩,
      ⟨iso (R := marked μ) (isoBelow (R := (marked μ).full) ((HalfBraided.forget _).map₂Iso ε))⟩⟩,
      commutes_evenHom L' (t := t.neutral b) (ht b) hq g'⟩
  exists_iso {b b'} g hg := by
    have := (Restriction.isDrinfeldCentre_full hc hm m).isEquivalence_lift b b'
    let g' := fullHom hD (opposite_oddObject hD h2 hi) (ht b) (ht b') g hg.1 hg.2
    let F := (Restriction.fullLifts (R := marked μ) K m).central.lift b b'
    let i := F.objObjPreimageIso g'
    refine ⟨F.objPreimage g', ⟨⟨⟨⟨Cell.val (R := (marked μ).full) i.hom.1⟩, fun y => Cell.ext
      (congrArg (Cell.val (R := (marked μ).full)) (i.hom.2 ⟨y.obj, y.mark⟩))⟩,
      ⟨⟨Cell.val (R := (marked μ).full) i.inv.1⟩, fun y => Cell.ext
        (congrArg (Cell.val (R := (marked μ).full)) (i.inv.2 ⟨y.obj, y.mark⟩))⟩, ?_, ?_⟩⟩⟩
    · exact Subtype.ext (Cell.ext (congrArg (fun η => Cell.val (R := (marked μ).full) η.1)
        i.hom_inv_id))
    · exact Subtype.ext (Cell.ext (congrArg (fun η => Cell.val (R := (marked μ).full) η.1)
        i.inv_hom_id))
  bijective_map₂ {b b'} f f' := by
    have := hc.isEquivalence_lift b b'
    refine ⟨fun η θ h => (K.lift b b').map_injective ?_, fun ψ => ?_⟩
    · exact Subtype.ext (congrArg (fun η => Cell.val (R := marked μ) η.1) h)
    · obtain ⟨η, hη⟩ := (K.lift b b').map_surjective (X := f) (Y := f')
        ⟨Cell.val (R := marked μ) ψ.1, fun y =>
          congrArg (Cell.val (R := marked μ)) (ψ.2 ⟨y, (hm y).some⟩)⟩
      exact ⟨η, Subtype.ext (Cell.ext (congrArg Subtype.val hη))⟩

variable {Z' : Type u₂} [Bicategory.{w₂, v₂} Z'] {MZ' : MonoidalBicategory Z'}
  {Br' : BraidedMonoidalBicategory MZ'.toTensorAssociator MZ'.pentagonator MZ'.associahedron
    MZ'.tensorUnit MZ'.twoUnitors} [∀ a b : Z', Preadditive (a ⟶ b)] [∀ a b : Z', Linear k (a ⟶ b)]
  {K' : CentralHomomorphism Br' (marked μ).monoidal}
  {t' : (markedPair μ hD hs L).NeutralHomomorphism K'}

/-- **A centralizer of the odd pair is the Drinfeld centre** of the marked objects with all
1-morphisms, if there is a Drinfeld centre `K` with neutral images. -/
theorem isLinearDrinfeldCentre_full_of_isCentralizer (ht' : t'.IsCentralizer)
    (hK' : K'.toPseudofunctor.IsLinear k) :
    IsLinearDrinfeldCentre Br' k (marked μ).full.monoidal := by
  choose q hq using fun b => (t'.neutral b).exists_joins h2 hi
  let hu := opposite_oddObject (μ := μ) hD h2 hi
  refine isLinearDrinfeldCentre_of_isDrinfeldCentre (K := Restriction.trivialisedCentral (K := K')
    (q := q) (t₀ := t'.unit) (t₁ := t'.odd) hD hu L' hq) ((marked μ).full.isLinear_monoidal k hD)
    ⟨fun X h => ?_, fun b b' => ?_⟩ ⟨fun a b => ⟨Cell.ext (congrArg (Cell.val (R := marked μ))
      (hK'.additive a b).map_add)⟩, fun a b => ⟨fun η r => Cell.ext (congrArg
        (Cell.val (R := marked μ)) ((hK'.linear a b).map_smul η r))⟩⟩
  · obtain ⟨c, f, e, he⟩ := (Restriction.isDrinfeldCentre_full hc hm m).exists_equivalence X h
    obtain ⟨b, g, hg, hgt⟩ := ht'.exists_equivalence (t.neutral c)
    obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hg.map' (HalfBraided.forget _)
    let g' := fullHom hD hu (hq b) (ht c) g hgt.1 hgt.2
    let f' : fullBraided (X := (toHalfBraided hK.central).obj c)
      (MarkedBraiding.restrictedExtension (hK.admits c)) ⟶ ⟨X, h⟩ := f
    have hg' : Bicategory.IsEquivalence (TwoHalfBraiding.Hom.hom g') :=
      ⟨⟨Restriction.Hom.hom (R := marked μ) r, trivial⟩,
        ⟨iso (R := (marked μ).full) (isoBelow (R := marked μ) η)⟩,
        ⟨iso (R := (marked μ).full) (isoBelow (R := marked μ) ε)⟩⟩
    obtain ⟨r', ⟨η'⟩, ⟨ε'⟩⟩ := hg'.comp (he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ :
      Bicategory.IsEquivalence f.hom)
    exact ⟨b, g' ≫ f', Bicategory.Equivalence.mkOfAdjointifyCounit η' ε', rfl⟩
  · exact Restriction.isEquivalence_lift_trivialisedCentral hD hu L' hq
      ⟨fun {f g} η => (ht'.bijective_map₂ f g).2 η⟩
      ⟨fun {f g _ _} e => (ht'.bijective_map₂ f g).1 e⟩ fun g =>
        ⟨_, ht'.exists_iso _ (commutes_evenHom L' (hq b) (hq b') g)⟩

end FurtherProofs.EmergentFermions
