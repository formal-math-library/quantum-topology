/-
Simple odd pairs.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.NeutralHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.UnitImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InverseObjects
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkedPair

/-!
# Simple odd pairs

The odd pair of the marked objects is simple if the fermion is the only nontrivial simple
endomorphism of the unit, and images of simple odd pairs along monoidal homomorphisms that are
equivalences on 1-morphisms are simple.

* `FurtherProofs.EmergentFermions.isSimple_markedPair`
* `FurtherProofs.EmergentFermions.OddPair.IsSimple.of_isImage`
* `FurtherProofs.EmergentFermions.OddPair.Hom.isEmpty_equivalence`
-/

universe w₀ w₁ w₂ w v₁ v₂ v u₁ u₂ u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

/-- **The odd pair of the marked objects is simple** if the fermion is the only nontrivial simple
endomorphism of the unit. -/
theorem isSimple_markedPair {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}
    [∀ a b : D, Preadditive (a ⟶ b)] {k : Type w₀} [Field k] [∀ a b : D, Linear k (a ⟶ b)]
    (hD : IsFusionTwoCategory k MD) {U : CentreUnit MD}
    {s : (unitBraided U).obj ⟶ (unitBraided U).obj} (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)) (L : TensorLaws (marked μ).monoidal)
    (h : ∀ t : (unitBraided U).obj ⟶ (unitBraided U).obj, Simple t →
      Nonempty (t ≅ 𝟙 _) ∨ Nonempty (t ≅ s)) : (markedPair μ hD.isLinear hs L).IsSimple where
  unit := (simple_id_marked_iff hD).2 hD.simple_unit
  odd := (simple_id_marked_iff hD).2 hD.simple_unit
  isEquivalence_loop := isEquivalence_of_below _ ⟨TwoHalfBraiding.Hom.hom (oddMarkHom μ _ hs),
    ⟨Restriction.iso μ.symm⟩, ⟨Restriction.iso μ⟩⟩
  iso_of_simple S hS := (h _ ((simple_marked_iff hD S).1 hS)).imp
    (fun ⟨i⟩ => ⟨Restriction.iso i⟩) fun ⟨i⟩ => ⟨Restriction.iso i⟩

/-- **Images of simple odd pairs are simple.** -/
theorem OddPair.IsSimple.of_isImage {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {MB : MonoidalBicategory B} {B' : Type u₂} [Bicategory.{w₂, v₂} B']
    {MB' : MonoidalBicategory B'} [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B', Preadditive (a ⟶ b)]
    {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
    [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] {L : TensorLaws MB}
    {L' : TensorLaws MB'} {N : OddPair L} {N' : OddPair L'} (hN : N.IsSimple)
    (h : N.cells.IsImage H N'.cells) : N'.IsSimple := by
  obtain ⟨E, E', -, -, nl, -⟩ := h
  have key {a : B} (ha : Simple (𝟙 a)) {z : B'} {e : z ⟶ H.obj a}
      (he : Bicategory.IsEquivalence e) : Simple (𝟙 z) := by
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := he
    have h₁ : Simple (𝟙 (H.obj a)) :=
      (Simple.iff_of_iso (H.mapId a)).1 (simple_obj (H.toPseudofunctor.mapFunctor a a) (𝟙 a))
    exact (Simple.iff_of_iso (whiskerLeftIso e (λ_ g) ≪≫ η.symm)).1
      ((simple_conj (.mkOfAdjointifyCounit η ε)).1.2 h₁)
  have he := E'.isEquivalence
  refine ⟨key hN.unit E.isEquivalence, key hN.odd he, isEquivalence_of_below _
    (Pseudofunctor.OverCell.isEquivalence_of_under nl he he
      (hN.isEquivalence_loop.map' (HalfBraided.forget MB))), fun S hS => ?_⟩
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := id he
  let e : Bicategory.Equivalence (H.obj N.odd.obj) N'.odd.obj := .mkOfAdjointifyCounit ε.symm η.symm
  let S₀ : N.odd.obj ⟶ N.odd.obj :=
    (H.toPseudofunctor.mapFunctor _ _).objPreimage (e.hom ≫ S ≫ e.inv)
  let i : H.map S₀ ≅ e.hom ≫ S ≫ e.inv := (H.toPseudofunctor.mapFunctor _ _).objObjPreimageIso _
  have h₀ : Simple S₀ := (simple_obj_iff (H.toPseudofunctor.mapFunctor _ _) S₀).1
    ((Simple.iff_of_iso i).2 ((simple_conj e).1.2 hS))
  obtain ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩ := hN.iso_of_simple S₀ h₀
  · exact .inl ((simple_conj e).2 _ ⟨i.symm ≪≫ H.map₂Iso j ≪≫ H.mapId _ ≪≫ e.unit ≪≫
      whiskerLeftIso _ (λ_ _).symm⟩)
  · exact .inr ((simple_conj e).2 _ ⟨i.symm ≪≫ H.map₂Iso j ≪≫ (λ_ _).symm ≪≫
      whiskerRightIso e.unit _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ nl.symm⟩)

/-- **A 1-morphism that absorbs a nontrivial fermion** is not one between equivalent objects. -/
theorem OddPair.Hom.isEmpty_equivalence {C : Type u} [Bicategory.{w, v} C]
    [∀ a b : C, Preadditive (a ⟶ b)] {MC : MonoidalBicategory C} {L : TensorLaws MC}
    {X N : OddPair L} (ψ : X.Hom N) (hX : X.IsSimple)
    (hψ : Simple (TwoHalfBraiding.Hom.hom ψ.onOdd))
    (hl : IsEmpty (TwoHalfBraiding.Hom.hom X.loop ≅ 𝟙 _)) :
    IsEmpty (Bicategory.Equivalence X.odd.obj N.odd.obj) := by
  refine ⟨fun e => not_nonempty_iff.2 hl ?_⟩
  let f := TwoHalfBraiding.Hom.hom ψ.onOdd
  let l := TwoHalfBraiding.Hom.hom X.loop
  have : (postcomp X.odd.obj e.inv).IsEquivalence :=
    Reduction.isEquivalence_postcomp ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩ _
  have hS : Simple (f ≫ e.inv) := simple_obj (postcomp X.odd.obj e.inv) f
  obtain ⟨g, ⟨η⟩, -⟩ : Bicategory.IsEquivalence (f ≫ e.inv) := (hX.iso_of_simple _ hS).elim
    (fun ⟨i⟩ => isEquivalence_of_iso i.symm (.id _)) fun ⟨i⟩ => isEquivalence_of_iso i.symm
      (hX.isEquivalence_loop.map' (HalfBraided.forget MC))
  let i : l ≫ f ≅ f := (HalfBraided.forget MC).map₂Iso ψ.absorb
  exact ⟨(ρ_ l).symm ≪≫ whiskerLeftIso l (η ≪≫ α_ f e.inv g) ≪≫ (α_ l f (e.inv ≫ g)).symm ≪≫
    whiskerRightIso i (e.inv ≫ g) ≪≫ (α_ f e.inv g).symm ≪≫ η.symm⟩

end FurtherProofs.EmergentFermions
