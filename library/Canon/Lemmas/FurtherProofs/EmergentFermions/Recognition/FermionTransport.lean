import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Fermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Anticommuting

/-!
# Transport of fermions

An object has one fermion up to isomorphism. Pseudofunctors that are equivalences on endomorphisms
carry fermions to fermions, and equivalences of objects carry the fermion of one to that of the
other.

## Main results

* `FurtherProofs.EmergentFermions.IsFermion.map`
* `FurtherProofs.EmergentFermions.IsFermion.nonempty_square`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.EmergentFermions.IsFermion

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [∀ a b : A, Preadditive (a ⟶ b)] {x y : A}
  {p p' : x ⟶ x} {q : y ⟶ y}

/-- The fermion of an object is unique. -/
theorem nonempty_iso (h : IsFermion p) (h' : IsFermion p') : Nonempty (p ≅ p') :=
  (h'.iso_of_simple p h.simple).resolve_left fun ⟨e⟩ => h.isEmpty_iso.false e

/-- An isomorphic endomorphism is a fermion. -/
theorem of_iso (h : IsFermion p) (e : p' ≅ p) : IsFermion p' where
  simple_id := h.simple_id
  simple := have := h.simple; Simple.of_iso e
  isEmpty_iso := ⟨fun i => h.isEmpty_iso.false (e.symm ≪≫ i)⟩
  square := h.square.map fun i => whiskerRightIso e p' ≪≫ whiskerLeftIso p e ≪≫ i
  iso_of_simple f hf := (h.iso_of_simple f hf).imp id (Nonempty.map (· ≪≫ e.symm))

/-- An equivalence carries the fermion of one object to that of the other. -/
theorem nonempty_square (h : IsFermion p) (h' : IsFermion q) {u : x ⟶ y} (hu : IsEquivalence u) :
    Nonempty (p ≫ u ≅ u ≫ q) := by
  have := Reduction.isEquivalence_precomp (z := x) hu
  obtain ⟨v, ⟨η⟩, ⟨ε⟩⟩ := hu
  have := h'.simple
  have : Simple (q ≫ v) :=
    simple_obj (postcompEquivalenceOfIso (f := v) (g := u) ε.symm η.symm y).functor q
  let r (g : x ⟶ x) (e : u ≫ q ≫ v ≅ g) : u ≫ q ≅ g ≫ u :=
    whiskerLeftIso u ((ρ_ q).symm ≪≫ whiskerLeftIso q ε.symm ≪≫ (α_ _ _ _).symm) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso e u
  obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := h.iso_of_simple _ (simple_obj (precomp x u) (q ≫ v))
  · exact (h'.isEmpty_iso.false ((λ_ q).symm ≪≫ whiskerRightIso ε.symm q ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso v (r _ e ≪≫ λ_ u) ≪≫ ε)).elim
  · exact ⟨(r p e).symm⟩

/-- Pseudofunctors that are equivalences on endomorphisms preserve fermions. -/
theorem map {B : Type u₂} [Bicategory.{w₂, v₂} B] [∀ a b : B, Preadditive (a ⟶ b)] (T : A ⥤ᵖ B)
    [(T.mapFunctor x x).IsEquivalence] (h : IsFermion p) : IsFermion (T.map p) := by
  have hs {f g : x ⟶ x} (e : T.map f ≅ T.map g) : Nonempty (f ≅ g) :=
    ⟨(T.mapFunctor x x).preimageIso e⟩
  have := h.simple_id
  have := h.simple
  refine ⟨@Simple.of_iso _ _ _ _ _ (simple_obj (T.mapFunctor x x) (𝟙 x)) (T.mapId x).symm,
    simple_obj (T.mapFunctor x x) p, ⟨fun e => ?_⟩, ?_, fun f hf => ?_⟩
  · exact (hs (e ≪≫ (T.mapId x).symm)).elim h.isEmpty_iso.false
  · exact h.square.map fun e => (T.mapComp p p).symm ≪≫ T.map₂Iso e ≪≫ T.mapId x
  · let i : T.map _ ≅ f := (T.mapFunctor x x).objObjPreimageIso f
    have : Simple ((T.mapFunctor x x).obj ((T.mapFunctor x x).objPreimage f)) := Simple.of_iso i
    exact (h.iso_of_simple _ (Functor.simple_of_simple_obj (T.mapFunctor x x) _)).imp
      (Nonempty.map fun e => i.symm ≪≫ T.map₂Iso e ≪≫ T.mapId x)
      (Nonempty.map fun e => i.symm ≪≫ T.map₂Iso e)

end FurtherProofs.EmergentFermions.IsFermion
