/-
Endomorphisms of the image of the unit under a Drinfeld centre.
-/
import Canon.Lemmas.HigherFusion.Suspension.UnitEndMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Retracts
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Below
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Lift

/-!
# Endomorphisms of the image of the unit

Let the unit of a monoidal 2-category have a single nontrivial simple endomorphism, and let `K` be a
homomorphism for which some image of an endomorphism of the unit has a nontrivial simple summand.
Then every endomorphism of the image of the unit is a retract of an image. The condition holds for
all Drinfeld centres if it holds for one.

* `FurtherProofs.EmergentFermions.exists_retract_map_of_hom`: 1-morphisms of half-braided objects.
* `FurtherProofs.EmergentFermions.exists_simple_retract_map_of_isDrinfeldCentre`: the condition.
* `FurtherProofs.EmergentFermions.exists_retract_map_unit`: endomorphisms of the image.
-/

universe w₀ w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {Z' : Type u₂} [Bicategory.{w₂, v₂} Z'] {MZ' : MonoidalBicategory Z'}
  {Br' : BraidedMonoidalBicategory MZ'.toTensorAssociator MZ'.pentagonator MZ'.associahedron
    MZ'.tensorUnit MZ'.twoUnitors}

/-- A retract of a 1-morphism of half-braided objects is one of an image of a Drinfeld centre. -/
theorem exists_retract_map_of_hom {K : CentralHomomorphism Br MD} (hK : K.IsDrinfeldCentre)
    {a b : Z} (F : (toHalfBraided K).obj a ⟶ (toHalfBraided K).obj b) {u : K.obj a ⟶ K.obj b}
    (r : Retract u (TwoHalfBraiding.Hom.hom F)) :
    ∃ f : a ⟶ b, Nonempty (Retract u (K.map f)) := by
  have := hK.isEquivalence_lift a b
  let i := (K.lift a b).objObjPreimageIso F
  exact ⟨(K.lift a b).objPreimage F,
    ⟨r.trans ⟨i.inv.1, i.hom.1, congrArg Subtype.val i.inv_hom_id⟩⟩⟩

variable [∀ a b : D, Preadditive (a ⟶ b)]

/-- Conjugation by an equivalence reflects simple endomorphisms and isomorphisms. -/
theorem simple_conj {a b : D} (e : Bicategory.Equivalence a b) {t : b ⟶ b} :
    (Simple (e.hom ≫ t ≫ e.inv) ↔ Simple t) ∧ ∀ t' : b ⟶ b,
      Nonempty (e.hom ≫ t ≫ e.inv ≅ e.hom ≫ t' ≫ e.inv) → Nonempty (t ≅ t') := by
  let Φ : (b ⟶ b) ⥤ (a ⟶ a) := e.endFunctor
  have : Φ.IsEquivalence := endFunctor_isEquivalence e
  exact ⟨simple_obj_iff Φ t, fun t' ⟨i⟩ => ⟨Φ.preimageIso i⟩⟩

/-- If some image of an endomorphism of the unit has a nontrivial simple summand for one Drinfeld
centre, then it does for every other one. -/
theorem exists_simple_retract_map_of_isDrinfeldCentre (L : CentreLaws MD)
    {K : CentralHomomorphism Br MD} (hK : K.IsDrinfeldCentre) {K' : CentralHomomorphism Br' MD}
    (hK' : K'.IsDrinfeldCentre) {v : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
    {t : K.obj MZ.tensorUnit.unit ⟶ K.obj MZ.tensorUnit.unit} (ht : Simple t)
    (ht' : IsEmpty (t ≅ 𝟙 _)) (r : Retract t (K.map v)) :
    ∃ (v' : MZ'.tensorUnit.unit ⟶ MZ'.tensorUnit.unit)
      (t' : K'.obj MZ'.tensorUnit.unit ⟶ K'.obj MZ'.tensorUnit.unit), Simple t' ∧
        IsEmpty (t' ≅ 𝟙 _) ∧ Nonempty (Retract t' (K'.map v')) := by
  let E' := L.liftUnit K' hK'
  let E₀ := L.liftUnit K hK
  have h₁ : Bicategory.IsEquivalence E'.inv := ⟨E'.hom, ⟨E'.counit.symm⟩, ⟨E'.unit.symm⟩⟩
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := h₁.comp (g := E₀.hom) ⟨E₀.inv, ⟨E₀.unit⟩, ⟨E₀.counit⟩⟩
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  let e := equivalenceVal E
  let t' := e.hom ≫ t ≫ e.inv
  obtain ⟨v', r'⟩ := exists_retract_map_of_hom hK' (E.hom ≫ (toHalfBraided K).map v ≫ E.inv)
    (u := t') ((r.map (postcomp _ e.inv)).map (precomp _ e.hom))
  exact ⟨v', t', (simple_conj e).1.2 ht, ⟨fun i => ht'.false ((simple_conj e).2 _
    ⟨i ≪≫ e.unit ≪≫ whiskerLeftIso e.hom (λ_ _).symm⟩).some⟩, r'⟩

variable {k : Type w₀} [Field k] [∀ a b : D, Linear k (a ⟶ b)] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear k (a ⟶ b)]

/-- **Endomorphisms of the image of the unit are retracts of images**, if some image has a
nontrivial simple summand and the unit has a single nontrivial simple endomorphism. -/
theorem exists_retract_map_unit {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit}
    (hs₁ : ∀ t : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, Simple t →
      Nonempty (t ≅ 𝟙 _) ∨ Nonempty (t ≅ s))
    (hZ : Linear.IsFiniteSemisimple k (MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit))
    {K : MonoidalHomomorphism MZ MD} (hD : Linear.IsFiniteSemisimple k
      (K.obj MZ.tensorUnit.unit ⟶ K.obj MZ.tensorUnit.unit)) (hl : K.toPseudofunctor.IsLinear k)
    {v : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit}
    {t : K.obj MZ.tensorUnit.unit ⟶ K.obj MZ.tensorUnit.unit} (ht : Simple t)
    (ht' : IsEmpty (t ≅ 𝟙 _)) (r : Retract t (K.map v))
    (p : K.obj MZ.tensorUnit.unit ⟶ K.obj MZ.tensorUnit.unit) :
    ∃ v : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit, Nonempty (Retract p (K.map v)) := by
  let I := MZ.tensorUnit.unit
  have := hZ.1
  have := hD.1
  have := hl.additive I I
  have hne {X S : K.obj I ⟶ K.obj I} (hS : Simple S) {g : S ⟶ X} {f : X ⟶ S} (h : g ≫ f = 𝟙 S) :
      f ≠ 0 := fun hf => Simple.not_isZero S
    ((IsZero.iff_id_eq_zero S).2 (h.symm.trans (by rw [hf, comp_zero])))
  have h₁ {S : K.obj I ⟶ K.obj I} (e : K.ι.hom ≫ S ≫ K.ι.inv ≅ 𝟙 _) : Nonempty (S ≅ 𝟙 _) :=
    (simple_conj K.ι).2 (𝟙 _) ⟨e ≪≫ K.ι.unit ≪≫ whiskerLeftIso K.ι.hom (λ_ _).symm⟩
  refine exists_retract_obj_of_simple (K.mapFunctor I I) (fun S hS => ?_) p
  obtain ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ := hs₁ _ ((simple_conj K.ι).1.2 hS)
  · obtain ⟨i⟩ := h₁ e
    let r' : Retract S (K.map (𝟙 I)) := .ofIso (i ≪≫ (K.mapId I).symm)
    exact ⟨𝟙 I, r'.r, hne hS r'.retract⟩
  · obtain ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩ := hs₁ _ ((simple_conj K.ι).1.2 ht)
    · exact (ht'.false (h₁ e').some).elim
    · obtain ⟨i⟩ := (simple_conj K.ι).2 S ⟨e' ≪≫ e.symm⟩
      let r' : Retract S (K.map v) := (Retract.ofIso i.symm).trans r
      exact ⟨v, r'.r, hne hS r'.retract⟩

end FurtherProofs.EmergentFermions
