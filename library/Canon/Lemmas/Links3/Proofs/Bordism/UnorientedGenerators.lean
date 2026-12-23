/-
The generating 2-morphisms of the unoriented bordism presentation generate all surfaces.
-/
import Canon.Geometry.Manifold.Bordism.SymmetryPresentation.Proofs

/-!
# The ten generators of the unoriented bordism bicategory

In the bicategory `Bordism.Unoriented.BordismBicat 0` of compact 0-manifolds, 1-dimensional bordisms
and classes of 2-dimensional bordisms, a point, two elbows and ten surfaces generate everything, and
the seventeen relations of `FurtherNotions.UnorientedBordism.presentation` suffice.

* `Bordism.exists_model_surjective_paragraph`: the ten generating 2-morphisms have values in the
  bordism bicategory such that every surface between sentences in the elbows is a pasting of them,
  and two pastings of them give the same surface exactly when the relations force it.
-/

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace Canon.Bridge.UnorientedDictionary

open Canon.Bord2.Unoriented
open _root_.Bordism (BordTwoGen₁)
open FurtherNotions.UnorientedBordism (Generator)

attribute [local instance] symMon

/-- If evaluation in a model of the presentation by elbows, cusps and twists is a biequivalence, the
target has a model of the bordism presentation in which the generators generate everything and the
relations suffice. -/
theorem exists_model_surjective_paragraph {B : SymMonBicat.{1, 1, 1}}
    (J : presentation.Model B.carrier)
    (hJ : IsBiequivalence (SymmetricMonoidalPresentation.Free.evalPseudofunctor J)) :
    ∃ κ : FurtherNotions.UnorientedBordism.presentation.Model B,
      (∀ X : B.carrier, ∃ a, Nonempty (κ.word a ≌ X)) ∧
      (∀ {a b} (h : κ.word a ⟶ κ.word b), ∃ f : BinarySentence BordTwoGen₁ a b,
        Nonempty (κ.sentence f ≅ h)) ∧
      ∀ {a b} (f g : BinarySentence BordTwoGen₁ a b),
        (Function.Surjective fun p : Paragraph @Generator f g => κ.paragraph p) ∧
        ∀ p q : Paragraph @Generator f g, κ.paragraph p = κ.paragraph q ↔
          FurtherNotions.UnorientedBordism.presentation.freeRel p q := by
  obtain ⟨φ, hφ⟩ := exists_matches_presentation J
  have hw := toWord_eval point J.toInterpretation φ.obj hφ.obj
  let n {a b : FreeMonoidalCategory PUnit.{2}} (s : BinarySentence BordTwoGen₁ a b) :=
    B.normIso φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom s
  refine ⟨φ, fun X => ?_, fun {a b} h => ?_, fun {a b} f g => ?_⟩
  · obtain ⟨⟨A⟩, i, j, ⟨η⟩, ⟨ε⟩⟩ := hJ.essSurj X
    obtain ⟨a, rfl⟩ := bijective_word.2 A
    refine ⟨a, ?_⟩
    rw [show φ.word a = J.evalObj (toWord point a) from hw a]
    exact ⟨.mkOfAdjointifyCounit η ε⟩
  · obtain ⟨h', hh⟩ : ∃ h' : J.evalObj (toWord point a) ⟶ J.evalObj (toWord point b), HEq h' h :=
      ⟨cast (congrArg₂ (fun x y => x ⟶ y) (hw a) (hw b)) h, cast_heq _ _⟩
    obtain ⟨G, ⟨e⟩⟩ :=
      (hJ.isEquivalence_mapFunctor ⟨toWord point a⟩ ⟨toWord point b⟩).essSurj.mem_essImage h'
    obtain ⟨f, rfl⟩ := (bijective_sentence a b).2 G
    obtain ⟨e'⟩ := nonempty_iso_of_heq (hw a).symm (hw b).symm (hφ.sentence f).symm hh e
    exact ⟨f, ⟨n f ≪≫ e'⟩⟩
  · have := hJ.isEquivalence_mapFunctor ⟨toWord point a⟩ ⟨toWord point b⟩
    let E := (SymmetricMonoidalPresentation.Free.evalPseudofunctor J).mapFunctor
      ⟨toWord point a⟩ ⟨toWord point b⟩
    let s (f : BinarySentence BordTwoGen₁ a b) :
      (⟨toWord point a⟩ : presentation.Free) ⟶ ⟨toWord point b⟩ := toSentence point elbow f
    let c (p : Paragraph @Generator f g) : s f ⟶ s g :=
      SymmetricMonoidalPresentation.Free.cellMk (toParagraph
        (G' := presentation.toSymmetricMonoidalComputad) point elbow cell p)
    have hc (p : Paragraph @Generator f g) : HEq (B.normCell φ.obj (fun _ => 𝟙 _)
      (fun _ => Iso.refl _) φ.hom (φ.paragraph p)) (E.map (c p)) := hφ.paragraph p
    refine ⟨fun θ => ?_, fun p q => ⟨fun e => ?_, φ.eq_of_freeRel⟩⟩
    · obtain ⟨z, hz⟩ := exists_heq_hom₂ (hw a).symm (hw b).symm (hφ.sentence f).symm
        (hφ.sentence g).symm ((n f).inv ≫ θ ≫ (n g).hom)
      obtain ⟨x, hx⟩ := E.map_surjective (X := s f) (Y := s g) z
      obtain ⟨p, hp⟩ : ∃ p, x = c p := by
        induction x using Quotient.inductionOn with | _ x => ?_
        exact exists_toParagraph bijective_word bijective_sentence isImage_cell x
      refine ⟨p, B.normCell_inj _ _ _ _ (eq_of_heq ((hc p).trans (HEq.trans ?_ hz)))⟩
      exact heq_of_eq ((congrArg E.map hp).symm.trans hx)
    · have hpq : c p = c q := E.map_injective (eq_of_heq ((hc p).symm.trans ((heq_of_eq (congrArg
        (B.normCell φ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) φ.hom) e)).trans (hc q))))
      let Q := FurtherNotions.UnorientedBordism.presentation
      let κ := Q.tautModel Q.isAdmissible_freeRel fun _ _ _ _ _ _ => Q.freeRel_of_rel
      have hκ := matches_plainData κ
      let I : presentation.Model Q.freeQuotient.carrier := ⟨ofPlain (plainData κ), fun h =>
        (isReduced_ofPlain (relationsHold_plainData κ)).relation_eval h⟩
      have hI : Matches (Q := Q) (P := presentation) point elbow cell κ I :=
        ⟨hκ.obj, hκ.hom, fun e => (hκ.hom₂ e).trans (eval₂_cell_ofPlain e).symm⟩
      refine (Q.tautModel_paragraph_eq_iff _ _ p q).1 (Q.freeQuotient.normCell_inj _ _ _ _
        (eq_of_heq ((hI.paragraph p).trans ((heq_of_eq ?_).trans (hI.paragraph q).symm))))
      exact congrArg (SymmetricMonoidalPresentation.Free.evalCell I) hpq

end Canon.Bridge.UnorientedDictionary

namespace Bordism

open FurtherNotions FurtherNotions.UnorientedBordism

/-- **The ten generators generate the bordism bicategory.** In `Unoriented.BordismBicat 0` there are
a point, two elbows and ten surfaces, one for each `Generator`, that satisfy the seventeen relations
(`κ`) and such that

* every compact 0-manifold is equivalent to a word in the point;
* every 1-dimensional bordism between such words is isomorphic to a sentence in the two elbows;
* every class of 2-dimensional bordisms between such sentences is a pasting of the ten surfaces;
* two pastings give the same class exactly when the relations force it. -/
theorem exists_model_surjective_paragraph :
    ∃ κ : UnorientedBordism.presentation.Model (Unoriented.BordismBicat 0),
      (∀ X : (Unoriented.BordismBicat 0).carrier, ∃ a, Nonempty (κ.word a ≌ X)) ∧
      (∀ {a b} (h : κ.word a ⟶ κ.word b), ∃ f : BinarySentence BordTwoGen₁ a b,
        Nonempty (κ.sentence f ≅ h)) ∧
      ∀ {a b} (f g : BinarySentence BordTwoGen₁ a b),
        (Function.Surjective fun p : Paragraph @Generator f g => κ.paragraph p) ∧
        ∀ p q : Paragraph @Generator f g, κ.paragraph p = κ.paragraph q ↔
          UnorientedBordism.presentation.freeRel p q := by
  let := Canon.Bridge.symMon (Unoriented.BordismBicat 0)
  obtain ⟨W, hW⟩ := Bridge.Bord2.Unsigned.exists_isEquivalence (ε := PUnit.{1})
  obtain ⟨J, hJ⟩ := Canon.Bridge.Unoriented.exists_model hW
  exact Canon.Bridge.UnorientedDictionary.exists_model_surjective_paragraph J hJ

end Bordism
