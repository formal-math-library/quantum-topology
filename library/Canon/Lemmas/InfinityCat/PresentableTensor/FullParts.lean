import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Equivalences restricted to full subcategories

An equivalence of quasicategories restricts to an equivalence between a full subcategory closed
under isomorphisms and its preimage.  Maps between full subcategories of two quasicategories that
are compared with one map of the ambient quasicategories are naturally equivalent when their
composites with the inclusions are.

## Main results

* `InfinityCat.exists_isEquivalence_restrict_of_iff`: the restriction of an equivalence.
* `InfinityCat.isEquivalence_of_comparison`: two maps onto the same full subcategory that are
  equivalences are compared by an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CobordismGeneral.Localisation

namespace InfinityCat

variable {A B X Y : SSet.{u}}

/-- An equivalence of quasicategories restricts to an equivalence from the preimage of a full
subcategory closed under isomorphisms onto that subcategory. -/
theorem exists_isEquivalence_restrict_of_iff {F : X ⟶ Y} (hF : IsEquivalence F)
    {P : Set (X _⦋0⦌)} {Q : Set (Y _⦋0⦌)} (hPQ : ∀ x, x ∈ P ↔ F.app _ x ∈ Q)
    (hQ : ∀ a b, Y.VertexIso a b → a ∈ Q → b ∈ Q) :
    ∃ F' : (fullSubcomplex X P : SSet.{u}) ⟶ (fullSubcomplex Y Q : SSet.{u}),
      F' ≫ (fullSubcomplex Y Q).ι = (fullSubcomplex X P).ι ≫ F ∧ IsEquivalence F' := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := hF
  let iP := (fullSubcomplex X P).ι
  let iQ := (fullSubcomplex Y Q).ι
  let F' := Subcomplex.lift (iP ≫ F) (range_le_fullSubcomplex _ fun x =>
    (hPQ _).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  let G' := Subcomplex.lift (iQ ≫ G) (range_le_fullSubcomplex _ fun y => (hPQ _).2 <|
    hQ y.1 _ (vertexIso_app_of_areNaturallyEquivalent h₂.symm y.1)
      ((vertex_mem_fullSubcomplex_iff _).1 y.2))
  have hF' : F' ≫ iQ = iP ≫ F := Subcomplex.lift_ι _ _
  have hG' : G' ≫ iP = iQ ≫ G := Subcomplex.lift_ι _ _
  refine ⟨F', hF', inferInstance, inferInstance, G',
    areNaturallyEquivalent_of_comp_ι ?_, areNaturallyEquivalent_of_comp_ι ?_⟩
  · rw [Category.id_comp, Category.assoc, hG', ← Category.assoc, hF', Category.assoc]
    simpa only [Category.comp_id] using h₁.comp_left iP
  · rw [Category.id_comp, Category.assoc, hF', ← Category.assoc, hG', Category.assoc]
    simpa only [Category.comp_id] using h₂.comp_left iQ

/-- Let `R` be a full subcategory and let `a` and `b` be maps to it.  If `b` is an equivalence
and the composite of a map `t` with `b` is naturally equivalent in the ambient quasicategory to
an equivalence `a`, then `t` is an equivalence. -/
theorem isEquivalence_of_comparison [Quasicategory X] {R : Set (X _⦋0⦌)}
    {a : A ⟶ (fullSubcomplex X R : SSet.{u})} {b : B ⟶ (fullSubcomplex X R : SSet.{u})}
    {t : A ⟶ B} (ha : IsEquivalence a) (hb : IsEquivalence b)
    (h : AreNaturallyEquivalent (a ≫ (fullSubcomplex X R).ι)
      (t ≫ b ≫ (fullSubcomplex X R).ι)) :
    IsEquivalence t :=
  hb.of_comp_right (ha.of_areNaturallyEquivalent (areNaturallyEquivalent_of_comp_ι
    (by rwa [Category.assoc])))

end InfinityCat
