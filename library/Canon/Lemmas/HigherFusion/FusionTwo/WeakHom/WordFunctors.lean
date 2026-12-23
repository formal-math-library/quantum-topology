import Canon.Lemmas.Bicategory.LiftComparison
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Universal
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.WordGray
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.OfFunctor

/-!
# The two strict functors out of the Gray monoid of words
-/

universe w u

open CategoryTheory Bicategory HigherFusion Pseudofunctor
open FurtherProofs.GrayCategories FurtherProofs.CoherentSections

namespace CategoryTheory.Bicategory.Ends

variable {k : Type w} [Field k] {ι ι' : Type} {X : LinearGrayCat.{w, u} k ι}
  {Y : LinearGrayCat.{w, u} k ι'} {i : ι} {j : ι'}
  (H : MonoidalHomomorphism (X.monoidalBicategory i) (Y.monoidalBicategory j))
  [H.toMonoidalHomomorphismData.toPseudofunctor.IsLinear k]

/-- The Gray monoid of words. -/
noncomputable def wordGray : LinearGrayCat.{w, u} k (Fin 1) := (wordBox H).toGrayCat

/-- The sources of the ends of words, as a strict functor. -/
noncomputable def srcFunctor : wordGray H ⟶ Y.reindex fun _ : Fin 1 => j :=
  functorToBox (E := wordBox H) (D := Y.reindex fun _ : Fin 1 => j)
    { obj := fun _ _ v => (wordEnd H v).src
      fn := fun _ _ => OverEnd.srcFun (wordEnd H)
      obj_unit := fun _ => rfl
      map := cell_map₂_fst
      comp := cell_comp_fst }

/-- The objects at whose values the ends of words end, as a strict functor. -/
noncomputable def tgtFunctor : wordGray H ⟶ X.reindex fun _ : Fin 1 => i :=
  functorToBox (E := wordBox H) (D := X.reindex fun _ : Fin 1 => i)
    { obj := fun _ _ v => (wordEnd H v).tgt
      fn := fun _ _ => OverEnd.tgtFun (wordEnd H)
      obj_unit := fun _ => rfl
      map := cell_map₂_snd
      comp := cell_comp_snd }

/-- **Words map to the standard resolution.** -/
theorem exists_comp_tgtFunctor : ∃ G : (X.reindex fun _ : Fin 1 => i).resolution.left ⟶ wordGray H,
    G ≫ tgtFunctor H = (X.reindex fun _ : Fin 1 => i).counit := by
  have he (v : words H) : IsEquivalence (wordEnd H v).mor := isEquivalence_formalObj _
  have hf (v w : words H) := OverEnd.tgtFun_faithful (e := wordEnd H) (v := v) (he w)
  have hF (v w : words H) := OverEnd.tgtFun_full (e := wordEnd H) (v := v) (he w)
  have hf' a b (v w : (wordGray H).hom a b) :
      ((LinearGrayCat.Functor.fn (tgtFunctor H) a b).map v w).Faithful := hf v w
  have hF' a b (v w : (wordGray H).hom a b) :
      ((LinearGrayCat.Functor.fn (tgtFunctor H) a b).map v w).Full := hF v w
  obtain ⟨G, hG, -⟩ := LinearGrayCat.existsUnique_comp_eq_counit (tgtFunctor H)
    (s := fun a => FreeMonoidalCategory.Word.of a) (fun a => X.tensor_unit a)
    (t := fun f => (OverEnd.exists_tgtFun_obj (e := wordEnd H) (he _) f).choose)
    (fun f => (OverEnd.exists_tgtFun_obj (e := wordEnd H) (he _) f).choose_spec)
  exact ⟨G, hG.1⟩

end CategoryTheory.Bicategory.Ends
