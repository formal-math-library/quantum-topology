import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Summand.Inclusion

/-!
# Restrictions of summands

The summands of objects and 1-morphisms of a restriction are the restriction of the summands.

## Main definitions

* `FurtherProofs.GrayCategories.Summand.reindex c`: this isomorphism of functors.
-/

universe w u

open CategoryTheory HigherFusion
open LinearGrayCat (reindexFunctor)

namespace FurtherProofs.GrayCategories.Summand

variable {k : Type w} [Field k] {ι κ μ : Type} (c : κ → ι) (d : μ → κ)

variable (k) in
/-- Summands commute with restriction. -/
def reindex : reindexFunctor c ⋙ functor ≅ functor ⋙ reindexFunctor.{w, u} (k := k) c :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

variable {C D : LinearGrayCat.{w, u} k ι} {C' D' : LinearGrayCat.{w, u} k κ}

variable (D) in
theorem inclusion_reindex : inclusion.app ((reindexFunctor c).obj D) ≫ (reindex k c).hom.app D =
    (reindexFunctor c).map (inclusion.app D) := rfl

theorem comp_reindex {F : C ⟶ D} {F' : (reindexFunctor c).obj C ⟶ D'}
    (R : D' ≅ (reindexFunctor c).obj D) (h : F' ≫ R.hom = (reindexFunctor c).map F) :
    (F' ≫ inclusion.app D') ≫ (functor.mapIso R ≪≫ (reindex k c).app D).hom =
      (reindexFunctor c).map (F ≫ inclusion.app D) := by
  have e := inclusion.naturality R.hom
  simp only [Functor.id_map] at e
  simp [← h, ← inclusion_reindex, reassoc_of% e]

theorem reindex_naturality {G : D ⟶ C} {G' : D' ⟶ C'} {R : D' ≅ (reindexFunctor c).obj D}
    {S : C' ≅ (reindexFunctor c).obj C} (h : G' ≫ S.hom = R.hom ≫ (reindexFunctor c).map G) :
    functor.map G' ≫ (functor.mapIso S ≪≫ (reindex k c).app C).hom =
      (functor.mapIso R ≪≫ (reindex k c).app D).hom ≫ (reindexFunctor c).map (functor.map G) := by
  have e := congrArg functor.map h
  have e' := (reindex k c).hom.naturality G
  simp only [Functor.map_comp] at e
  simp only [Functor.comp_map] at e'
  simp [reassoc_of% e, e']

theorem reindex_map_id {D' : LinearGrayCat.{w, u} k ι} (hD : D' = D)
    {R : D' ≅ (reindexFunctor id).obj D} (h : R.hom ≍ 𝟙 D) :
    (functor.mapIso R ≪≫ (reindex k id).app D).hom ≍ 𝟙 (functor.obj D) := by
  subst hD
  have h : R.hom = 𝟙 D' := eq_of_heq h
  exact heq_of_eq ((congrArg (functor.map · ≫ _) h).trans ((Category.comp_id _).trans
    (functor.map_id D')))

theorem reindex_map_comp {D'' D₁ : LinearGrayCat.{w, u} k μ} (hD : D₁ = D'')
    {R : D' ≅ (reindexFunctor c).obj D} {R' : D₁ ≅ (reindexFunctor (c ∘ d)).obj D}
    {S : D'' ≅ (reindexFunctor d).obj D'} (h : R'.hom ≍ S.hom ≫ (reindexFunctor d).map R.hom) :
    (functor.mapIso R' ≪≫ (reindex k (c ∘ d)).app D).hom ≍
      (functor.mapIso S ≪≫ (reindex k d).app D').hom ≫
        (reindexFunctor d).map (functor.mapIso R ≪≫ (reindex k c).app D).hom := by
  subst hD
  have h : R'.hom = S.hom ≫ (reindexFunctor d).map R.hom := eq_of_heq h
  have e : functor.map R'.hom ≫ (reindex k (c ∘ d)).hom.app D =
      (functor.map S.hom ≫ functor.map ((reindexFunctor d).map R.hom)) ≫ (reindex k d).hom.app _ ≫
        (reindexFunctor d).map ((reindex k c).hom.app D) :=
    congrArg (· ≫ _) ((congrArg functor.map h).trans (functor.map_comp _ _))
  have e' := (reindex k d).hom.naturality R.hom
  simp only [Functor.comp_map] at e'
  refine heq_of_eq (e.trans ?_)
  simp only [Category.assoc, reassoc_of% e', Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Functor.map_comp]
  rfl

end FurtherProofs.GrayCategories.Summand
