import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CentreOfSimplex
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CodiscreteDiagrams
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ContextEquivalences
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.UniversalIdentification
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.CostructuredArrows
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.UniversalContraction

/-!
# The identifications of the Müger centres can be forgotten

The strings of Witt equivalences over all symmetric multifusion categories `E` come with an
identification of `E` with the Müger centres of their braided categories.  Forgetting `E` and the
identification is a weak equivalence to the 4-groupoid of objects of the Morita 4-category.

## Main definitions

* `FurtherNotions.MugerFibre.forgetIdentification k n`: forgetting the identification.
* `FurtherNotions.MugerFibre.simplexSpace k`: the 4-groupoid of objects, as a space.

## Main results

* `FurtherNotions.MugerFibre.isWeakEquivalence_toSimplexSpace`: the map from `moritaSpace k` to it is a
  weak equivalence.
-/

open CategoryTheory Opposite HigherFusion TensorCat
open FurtherProofs FurtherProofs.MultifusionClassification
open CobordismProgram.Bisimplicial (diag isWeakEquivalence_diag_map)

namespace FurtherNotions.MugerFibre

variable (k : Type 1) [Field k] (n : ℕ)

/-- Forgetting the identifications. -/
def forgetIdentification : Grothendieck (contexts k n) ⥤
    MoritaDiagram.{1, 1} k fun _ _ : Fin (n + 1) => True where
  obj X := ⟨X.fiber.1.toGrayCat, isMoritaDiagram_iff.2
    ((exists_contextOver_iff X.fiber.1).1 ⟨X.fiber, rfl⟩).1⟩
  map {X Y} f := ⟨functorOf f, (isWeakEquivalence_iff
    (((contexts k n).map f.base).toFunctor.obj X.fiber) Y.fiber f.fiber.1.functor).2 f.fiber.2⟩
  map_id X := Subtype.ext (functorOf_id X)
  map_comp f g := Subtype.ext (functorOf_comp f g)

variable {k n}

/-- The identifications of a linear Gray category, as contexts over it. -/
def overIdentified (X : Grothendieck (contexts k n)) :
    Identified (centre (A := X.base.unop) X.fiber) ⥤ CostructuredArrow (forgetIdentification k n)
      ((forgetIdentification k n).obj X) where
  obj B := CostructuredArrow.mk (Y := identified (A := X.base.unop) X.fiber B)
    ⟨𝟙 X.fiber.1.toGrayCat, LinearGrayCat.Functor.isWeakEquivalence_id _⟩
  map m := CostructuredArrow.homMk (identifiedMap (A := X.base.unop) X.fiber m)
    (Subtype.ext ((congrArg (· ≫ 𝟙 _)
      (functorOf_identifiedMap (A := X.base.unop) X.fiber m)).trans (Category.comp_id _)))
  map_id B := CostructuredArrow.hom_ext _ _
    ((identifiedFunctor (A := X.base.unop) X.fiber).map_id B)
  map_comp m m' := CostructuredArrow.hom_ext _ _
    ((identifiedFunctor (A := X.base.unop) X.fiber).map_comp m m')

/-- The contexts over a simplex contract to its identifications. -/
theorem contracts_costructuredArrow (D : MoritaDiagram.{1, 1} k fun _ _ : Fin (n + 1) => True) :
    Contracts (CostructuredArrow (forgetIdentification k n) D) := by
  obtain ⟨_, hD⟩ := D
  obtain ⟨A, X, rfl⟩ := (isMoritaDiagram_iff.1 hD).exists_context
  let X : Grothendieck (contexts k n) := ⟨.op A, X⟩
  refine contracts_of_universal (overIdentified X) (fun c => ?_) (Identified.contracts _)
  obtain ⟨Y, ⟨⟩, Φ, hΦ⟩ := c
  refine ⟨pushedIdentification (A := X.base.unop) X.fiber hΦ,
    CostructuredArrow.homMk (toIdentified (A := X.base.unop) X.fiber hΦ)
      (Subtype.ext ((Category.comp_id _).trans
        (functorOf_toIdentified (A := X.base.unop) X.fiber hΦ))), fun b g => ?_⟩
  obtain ⟨g, ⟨⟩, hg⟩ := g
  change Y ⟶ identified (A := X.base.unop) X.fiber b at g
  have e : functorOf g = Φ :=
    (Category.comp_id _).symm.trans ((congrArg Subtype.val hg).trans (Category.comp_id _))
  subst e
  exact ⟨ofIdentified g hΦ, CostructuredArrow.hom_ext _ _ (toIdentified_comp g hΦ),
    fun m hm => eq_ofIdentified g hΦ (congrArg CommaMorphism.left hm)⟩

/-- Forgetting the identifications is a weak equivalence of nerves. -/
theorem isWeakEquivalence_forgetIdentification :
    HigherCat.IsWeakEquivalence (nerveMap (forgetIdentification k n)) :=
  isWeakEquivalence_nerveMap_of_costructuredArrow.{2, 1} _ contracts_costructuredArrow

/-- Forgetting the identifications commutes with restriction. -/
theorem map_comp_forgetIdentification {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    Grothendieck.map (reindexContexts k f) ⋙ forgetIdentification k m =
      forgetIdentification k n ⋙ MoritaDiagram.reindex (fun _ _ => True) f := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y g => ?_
  exact heq_of_eq (Subtype.ext (eq_of_heq (functor_eqToHom_comp
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor
      ((reindexContexts k f).naturality g.base)) X.fiber).symm
    (((reindexContexts k f).app Y.base).toFunctor.map g.fiber))))

variable (k) in
/-- Forgetting the identifications. -/
def forgetNerve : moritaNerve k ⟶ moritaObjects.{1, 1} k ⋙ nerveFunctor where
  app n := nerveMap (forgetIdentification k n.unop.len)
  naturality _ _ φ := congrArg nerveMap (map_comp_forgetIdentification φ.unop.toOrderHom)

variable (k) in
/-- The 4-groupoid of objects of the Morita 4-category, as a space: its points are the braided
multifusion categories, its paths come from their Witt equivalences. -/
abbrev simplexSpace : SSet.{2} := diag.obj (moritaObjects.{1, 1} k ⋙ nerveFunctor)

variable (k) in
/-- Forgetting the identifications of the Müger centres. -/
abbrev toSimplexSpace : moritaSpace k ⟶ simplexSpace k := diag.map (forgetNerve k)

variable (k) in
/-- **The identifications of the Müger centres can be forgotten**: this is a weak equivalence. -/
theorem isWeakEquivalence_toSimplexSpace : HigherCat.IsWeakEquivalence (toSimplexSpace k) :=
  isWeakEquivalence_diag_map _ fun _ => isWeakEquivalence_forgetIdentification

end FurtherNotions.MugerFibre
