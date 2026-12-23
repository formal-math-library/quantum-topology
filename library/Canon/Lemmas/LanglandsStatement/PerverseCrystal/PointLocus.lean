import Canon.Lemmas.ClassicalLanglands.IndScheme.RationalLocus
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations

/-!
# The locus of a rational point of an ind-scheme

On an ind-scheme of ind-finite type, the points that come from a given rational point are cut out by
finitely many functions, together with the points that avoid it.

## Main results

* `LanglandsStatement.exists_finset_hom_iff`: the functions;
* `LanglandsStatement.cutOut_rationalPoint`: the two loci are cut out.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsTheory.Kashiwara
open DerivedGeometry.ClassicalPrestack (ofFunctor)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] {F : CommAlgCat.{u} k ⥤ Type u} {J : Type u} [SmallCategory J]
  [IsFiltered J] {Z : J ⥤ Over (Spec (.of k))}
  {ι : ∀ j, (Scheme.schemePoints (.of k)).obj (Z.obj j) ⋙ uliftFunctor.{u} ⟶ F}
  (hZ : IsIndPresentation Z ι) (hft : ∀ j, LocallyOfFiniteType (Z.obj j).hom)
  {b : (ofFunctor F).obj} (hb : Nonempty ((ofFunctor F).p.obj b ≅ CommAlgCat.of k k))

include hZ hft hb

/-- **The locus of a rational point** of an ind-scheme of ind-finite type has finitely many
equations at each point. -/
theorem exists_finset_hom_iff (a : (ofFunctor F).obj) :
    ∃ t : Finset ((ofFunctor F).p.obj a), ∀ (c : (ofFunctor F).obj) (φ : a ⟶ c),
      _root_.IsReduced ((ofFunctor F).p.obj c) →
        (Nonempty (b ⟶ c) ↔ ∀ r ∈ t, ((ofFunctor F).p.map φ).hom r = 0) := by
  obtain ⟨e⟩ := hb
  obtain ⟨t, ht⟩ := hZ.exists_finset_rationalPoint hft (F.map e.hom b.2) a.2
  refine ⟨t, fun c φ hc => ?_⟩
  let η : CommAlgCat.of k k ⟶ c.1 := CommAlgCat.ofHom (Algebra.ofId k c.1)
  have hη : F.map η (F.map e.hom b.2) = F.map (e.hom ≫ η) b.2 :=
    (Functor.map_comp_apply F e.hom η b.2).symm
  have he (f : b.1 ⟶ c.1) : e.hom ≫ η = f := (cancel_epi e.inv).1 (by ext)
  exact Iff.trans ⟨fun ⟨f⟩ => hη.trans (he f.1 ▸ f.2.trans φ.2.symm), fun h =>
    ⟨CategoryOfElements.homMk b c (e.hom ≫ η) (hη.symm.trans (h.trans φ.2))⟩⟩ (ht c.1 φ.1 η hc)

/-- **A rational point of an ind-scheme** of ind-finite type and its complement are cut out. -/
theorem cutOut_rationalPoint :
    CutOut (ofFunctor F) {c | Nonempty (b ⟶ c)} (avoiding _ {c | Nonempty (b ⟶ c)}) :=
  cutOut_avoiding_of_isReduced (fun φ ⟨m⟩ => ⟨m ≫ φ⟩) fun a _ => exists_finset_hom_iff hZ hft hb a

end LanglandsStatement

end
