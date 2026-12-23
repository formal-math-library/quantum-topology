/-
Composites of sums of shifted webs.
-/
import Canon.Lemmas.FoamCategories.Foamation.Matrices

/-!
# Composites of webs

The sum of a web that is composed of two webs is the composite of their sums.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {a b c : NFoam k n} {w v : List WebStep}

/-- Words of vertices that lead from one object to the next compose. -/
theorem LeadsTo.comp (h : LeadsTo a b w) (h' : LeadsTo b c v) : LeadsTo a c (v ++ w) :=
  ⟨by rw [wordAct_append, h.1, h'.1], h'.2⟩

/-- The sum of a web between non-zero objects that is composed of two webs is the composite of their
sums, the shifts adding. -/
theorem nonempty_webSum_comp (h : LeadsTo a b w) (h' : LeadsTo b c v) (s t : ℤ) :
    Nonempty (webSum a c (v ++ w) (s + t) ≅ webSum a b w s ≫ webSum b c v t) := by
  have e : FoamTwoCategory.web (v ++ w) (h.comp h').1 =
      FoamTwoCategory.web w h.1 ≫ FoamTwoCategory.web v h'.1 :=
    FoamTwoCategory.word_injective (by simp)
  rw [webSum_of_leadsTo s h, webSum_of_leadsTo t h', webSum_of_leadsTo _ (h.comp h'), e]
  let f : underObj a ⟶ underObj b := FoamTwoCategory.web w h.1
  let g : underObj b ⟶ underObj c := FoamTwoCategory.web v h'.1
  let M : a ⟶ c := Shifted.oneSum (Shifted.Hom.mk (f ≫ g) (s + t))
  let N : a ⟶ c := Shifted.oneSum (Shifted.Hom.mk f s) ≫ Shifted.oneSum (Shifted.Hom.mk g t)
  refine ⟨({ hom := fun _ _ => 𝟙 _
             inv := fun _ _ => 𝟙 _
             hom_inv_id := ?_
             inv_hom_id := ?_ } : M ≅ N)⟩
  · refine Mat_.hom_ext _ _ fun p q => ?_
    obtain ⟨⟩ := p
    obtain ⟨⟩ := q
    refine (Mat_.comp_apply _ _ _ _).trans ((Fintype.sum_prod_type _).trans ?_)
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact (Category.id_comp _).trans (Mat_.id_apply_self M PUnit.unit).symm
  · refine Mat_.hom_ext _ _ fun p q => ?_
    obtain ⟨⟨⟩, ⟨⟩⟩ := p
    obtain ⟨⟨⟩, ⟨⟩⟩ := q
    refine (Mat_.comp_apply _ _ _ _).trans ?_
    simp only [Finset.univ_unique, Finset.sum_singleton]
    exact (Category.id_comp _).trans (Mat_.id_apply_self N (PUnit.unit, PUnit.unit)).symm

end FoamCat
