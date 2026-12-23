import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# Elements of a composite

For a map `r : S ⟶ nerve B'` and a functor `J : B' ⥤ B` the elements of `J ⋙ F` along `r` are
those of `F` along the composite of `r` with the nerve of `J`.

## Main definitions

* `InfinityCat.nerveElementsPrecomp r J F`: the map, with
  `InfinityCat.isIso_nerveElementsPrecomp`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

variable {B B' : Type (u + 1)} [Category.{u} B] [Category.{u} B'] {S : SSet.{u + 1}}
  (r : S ⟶ nerve B') (J : B' ⥤ B) (F : B ⥤ Type (u + 1))

/-- An element of `J ⋙ F` is one of `F`. -/
def elementsPrecomp : (J ⋙ F).Elements ⥤ F.Elements where
  obj e := ⟨J.obj e.1, e.2⟩
  map f := ⟨J.map f.1, f.2⟩
  map_id _ := CategoryOfElements.ext _ _ _ (J.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (J.map_comp _ _)

/-- The elements of a composite are elements along the composite. -/
def nerveElementsPrecomp :
    (nerveElements r (J ⋙ F)).left ⟶ (nerveElements (r ≫ nerveMap J) F).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap (elementsPrecomp J F))
    (by
      rw [← Category.assoc, pullback.condition, Category.assoc, Category.assoc]
      rfl)

/-- It keeps the simplex of `S`. -/
theorem nerveElementsPrecomp_fst :
    nerveElementsPrecomp r J F ≫ pullback.fst (r ≫ nerveMap J) (nerveMap (CategoryOfElements.π F)) =
      pullback.fst r (nerveMap (CategoryOfElements.π (J ⋙ F))) :=
  pullback.lift_fst _ _ _

/-- It carries chains of elements along. -/
theorem nerveElementsPrecomp_snd :
    nerveElementsPrecomp r J F ≫ pullback.snd (r ≫ nerveMap J) (nerveMap (CategoryOfElements.π F)) =
      pullback.snd r (nerveMap (CategoryOfElements.π (J ⋙ F))) ≫ nerveMap (elementsPrecomp J F) :=
  pullback.lift_snd _ _ _

/-- On a simplex given by an element it gives the same element. -/
theorem nerveElementsPrecomp_mk {n : SimplexCategory} (σ : S.obj (op n))
    (a : (J ⋙ F).obj ((r.app (op n) σ).obj 0)) :
    (nerveElementsPrecomp r J F).app (op n) (elementsOverMk r (J ⋙ F) σ a) =
      elementsOverMk (r ≫ nerveMap J) F σ a := by
  refine elementsOver_ext _ ?_ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveElementsPrecomp_fst r J F) _)
      _).trans
      ((fst_elementsOverMk r σ a).trans (fst_elementsOverMk (r ≫ nerveMap J) σ _).symm)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (nerveElementsPrecomp_snd r J F) _)
      _).trans
      ((congrArg ((nerveMap (elementsPrecomp J F)).app _) (snd_elementsOverMk r σ a)).trans
        (Eq.trans ?_ (snd_elementsOverMk (r ≫ nerveMap J) σ _).symm))
    refine elements_simplex_ext F _ _ rfl ?_
    rfl

/-- The elements of a composite are all elements along the composite. -/
theorem isIso_nerveElementsPrecomp : IsIso (nerveElementsPrecomp r J F) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  all_goals obtain ⟨n⟩ := n
  · intro z z' h
    obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk r z
    obtain ⟨σ', a', rfl⟩ := exists_elementsOverMk r z'
    rw [nerveElementsPrecomp_mk, nerveElementsPrecomp_mk] at h
    obtain rfl : σ = σ' := by
      have := congrArg ((pullback.fst (r ≫ nerveMap J)
        (nerveMap (CategoryOfElements.π F))).app (op n)) h
      exact (fst_elementsOverMk (r ≫ nerveMap J) σ a).symm.trans
        (this.trans (fst_elementsOverMk (r ≫ nerveMap J) σ' a'))
    obtain rfl : a = a' := elementsOverMk_injective (r ≫ nerveMap J) h
    rfl
  · intro p
    obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk (r ≫ nerveMap J) p
    exact ⟨elementsOverMk r _ σ a, nerveElementsPrecomp_mk r J F σ a⟩

end InfinityCat
