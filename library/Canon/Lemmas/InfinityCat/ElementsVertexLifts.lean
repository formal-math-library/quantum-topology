import Canon.Lemmas.InfinityCat.ElementsVertices

/-!
# Vertices with a given element

For a map `r` from a simplicial set to the nerve of a category, an element of a functor over the
image of a vertex is that of a vertex of the elements along `r`, and an element with a property
that maps to the element of a vertex is that of a vertex over it.

## Main results

* `InfinityCat.exists_nerveElements_obj_eq`: vertices of the elements along `r`.
* `InfinityCat.exists_elementsWith_obj_eq`: vertices of the elements with a property.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace InfinityCat

variable {B : Type (u + 1)} [Category.{u} B] {S : SSet.{u + 1}} {r : S ⟶ nerve B}
  {F G : B ⥤ Type (u + 1)}

/-- An element over the image of a vertex is that of a vertex of the elements along `r`. -/
theorem exists_nerveElements_obj_eq {σ : S _⦋0⦌} {e : F.Elements}
    (h : r.app (op ⦋0⦌) σ = ComposableArrows.mk₀ e.1) :
    ∃ s : (nerveElements r F).left _⦋0⦌, (nerveElements r F).hom.app _ s = σ ∧
      ((pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op ⦋0⦌) s).obj 0 = e := by
  obtain ⟨s, h₁, h₂⟩ := exists_pullback_simplex (f := r)
    (g := nerveMap (CategoryOfElements.π F)) (b := ComposableArrows.mk₀ e)
    (h.trans (ComposableArrows.ext₀ rfl))
  exact ⟨s, h₁, congrArg (fun c : ComposableArrows F.Elements 0 ↦ c.obj 0) h₂⟩

/-- An element with the property that maps to the element of a vertex is that of a vertex over
it. -/
theorem exists_elementsWith_obj_eq {t : G ⟶ F} {P : ObjectProperty G.Elements}
    (s : (nerveElements r F).left _⦋0⦌) (q : P.FullSubcategory)
    (h : (NatTrans.mapElements t).obj q.obj =
      ((pullback.snd r (nerveMap (CategoryOfElements.π F))).app (op ⦋0⦌) s).obj 0) :
    ∃ z : (elementsWith r t P).left _⦋0⦌, (elementsWith r t P).hom.app _ z = s ∧
      ((pullback.snd r (nerveMap (P.ι ⋙ CategoryOfElements.π G))).app (op ⦋0⦌) z).obj 0 = q := by
  let a : S _⦋0⦌ := (nerveElements r F).hom.app _ s
  have ha : r.app (op ⦋0⦌) a = ComposableArrows.mk₀ q.obj.1 := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := r)
      (g := nerveMap (CategoryOfElements.π F))) (op ⦋0⦌)) s).trans ?_
    exact ComposableArrows.ext₀ (congrArg Sigma.fst h).symm
  obtain ⟨z, h₁, h₂⟩ := exists_pullback_simplex (f := r)
    (g := nerveMap (P.ι ⋙ CategoryOfElements.π G)) (a := a) (b := ComposableArrows.mk₀ q)
    (ha.trans (ComposableArrows.ext₀ rfl))
  have e₁ : (elementsWith r t P).hom ≫ pullback.fst r (nerveMap (CategoryOfElements.π F)) =
      pullback.fst _ _ := pullback.lift_fst _ _ _
  have e₂ : (elementsWith r t P).hom ≫ pullback.snd r (nerveMap (CategoryOfElements.π F)) =
      pullback.snd _ _ ≫ nerveMap (P.ι ⋙ NatTrans.mapElements t) := pullback.lift_snd _ _ _
  refine ⟨z, elementsOver_ext r ?_ ?_,
    congrArg (fun c : ComposableArrows P.FullSubcategory 0 ↦ c.obj 0) h₂⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app e₁ _) z).trans h₁
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ _) z).trans
      ((congrArg ((nerveMap (P.ι ⋙ NatTrans.mapElements t)).app _) h₂).trans
        (ComposableArrows.ext₀ h))

end InfinityCat

end
