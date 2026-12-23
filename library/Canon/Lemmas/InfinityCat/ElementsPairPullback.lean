import Canon.Lemmas.InfinityCat.NerveElementsPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The nerve of the elements of a composite as a pullback

The nerve of the elements of `T ⋙ F` is the pullback of the nerve of the elements of `F` along
the nerve of `T`.

## Main definitions and results

* `InfinityCat.elementsBaseMap`: the functor `(T ⋙ F).Elements ⥤ F.Elements`.
* `InfinityCat.isPullback_nerve_elementsBaseMap`: the square of nerves is a pullback.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] (T : C ⥤ D)
  (F : D ⥤ Type u)

/-- An element of the composite is an element over the image. -/
def elementsBaseMap : (T ⋙ F).Elements ⥤ F.Elements where
  obj a := ⟨T.obj a.1, a.2⟩
  map f := ⟨T.map f.1, f.2⟩
  map_id a := Subtype.ext (T.map_id a.1)
  map_comp f g := Subtype.ext (T.map_comp f.1 g.1)

variable {T F}

/-- Chains of elements with the same chain below and the same elements are equal. -/
theorem chain_elements_ext {n : ℕ} {s t : ComposableArrows F.Elements n}
    (h : s ⋙ CategoryOfElements.π F = t ⋙ CategoryOfElements.π F)
    (h' : ∀ i, s.obj i = t.obj i) : s = t := by
  refine CategoryTheory.Functor.ext h' fun i j g => CategoryOfElements.ext F _ _ ?_
  change (CategoryOfElements.π F).map (s.map g) =
    (CategoryOfElements.π F).map (eqToHom (h' i) ≫ t.map g ≫ eqToHom (h' j).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h g

variable (T F)

/-- **The nerve of the elements of a composite is a pullback.** -/
theorem isPullback_nerve_elementsBaseMap :
    IsPullback (nerveMap (CategoryOfElements.π (T ⋙ F)))
      (nerveMap (elementsBaseMap T F)) (nerveMap T) (nerveMap (CategoryOfElements.π F)) := by
  refine IsPullback.mk' rfl (fun K φ φ' h₁ h₂ => ?_) fun K a b h => ?_
  · ext n x
    refine chain_elements_ext (congr($(h₁).app n x)) fun i => ?_
    have e₁ : ((φ.app n x).obj i).1 = ((φ'.app n x).obj i).1 :=
      Functor.congr_obj (congr($(h₁).app n x)) i
    have e₂ : (elementsBaseMap T F).obj ((φ.app n x).obj i) =
        (elementsBaseMap T F).obj ((φ'.app n x).obj i) :=
      Functor.congr_obj (congr($(h₂).app n x)) i
    revert e₁ e₂
    generalize (φ.app n x).obj i = p, (φ'.app n x).obj i = q
    obtain ⟨A, p⟩ := p
    obtain ⟨B, q⟩ := q
    rintro (rfl : A = B) e
    exact Sigma.ext rfl (Sigma.mk.inj_iff.1 e).2
  · refine ⟨nerveElementsOfPair T a b h, nerveElementsOfPair_π T a b h, ?_⟩
    ext n x
    refine chain_elements_ext (congr($(h).app n x)) fun i => ?_
    have e : T.obj ((a.app n x).obj i) = ((b.app n x).obj i).1 :=
      Functor.congr_obj (congr($(h).app n x)) i
    change (⟨T.obj ((a.app n x).obj i), F.map (eqToHom e.symm) ((b.app n x).obj i).2⟩ :
      F.Elements) = (b.app n x).obj i
    revert e
    generalize T.obj ((a.app n x).obj i) = D₀, (b.app n x).obj i = q
    obtain ⟨D₁, q⟩ := q
    rintro (rfl : D₀ = D₁)
    exact congrArg (Sigma.mk D₀) (Functor.map_id_apply F _ q)

end InfinityCat

end
