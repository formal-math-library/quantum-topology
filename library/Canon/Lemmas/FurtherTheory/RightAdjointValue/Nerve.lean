import Canon.Lemmas.InfinityCat.OverSliceNerve
import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.SimplicialPresheaf.DiscreteDelta
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# The objects over an object along a map of nerves

For a functor `F` of categories the objects over `d` of the map of nerves are the nerve of the
category `CostructuredArrow F d`.

## Main results

* `FurtherTheory.RightAdjointValue.isIso_toOverObjects`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FurtherTheory.RightAdjointValue

noncomputable section

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) (d : D)

/-- The nerve of the morphisms from values of `F` to `d`, mapped to the objects over `d`. -/
def toOverObjects : nerve (CostructuredArrow F d) ⟶
    overObjects (nerveMap F) (nerveEquiv.symm d : (nerve D) _⦋0⦌) :=
  pullback.lift (nerveMap (CostructuredArrow.proj F d))
    (nerveMap (CostructuredArrow.toOver F d) ≫ overToSlice d)
    (by rw [Category.assoc, overToSlice_comp_forget]; rfl)

/-- The object of `C` of a morphism from a value of `F` to `d`. -/
theorem toOverObjects_fst (n : SimplexCategoryᵒᵖ) (a : (nerve (CostructuredArrow F d)).obj n) :
    (pullback.fst (nerveMap F)
        (altSliceOver.forget (SSet.yonedaEquiv.symm (nerveEquiv.symm d : (nerve D) _⦋0⦌)))).app n
          ((toOverObjects F d).app n a) =
      (nerveMap (CostructuredArrow.proj F d)).app n a :=
  have h : toOverObjects F d ≫ pullback.fst _ _ = nerveMap (CostructuredArrow.proj F d) :=
    pullback.lift_fst _ _ _
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) a

/-- The arrow in `D` of a morphism from a value of `F` to `d`. -/
theorem toOverObjects_snd (n : SimplexCategoryᵒᵖ) (a : (nerve (CostructuredArrow F d)).obj n) :
    (pullback.snd (nerveMap F)
        (altSliceOver.forget (SSet.yonedaEquiv.symm (nerveEquiv.symm d : (nerve D) _⦋0⦌)))).app n
          ((toOverObjects F d).app n a) =
      (overToSlice d).app n ((nerveMap (CostructuredArrow.toOver F d)).app n a) :=
  have h : toOverObjects F d ≫ pullback.snd _ _ =
      nerveMap (CostructuredArrow.toOver F d) ≫ overToSlice d := pullback.lift_snd _ _ _
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) a

/-- Morphisms to `d` from values of `F` with the same object and the same arrow are equal. -/
theorem costructuredArrow_ext {X Y : CostructuredArrow F d} (h₁ : X.left = Y.left)
    (h₂ : Over.mk X.hom = Over.mk Y.hom) : X = Y := by
  obtain ⟨a, ⟨⟨⟩⟩, f⟩ := X
  obtain ⟨b, ⟨⟨⟩⟩, g⟩ := Y
  obtain rfl : a = b := h₁
  obtain rfl : f = g := by cases h₂; rfl
  rfl

/-- The condition on a map of morphisms to `d` that lies over a map of objects over `d`. -/
theorem comp_eqToHom_comp_hom {X Y : Over d} (f : X ⟶ Y) {a b : D} (ha : a = X.left)
    (hb : b = Y.left) {g : a ⟶ b} (hg : g = eqToHom ha ≫ f.left ≫ eqToHom hb.symm) :
    g ≫ eqToHom hb ≫ Y.hom = eqToHom ha ≫ X.hom := by
  subst ha hb hg
  simp

/-- Diagrams of objects over `d` with the same objects and the same underlying diagram are
equal. -/
theorem functor_over_ext {J : Type*} [Category J] {s t : J ⥤ Over d}
    (hobj : ∀ i, s.obj i = t.obj i) (h : s ⋙ Over.forget d = t ⋙ Over.forget d) : s = t :=
  CategoryTheory.Functor.ext hobj fun i j g => (Over.forget d).map_injective <| by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h g

/-- The objects over `d` of a map of nerves are the morphisms from values of `F` to `d`. -/
instance isIso_toOverObjects : IsIso (toOverObjects F d) := by
  have := isIso_overToSlice (D := D) d
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  rw [isIso_iff_bijective]
  constructor
  · intro a b h
    have h₁ : (nerveMap (CostructuredArrow.proj F d)).app (op n) a =
        (nerveMap (CostructuredArrow.proj F d)).app (op n) b :=
      (toOverObjects_fst F d _ a).symm.trans
        ((congrArg ((pullback.fst (nerveMap F) _).app (op n)) h).trans (toOverObjects_fst F d _ b))
    have h₂ : (overToSlice d).app (op n) ((nerveMap (CostructuredArrow.toOver F d)).app (op n) a) =
        (overToSlice d).app (op n) ((nerveMap (CostructuredArrow.toOver F d)).app (op n) b) :=
      (toOverObjects_snd F d _ a).symm.trans
        ((congrArg ((pullback.snd (nerveMap F) _).app (op n)) h).trans (toOverObjects_snd F d _ b))
    have h₂' := ((isIso_iff_bijective _).1 (inferInstance :
      IsIso ((overToSlice d).app (op n)))).1 h₂
    refine CategoryTheory.Functor.ext (fun i => costructuredArrow_ext F d
      (Functor.congr_obj h₁ i) (Functor.congr_obj h₂' i)) fun i j g => ?_
    refine (CostructuredArrow.proj F d).map_injective ?_
    simp only [Functor.map_comp, eqToHom_map]
    exact (Functor.congr_hom h₁ g).trans (by rfl)
  · intro w
    let σ : ComposableArrows C n.len := (pullback.fst (nerveMap F) _).app (op n) w
    let τ : ComposableArrows (Over d) n.len :=
      (inv (overToSlice d)).app (op n) ((pullback.snd (nerveMap F) _).app (op n) w)
    have hστ : σ ⋙ F = τ ⋙ Over.forget d := by
      have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := nerveMap F)
          (g := altSliceOver.forget (SSet.yonedaEquiv.symm (nerveEquiv.symm d : (nerve D) _⦋0⦌))))
        (op n)) w
      have hi := NatTrans.congr_app ((IsIso.inv_hom_id_assoc (overToSlice d)
        (altSliceOver.forget _)).symm.trans
          (congrArg (inv (overToSlice d) ≫ ·) (overToSlice_comp_forget d))) (op n)
      exact hc.trans (ConcreteCategory.congr_hom hi _)
    let ρ : ComposableArrows (CostructuredArrow F d) n.len :=
      { obj := fun i => CostructuredArrow.mk (Y := σ.obj i)
          (eqToHom (Functor.congr_obj hστ i) ≫ (τ.obj i).hom)
        map := fun {i j} g => CostructuredArrow.homMk (σ.map g)
          (comp_eqToHom_comp_hom d (τ.map g) (Functor.congr_obj hστ i) (Functor.congr_obj hστ j)
            (Functor.congr_hom hστ g))
        map_id := fun i => CostructuredArrow.hom_ext _ _ (σ.map_id i)
        map_comp := fun f g => CostructuredArrow.hom_ext _ _ (σ.map_comp f g) }
    refine ⟨ρ, CategoryTheory.DiscretePresheaf.pullback_ext_simplex ?_ ?_⟩
    · refine (toOverObjects_fst F d _ ρ).trans ?_
      exact rfl
    · refine (toOverObjects_snd F d _ ρ).trans ?_
      have hρ : (nerveMap (CostructuredArrow.toOver F d)).app (op n) ρ = τ := by
        have ho : ∀ (o : Over d) (q : D) (h : q = o.left),
            Over.mk (eqToHom h ≫ o.hom) = o := by
          rintro ⟨a, ⟨⟨⟩⟩, g⟩ q h
          obtain rfl : q = a := h
          exact congrArg Over.mk (Category.id_comp g)
        exact functor_over_ext d (fun i => ho (τ.obj i) _ (Functor.congr_obj hστ i)) hστ
      refine (congrArg ((overToSlice d).app (op n)) hρ).trans ?_
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (IsIso.inv_hom_id (overToSlice d)) (op n)) _

end

end FurtherTheory.RightAdjointValue
