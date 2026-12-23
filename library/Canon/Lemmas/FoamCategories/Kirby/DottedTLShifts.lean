import Canon.FoamCategories.Kirby.DottedTemperleyLieb
import Canon.Lemmas.GradedModule.Internal

/-!
# The shifts of the dotted Temperley–Lieb category

The category of shifted tensor powers `q^t cⁿ` has only morphisms of degree zero. Its morphisms
between all shifts of two powers together are the morphisms of the dotted Temperley–Lieb category
between these powers, so that the graded category is recovered from the shifted one.

## Main definition

* `FoamCat.ShiftedDottedTL.forget`: the functor that forgets the shifts.

## Main results

* `FoamCat.ShiftedDottedTL.exists_directSum_linearEquiv`: the morphisms `cⁿ ⟶ cᵐ` are the direct
  sum of the morphisms `q^s cⁿ ⟶ q^t cᵐ` over all `s`.
* `FoamCat.ShiftedDottedTL.existsUnique_functor`: functors to the category of the shifted powers.
* `FoamCat.ShiftedDottedTL.eq_preadditive_iff`, `FoamCat.ShiftedDottedTL.eq_linear_iff`: the
  addition and the linear structure are the only ones that agree with those of the dotted
  Temperley–Lieb category.
-/

open CategoryTheory DirectSum

namespace FoamCat.ShiftedDottedTL

variable (k : Type) [CommRing k]

/-- **The graded category is recovered from the shifts.** For every `t` the module of the morphisms
`cⁿ ⟶ cᵐ` of the dotted Temperley–Lieb category is the direct sum, over all `s`, of the modules of
morphisms `q^s cⁿ ⟶ q^t cᵐ` between shifted powers. -/
theorem exists_directSum_linearEquiv (t : ℤ) (n m : ℕ) :
    ∃ e : (⨁ s, (obj k s n ⟶ obj k t m)) ≃ₗ[k] (DottedTL.obj k n ⟶ DottedTL.obj k m),
      ∀ s f, e (lof k ℤ (fun s => (obj k s n ⟶ obj k t m)) s f) = f.1 := by
  let u (s : ℤ) : (obj k s n ⟶ obj k t m) →ₗ[k] (DottedTL.obj k n ⟶ DottedTL.obj k m) :=
    { toFun := fun f => f.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := GradedModule.isInternal_comp_equiv (Equiv.subRight t)
    (Bicategory.Grading.isInternal (DottedTL.obj k n) (DottedTL.obj k m))
  exact ⟨.ofBijective (toModule k ℤ _ u) h, fun s f => toModule_lof (φ := u) k s f⟩

/-- The functor that forgets the shifts: it takes `q^t cⁿ` to `cⁿ`. -/
def forget : Obj k ⥤ DottedTL k where
  obj X := X.hom
  map f := f.1

variable {k}

/-- **The category of the shifted powers `q^t cⁿ`.** A functor to it is the same as a functor to the
dotted Temperley–Lieb category together with a shift of every object, such that morphisms have the
difference of the shifts as their degree. -/
theorem existsUnique_functor {C : Type*} [Category C] (G : C ⥤ DottedTL k) (t : C → ℤ)
    (h : ∀ {X Y : C} (f : X ⟶ Y),
      G.map f ∈ Bicategory.Grading.deg (G.obj X) (G.obj Y) (t X - t Y)) :
    ∃! H : @Functor C _ (Obj k) ShiftedDottedTL.category,
      H ⋙ forget k = G ∧ ∀ X, (H.obj X).shift = t X := by
  refine ⟨{ obj := fun X => (G.obj X, t X)
            map := fun f => ⟨G.map f, h f⟩
            map_id := fun X => Subtype.ext (G.map_id X)
            map_comp := fun f g => Subtype.ext (G.map_comp f g) }, ⟨rfl, fun _ => rfl⟩, ?_⟩
  rintro H ⟨rfl, ht⟩
  obtain rfl : (fun X => (H.obj X).shift) = t := funext ht
  rfl

/-- The addition of morphisms between shifted powers is the only one that agrees with the addition
of morphisms in the dotted Temperley–Lieb category. -/
theorem eq_preadditive_iff (P : Preadditive (Obj k)) :
    P = preadditive ↔ ∀ (X Y : Obj k) (f g : X ⟶ Y), ((P.homGroup X Y).add f g).1 = f.1 + g.1 := by
  refine ⟨fun h X Y f g => h ▸ rfl, fun h => ?_⟩
  have key : P.homGroup = preadditive.homGroup := funext fun X => funext fun Y =>
    AddCommGroup.ext (funext fun f => funext fun g => Subtype.ext (h X Y f g))
  cases P
  subst key
  rfl

/-- The linear structure on the category of shifted powers is the only one whose scalars act on the
morphisms of each degree as in the dotted Temperley–Lieb category. -/
theorem eq_linear_iff (L : Linear k (Obj k)) :
    L = linear ↔
      ∀ (X Y : Obj k) (c : k) (η : X ⟶ Y), ((L.homModule X Y).smul c η).1 = c • η.1 := by
  refine ⟨fun h => h ▸ fun _ _ _ _ => rfl, fun h => ?_⟩
  have key (X Y : Obj k) : L.homModule X Y = homModule X Y :=
    Module.ext' _ _ fun c η => Subtype.ext (h X Y c η)
  cases L with
  | mk hm _ _ =>
    obtain rfl : hm = homModule := funext fun X => funext fun Y => key X Y
    rfl

end FoamCat.ShiftedDottedTL
