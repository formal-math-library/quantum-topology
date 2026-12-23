/-
The foamation at parameter zero and any other skew Howe 2-representation.
-/
import Canon.FoamCategories.Sl2.LinkComplex
import Canon.Lemmas.FurtherNotions.Foamation.FoamationValues

/-!
# The foamation at parameter zero

The functor of the foamation at parameter zero is its functor on 1-morphisms followed by the
quotient by the parameter. As two skew Howe 2-representations have isomorphic functors on
1-morphisms, any of them may be put in the place of the foamation.

* `FurtherTheory.SkewHowe.imageZero_eq`: the functor as a composite.
* `FurtherTheory.SkewHowe.nonempty_imageZero_iso`: it comes from any skew Howe 2-representation.
-/

open CategoryTheory Bicategory PresentedBicategory
open FoamCat FoamCat.Sl2 FurtherNotions.Foamation

noncomputable section

namespace FurtherTheory.SkewHowe

/-- The functor on 1-morphisms of a composite of pseudofunctors, between given objects. -/
theorem mapFunctor_comp_homCongr {A B C : Type*} [Bicategory A] [Bicategory B] [Bicategory C]
    (F : Pseudofunctor A B) (G : Pseudofunctor B C) {a b : A} {x y : B} {x' y' : C}
    (hx : F.obj a = x) (hy : F.obj b = y) (hx' : G.obj x = x') (hy' : G.obj y = y')
    (ha : (F.comp G).obj a = x') (hb : (F.comp G).obj b = y') :
    (F.comp G).mapFunctor a b ⋙ homCongr ha hb =
      (F.mapFunctor a b ⋙ homCongr hx hy) ⋙ G.mapFunctor x y ⋙ homCongr hx' hy' := by
  subst hx hy hx' hy'
  rfl

variable {m N : ℕ} {lam mu : Fin (m - 1) → ℤ} {x y : Option (Labels m)}

/-- The foamation at parameter zero is the functor on 1-morphisms of the foamation followed by the
quotient by the parameter. -/
theorem imageZero_eq (hx : ofWeight N (lam ∘ Fin.rev) = x) (hy : ofWeight N (mu ∘ Fin.rev) = y) :
    imageZero N lam mu hx hy =
      homImage (foamation N).1 (hasFoamationValues N).obj_eq lam mu ⋙
        (Foam.toZero m).mapFunctor _ _ ⋙
          homCongr (congrArg (FoamZero.obj m) hx) (congrArg (FoamZero.obj m) hy) :=
  mapFunctor_comp_homCongr (foamation N).1 (Foam.toZero m) _ _ _ _ _ _

/-- **At parameter zero any skew Howe 2-representation gives the functors of the foamation.** -/
theorem nonempty_imageZero_iso {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)} (hΦ : IsSkewHowe true N Φ)
    (hx : ofWeight N (lam ∘ Fin.rev) = x) (hy : ofWeight N (mu ∘ Fin.rev) = y) :
    Nonempty (imageZero N lam mu hx hy ≅ homImage Φ hΦ.obj_eq lam mu ⋙
      (Foam.toZero m).mapFunctor _ _ ⋙
        homCongr (congrArg (FoamZero.obj m) hx) (congrArg (FoamZero.obj m) hy)) := by
  obtain ⟨α⟩ := nonempty_homImage_iso_of_values (hasFoamationValues N) hΦ.toHasFoamationValues lam mu
  rw [imageZero_eq hx hy]
  exact ⟨Functor.isoWhiskerRight α _⟩

end FurtherTheory.SkewHowe
