import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Tensor products of universal arrows over a square

Let `F : C ⥤ X`, `G : C ⥤ U`, `P : X ⥤ T` and `Q : U ⥤ T` form a square of monoidal functors.
If base change holds for a universal arrow `v` of `F`, and the projection formula for `Q` and
`G`, then the tensor product of `v` with a universal arrow of `G` is universal over `C`.  For
pullbacks along maps of spaces over a base this is the Künneth formula of their push-forwards.

## Main results

* `LanglandsSpectral.isUniversalArrowTo_tensorHom`
-/

namespace LanglandsSpectral

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C X U T : Type*} [Category* C] [Category* X] [Category* U] [Category* T]
  [MonoidalCategory C] [MonoidalCategory U] [MonoidalCategory T]
  {F : C ⥤ X} {G : C ⥤ U} {P : X ⥤ T} {Q : U ⥤ T} [G.Monoidal] [Q.Monoidal]

/-- **The Künneth formula for universal arrows**: over a square, the tensor product of a
universal arrow on one side with one on the other side is universal over the corner. -/
theorem isUniversalArrowTo_tensorHom (e : F ⋙ P ≅ G ⋙ Q) {a : X} {r : C} {v : a ⟶ F.obj r}
    {b : U} {s : C} {w : b ⟶ G.obj s}
    (hpush : Q.IsUniversalArrowTo (P.map v ≫ e.hom.app r))
    (hQ : ∀ {x : T} {y : U} (u : x ⟶ Q.obj y), Q.IsUniversalArrowTo u →
      Q.IsUniversalArrowTo (u ▷ Q.obj b ≫ μ Q y b))
    (hG : G.IsUniversalArrowTo (G.obj r ◁ w ≫ μ G r s)) :
    (G ⋙ Q).IsUniversalArrowTo (((P.map v ≫ e.hom.app r) ⊗ₘ Q.map w) ≫
      μ Q (G.obj r) (G.obj s) ≫ Q.map (μ G r s)) := by
  have h := (Functor.IsUniversalArrowTo.comp_iff (hQ _ hpush) (G.obj r ◁ w ≫ μ G r s)).2 hG
  have hμ := μ_natural_right (F := Q) (G.obj r) w
  simp only [Category.assoc, Functor.map_comp, ← reassoc_of% hμ] at h
  rwa [tensorHom_def, Category.assoc]

end LanglandsSpectral
