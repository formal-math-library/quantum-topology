import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Lifting points along a morphism after an fppf base change

A morphism `f : X ⟶ Y` of schemes over `S` lifts points fppf locally when every point
`c : T ⟶ Y`, with values in a scheme `T` over `S`, comes from a point of `X` after a base change
`T' ⟶ T` that is flat, surjective and locally of finite presentation.  For homomorphisms of
group schemes this is surjectivity in the sense of sheaves for the fppf topology.

This file proves that a flat, surjective morphism locally of finite presentation lifts points
in this sense, that a morphism lifting points after surjective base changes is surjective on
the underlying spaces, and that a section of a morphism which lifts the identity point after a
flat surjective base change is an isomorphism.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}} {X Y : Over S}

/-- A flat, surjective morphism `f : X ⟶ Y`, locally of finite presentation, lifts points fppf
locally: a point `c : T ⟶ Y` lifts to `X` over the base change `X ×_Y T ⟶ T` of `f`. -/
theorem exists_fppf_lift (f : X ⟶ Y) [Flat f.left] [Surjective f.left]
    [LocallyOfFinitePresentation f.left] (T : Over S) (c : T ⟶ Y) :
    ∃ (T' : Over S) (g : T' ⟶ T) (b : T' ⟶ X),
      Flat g.left ∧ Surjective g.left ∧ LocallyOfFinitePresentation g.left ∧
        g ≫ c = b ≫ f := by
  have hw : pullback.fst f.left c.left ≫ X.hom = pullback.snd f.left c.left ≫ T.hom := by
    rw [← Over.w f, ← Over.w c, pullback.condition_assoc]
  refine ⟨Over.mk (pullback.snd f.left c.left ≫ T.hom),
    Over.homMk (pullback.snd f.left c.left) rfl, Over.homMk (pullback.fst f.left c.left) hw,
    ?_, ?_, ?_, ?_⟩
  · exact inferInstanceAs (Flat (pullback.snd f.left c.left))
  · exact inferInstanceAs (Surjective (pullback.snd f.left c.left))
  · exact inferInstanceAs (LocallyOfFinitePresentation (pullback.snd f.left c.left))
  · ext : 1
    exact pullback.condition.symm

/-- A morphism `f : X ⟶ Y` that lifts points after surjective base changes is surjective on
the underlying spaces: the point of `Y` with values in the residue field at `y` lifts, after a
surjective base change, to a point of `X` lying over `y`. -/
theorem surjective_left_of_exists_lift (f : X ⟶ Y)
    (h : ∀ (T : Over S) (c : T ⟶ Y), ∃ (T' : Over S) (g : T' ⟶ T) (b : T' ⟶ X),
      Surjective g.left ∧ g ≫ c = b ≫ f) :
    Surjective f.left := by
  refine ⟨fun y => ?_⟩
  obtain ⟨T', g, b, hg, hgb⟩ := h (Over.mk (Y.left.fromSpecResidueField y ≫ Y.hom))
    (Over.homMk (Y.left.fromSpecResidueField y) rfl)
  obtain ⟨t, -⟩ := hg.surj (IsLocalRing.closedPoint (Y.left.residueField y))
  refine ⟨b.left t, ?_⟩
  have h1 : g.left ≫ Y.left.fromSpecResidueField y = b.left ≫ f.left :=
    congrArg CommaMorphism.left hgb
  have h2 : f.left (b.left t) = Y.left.fromSpecResidueField y (g.left t) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h1]
  rw [h2]
  exact Scheme.fromSpecResidueField_apply _ _

/-- A section `s : X ⟶ Y` of a morphism `r : Y ⟶ X` that lifts the identity point of `Y` after
a flat surjective base change is inverse to `r`: the base change is an epimorphism, and it
equalises `r ≫ s` and the identity. -/
theorem retraction_comp_eq_id_of_exists_lift (s : X ⟶ Y) (r : Y ⟶ X) (hsr : s ≫ r = 𝟙 X)
    (h : ∃ (T' : Over S) (g : T' ⟶ Y) (b : T' ⟶ X),
      Flat g.left ∧ Surjective g.left ∧ g ≫ 𝟙 Y = b ≫ s) :
    r ≫ s = 𝟙 Y := by
  obtain ⟨T', g, b, hflat, hsurj, hgb⟩ := h
  have hepi : Epi g.left := Flat.epi_of_flat_of_surjective g.left
  have hepi' : Epi g := Over.epi_of_epi_left g
  rw [Category.comp_id] at hgb
  rw [← cancel_epi g, Category.comp_id]
  calc g ≫ r ≫ s = b ≫ (s ≫ r) ≫ s := by rw [hgb]; simp only [Category.assoc]
    _ = g := by rw [hsr, Category.id_comp, hgb]

end AlgebraicGeometry.GroupScheme
