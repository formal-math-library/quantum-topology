import Canon.Lemmas.LanglandsSpectral.SL.SectionsPostcomp

/-!
# Composition of sections with an adjunction over the base

An adjunction over `B` gives, by composition, an adjunction of the infinity-categories of maps over
`B` with given properties.  This is stated here for simplicial subsets that are known to consist of
these maps, together with the counit.

## Main definitions and results

* `InfinityCat.Adjunction.IsOver.postcompositionOfEq`: the adjunction of compositions.
* `InfinityCat.Adjunction.IsOver.postcompositionOfEq_counit_ι`: its counit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {M E E' B S : SSet.{u}} {m : M ⟶ B}

/-- A family of composites with a transformation, in the other variable. -/
theorem uncurry_family_postcompTransformation {L : SSet.{u}} (j : L ⟶ (ihom M).obj E)
    (h : E ⊗ S ⟶ E') :
    MonoidalClosed.uncurry ((j ▷ S) ≫ postcompTransformation M h) =
      (α_ M L S).inv ≫ (MonoidalClosed.uncurry j ▷ S) ≫ h := by
  rw [postcompTransformation, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq]

variable {E₀ E₁ : SSet.QCat.{u}} {π₀ : E₀.obj ⟶ B} {π₁ : E₁.obj ⟶ B} {F : E₀ ⟶ E₁} {G : E₁ ⟶ E₀}
  {adj : Adjunction F G} [InnerFibration π₀] [InnerFibration π₁] {P : (M ⟶ E₀.obj) → Prop}
  {Q : (M ⟶ E₁.obj) → Prop}

namespace Adjunction.IsOver

/-- An adjunction over the base gives, by composition, an adjunction between simplicial subsets
known to consist of the maps over the base with properties that both compositions respect. -/
noncomputable def postcompositionOfEq (hadj : adj.IsOver π₀ π₁)
    (hF : ∀ H, H ≫ π₀ = m → P H → Q (H ≫ F.hom)) (hG : ∀ H, H ≫ π₁ = m → Q H → P (H ≫ G.hom))
    {U : ((ihom M).obj E₀.obj).Subcomplex} {V : ((ihom M).obj E₁.obj).Subcomplex}
    [hU' : Quasicategory (U : SSet.{u})] [hV' : Quasicategory (V : SSet.{u})]
    (hU : U = sectionsWith π₀ m P) (hV : V = sectionsWith π₁ m Q)
    (a : Subcomplex.range (U.ι ≫ (ihom M).map F.hom) ≤ V)
    (b : Subcomplex.range (V.ι ≫ (ihom M).map G.hom) ≤ U) :
    Adjunction (C := ⟨(U : SSet.{u}), hU'⟩) (D := ⟨(V : SSet.{u}), hV'⟩)
      (ObjectProperty.homMk (Subcomplex.lift _ a))
      (ObjectProperty.homMk (Subcomplex.lift _ b)) := by
  subst hU hV
  exact LanglandsSpectral.sectionsAdjunction hadj hF hG

/-- The counit of the adjunction of compositions is composition with the counit. -/
theorem postcompositionOfEq_counit_ι (hadj : adj.IsOver π₀ π₁)
    (hF : ∀ H, H ≫ π₀ = m → P H → Q (H ≫ F.hom)) (hG : ∀ H, H ≫ π₁ = m → Q H → P (H ≫ G.hom))
    {U : ((ihom M).obj E₀.obj).Subcomplex} {V : ((ihom M).obj E₁.obj).Subcomplex}
    [Quasicategory (U : SSet.{u})] [Quasicategory (V : SSet.{u})]
    (hU : U = sectionsWith π₀ m P) (hV : V = sectionsWith π₁ m Q)
    (a : Subcomplex.range (U.ι ≫ (ihom M).map F.hom) ≤ V)
    (b : Subcomplex.range (V.ι ≫ (ihom M).map G.hom) ≤ U) :
    (hadj.postcompositionOfEq hF hG hU hV a b).counit ≫ V.ι =
      (V.ι ▷ Δ[1]) ≫ postcompTransformation M adj.counit := by
  subst hU hV
  rfl

end Adjunction.IsOver

end InfinityCat
