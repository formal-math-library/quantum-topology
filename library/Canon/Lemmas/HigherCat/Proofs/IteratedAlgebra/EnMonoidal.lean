import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.Rectification

/-!
# `E_n`-monoidal (∞,k)-categories as monoid diagrams

In a model of (∞,k)-categories, the diagrams indexed by `n` simplices that are monoids in each
direction are, up to equivalence, the `E_n`-monoidal (∞,k)-categories.

## Main definition and results

* `HigherCat.EnMonoidalCategory.diagram L C`: the monoid diagram of `C` in a model `L`.
* `HigherCat.EnMonoidalCategory.isMonoidDiagram_diagram`,
  `HigherCat.EnMonoidalCategory.exists_areNaturallyEquivalent_diagram`,
  `HigherCat.EnMonoidalCategory.areNaturallyEquivalent_diagram_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat

namespace HigherCat.EnMonoidalCategory

variable {n k : ℕ}

/-- The levels of an `E_n`-monoidal (∞,k)-category in its first `n` directions. -/
def levels (C : EnMonoidalCategory.{u} n k) :
    (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k :=
  ObjectProperty.lift _ (splitLevels C.carrier) fun a => by
    induction a using Opposite.rec with | _ a
    rw [splitLevels_obj]
    exact C.isIteratedMonoid.1 a

/-- The levels of an `E_n`-monoidal (∞,k)-category determine it. -/
theorem joinLevels_obj_levels (C : EnMonoidalCategory.{u} n k) :
    (joinLevels n k).obj (C.levels ⋙ ObjectProperty.ι _) = C.carrier :=
  joinLevels_obj_splitLevels C.carrier

/-- An iterated monoid of (∞,k)-categories with at least one direction. -/
def ofLevels (hn : n ≠ 0) (F : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k)
    (hF : IsIteratedMonoid n ((joinLevels n k).obj (F ⋙ ObjectProperty.ι _))) :
    EnMonoidalCategory.{u} n k where
  carrier := (joinLevels n k).obj (F ⋙ ObjectProperty.ι _)
  isIteratedMonoid := hF
  unit h := absurd h hn

/-- The levels of the `E_n`-monoidal (∞,k)-category of an iterated monoid. -/
theorem levels_ofLevels (hn : n ≠ 0) (F : (Fin n → SimplexCategory)ᵒᵖ ⥤ InftyNCat.{u} k)
    (hF : IsIteratedMonoid n ((joinLevels n k).obj (F ⋙ ObjectProperty.ι _))) :
    (ofLevels hn F hF).levels = F := by
  have h (F' : (Fin n → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} k)
      (e : F' = F ⋙ ObjectProperty.ι _) (hF') :
      ObjectProperty.lift (IsCompleteNFoldSegal.{u} (n := k)) F' hF' = F := by
    subst e
    rfl
  exact h _ (splitLevels_joinLevels_obj _) _

/-- A map of carriers acts on the levels. -/
def levelsMap {C E : EnMonoidalCategory.{u} n k} (f : C.carrier ⟶ E.carrier) :
    C.levels ⟶ E.levels where
  app a := ObjectProperty.homMk ((Functor.curry.map (Functor.whiskerLeft (prodOpEquiv _).inverse
    (Functor.whiskerLeft (appendIndexFunctor n k).op f))).app a)
  naturality _ _ g := ObjectProperty.hom_ext _ ((Functor.curry.map (Functor.whiskerLeft
    (prodOpEquiv _).inverse (Functor.whiskerLeft (appendIndexFunctor n k).op f))).naturality g)

variable {D : SSet.{u + 1}} (L : nerve (InftyNCat.{u} k) ⟶ D)

/-- The monoid diagram of an `E_n`-monoidal (∞,k)-category in a model. -/
def diagram (C : EnMonoidalCategory.{u} n k) : NDelta.{u + 1} n ⟶ D :=
  nerveDiagram C.levels ≫ L

variable {L} [Quasicategory D]
  (hL : IsLocalizationAt
    (fun t => levelwiseWeakEquivalences k (t : ComposableArrows (InftyNCat.{u} k) 1).hom) L)
  (hD : ∀ (m : ℕ) (a : Fin m → D _⦋0⦌),
    ∃ (v : D _⦋0⦌) (g : ∀ i, hoObj v ⟶ hoObj (a i)), IsProductCone (Fan.mk (hoObj v) g))

include hL hD

/-- An `E_n`-monoidal (∞,k)-category gives a diagram in a model that is a monoid in each
direction. -/
theorem isMonoidDiagram_diagram (C : EnMonoidalCategory.{u} n k) :
    IsMonoidDiagram (C.diagram L) := by
  refine (isMonoidDiagram_nerveDiagram_iff hL hD C.levels).2 ?_
  rw [joinLevels_obj_levels]
  exact C.isIteratedMonoid

/-- **Rectification of monoid diagrams.** Every diagram in a model that is a monoid in each of its
`n ≥ 1` directions is equivalent to that of an `E_n`-monoidal (∞,k)-category. -/
theorem exists_areNaturallyEquivalent_diagram (hn : n ≠ 0) {M : NDelta.{u + 1} n ⟶ D}
    (hM : IsMonoidDiagram M) :
    ∃ C : EnMonoidalCategory.{u} n k, AreNaturallyEquivalent (C.diagram L) M := by
  obtain ⟨F, hF⟩ := exists_areNaturallyEquivalent_nerveDiagram hL M
  have h := (isMonoidDiagram_nerveDiagram_iff hL hD F).1 (hM.of_areNaturallyEquivalent hF.symm)
  refine ⟨ofLevels hn F h, ?_⟩
  rwa [diagram, levels_ofLevels]

/-- **Equivalent monoid diagrams.** The diagrams of two `E_n`-monoidal (∞,k)-categories in a model
are equivalent exactly when levelwise weak equivalences join them to a third one. -/
theorem areNaturallyEquivalent_diagram_iff (hn : n ≠ 0) (C C' : EnMonoidalCategory.{u} n k) :
    AreNaturallyEquivalent (C.diagram L) (C'.diagram L) ↔
      ∃ (E : EnMonoidalCategory.{u} n k) (f : C.carrier ⟶ E.carrier) (g : C'.carrier ⟶ E.carrier),
        (∀ x, IsWeakEquivalence (f.app x)) ∧ ∀ x, IsWeakEquivalence (g.app x) := by
  refine (areNaturallyEquivalent_nerveDiagram_iff hL).trans ⟨fun ⟨R, f, g, hf, hg⟩ => ?_,
    fun ⟨E, f, g, hf, hg⟩ => ⟨E.levels, levelsMap f, levelsMap g, fun _ _ => hf _, fun _ _ => hg _⟩⟩
  have h := (isMonoidDiagram_diagram hL hD C).of_areNaturallyEquivalent
    ((areNaturallyEquivalent_nerveDiagram_iff hL).2
      ⟨R, f, 𝟙 R, hf, fun _ _ => isWeakEquivalence_id _⟩)
  let E := ofLevels hn R ((isMonoidDiagram_nerveDiagram_iff hL hD R).1 h)
  have key {B : EnMonoidalCategory.{u} n k} (q : B.levels ⟶ R)
      (hq : (levelwiseWeakEquivalences k).functorCategory _ q) :
      ∃ q' : B.carrier ⟶ E.carrier, ∀ x, IsWeakEquivalence (q'.app x) := by
    rw [← joinLevels_obj_levels B]
    exact ⟨(joinLevels n k).map (Functor.whiskerRight q _), fun x => hq _ _⟩
  obtain ⟨f', hf'⟩ := key f hf
  obtain ⟨g', hg'⟩ := key g hg
  exact ⟨E, f', g', hf', hg'⟩

end HigherCat.EnMonoidalCategory
