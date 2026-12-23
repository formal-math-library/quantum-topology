import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence
import Canon.Lemmas.FurtherNotions.SpacesInCat
import Canon.Lemmas.FurtherNotions.StrictColimit

/-!
# Weights on the edges of a colimit of spaces

A map to the nerve of a group gives every edge a weight. On a simplicial set that is weakly
equivalent to a discrete one the weights are the differences of values at the vertices. So this
holds for the formula of Bousfield and Kan when the colimit of a diagram of spaces, formed among
infinity-categories, is discrete.

## Main results

* `FurtherNotions.EdgeWeights.exists_potential`
* `FurtherNotions.EdgeWeights.exists_potential_of_isColimitCocone`
-/

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite CoherentNerve
  InfinityCat SSet SatakeTheory.AnimatedEquivalence

noncomputable section

universe v

namespace FurtherNotions.EdgeWeights

variable {G : Type v} [Group G]

/-- The element of a group that an edge of its nerve is. -/
def weight (s : (nerve (SingleObj G)) _⦋1⦌) : G :=
  ComposableArrows.map' s 0 1

/-- The morphism that an edge of the nerve stands for is its weight. -/
theorem homEquiv_eq_weight {x y : (nerve (SingleObj G)) _⦋0⦌} (e : Edge x y) :
    nerve.homEquiv e = weight e.edge :=
  (Category.id_comp _).trans (Category.comp_id (X := SingleObj.star G) _)

/-- Degenerate edges have trivial weight. -/
theorem weight_σ (v : (nerve (SingleObj G)) _⦋0⦌) :
    weight ((nerve (SingleObj G)).σ 0 v) = 1 :=
  CategoryTheory.Functor.map_id v _

/-- On a simplicial set that is weakly equivalent to one with degenerate edges only, the weights are
the differences of values at the vertices. -/
theorem exists_potential {X P : SSet.{v}} {κ : X ⟶ P} (hκ : HigherCat.IsWeakEquivalence κ)
    (hP : ∀ s : P _⦋1⦌, s = P.σ 0 (P.δ 0 s)) (w : X ⟶ nerve (SingleObj G)) :
    ∃ g : X _⦋0⦌ → G, ∀ e : X _⦋1⦌, g (X.δ 0 e) * weight (w.app _ e) = g (X.δ 1 e) := by
  have : SSet.KanComplex (nerve (SingleObj G)) := HigherCat.kanComplex_nerve_of_groupoid _
  obtain ⟨c, hc⟩ := (hκ (nerve (SingleObj G))).2 (.mk w)
  obtain ⟨y, rfl⟩ := HigherCat.HomotopyClass.mk_surjective c
  obtain ⟨H⟩ := HigherCat.nonempty_homotopy_of_mk_eq (f := w) (g := κ ≫ y) hc.symm
  refine ⟨fun x => weight (componentEdge H.h H.h₀ H.h₁ x).edge, fun e => ?_⟩
  have h := homEquiv_map_comp_componentEdge H.h H.h₀ H.h₁ (Edge.mk' e)
  rw [homEquiv_eq_weight, homEquiv_eq_weight, homEquiv_eq_weight, homEquiv_eq_weight] at h
  have h₁ : weight ((κ ≫ y).app _ e) = 1 := by
    refine (congrArg (fun s => weight (y.app _ s)) (hP (κ.app _ e))).trans ?_
    rw [SSet.σ_naturality_apply, weight_σ]
  exact h.trans ((congrArg (· * _) h₁).trans (one_mul _))

/-- A space is weakly equivalent to its core. -/
theorem isWeakEquivalence_unit (S : Kan.{v}) :
    HigherCat.IsWeakEquivalence (SpacesInCat.unit S).hom :=
  HigherCat.isWeakEquivalence_of_homotopyInverse _ (core S.obj).ι rfl rfl

/-- If a diagram of spaces has a colimit with degenerate edges only, formed among
infinity-categories, then every weight on the chains of its shape with a simplex of the value at
their first object is the difference of values at the vertices. -/
theorem exists_potential_of_isColimitCocone {A : Type} [Category.{v} A] {D : A ⥤ Kan.{v}}
    {J : Type (v + 1)} [Category.{v} J] (F : J ⥤ A) [IsIso (StrictColimit.lowerNerve F)]
    {h : nerve J ⊗ Δ[1] ⟶ SimplicialNerve CatObj.{v}} {x : (SimplicialNerve CatObj.{v}) _⦋0⦌}
    (hh : IsColimitCocone h x)
    (h₀ : ι₀ ≫ h = nerveMap (F ⋙ D) ≫ ofNerve Kan.{v} ≫ mapOfEnriched SpacesInCat.kanToCat)
    {P : Kan.{v}} (hP : ∀ s : P.obj _⦋1⦌, s = P.obj.σ 0 (P.obj.δ 0 s))
    {e : Edge x ((mapOfEnriched SpacesInCat.kanToCat).app _ (vertexOf P))} (he : IsInvertibleEdge e)
    (w : chainValues D ⟶ nerve (SingleObj G)) :
    ∃ g : (chainValues D) _⦋0⦌ → G, ∀ e : (chainValues D) _⦋1⦌,
      g ((chainValues D).δ 0 e) * weight (w.app _ e) = g ((chainValues D).δ 1 e) := by
  let X : Over (nerve A) := Over.mk (𝟙 (nerve A))
  obtain ⟨S, κ, hκ⟩ : ∃ (S : Kan.{v}) (κ : shapeValues D X ⟶ S.obj),
      HigherCat.IsWeakEquivalence κ := by
    obtain ⟨R, η, hR, hη⟩ := HigherCat.exists_functor_isWeakEquivalence_kanComplex.{v}
    exact ⟨⟨R.obj _, hR _⟩, η.app _, hη _⟩
  have h₁ := isColimitCocone_labellingOfMap hκ
  have h₂ := SpacesInCat.isColimitCocone_comp ((isColimitCocone_whiskerRight_iff
    (asIso (StrictColimit.lowerNerve F)) _ _ h₁.1).2 h₁)
  have h₃ : ι₀ ≫ StrictColimit.lowerNerve F ▷ Δ[1] ≫
      (labellingOfMap κ).toStrictCocone.cylinder = nerveMap (F ⋙ D) ≫ ofNerve Kan.{v} :=
    (ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) (labellingOfMap κ).toStrictCocone.ι₀_cylinder)
  obtain ⟨e', he'⟩ := hh.exists_isInvertibleEdge h₂ (h₀.trans
    (congrArg (· ≫ mapOfEnriched SpacesInCat.kanToCat) h₃).symm)
  obtain ⟨f, hf⟩ := exists_isHomotopyEquivalence_of_isInvertibleEdge
    (he.map (mapOfEnriched SpacesInCat.catToKan))
  obtain ⟨f', g, hg, hg'⟩ := exists_isHomotopyEquivalence_of_isInvertibleEdge
    (he'.map (mapOfEnriched SpacesInCat.catToKan))
  have hκ' := ((hκ.comp (isWeakEquivalence_unit S)).comp
    (IsHomotopyEquivalence.isWeakEquivalence ⟨f'.hom, hg', hg⟩)).comp hf.isWeakEquivalence
  obtain ⟨p, hp⟩ := exists_potential hκ' (fun s => Subtype.ext (hP s.1))
    ({ app := fun _ => ↾fun z => z.1.2 } ≫ w)
  exact ⟨fun z => p ⟨(z.1, z), rfl⟩, fun z => hp ⟨(z.1, z), rfl⟩⟩

end FurtherNotions.EdgeWeights

end
