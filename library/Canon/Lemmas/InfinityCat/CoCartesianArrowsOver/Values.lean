import Canon.Lemmas.InfinityCat.CatElements.JointEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Transport

/-!
# The values of the coCartesian edges of a diagram of infinity-categories

Let `D` be a diagram of infinity-categories.  The coCartesian edges of its infinity-category of
elements over the edges of a family of edges are again the elements of a diagram: that of the
infinity-categories of `D` at the starts of the edges.

## Main results

* `InfinityCat.coCartesianArrowsOver.exists_values`: the fibres and the functors between them are
  those of the starts, and the functors to the ends are those of the edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.coCartesianArrowsOver

variable {S W : SSet.{u}} [Quasicategory S] [Quasicategory W]
  {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

/-- **The values of the coCartesian edges of a diagram**: over a parameter they form the value of
the diagram at the start of its edge, the functor to the ends is that of the edge, and the functors
between them are those between the values at the starts. -/
theorem exists_values (D : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u})
    {x y : W _⦋0⦌ → CatInfty.{u} _⦋0⦌} (hx : ∀ k, D.app _ ⟨(g ≫ arrowEnd S 0).app _ k⟩ = x k)
    (hy : ∀ k, D.app _ ⟨(g ≫ arrowEnd S 1).app _ k⟩ = y k) :
    ∃ (a : ∀ k, (CatInfty.obj (x k)).obj ⟶ fibre (proj (catElements.proj D) g) k)
      (b : ∀ k, (CatInfty.obj (y k)).obj ⟶
        fibre (catElements.proj D) ((g ≫ arrowEnd S 1).app _ k)),
      (∀ k, IsEquivalence (a k)) ∧ (∀ k, IsEquivalence (b k)) ∧
      (∀ k (f : Edge (x k) (y k)), D.app _ ⟨(edgeAt g k).edge⟩ = f.edge → AreNaturallyEquivalent
        (a k ≫ finishAt (catElements.proj D) g k) ((CatInfty.functor f).hom ≫ b k)) ∧
      ∀ {s t} (e : Edge s t) (f : Edge (x s) (x t)) G,
        D.app _ ⟨(g ≫ arrowEnd S 0).app _ e.edge⟩ = f.edge →
          IsAssociatedFunctor (proj (catElements.proj D) g) e G →
            AreNaturallyEquivalent ((CatInfty.functor f).hom ≫ a t) (a s ≫ G) := by
  have hP := isCoCartesianFibration_catElementsProj D
  have hM := isCoCartesianFibration_proj (g := g) hP
  have := hP.1
  have := hM.1
  obtain ⟨β, hβ, hc⟩ := exists_fibre_equivalence D
  have hst := fun k => isEquivalence_startFibre (f := g) hP k
  choose _ _ j hj hj' using hst
  obtain rfl := funext hx
  obtain rfl := funext hy
  have hje (k) : IsEquivalence (j k) :=
    ⟨inferInstance, inferInstance, _, (hj' k).symm, (hj k).symm⟩
  refine ⟨fun k => β _ ≫ j k, fun k => β _, fun k => (hβ _).comp (hje k), fun k => hβ _,
    fun k f hf => ?_, fun {s t} e f G hf hG => ?_⟩
  · obtain rfl : (Ulift.edgeUp (edgeAt g k)).map D = f := Edge.ext hf
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP (edgeAt g k)
    have e₁ := (areNaturallyEquivalent_start_comp hP k hF).comp_left (β _ ≫ j k)
    have e₂ := ((hj' k).comp_left (β _)).comp_right F
    rw [Category.comp_id] at e₂
    simp only [Category.assoc] at e₁ e₂ ⊢
    exact e₁.symm.trans (e₂.trans (hc _ F hF))
  · obtain rfl : (Ulift.edgeUp (e.map (g ≫ arrowEnd S 0))).map D = f := Edge.ext hf
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
      (e.map (g ≫ arrowEnd S 0))
    have e₁ := ((areNaturallyEquivalent_comp_start hP hG hF).comp_left (β _ ≫ j s)).comp_right (j t)
    have e₂ := ((hj' s).comp_left (β _)).comp_right (F ≫ j t)
    have e₃ := (hj t).comp_left (β _ ≫ j s ≫ G)
    have e₄ := (hc _ F hF).comp_right (j t)
    rw [Category.comp_id] at e₂ e₃
    simp only [Category.assoc] at e₁ e₂ e₃ e₄ ⊢
    exact e₄.symm.trans (e₂.symm.trans (e₁.trans e₃.symm))

end InfinityCat.coCartesianArrowsOver
