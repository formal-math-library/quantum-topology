import Canon.Models.FurtherNotions.InfinityCat.ElementTransformations

/-!
# Elements are natural transformations

Let `p` be a functor from `K` to infinity-categories and `σ` an `n`-simplex of `K`, that is, a
functor from `[n]` to `K`.  Up to equivalence, the elements of `p` over `σ` are the natural
transformations to the restriction of `p` along `σ` from the functor `ιₙ : j ↦ {i ≤ j}`.

## Main results

* `InfinityCat.ElementCone.exists_naturalTransformations`
-/

open CategoryTheory SSet Simplicial SimplicialCategory FurtherTheory.ArrowCategory

namespace InfinityCat

/-- The natural transformations between two functors to infinity-categories, up to homotopy: the
morphisms between them in the homotopy category of the infinity-category of functors. -/
abbrev NaturalTransformations {S : SSet.{1}} (D F : S ⟶ CatInfty.{0}) : Type 1 :=
  Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom S CatInfty.{0}))
    (MapEdge.mapVertex D) ⟶ Truncated.HomotopyCategory.mk (MapEdge.mapVertex F)

namespace ElementCone

variable {K : SSet.{0}} {n : ℕ}

theorem simplexDiagram_comp {L : SSet.{0}} (σ : K _⦋n⦌) (f : K ⟶ L) :
    simplexDiagram σ ≫ f = simplexDiagram (f.app _ σ) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun c =>
    NatTrans.naturality_apply f (indexMap c).op σ

theorem simplexDiagram_bijective :
    Function.Bijective (simplexDiagram (X := K) (d := Opposite.op ⦋n⦌)) := by
  have h : simplexDiagram (X := K) (d := Opposite.op ⦋n⦌) =
      fun σ => (stdSimplex.isoNerve n).inv ≫ SSet.yonedaEquiv.symm σ := rfl
  rw [h]
  exact ((stdSimplex.isoNerve n).homCongr (Iso.refl K)).bijective.comp
    SSet.yonedaEquiv.symm.bijective

/-- **The elements over a simplex are the natural transformations from `ιₙ`.**  Let `p` be a
functor from `K` to infinity-categories and `σ` a functor from `[n]` to `K`.  Up to equivalence
over `K` the elements over `σ` are the natural transformations to the restriction of `p` along `σ`
from the functor `ιₙ`, which takes `j` to the ordered set `{i ≤ j}`. -/
theorem exists_naturalTransformations
    (p : SSet.uliftFunctor.{1, 0}.obj K ⟶ CatInfty.{0}) (σ : K _⦋n⦌) :
    ∃ Φ : ElementCone CatObj.forget (p.app _ ⟨σ⟩) →
        NaturalTransformations (strictDiagram (overDiagram (ULift.{0} (Fin (n + 1)))))
          (SSet.uliftFunctor.{1, 0}.map (simplexDiagram σ) ≫ p),
      Function.Surjective Φ ∧ ∀ c c', Φ c = Φ c' ↔
        AreNaturallyEquivalentOver (elements.proj CatObj.forget p)
          (simplexDiagram ⟨σ, c⟩) (simplexDiagram ⟨σ, c'⟩) := by
  obtain ⟨Φ, hs, hΦ⟩ := FurtherNotions.exists_elementTransformations p (simplexDiagram σ)
  let A (c : ElementCone CatObj.forget (p.app _ ⟨σ⟩)) :
      {a : nerve (ULift.{0} (Fin (n + 1))) ⟶ elements CatObj.forget p //
        a ≫ elements.proj CatObj.forget p = simplexDiagram σ} :=
    ⟨simplexDiagram (d := Opposite.op ⦋n⦌) ⟨σ, c⟩, simplexDiagram_comp _ _⟩
  have hA : Function.Surjective A := fun ⟨a, ha⟩ => by
    obtain ⟨⟨τ, c⟩, rfl⟩ := simplexDiagram_bijective.2 a
    obtain rfl : τ = σ := simplexDiagram_bijective.1 ((simplexDiagram_comp _ _).symm.trans ha)
    exact ⟨c, rfl⟩
  exact ⟨fun c => Φ (A c), hs.comp hA, fun c c' => hΦ (A c) (A c')⟩

end ElementCone

end InfinityCat
