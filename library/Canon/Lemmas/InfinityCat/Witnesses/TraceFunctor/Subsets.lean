import Canon.Lemmas.InfinityCat.TraceFunctor.Conjunction
import Canon.Lemmas.InfinityCat.TraceFunctor.Unique
import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Colimit
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.OperadMap

/-!
# The trace of the subsets of a monoid

The subsets of a monoid `M` are an associative algebra of presentable infinity-categories.  Its
trace is the subsets of the set of classes of `M`.

## Main results

* `InfinityCat.MonoidTrace.exists_isConeFunctor_subsets`
-/

universe w u

open CategoryTheory SSet Simplicial Limits Opposite FurtherTheory

noncomputable section

namespace InfinityCat

/-- The functor of a cone, followed by an equivalence. -/
theorem IsConeFunctor.comp {C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}}
    {A M N T T' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {P : pullback r l ⟶ T}
    (h : IsConeFunctor C p r l P) {e : T ⟶ T'} (he : IsEquivalence e) :
    IsConeFunctor C p r l (P ≫ e) :=
  have ⟨f, R, hf, hR, hE, hP⟩ := h
  ⟨f, R ≫ e, hf, fun a ha ↦ LocalizationExistence.isInvertibleEdge_app e (hR a ha), hE.comp he,
    (Category.assoc _ R e).symm ▸ (Category.assoc f P e).symm ▸ hP.comp_right e⟩

namespace MonoidTrace

/-- **The subsets of the set of classes are the trace of the subsets of a monoid.** -/
theorem exists_isConeFunctor_subsets (M : Type) [Monoid M] :
    ∃ (N : SSet.{0}) (r : N ⟶ NDelta.{0} 1) (P : pullback r (𝟙 _) ⟶ nerve (Set (Classes M))),
      IsConeFunctor (nerveMap (cone M) ≫ PowerSets.map) (𝟙 _) r (𝟙 _) P := by
  obtain ⟨N, T, r, P, h⟩ := exists_isConeFunctor (nerveMap (cone M) ≫ PowerSets.map)
  obtain ⟨e, h₁, h₂, g, hg, hg'⟩ := h.exists_isEquivalence
  have : IsIso (piSSetProj (X := fun _ : Fin 1 ↦ nerve (Set (Classes M))) 0) := isIso_piSSetProj _
  have : Quasicategory (piSSet fun _ : Fin 1 ↦ nerve (Set (Classes M))) := h₁
  have hg : IsEquivalence g := ⟨h₂, h₁, e, hg'.symm, hg.symm⟩
  exact ⟨N, r, _, h.comp (hg.comp (isEquivalence_of_isIso
    (piSSetProj (X := fun _ : Fin 1 ↦ nerve (Set (Classes M))) 0)))⟩

end MonoidTrace

end InfinityCat
