import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Functors associated to an edge, over the 1-simplex

Lurie defines the functor associated to a fibration over `Δ¹`.  For a coCartesian fibration
`p : X ⟶ S` over any base and an edge `f` of `S`, the functors between fibres which the library
calls associated to `f` are those which his definition gives for the base change of `p` along `f`.

## Main results

* `InfinityCat.isAssociatedFunctor_iff_exists_pullback`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X S M : SSet.{u}} {p : X ⟶ S} {q : M ⟶ Δ[1]} {r : M ⟶ X}

/-- **Functors associated to an edge of any base**: for a coCartesian fibration `p : X ⟶ S`, a
functor `F` between the fibres over the ends of an edge `f` of `S` is associated to `f` exactly when
it is associated to the coCartesian fibration `q : M ⟶ Δ¹` which `f` pulls back: there is a
transformation over `Δ¹` from the inclusion of the first fibre to `F` followed by the inclusion of
the second one whose components are `q`-coCartesian edges of `M`. -/
theorem isAssociatedFunctor_iff_exists_pullback (hp : IsCoCartesianFibration p) {s t : S _⦋0⦌}
    (f : Edge s t) (sq : IsPullback r q p (yonedaEquiv.symm f.edge))
    (F : (fibre p s : SSet.{u}) ⟶ (fibre p t : SSet.{u})) :
    IsAssociatedFunctor p f F ↔ ∃ h : (fibre p s : SSet.{u}) ⊗ Δ[1] ⟶ M, h ≫ q = snd _ _ ∧
      ι₀ ≫ h ≫ r = (fibre p s).ι ∧ ι₁ ≫ h ≫ r = F ≫ (fibre p t).ι ∧
        ∀ x : (fibre p s : SSet.{u}) _⦋0⦌,
          IsCoCartesianEdge q (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h)) := by
  constructor
  · rintro ⟨k, ⟨hk, hc⟩, h₀, h₁⟩
    refine ⟨sq.lift k (snd _ _) hk, sq.lift_snd _ _ _, ?_, ?_, fun x => ?_⟩
    · rw [sq.lift_fst, h₀]
    · rw [sq.lift_fst, h₁]
    · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq _).1 ?_
      rw [← yonedaEquiv_comp, Category.assoc, sq.lift_fst]
      exact hc x
  · rintro ⟨h, hq, h₀, h₁, hc⟩
    refine ⟨h ≫ r, ⟨?_, fun x => ?_⟩, h₀, h₁⟩
    · rw [Category.assoc, sq.w, reassoc_of% hq]
    · rw [← Category.assoc, yonedaEquiv_comp]
      exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq _).2 (hc x)

end InfinityCat
