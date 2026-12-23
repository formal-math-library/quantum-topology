/-
Coherent families of little boxes and spatial refinements.
-/
import Canon.Lemmas.Burnside.RefinementGlue

/-!
# Coherent families of little boxes are those of spatial refinements

Let `F` be a strictly unitary lax 2-functor from a category `C` to the Burnside category, let the
sequences of composable non-identity morphisms of `C` have length at most `m`, and let `m ≤ k`.  A
family of collections of `k`-dimensional little boxes on the chains of `C` satisfies the rules of a
coherent family on the chains with a closed condition exactly when a spatial refinement of `F` has
these collections on these chains.

## Main results

* `Published3.Links.CoherentOnChains.coherentOn_iff_exists_spatialRefinement`
-/

universe v₁ u₁ u

open CategoryTheory Burnside BoxMap

namespace Published3.Links.CoherentOnChains

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}

/-- A family that has the collections of little boxes of a spatial refinement on the chains with
a closed condition satisfies the rules of a coherent family on these chains. -/
theorem coherentOn_of_spatialRefinement {m : ℕ}
    {Q : ∀ ⦃x y : C⦄, Quiver.Path x y → Prop} (hQ : PathClosed Q) {E : BoxFamily F k m}
    (R : SpatialRefinement F k)
    (hR : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hc : IsChain m p), Q p →
      ∀ t : ℕ → unitInterval, R.boxes p (fun j => t j) = E p hc t) :
    CoherentOn Q E := by
  have hE := R.coherent_chainBoxes m
  have hfun : ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hc : IsChain m p), Q p →
      E p hc = R.chainBoxes m p hc :=
    fun x y p hc hq => funext fun t => (hR p hc hq t).symm
  refine ⟨fun x y p hp hq => ?_, fun x y p hp hq t t' h => ?_, ?_, ?_⟩
  · rw [hfun p hp hq]
    exact hE.continuous p hp
  · rw [hfun p hp hq]
    exact hE.dep p hp t t' h
  · rintro x z P hP hq t e ⟨y, p, q, hp, hq', h, ht, rfl⟩
    rw [hfun P hP hq, hfun p hp (hQ.comp_left p q (h ▸ hq)),
      hfun q hq' (hQ.comp_right p q (h ▸ hq))]
    exact hE.zero' P p q hP hp hq' h t ht
  · rintro w z' P hP hq t e ⟨x, y, z, p, f, g, q, hP', h, ht, rfl⟩
    rw [hfun P hP hq, hfun _ hP' (hQ.contract p f g q (h ▸ hq))]
    exact hE.one' P p f g q hP hP' h t ht

/-- **Coherent families and spatial refinements.**  A family of collections of little boxes is
coherent on the chains with a closed condition exactly when these collections are those of a
spatial refinement. -/
theorem coherentOn_iff_exists_spatialRefinement {m : ℕ} (hC : ChainLengthLE C m) (hk : m ≤ k)
    {Q : ∀ ⦃x y : C⦄, Quiver.Path x y → Prop} (hQ : PathClosed Q) (E : BoxFamily F k m) :
    CoherentOn Q E ↔
      ∃ R : SpatialRefinement F k, ∀ ⦃x y : C⦄ (p : Quiver.Path x y) (hc : IsChain m p), Q p →
        ∀ t : ℕ → unitInterval, R.boxes p (fun j => t j) = E p hc t :=
  ⟨exists_spatialRefinement_of_coherentOn hC hk hQ,
    fun ⟨R, hR⟩ => coherentOn_of_spatialRefinement hQ R hR⟩

end Published3.Links.CoherentOnChains
