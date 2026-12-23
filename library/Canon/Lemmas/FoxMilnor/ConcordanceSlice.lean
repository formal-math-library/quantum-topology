/-
The Fox–Milnor obstruction to concordance to the unknot, from the obstruction to sliceness.
-/
import Canon.Alexander.Module
import Canon.Lemmas.Knot.ConcordanceSlice
import Canon.Lemmas.TopManifold.SmoothLink

/-!
# From slice discs to concordance

A knot of the unit sphere of `ℝ⁴` that is smoothly concordant to the unknot is topologically
slice: the concordance, capped off by a disc, is a smooth slice disc, and smooth slice discs
are locally flat.  Hence every obstruction to topological sliceness of locally flat knots is an
obstruction to concordance to the unknot for parametrized smooth knots.  This is the step from
the Fox–Milnor theorem for slice knots in the `3`-sphere, and from its corollary on the
determinant, to the statement that the Alexander polynomial obstructs concordance.

## Main results

* `Knot.Concordant.isTopologicallySlice`: a knot concordant to the unknot is topologically
  slice.
* `FoxMilnor.not_concordant_and_not_isTopologicallySlice_of_forall`: a property of Alexander
  polynomials that holds for all topologically slice locally flat knots of the `3`-sphere and
  fails for a smooth knot shows that the knot is neither concordant to the unknot nor
  topologically slice.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace Knot

/-- **A knot concordant to the unknot is topologically slice**: a knot of the unit sphere of
`ℝ⁴` that is smoothly concordant to the unknot bounds a locally flat proper disc in the closed
unit ball, namely the concordance capped off by a disc. -/
theorem Concordant.isTopologicallySlice
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Concordant K unknot.toSphere) :
    TopManifold.IsTopologicallySlice
      ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  obtain ⟨S, hS⟩ := h.exists_isSliceSurface
  exact hS.isTopologicallySlice

end Knot

namespace FoxMilnor

/-- **Obstructions to sliceness obstruct concordance to the unknot.**  Let `P` be a property of
integral Laurent polynomials which holds for every Alexander polynomial of every topologically
slice locally flat knot of the unit sphere of `ℝ⁴`.  If an Alexander polynomial `Δ` of a
parametrized smooth knot `K` of that sphere does not have the property `P`, then `K` is not
concordant to the unknot and is not topologically slice.  The knot `K` is read as a locally flat
knot through its parametrization on the unit circle of `ℝ²`. -/
theorem not_concordant_and_not_isTopologicallySlice_of_forall {P : ℤ[T;T⁻¹] → Prop}
    (hP : ∀ K : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      TopManifold.IsLocallyFlatKnot K →
      TopManifold.IsTopologicallySlice
        ({p | ∃ t, (K t : EuclideanSpace ℝ (Fin 4)) = p} :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsAlexanderPolynomial ↥(Set.range K)ᶜ Δ → P Δ)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial ↥(K.carrier)ᶜ Δ) (hn : ¬ P Δ) :
    ¬ Knot.Concordant K Knot.unknot.toSphere ∧
      ¬ TopManifold.IsTopologicallySlice
        ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have hrange := K.range_toCircle_comp_homeomorphEuclideanSphere_symm
  have hset : {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ∃ t, ((K.toCircle 0 ∘ Circle.homeomorphEuclideanSphere.symm) t :
        EuclideanSpace ℝ (Fin 4)) = p} =
      {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} := by
    ext p
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨_, hrange ▸ Set.mem_range_self t, ht⟩
    · rintro ⟨q, hq, hqp⟩
      rw [← hrange] at hq
      obtain ⟨t, rfl⟩ := hq
      exact ⟨t, hqp⟩
  have hΔ' : Alexander.IsAlexanderPolynomial
      ↥(Set.range (K.toCircle 0 ∘ Circle.homeomorphEuclideanSphere.symm))ᶜ Δ := by
    rw [hrange]
    exact hΔ
  have key : TopManifold.IsTopologicallySlice
      ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) → P Δ := fun hs =>
    hP _ K.isLocallyFlatKnot_toCircle (hset ▸ hs) Δ hΔ'
  exact ⟨fun hc => hn (key hc.isTopologicallySlice), fun hs => hn (key hs)⟩

end FoxMilnor
