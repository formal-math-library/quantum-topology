/-
The Fox–Milnor obstruction for knots in the `3`-sphere, in the form used by tests and examples.
-/
import Canon.Lemmas.CyclicCover.FiniteChart
import Canon.Lemmas.FoxMilnor.Assembly
import Canon.Lemmas.FoxMilnor.ConcordanceSlice
import Canon.Lemmas.FoxMilnor.CoverDuality
import Canon.Lemmas.FoxMilnor.SliceCover

/-!
# The determinant of a slice knot is a square

The lemmas on the doubled slice disc, on the infinite cyclic coverings and on Milnor duality
combine to the Fox–Milnor factorisation of the Alexander polynomials of a topologically slice
locally flat knot of the unit sphere of `ℝ⁴`.  Evaluated at `-1`, it shows that the determinant
of such a knot is a square, and with the passage from parametrized smooth knots to locally flat
knots it gives a test that a given knot is neither concordant to the unknot nor topologically
slice.  Tests and examples, which may not use proofs of catalogued statements, take the
obstruction from here.

## Main results

* `FoxMilnor.exists_factorization_of_isTopologicallySlice`: every Alexander polynomial of a
  topologically slice locally flat knot is `± T ^ n * f(T) * f(T⁻¹)` with `f(1) = ± 1`.
* `FoxMilnor.not_concordant_and_not_isTopologicallySlice_of_not_isSquare`: a smooth knot one of
  whose Alexander polynomials has a value at `-1` that is not a square, up to sign, is not
  concordant to the unknot and not topologically slice.
-/

open LaurentPolynomial Metric
open scoped Manifold

namespace FoxMilnor

/-- **The Fox–Milnor factorisation in the `3`-sphere.**  Let `K` be a locally flat knot of the
unit sphere of `ℝ⁴` whose image bounds a locally flat proper disc in the closed unit ball.  Then
every Alexander polynomial `Δ` of `K` is `± T ^ n * f(T) * f(T⁻¹)` for an integer `n` and an
integral Laurent polynomial `f` with `f(1) = ± 1`. -/
theorem exists_factorization_of_isTopologicallySlice
    {K : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hK : TopManifold.IsLocallyFlatKnot K)
    (hslice : TopManifold.IsTopologicallySlice
      ({p | ∃ t, (K t : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial ↥(Set.range K)ᶜ Δ) :
    ∃ f : ℤ[T;T⁻¹],
      (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
        ∃ n : ℤ, Δ = T n * (f * invert f) ∨ Δ = -(T n * (f * invert f)) := by
  obtain ⟨Z, -, hflat, hσ, E, _, _, p, hp, _, r, A, B, hr, hA, hB, hAB, hrA, htA, htB, -, -,
    EY, _, _, q, hq, _, h, hh⟩ := exists_cover_of_isTopologicallySlice K hK hslice
  exact exists_eq_T_mul_mul_invert_of_split_covering hp hq
    (CyclicCovering.exists_finset_forall_eq_top_sphere (n := 3) (m := 1)
      hK.isKnotImage_range.isClosed (fun x hx => hK.isKnotImage_range.hasFlatChartAt hx) hq 1)
    hA hB hAB (fun e he => htA 1 e he) (fun e he => htB 1 e he) r (fun e => hr 1 e) hrA h
    (fun y => hh 1 y) (subsingleton_homology_two_knot hK hq)
    (exists_finite_and_associated_charpoly_knot hK hq)
    (exists_finite_and_associated_charpoly_sphere_four hflat hσ hp) hΔ

/-- **A knot whose determinant is not a square is not slice.**  Let `K` be a parametrized
smooth knot of the unit sphere of `ℝ⁴` and `Δ` an Alexander polynomial of `K`.  If `|Δ(-1)|` is
not the square of an integer, then `K` is not concordant to the unknot, and the image of `K`
bounds no locally flat proper disc in the closed unit ball. -/
theorem not_concordant_and_not_isTopologicallySlice_of_not_isSquare
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial ↥(K.carrier)ᶜ Δ)
    (hn : ¬ IsSquare |eval₂ (RingHom.id ℤ) (-1 : ℤˣ) Δ|) :
    ¬ Knot.Concordant K Knot.unknot.toSphere ∧
      ¬ TopManifold.IsTopologicallySlice
        ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  refine not_concordant_and_not_isTopologicallySlice_of_forall
    (P := fun Δ => IsSquare |eval₂ (RingHom.id ℤ) (-1 : ℤˣ) Δ|) ?_ K hΔ hn
  intro K' hK' hs Δ' hΔ'
  obtain ⟨m, -, h⟩ :=
    exists_odd_abs_eval₂_neg_one_eq_sq (exists_factorization_of_isTopologicallySlice hK' hs hΔ')
  exact ⟨m, by rw [h, sq]⟩

end FoxMilnor
