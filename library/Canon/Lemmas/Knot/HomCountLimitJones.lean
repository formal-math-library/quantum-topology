/-
The number of homomorphisms from a knot group to the symmetric group on three letters is a limit
of Vassiliev invariants.
-/
import Canon.Lemmas.Knot.ColouringValues
import Canon.Lemmas.Knot.HomCountColourings
import Canon.Lemmas.Knot.HomCountLimit
import Canon.Lemmas.LinkPoly.StateSumBridge
import Canon.Lemmas.RingTheory.PowerSeries.ExpExpansionLimit
import Canon.Lemmas.Vassiliev.BirmanLin

/-!
# The number of homomorphisms to `S₃` as a limit of Vassiliev invariants

The number of homomorphisms from the group of a knot `K` of the 3-sphere to the symmetric group on
three letters is `3 |V|² + 3`, where `V` is the value of the Jones polynomial of `K` at
`t = e ^ (iπ / 3)`.  The coefficients of the expansion of the Jones polynomial at `t = e ^ h` in
powers of `h` are Vassiliev invariants, by the theorem of Birman and Lin, and the partial sums of
the expansion at `h = iπ / 3` converge to `V`.

## Main result

* `Knot.exists_tendsto_homCount_perm_three`: a sequence of real Vassiliev invariants, the `n`-th
  of which is a function of the expansion up to order `n`, that tends to the number of
  homomorphisms to the symmetric group on three letters.
-/

open scoped Manifold ContDiff

namespace Knot

open Diagram LinkPoly LaurentPolynomial Metric

/-- **The number of homomorphisms to `S₃` is a limit of Vassiliev invariants.**  There is a
sequence `v n` of real Vassiliev invariants of knots of the 3-sphere that comes from the expansion
of the Jones polynomial at `t = e ^ h` in powers of `h`: `v n` takes the same value on two knots
whose expansions agree up to the coefficient of `h ^ n`, and `v n K` tends to the number of
homomorphisms from the group of `K` to the symmetric group on three letters, for every knot `K`
and every base point.  Here `v n K = 3 |s|² + 3` with `s` the sum of the terms of degree at most
`n` of the expansion at `h = iπ / 3`. -/
theorem exists_tendsto_homCount_perm_three :
    ∃ v : ℕ → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℝ,
      (∀ n, ∃ d, Link.IsVassilievOfOrderLE d (v n)) ∧
      (∀ (n : ℕ) (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
        P.IsDiagramOfSphere o K → P'.IsDiagramOfSphere o' K' →
        PowerSeries.trunc (n + 1) (expExpansion (1 / 2) (LinkPoly.jones P o)) =
          PowerSeries.trunc (n + 1) (expExpansion (1 / 2) (LinkPoly.jones P' o')) →
        v n K = v n K') ∧
      ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
        Filter.Tendsto (fun n => v n K) Filter.atTop
          (nhds (K.homCount x (Equiv.Perm (Fin 3)) : ℝ)) := by
  obtain ⟨S, hS, hV⟩ := Vassiliev.exists_isVassilievOfOrderLE_coeff_jones ℝ
  obtain ⟨v, hv, hval⟩ := exists_isVassilievOfOrderLE_normSq_partialSum S
    (fun n => ⟨n, hV n⟩) ((Real.pi / 3 : ℝ) * Complex.I) 3
  refine ⟨v, hv, ?_, ?_⟩
  · -- the value of `v n` is read off the first `n + 1` coefficients of the expansion
    intro n K K' P P' o o' hP hP' htr
    obtain ⟨L, hKL, hPL⟩ := hP
    obtain ⟨L', hKL', hPL'⟩ := hP'
    rw [hval n K L hKL, hval n K' L' hKL']
    have hc : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (S L) = PowerSeries.coeff k (S L') := by
      intro k hk
      have hk' : k < n + 1 := Finset.mem_range.1 hk
      rw [← hS L P o hPL, ← hS L' P' o' hPL']
      have h1 := congrArg (fun p : Polynomial ℚ => p.coeff k) htr
      simp only [PowerSeries.coeff_trunc, if_pos hk'] at h1
      exact h1
    rw [Finset.sum_congr rfl fun k hk => by rw [hc k hk]]
  · -- the partial sums converge to the Jones polynomial at `t ^ (1 / 2) = e ^ (iπ / 6)`
    intro K x
    obtain ⟨L, hKL⟩ := Link.exists_isotopic_toSphere K
    obtain ⟨P, o, hPL⟩ := PD.exists_isDiagramOf_link L
    have hP : P.IsDiagramOfSphere o K := ⟨L, hKL, hPL⟩
    obtain ⟨y, hy⟩ : ∃ y : ℂˣ, (y : ℂ) = Complex.exp ((Real.pi / 6 : ℝ) * Complex.I) :=
      ⟨Units.mk0 _ (Complex.exp_ne_zero _), rfl⟩
    have hy' : (y : ℂ) =
        Complex.exp (((1 / 2 : ℚ) : ℂ) * ((Real.pi / 3 : ℝ) * Complex.I)) := by
      rw [hy]
      congr 1
      push_cast
      ring
    have hlim := LaurentPolynomial.tendsto_sum_coeff_expExpansion (1 / 2) (jones P o)
      ((Real.pi / 3 : ℝ) * Complex.I) y hy'
    have hev : LaurentPolynomial.eval₂ (Int.castRingHom ℂ) y (jones P o) = jonesAt y P o :=
      eval₂_jonesSum y P o
    rw [hev] at hlim
    have hval' : ((K.homCount x (Equiv.Perm (Fin 3)) : ℕ) : ℝ) =
        3 * Complex.normSq (jonesAt y P o) + 3 := by
      rw [Link.homCount_perm_three K x hP, three_mul_normSq_jonesAt hP y hy]
      push_cast
      ring
    rw [hval']
    have hfun : (fun n => v n K) = fun n => 3 * Complex.normSq (∑ k ∈ Finset.range (n + 1),
        ((PowerSeries.coeff k (expExpansion (1 / 2) (jones P o)) : ℚ) : ℂ) *
          ((Real.pi / 3 : ℝ) * Complex.I) ^ k) + 3 := by
      funext n
      rw [hval n K L hKL, hS L P o hPL]
    rw [hfun]
    exact (((Complex.continuous_normSq.tendsto _).comp hlim).const_mul 3).add_const 3

end Knot
