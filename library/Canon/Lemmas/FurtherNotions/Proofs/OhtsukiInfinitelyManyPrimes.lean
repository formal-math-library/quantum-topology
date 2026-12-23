import Canon.Lemmas.Checks.KirbyColours.InfinitelyManyPrimes
import Canon.WRT.PerturbativeInvariant.Proofs.Perturbative
import Canon.WRT.PerturbativeInvariant.Proofs.SlWeight

/-!
# The Ohtsuki series is characterised by infinitely many primes

The literature characterises the Ohtsuki series of a rational homology sphere, and its relative for
`PSU(n)`, by congruences at infinitely many primes, while `WRT.IsRationalOhtsukiSeries` and
`WRT.IsPerturbativePSUSeries` ask for them at all large primes. As a series with the congruences at
all large primes exists and two series that share the congruences at infinitely many primes are
equal, the two characterisations agree.

## Main statements

* `FurtherNotions.isRationalOhtsukiSeries_iff_infinite`: the congruences of Ohtsuki modulo
  `(ζ - 1) ^ ((p - 1) / 2)` at infinitely many primes.
* `FurtherNotions.isRationalOhtsukiSeries_iff_forall_infinite`: for every `k` the congruence modulo
  `(ζ - 1) ^ (k + 1)` at infinitely many primes.
* `FurtherNotions.isPerturbativePSUSeries_iff_forall_infinite`: the same for `PSU(n)`.
-/

open scoped Manifold ContDiff

namespace FurtherNotions

open WRT

variable {n : ℕ} {M : BordismB.ClosedOrientedManifold 3} {x y : PowerSeries ℚ}

/-- The odd primes at which the normalised `PSU(n)` invariant of `M` is congruent to the partial sum
of `x` with `k p` terms. -/
def congruencePrimes (n : ℕ) (M : BordismB.ClosedOrientedManifold 3) (x : PowerSeries ℚ)
    (k : ℕ → ℕ) : Set ℕ :=
  {p | p.Prime ∧ Odd p ∧ IsCongruentAtPrime n p M.carrier M.orientation x (k p)}

/-- Two series are equal if for every `k` the first has the congruence modulo `(ζ - 1) ^ (k + 1)` at
infinitely many primes and the second at all large primes. -/
theorem eq_of_infinite_congruencePrimes
    (hx : ∀ k, (congruencePrimes n M x fun _ => k + 1).Infinite)
    (hy : IsPerturbativePSUSeries n M.carrier M.orientation y) : x = y :=
  (Checks.KirbyColours.forall_infinitely_many_iff hy x).1 fun k P =>
    let ⟨p, ⟨hp, ho, hc⟩, hlt⟩ := (hx k).exists_gt P
    ⟨p, hlt, hp, ho, hc⟩

/-- A property of all large odd primes holds at infinitely many of them. -/
theorem infinite_of_forall_prime {C : ℕ → Prop} {P : ℕ}
    (h : ∀ p : ℕ, p.Prime → Odd p → P < p → C p) : {p | p.Prime ∧ Odd p ∧ C p}.Infinite :=
  Set.infinite_of_forall_exists_gt fun N => by
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max (max N P) 2 + 1)
    have ho : Odd p := hp.odd_of_ne_two (by omega)
    exact ⟨p, ⟨hp, ho, h p hp ho (by omega)⟩, by omega⟩

/-- The perturbative `PSU(n)` invariant of a rational homology sphere is characterised by the
property that, for every `k`, its partial sum `∑_{i ≤ k} xᵢ (ζ - 1) ^ i` is congruent to the
normalised `PSU(n)` invariant modulo `(ζ - 1) ^ (k + 1)` for infinitely many primes. -/
theorem isPerturbativePSUSeries_iff_forall_infinite (hn : 2 ≤ n)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    IsPerturbativePSUSeries n M.carrier M.orientation x ↔
      ∀ k, (congruencePrimes n M x fun _ => k + 1).Infinite := by
  refine ⟨fun h k => ?_, fun h => ?_⟩
  · obtain ⟨P, hP⟩ := h.2 k
    exact infinite_of_forall_prime hP
  · obtain ⟨y, hy, -⟩ := (slWeightSeries_eq_perturbativePSUSeries_proved n hn M hM).1
    exact eq_of_infinite_congruencePrimes h hy ▸ hy

/-- The Ohtsuki series of a rational homology sphere is characterised by the property that, for
every `k`, its partial sum `∑_{i ≤ k} xᵢ (ζ - 1) ^ i` is congruent to the normalised `SO(3)`
invariant modulo `(ζ - 1) ^ (k + 1)` for infinitely many primes. -/
theorem isRationalOhtsukiSeries_iff_forall_infinite
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    IsRationalOhtsukiSeries M.carrier M.orientation x ↔
      ∀ k, (congruencePrimes 2 M x fun _ => k + 1).Infinite := by
  refine ⟨fun h => (isPerturbativePSUSeries_iff_forall_infinite le_rfl hM).1
    h.isPerturbativePSUSeries, fun h => ?_⟩
  obtain ⟨y, hy⟩ := (exists_isRationalOhtsukiSeries_proved M hM).2
  exact eq_of_infinite_congruencePrimes h hy.isPerturbativePSUSeries ▸ hy

/-- The Ohtsuki series of a rational homology sphere is characterised by the congruences of Ohtsuki,
modulo `(ζ - 1) ^ ((p - 1) / 2)`, at infinitely many primes `p`. -/
theorem isRationalOhtsukiSeries_iff_infinite
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    IsRationalOhtsukiSeries M.carrier M.orientation x ↔
      (congruencePrimes 2 M x fun p => (p - 1) / 2).Infinite := by
  refine ⟨fun h => ?_, fun h => (isRationalOhtsukiSeries_iff_forall_infinite hM).2 fun k => ?_⟩
  · obtain ⟨-, P, hP⟩ := h
    exact infinite_of_forall_prime hP
  · refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨p, ⟨hp, ho, t, ht, hint, hc⟩, hlt⟩ := h.exists_gt (max N (2 * k + 3))
    have hk : k + 1 ≤ (p - 1) / 2 := by omega
    exact ⟨p, ⟨hp, ho, t, ht, fun i hi => hint i (hi.trans_le hk),
      CyclotomicAdic.exists_congruence_of_le hp (fun i => PowerSeries.coeff i x) hk
        (fun i _ hi => hint i hi) hc⟩, by omega⟩

end FurtherNotions
