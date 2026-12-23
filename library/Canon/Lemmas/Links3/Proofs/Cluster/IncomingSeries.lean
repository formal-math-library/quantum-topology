import Canon.Lemmas.Cluster.Scattering.ClusterFamily
import Canon.Published3.Cluster.IncomingSeries

/-!
# The incoming functions of a cluster scattering diagram

The proofs rescale the scattering diagram of a seed with multipliers: the function of a wall with
the normal `n` is raised to the power `c / D`, where `D` is the least common multiple of the
multipliers and `c • n` is the first multiple of `n` in the lattice `N°`. The functions of the
incoming walls of the rescaled diagram, `Cluster.farSeries`, are these powers of the official ones.

## Main results

* `Published3.Links.IncomingSeries.eq_farSeries_iff`: the functions of the proofs are the powers of
  exponent `c / D` of the official ones.
* `Published3.Links.IncomingSeries.farSeries_one`: they are equal when all multipliers are `1`.
-/

namespace Published3.Links.IncomingSeries

open _root_.Cluster Published3.Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : Type*} [Field k] [CharZero k]

/-- The function of the proofs is the power of exponent `c / D` of the official one: the series `f`
with constant term `1` and `f ^ D = incomingSeries k n ^ c`. -/
theorem eq_farSeries_iff (d : ι → ℕ+) (n : ex →₀ ℕ) (f : PowerSeries k) :
    f = farSeries k d n ↔ PowerSeries.constantCoeff f = 1 ∧
      f ^ multiplierLcm d = incomingSeries k n ^ normalMultiplier d n := by
  have h1 : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries k) = 1 := by simp
  have h : PowerSeries.constantCoeff (farSeries k d n) = 1 ∧
      farSeries k d n ^ multiplierLcm d = incomingSeries k n ^ normalMultiplier d n := by
    rw [farSeries, incomingSeries]
    split_ifs
    · exact ⟨constantCoeff_ratPower h1 _,
        ratPower_mul_denominator h1 _ _ (multiplierLcm_ne_zero d)⟩
    · simp
  exact ⟨fun e => e ▸ h, fun e =>
    eq_of_seriesPow_eq e.1 h.1 (multiplierLcm_ne_zero d) (e.2.trans h.2.symm)⟩

/-- The functions are equal when all multipliers are `1`. -/
theorem farSeries_one (n : ex →₀ ℕ) : farSeries k (fun _ : ι => 1) n = incomingSeries k n := by
  refine ((eq_farSeries_iff _ n _).2 ⟨?_, ?_⟩).symm
  · rw [incomingSeries]
    split_ifs <;> simp
  · have h1 : multiplierLcm (fun _ : ι => 1) = 1 :=
      Nat.dvd_one.1 (Finset.lcm_dvd fun _ _ => dvd_rfl)
    have h2 : normalMultiplier (fun _ : ι => 1) n = 1 :=
      Nat.dvd_one.1 (Finset.lcm_dvd fun _ _ => by simp)
    rw [h1, h2]

end Published3.Links.IncomingSeries
