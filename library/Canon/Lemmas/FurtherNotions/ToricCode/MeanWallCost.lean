/-
The mean cost of a domain wall in the random-bond Ising model on the Nishimori line.
-/
import Canon.Lemmas.FurtherNotions.ToricCode.FixedRows

/-!
# The mean cost of a domain wall on the Nishimori line

On the Nishimori line the factor `exp (-F)` of the free energy cost `F` of a domain wall has mean
one over the bonds, so a wall seldom gains free energy. Where the cost of the cheapest domain wall
around the torus diverges in probability, its mean therefore diverges as well.

## Main results

* `FurtherNotions.ToricCode.sum_exp_neg_domainWallFreeEnergy`: the mean of the factor of a wall.
* `FurtherNotions.ToricCode.isDomainWallOrdered_iff`: order in probability is enough.

## See more

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, p. 24
-/

open Finset Filter Topology Checks.ToricThreshold
open scoped Classical

namespace FurtherNotions.ToricCode

variable {L : ℕ} [NeZero L] {p : ℝ}

/-- The factor `exp (-F)` of the cost `F` of a domain wall has mean one over the bonds. -/
theorem sum_exp_neg_domainWallFreeEnergy (h0 : 0 < p) (h1 : p < 1)
    (z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c *
      Real.exp (-ToricCode.domainWallFreeEnergy L p (ToricCode.bondSigns L c) z) = 1 := by
  obtain ⟨K, hK, hw⟩ := exists_bernoulliWeight_eq (L := L) h0 h1
  set ω := boltzmann (L := L) (ToricCode.nishimoriCoupling p) with hω
  have hpos := orbitWeight_pos (ω := ω) bonds ⊤ fun _ => Real.exp_pos _
  have hexp : ∀ c, Real.exp (-ToricCode.domainWallFreeEnergy L p (ToricCode.bondSigns L c) z) =
      orbitWeight ω bonds ⊤ (c + z) / orbitWeight ω bonds ⊤ c := fun c => by
    rw [ToricCode.domainWallFreeEnergy, ← bondSigns_add, randomBondPartition_eq,
      randomBondPartition_eq, neg_sub, Real.exp_sub, Real.exp_log (hpos _), Real.exp_log (hpos _)]
  have hN : (0 : ℝ) < #{x : ZMod L × ZMod L → ZMod 2 | x ∈ (⊤ : AddSubgroup _)} :=
    Nat.cast_pos.2 (card_pos.2 ⟨0, by simp⟩)
  have hsum := card_mul_sum (ω := ω) bonds ⊤
    (φ := fun c => orbitWeight ω bonds ⊤ (c + z) / orbitWeight ω bonds ⊤ c) fun x hx c => by
      rw [add_right_comm, orbitWeight_add _ _ _ hx, orbitWeight_add _ _ _ hx]
  have hone := card_mul_sum (ω := ω) bonds ⊤ (φ := 1) fun _ _ _ => rfl
  simp only [mul_div_cancel₀ _ (hpos _).ne', Pi.one_apply, mul_one] at hsum hone
  replace hsum := hsum.trans (Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ => rfl)
  rw [← sum_bernoulliWeight (ι := ZMod L × ZMod L × Fin 2) p]
  simp only [hexp, hw, mul_assoc, ← mul_sum]
  rw [mul_left_cancel₀ hN.ne' (hsum.trans hone.symm)]

/-- The mean cost of the cheapest domain wall is at least `M` times the probability that the cost is
greater than `M`, up to a constant. -/
theorem le_mean_cheapestDomainWall (h0 : 0 < p) (h1 : p < 1) (M : ℝ) :
    M * ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2
        with M < ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c),
        ToricCode.bernoulliWeight p c - 3 ≤
      ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c *
        ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c) := by
  set f := fun z c => Real.exp (-ToricCode.domainWallFreeEnergy L p (ToricCode.bondSigns L c) z)
    with hf
  set u := ToricCode.horizontalCycle L
  set v := ToricCode.verticalCycle L
  have h3 : ∑ c, ToricCode.bernoulliWeight p c * (f u c + f v c + f (u + v) c) = 3 := by
    simp only [mul_add, sum_add_distrib, hf, sum_exp_neg_domainWallFreeEnergy h0 h1]
    norm_num
  rw [← h3, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun c _ => ?_
  have hw := bernoulliWeight_nonneg h0.le h1.le c
  have hpos : ∀ z, 0 < f z c := fun z => Real.exp_pos _
  have hlow : ∀ z, -f z c ≤ ToricCode.domainWallFreeEnergy L p (ToricCode.bondSigns L c) z := by
    intro z
    have := Real.add_one_le_exp (-ToricCode.domainWallFreeEnergy L p (ToricCode.bondSigns L c) z)
    linarith
  split_ifs with hc
  · nlinarith [mul_nonneg hw (hpos u).le, mul_nonneg hw (hpos v).le,
      mul_nonneg hw (hpos (u + v)).le, mul_le_mul_of_nonneg_left hc.le hw]
  · rw [mul_zero, zero_sub, ← mul_neg]
    refine mul_le_mul_of_nonneg_left (le_min ?_ (le_min ?_ ?_)) hw
    · linarith [hlow u, hpos v, hpos (u + v)]
    · linarith [hlow v, hpos u, hpos (u + v)]
    · linarith [hlow (u + v), hpos u, hpos v]

/-- **Domain-wall order is order in probability**: where the cost of the cheapest domain wall around
the torus diverges in probability, its mean over the bonds diverges as well. -/
theorem isDomainWallOrdered_iff (h0 : 0 < p) (h1 : p < 1) :
    ToricCode.IsDomainWallOrdered p ↔
      ∀ M : ℝ, Tendsto (fun n : ℕ => ∑ c : ZMod (n + 2) × ZMod (n + 2) × Fin 2 → ZMod 2
        with M < ToricCode.cheapestDomainWall (n + 2) p (ToricCode.bondSigns (n + 2) c),
        ToricCode.bernoulliWeight p c) atTop (𝓝 1) := by
  refine ⟨fun h M => (h.2 ⟨h0, h1⟩ M).2, fun h => ⟨⟨h0.le, h1.le⟩, fun _ M => ⟨?_, h M⟩⟩⟩
  filter_upwards [(h (2 * (|M| + 4))).eventually
    (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
  have := le_mean_cheapestDomainWall (L := n + 2) h0 h1 (2 * (|M| + 4))
  have := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ 2 * (|M| + 4) by positivity)
  linarith [le_abs_self M]

end FurtherNotions.ToricCode
