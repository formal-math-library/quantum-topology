/-
The numbers of factorisations that belong to spheres with one or two special points.
-/
import Canon.Lemmas.GromovWitten.ELSV.RecursionNumbers
import Canon.Lemmas.TopologicalVertex.OneLeg.Unstable

/-!
# The ELSV formula for spheres with one or two points

The formula of Ekedahl, Lando, Shapiro and Vainshtein has an integral over the moduli space of
stable curves of genus `g` with `n` points.  For a sphere with one point the integral is replaced by
`1 / w ^ 2`, and for two points by `1 / (w + k)`.

## Main results

* `GromovWitten.coeff_cumulant_factorizationSeries_one`: one cycle.
* `GromovWitten.coeff_cumulant_factorizationSeries_two`: two cycles.
-/

noncomputable section

open Finset Filter Homfly.TorusKnot TopologicalRecursion.Local TopologicalVertex
open TopologicalVertex.OneLeg
open scoped Topology Nat

namespace GromovWitten

/-- The connected parts for large framing give those of the series of factorisations. -/
theorem coeff_cumulant_factorizationSeries_of_tendsto {g : ℕ} {m : ℕ+} {K : List ℕ+} {d : ℕ}
    (hd : (m : ℕ) + (K.map PNat.val).sum = d) {L : ℂ}
    (h : Tendsto (fun s : ℂ => s ^ (2 * (g : ℤ) - 1 + K.length + d) *
      expansionCoeff s⁻¹ 1 0 g (m : ℕ) K) (𝓝[≠] 0) (𝓝 L)) :
    (cumulant factorizationSeries m K).coeff (2 * (g : ℤ) - 1 + K.length + d) = (-1) ^ d * L := by
  obtain ⟨Q, hQ, hQ0⟩ := exists_coeff_evalScaled_cumulant m K hd (2 * (g : ℤ) - 1 + K.length)
  have h1 : Q.eval 0 = L := tendsto_nhds_unique
    ((Q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds) (h.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
      rw [expansionCoeff_eq_coeff_cumulant, hQ _ (inv_ne_zero hs), inv_inv, inv_zpow,
        mul_inv_cancel_left₀ (zpow_ne_zero _ hs)]))
  rw [← h1, hQ0, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- **One cycle.** -/
theorem coeff_cumulant_factorizationSeries_one (m : ℕ+) :
    (cumulant factorizationSeries m []).coeff ((m : ℕ) - 1 : ℤ) =
      ((m : ℕ) : ℂ) ^ (m : ℕ) / ((m : ℕ) - 1)! / ((m : ℕ) : ℂ) ^ 2 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero m.ne_zero
  have hm : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have key := coeff_cumulant_factorizationSeries_of_tendsto (g := 0) (m := m) (K := []) (d := m)
    (by simp) (L := -((-((m : ℕ) : ℂ)) ^ ((m : ℕ) - 1) / (((m : ℕ) - 1)! : ℂ)) / ((m : ℕ) : ℂ)) ?_
  · rw [show 2 * ((0 : ℕ) : ℤ) - 1 + ([] : List ℕ+).length + (m : ℕ) = (m : ℕ) - 1 by simp; ring]
      at key
    have h1 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    have h2 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    rw [key, hk, Nat.succ_sub_one, neg_pow ((k.succ : ℕ) : ℂ), Nat.cast_succ, pow_succ, pow_succ]
    field_simp
    linear_combination h1
  · refine ((tendsto_pow_mul_discCoeff_inv m).neg.div_const ((m : ℕ) : ℂ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    have h1 := coeff_connectedCorrelator_framedLeg_eq (inv_ne_zero hs) 0 fun _ : Fin 1 => m
    have h2 := coeff_connectedCorrelator_framedLeg_disc (inv_ne_zero hs) fun _ : Fin 1 => m
    rw [show 2 * ((0 : ℕ) : ℤ) - 2 + (0 + 1 : ℕ) = -1 by norm_num, h2] at h1
    rw [show 2 * ((0 : ℕ) : ℤ) - 1 + ([] : List ℕ+).length + (m : ℕ) = ((m : ℕ) - 1 : ℕ) by
      simp; omega, zpow_natCast]
    refine Eq.trans ?_ (congrArg (s ^ _ * ·) h1)
    ring

/-- **Two cycles.** -/
theorem coeff_cumulant_factorizationSeries_two (m k : ℕ+) :
    (cumulant factorizationSeries m [k]).coeff ((m : ℕ) + (k : ℕ) : ℤ) =
      ((m : ℕ) : ℂ) ^ (m : ℕ) / ((m : ℕ) - 1)! * (((k : ℕ) : ℂ) ^ (k : ℕ) / ((k : ℕ) - 1)!) /
        (((m : ℕ) : ℂ) + ((k : ℕ) : ℂ)) := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero m.ne_zero
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero k.ne_zero
  have key := coeff_cumulant_factorizationSeries_of_tendsto (g := 0) (m := m) (K := [k])
    (d := m + k) (by simp) (L := ((m : ℕ) : ℂ) * ((k : ℕ) : ℂ) *
      ((-((m : ℕ) : ℂ)) ^ ((m : ℕ) - 1) / (((m : ℕ) - 1)! : ℂ)) *
      ((-((k : ℕ) : ℂ)) ^ ((k : ℕ) - 1) / (((k : ℕ) - 1)! : ℂ)) /
        (((m : ℕ) : ℂ) + ((k : ℕ) : ℂ))) ?_
  · rw [show 2 * ((0 : ℕ) : ℤ) - 1 + [k].length + ((m : ℕ) + (k : ℕ) : ℕ) =
      (m : ℕ) + (k : ℕ) by simp] at key
    have h1 : (-1 : ℂ) ^ (p.succ + q.succ) * ((-1) ^ p * (-1) ^ q) = 1 := by
      rw [← pow_add, ← pow_add, show p.succ + q.succ + (p + q) = 2 * (p + q + 1) by omega, pow_mul]
      simp
    rw [key, hp, hq, Nat.succ_sub_one, Nat.succ_sub_one, neg_pow ((p.succ : ℕ) : ℂ),
      neg_pow ((q.succ : ℕ) : ℂ), pow_succ ((p.succ : ℕ) : ℂ), pow_succ ((q.succ : ℕ) : ℂ)]
    linear_combination ((p.succ : ℕ) : ℂ) * ((q.succ : ℕ) : ℂ) * (((p.succ : ℕ) : ℂ) ^ p / p !) *
      (((q.succ : ℕ) : ℂ) ^ q / q !) / (((p.succ : ℕ) : ℂ) + ((q.succ : ℕ) : ℂ)) * h1
  · have h0 : Tendsto (fun s : ℂ => 1 - s) (𝓝[≠] 0) (𝓝 (1 - 0)) :=
      ((by fun_prop : Continuous fun s : ℂ => 1 - s).tendsto 0).mono_left nhdsWithin_le_nhds
    have h := (((h0.mul_const (((m : ℕ) : ℂ) * ((k : ℕ) : ℂ))).mul
      (tendsto_pow_mul_discCoeff_inv m)).mul (tendsto_pow_mul_discCoeff_inv k)).div_const
        (((m : ℕ) : ℂ) + ((k : ℕ) : ℂ))
    rw [sub_zero, one_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds zero_ne_one)] with s (hs : s ≠ 0) hs1
    have hs1' : s⁻¹ ≠ 1 := fun h => hs1 (inv_eq_one.1 h)
    obtain ⟨σ, hσ⟩ := exists_framedDeck (inv_ne_zero hs) hs1'
    have h1 := coeff_connectedCorrelator_framedLeg_eq (inv_ne_zero hs) 0 ![m, k]
    have h2 := coeff_connectedCorrelator_framedLeg_annulus (inv_ne_zero hs) hs1'
      (σ := fun _ => σ) hσ ![m, k]
    rw [show 2 * ((0 : ℕ) : ℤ) - 2 + (1 + 1 : ℕ) = 0 by norm_num, h2] at h1
    rw [show 2 * ((0 : ℕ) : ℤ) - 1 + [k].length + ((m : ℕ) + (k : ℕ) : ℕ) =
      ((m : ℕ) - 1 + ((k : ℕ) - 1) + 2 : ℕ) by simp; omega, zpow_natCast]
    refine Eq.trans ?_ (congrArg (s ^ _ * ·) h1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_add]
    field_simp

end GromovWitten
