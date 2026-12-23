/-
Thickenings of finite sets of sites and pair sums of bounds of thickened terms.
-/
import Canon.Lemmas.LatticeDynamics.FiniteRange

/-!
# Thickened terms

The sites within distance `n` of a finite set `Y` form its thickening.  When bounds `w Y` of sets
have pair sums decaying exponentially with the distance, and `g n` decays fast, the numbers
`w Y * g n` put on the thickenings have pair sums bounded by an exponential of half the distance
and a tail of `g` beyond a quarter of it.

* `FurtherTheorems.SpectralFlow.thicken`: the thickening.
* `FurtherTheorems.SpectralFlow.sum_thicken_le`: pair sums of the thickenings of one radius.
* `FurtherTheorems.SpectralFlow.sum_thicken_pair_le`: pair sums over all radii.
-/

open Finset Real LatticeDynamics

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

/-- The sites within distance `n` of the finite set `Y`. -/
def thicken (Y : Finset V) (n : ℕ) : Finset V := Y.biUnion fun y => G.ball y n

/-- A site is in the thickening when it is within the radius of a site of the set. -/
theorem mem_thicken {Y : Finset V} {n : ℕ} {z : V} :
    z ∈ thicken G Y n ↔ ∃ y ∈ Y, G.dist y z ≤ n := by
  simp [thicken, G.mem_ball]

/-- The thickening grows with the radius. -/
theorem thicken_mono (Y : Finset V) : Monotone (thicken G Y) := fun _ _ h _ hz => by
  obtain ⟨y, hy, hyz⟩ := (mem_thicken G).1 hz
  exact (mem_thicken G).2 ⟨y, hy, hyz.trans h⟩

/-- The thickening contains the set. -/
theorem subset_thicken (Y : Finset V) (n : ℕ) : Y ⊆ thicken G Y n := fun y hy =>
  (mem_thicken G).2 ⟨y, hy, (G.dist_self y).trans_le n.zero_le⟩

/-- Two sites are within `n` of a set only if the set contains sites within `n` of them. -/
theorem sum_thicken_le {w : Finset V → ℝ} (hw : ∀ Y, 0 ≤ w Y) (n : ℕ) (x y : V)
    (T : Finset (Finset V)) (hT : ∀ Y ∈ T, x ∈ thicken G Y n ∧ y ∈ thicken G Y n) :
    ∑ Y ∈ T, w Y ≤ ∑ x' ∈ G.ball x n, ∑ y' ∈ G.ball y n,
      ∑ Y ∈ T.filter (fun Y => x' ∈ Y ∧ y' ∈ Y), w Y := by
  have h0 : ∀ (x' y' : V) (Y : Finset V), 0 ≤ if x' ∈ Y ∧ y' ∈ Y then w Y else 0 :=
    fun x' y' Y => by split_ifs <;> [exact hw Y; exact le_rfl]
  simp_rw [sum_filter]
  calc ∑ Y ∈ T, w Y ≤ ∑ Y ∈ T, ∑ x' ∈ G.ball x n, ∑ y' ∈ G.ball y n,
        (if x' ∈ Y ∧ y' ∈ Y then w Y else 0) := by
        refine sum_le_sum fun Y hY => ?_
        obtain ⟨x', hx', hxx'⟩ := (mem_thicken G).1 (hT Y hY).1
        obtain ⟨y', hy', hyy'⟩ := (mem_thicken G).1 (hT Y hY).2
        rw [G.dist_comm] at hxx' hyy'
        calc w Y = if x' ∈ Y ∧ y' ∈ Y then w Y else 0 := (if_pos ⟨hx', hy'⟩).symm
          _ ≤ ∑ y' ∈ G.ball y n, if x' ∈ Y ∧ y' ∈ Y then w Y else 0 :=
            single_le_sum (f := fun y' => if x' ∈ Y ∧ y' ∈ Y then w Y else 0)
              (fun y' _ => h0 x' y' Y) ((G.mem_ball _ _ _).2 hyy')
          _ ≤ _ := single_le_sum
              (f := fun x' => ∑ y' ∈ G.ball y n, if x' ∈ Y ∧ y' ∈ Y then w Y else 0)
              (fun x' _ => sum_nonneg fun y' _ => h0 x' y' Y) ((G.mem_ball _ _ _).2 hxx')
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun x' _ => sum_comm

/-- **Pair sums of thickened bounds.** If the sets through two sites have bounds of total at most
`K exp (-κ d)`, then the bounds times `g n`, put on the thickenings, have pair sums at most a
multiple of `exp (-κ d / 2)` and of the tail of `g` beyond `d / 4`. -/
theorem sum_thicken_pair_le {w : Finset V → ℝ} (hw : ∀ Y, 0 ≤ w Y) {K κ : ℝ} (hK : 0 ≤ K)
    (hκ : 0 ≤ κ) (hpair : ∀ (x y : V) (T : Finset (Finset V)), (∀ Y ∈ T, x ∈ Y ∧ y ∈ Y) →
      ∑ Y ∈ T, w Y ≤ K * exp (-(κ * G.dist x y)))
    {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hsum : Summable fun n : ℕ => g n * (1 + n : ℝ) ^ (2 * G.dim))
    (x y : V) (T : Finset (Finset V × ℕ))
    (hT : ∀ q ∈ T, x ∈ thicken G q.1 q.2 ∧ y ∈ thicken G q.1 q.2) :
    ∑ q ∈ T, w q.1 * g q.2 ≤ K * G.growth ^ 2 *
      (exp (-(κ / 2 * G.dist x y)) * ∑' n : ℕ, g n * (1 + n : ℝ) ^ (2 * G.dim) +
        ∑' n : ℕ, if G.dist x y < 4 * n then g n * (1 + n : ℝ) ^ (2 * G.dim) else 0) := by
  set p : ℕ → ℝ := fun n => g n * (1 + n : ℝ) ^ (2 * G.dim) with hp
  have hp0 : ∀ n, 0 ≤ p n := fun n => mul_nonneg (hg n) (by positivity)
  set e : ℝ := exp (-(κ / 2 * G.dist x y)) with he
  have htail : Summable fun n : ℕ => if G.dist x y < 4 * n then p n else 0 :=
    hsum.of_nonneg_of_le (fun n => by split_ifs <;> [exact hp0 n; exact le_rfl])
      fun n => by split_ifs <;> [exact le_rfl; exact hp0 n]
  have hcard : ∀ z n, ((G.ball z n).card : ℝ) ≤ G.growth * (1 + n : ℝ) ^ G.dim := G.card_ball_le
  have hlayer : ∀ n, ∀ S : Finset (Finset V),
      (∀ Y ∈ S, x ∈ thicken G Y n ∧ y ∈ thicken G Y n) → (∑ Y ∈ S, w Y) * g n ≤
        K * G.growth ^ 2 * (e * p n + if G.dist x y < 4 * n then p n else 0) := by
    intro n S hS
    set D : ℝ := e + if G.dist x y < 4 * n then 1 else 0 with hD
    have hD0 : 0 ≤ D := add_nonneg (exp_pos _).le (by split_ifs <;> norm_num)
    have hterm : ∀ x' ∈ G.ball x n, ∀ y' ∈ G.ball y n,
        ∑ Y ∈ S.filter (fun Y => x' ∈ Y ∧ y' ∈ Y), w Y ≤ K * D := fun x' hx' y' hy' => by
      refine (hpair x' y' _ fun Y hY => (Finset.mem_filter.1 hY).2).trans
        (mul_le_mul_of_nonneg_left ?_ hK)
      by_cases h : G.dist x y < 4 * n
      · rw [hD, if_pos h]
        exact le_add_of_nonneg_of_le (exp_pos _).le
          (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ (Nat.cast_nonneg _))))
      · rw [hD, if_neg h, add_zero, he, exp_le_exp]
        have h1 := (G.mem_ball _ _ _).1 hx'
        have h2 := (G.mem_ball _ _ _).1 hy'
        have h3 := G.dist_triangle x y x'
        have h4 := G.dist_triangle x' y y'
        have h5 := G.dist_comm y y'
        have h6 : (G.dist x y : ℝ) ≤ 2 * G.dist x' y' := by
          exact_mod_cast (by omega : G.dist x y ≤ 2 * G.dist x' y')
        nlinarith
    calc (∑ Y ∈ S, w Y) * g n
        ≤ (∑ _x' ∈ G.ball x n, ∑ _y' ∈ G.ball y n, K * D) * g n :=
          mul_le_mul_of_nonneg_right ((sum_thicken_le G hw n x y S hS).trans
            (sum_le_sum fun x' hx' => sum_le_sum fun y' hy' => hterm x' hx' y' hy')) (hg n)
      _ = (G.ball x n).card * (G.ball y n).card * (K * D * g n) := by
          simp only [sum_const, nsmul_eq_mul]; ring
      _ ≤ (G.growth * (1 + n : ℝ) ^ G.dim) * (G.growth * (1 + n : ℝ) ^ G.dim) * (K * D * g n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hcard x n) (hcard y n) (Nat.cast_nonneg _)
            (mul_nonneg G.growth_nonneg (by positivity))) (mul_nonneg (mul_nonneg hK hD0) (hg n))
      _ = K * G.growth ^ 2 * (D * p n) := by simp only [hp]; ring
      _ = _ := by rw [hD, add_mul, ite_mul, one_mul, zero_mul]
  calc ∑ q ∈ T, w q.1 * g q.2
      = ∑ n ∈ T.image Prod.snd,
          (∑ Y ∈ (T.filter fun q => q.2 = n).image Prod.fst, w Y) * g n := by
        rw [← sum_fiberwise_of_maps_to fun q hq => mem_image_of_mem Prod.snd hq]
        refine sum_congr rfl fun n _ => ?_
        rw [sum_image fun a ha b hb hab => Prod.ext hab
          ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm), sum_mul]
        exact sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]
    _ ≤ ∑ n ∈ T.image Prod.snd,
          K * G.growth ^ 2 * (e * p n + if G.dist x y < 4 * n then p n else 0) := by
        refine sum_le_sum fun n _ => hlayer n _ fun Y hY => ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hY
        obtain ⟨hqT, rfl⟩ := Finset.mem_filter.1 hq
        exact hT q hqT
    _ = K * G.growth ^ 2 * (e * ∑ n ∈ T.image Prod.snd, p n +
          ∑ n ∈ T.image Prod.snd, if G.dist x y < 4 * n then p n else 0) := by
        rw [← mul_sum, sum_add_distrib, mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ fun n _ => hp0 n) (exp_pos _).le)
          (htail.sum_le_tsum _ fun n _ => ?_)) (by positivity)
        split_ifs <;> [exact hp0 n; exact le_rfl]

end FurtherTheorems.SpectralFlow
