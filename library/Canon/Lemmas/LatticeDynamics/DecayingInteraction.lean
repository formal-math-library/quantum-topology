/-
Interactions decaying with the radii of their supports, with explicit constants.
-/
import Canon.Lemmas.LatticeDynamics.QuasiLocal

/-!
# Decay weights with constants depending only on the growth of balls

For balls of at most `growth * (1 + n) ^ dim` sites the weights `exp (-α d) / (1 + d) ^ p` are
summable and closed under convolution, and terms with radially decaying bounds have pair sums
dominated by them.  The constants are explicit functions of the growth and the degrees, so they are
uniform in families of geometries with a common growth.

* `LatticeDynamics.sum_decayWeight_mul_le`: the convolution bound.
* `LatticeDynamics.pairSum_le_decayWeight`: the pair sums of radially decaying terms.
* `LatticeDynamics.sum_decayWeight_ball_le`: the weights between a ball and far sites.
-/

open Real Finset

namespace LatticeDynamics

variable {V : Type*} (G : SiteGeometry V)

/-- The weight `exp (-α d) / (1 + d) ^ p`. -/
noncomputable def decayWeight (α : ℝ) (p : ℕ) (x y : V) : ℝ :=
  exp (-(α * G.dist x y)) / (1 + G.dist x y : ℝ) ^ p

/-- The weight is nonnegative. -/
theorem decayWeight_nonneg (α : ℝ) (p : ℕ) (x y : V) : 0 ≤ decayWeight G α p x y := by
  unfold decayWeight; positivity

/-- The weight at equal sites is one. -/
theorem decayWeight_self (α : ℝ) (p : ℕ) (x : V) : decayWeight G α p x x = 1 := by
  simp [decayWeight, G.dist_self]

/-- The convolution constant of the weights of degree `p`. -/
noncomputable def convConst (growth : ℝ) (p : ℕ) : ℝ :=
  2 ^ (p + 1) * (growth * inverseSquareSum) + 1

/-- The convolution constant is positive. -/
theorem convConst_pos {growth : ℝ} (hg : 0 ≤ growth) (p : ℕ) : 0 < convConst growth p := by
  have := inverseSquareSum_nonneg
  unfold convConst; positivity

/-- Inverse powers of the distance above the dimension sum to at most the growth times the sum of
the inverse squares. -/
theorem sum_inv_one_add_dist_pow_le {p : ℕ} (hp : G.dim + 2 ≤ p) (x : V) (s : Finset V) :
    ∑ z ∈ s, ((1 + G.dist x z : ℝ) ^ p)⁻¹ ≤ G.growth * inverseSquareSum := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem (G.dist x) hz)]
  calc ∑ n ∈ s.image (G.dist x), ∑ z ∈ s.filter (G.dist x · = n), ((1 + G.dist x z : ℝ) ^ p)⁻¹
      ≤ ∑ n ∈ s.image (G.dist x), G.growth * ((1 + n : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun n _ => ?_
        rw [sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2], sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right
          (G.card_le x n _ fun z hz => (Finset.mem_filter.1 hz).2.le) (by positivity)).trans ?_
        rw [mul_assoc, ← div_eq_mul_inv, ← one_div]
        refine mul_le_mul_of_nonneg_left ?_ G.growth_nonneg
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by simp) hp
    _ ≤ G.growth * inverseSquareSum := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_le _) G.growth_nonneg

/-- The weights are closed under convolution. -/
theorem sum_decayWeight_mul_le {α : ℝ} (hα : 0 ≤ α) {p : ℕ} (hp : G.dim + 2 ≤ p) (x y : V)
    (W : Finset V) :
    ∑ z ∈ W, decayWeight G α p x z * decayWeight G α p z y
      ≤ convConst G.growth p * decayWeight G α p x y := by
  have hF := decayWeight_nonneg G α p x y
  calc ∑ z ∈ W, decayWeight G α p x z * decayWeight G α p z y
      ≤ ∑ z ∈ W, 2 ^ p * decayWeight G α p x y *
          (((1 + G.dist x z : ℝ) ^ p)⁻¹ + ((1 + G.dist y z : ℝ) ^ p)⁻¹) := by
        refine sum_le_sum fun z _ => ?_
        simp only [decayWeight, G.dist_comm y z]
        set a : ℝ := (G.dist x z : ℝ) with ha
        set b : ℝ := (G.dist z y : ℝ) with hb
        set D : ℝ := (G.dist x y : ℝ) with hD
        have hab : D ≤ a + b := by rw [ha, hb, hD]; exact_mod_cast G.dist_triangle x y z
        have ha0 : 0 ≤ a := Nat.cast_nonneg _
        have hb0 : 0 ≤ b := Nat.cast_nonneg _
        have hD0 : 0 ≤ D := Nat.cast_nonneg _
        have hexp : exp (-(α * a)) * exp (-(α * b)) ≤ exp (-(α * D)) := by
          rw [← exp_add, exp_le_exp]; nlinarith
        have hkey : (1 + D) ^ p ≤ 2 ^ p * ((1 + a) ^ p + (1 + b) ^ p) := by
          refine (pow_le_pow_left₀ (by linarith)
            (by linarith : 1 + D ≤ (1 + a) + (1 + b)) p).trans ?_
          refine (add_pow_le (by linarith) (by linarith) p).trans ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le p 1))
            (by positivity)
        rw [inv_add_inv (by positivity) (by positivity), div_mul_div_comm, ← mul_div_assoc,
          mul_div_assoc' _ _ ((1 + D) ^ p), div_mul_eq_mul_div, div_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul hexp hkey (by positivity) (exp_pos _).le
        nlinarith [mul_le_mul_of_nonneg_left this
          (by positivity : (0 : ℝ) ≤ (1 + a) ^ p * (1 + b) ^ p)]
    _ ≤ 2 ^ p * decayWeight G α p x y * (G.growth * inverseSquareSum
          + G.growth * inverseSquareSum) := by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (sum_inv_one_add_dist_pow_le G hp x W)
          (sum_inv_one_add_dist_pow_le G hp y W)) (by positivity)
    _ ≤ _ := by rw [convConst, pow_succ]; nlinarith

/-- Terms with radially decaying bounds, at most `Q` for each centre and radius, have pair sums
dominated by a decay weight. -/
theorem pairSum_le_decayWeight [DecidableEq V] {α : ℝ} (hα : 0 ≤ α) (p : ℕ) {Q : ℕ} {ι : Type*}
    [Fintype ι] {S : ι → Finset V} {anchor : ι → V} {rad : ι → ℕ} {b : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hS : ∀ i, S i ⊆ G.ball (anchor i) (rad i))
    (hQ : ∀ x n, (univ.filter fun i => anchor i = x ∧ rad i = n).card ≤ Q)
    (hb : ∀ i, b i ≤ M * exp (-(2 * α * rad i)) / (1 + rad i : ℝ) ^ (p + G.dim + 2)) (x y : V) :
    ∑ i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), b i
      ≤ Q * G.growth * 2 ^ p * inverseSquareSum * M * decayWeight G α p x y := by
  have hg := G.growth_nonneg
  set s := univ.filter (fun i => x ∈ S i ∧ y ∈ S i)
  set D : ℝ := (G.dist x y : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hw := decayWeight_nonneg G α p x y
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image rad) (g := rad)
    fun i hi => mem_image_of_mem rad hi]
  calc ∑ n ∈ s.image rad, ∑ i ∈ s.filter (fun i => rad i = n), b i
      ≤ ∑ n ∈ s.image rad, Q * G.growth * 2 ^ p * M * decayWeight G α p x y *
          ((1 + n : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨i₀, hi₀, rfl⟩ := mem_image.1 hn
        have h2 := (Finset.mem_filter.1 hi₀).2
        have hdist : G.dist x y ≤ 2 * rad i₀ := by
          have h3 := (G.mem_ball _ _ _).1 (hS i₀ h2.1)
          have h4 := (G.mem_ball _ _ _).1 (hS i₀ h2.2)
          have h5 := G.dist_triangle x y (anchor i₀)
          rw [G.dist_comm x (anchor i₀)] at h5
          omega
        set r : ℝ := (rad i₀ : ℝ) with hr
        have hDr : D ≤ 2 * r := by simp only [D, hr]; exact_mod_cast hdist
        have hcard : ((s.filter fun i => rad i = rad i₀).card : ℝ)
            ≤ Q * (G.growth * (1 + r) ^ G.dim) := by
          refine le_trans (Nat.cast_le.2 (card_le_mul_card_image_of_maps_to (f := anchor)
            (t := G.ball x (rad i₀)) (fun i hi => ?_) Q fun z _ =>
              (card_le_card fun i hi => ?_).trans (hQ z (rad i₀)))) ?_
          · simp only [s, Finset.mem_filter] at hi
            rw [G.mem_ball, G.dist_comm, ← hi.2]
            exact (G.mem_ball _ _ _).1 (hS i hi.1.2.1)
          · simp only [s, Finset.mem_filter] at hi
            simp [hi.2, hi.1.2]
          · push_cast
            exact mul_le_mul_of_nonneg_left (G.card_ball_le x _) (Nat.cast_nonneg Q)
        have hterm : ∀ i ∈ s.filter (fun i => rad i = rad i₀),
            b i ≤ M * exp (-(2 * α * r)) / (1 + r) ^ (p + G.dim + 2) := fun i hi => by
          have := hb i
          rwa [(Finset.mem_filter.1 hi).2] at this
        refine (sum_le_sum hterm).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have hr0 : 0 ≤ r := Nat.cast_nonneg _
        refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
        have he : exp (-(2 * α * r)) ≤ exp (-(α * D)) := exp_le_exp.2 (by nlinarith)
        have hp : (1 + D) ^ p ≤ 2 ^ p * (1 + r) ^ p := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) p
        rw [decayWeight, pow_add, pow_add]
        calc (Q : ℝ) * (G.growth * (1 + r) ^ G.dim) *
              (M * exp (-(2 * α * r)) / ((1 + r) ^ p * (1 + r) ^ G.dim * (1 + r) ^ 2))
            = Q * G.growth * M * exp (-(2 * α * r)) / (1 + r) ^ p * ((1 + r) ^ 2)⁻¹ := by
              field_simp
          _ ≤ Q * G.growth * M * exp (-(α * D)) * (2 ^ p / (1 + D) ^ p) * ((1 + r) ^ 2)⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
              calc Q * G.growth * M * exp (-(2 * α * r)) * (1 + D) ^ p
                  ≤ Q * G.growth * M * exp (-(α * D)) * (2 ^ p * (1 + r) ^ p) := by gcongr
                _ = _ := by ring
          _ = _ := by simp only [D]; ring
    _ ≤ Q * G.growth * 2 ^ p * M * decayWeight G α p x y * inverseSquareSum := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_inv_one_add_sq_le _) (by positivity)
    _ = _ := by ring

/-- The weights of degree `dim + 2 + (j + dim)` between a ball of radius `n ≤ m / 2` and sites at
distance more than `m` from its centre sum to `O ((1 + m) ^ -j)`. -/
theorem sum_decayWeight_ball_le {α : ℝ} (hα : 0 ≤ α) (j : ℕ) {x : V} {n m : ℕ} {X Y : Finset V}
    (hX : X ⊆ G.ball x n) (hn : 2 * n ≤ m) (hY : ∀ y ∈ Y, m < G.dist x y) :
    ∑ z ∈ X, ∑ y ∈ Y, decayWeight G α (G.dim + 2 + (j + G.dim)) z y
      ≤ G.growth ^ 2 * inverseSquareSum * 2 ^ (j + G.dim) * exp (-(α * (m : ℝ) / 2))
          / (1 + m : ℝ) ^ j := by
  have hg := G.growth_nonneg
  have hI := inverseSquareSum_nonneg
  set q := j + G.dim with hq
  have hterm : ∀ z ∈ X, ∀ y ∈ Y, decayWeight G α (G.dim + 2 + q) z y
      ≤ exp (-(α * (m : ℝ) / 2)) * 2 ^ q / (1 + m : ℝ) ^ q *
          ((1 + G.dist z y : ℝ) ^ (G.dim + 2))⁻¹ := fun z hz y hy => by
    have h1 := G.dist_triangle x y z
    have h2 := (G.mem_ball _ _ _).1 (hX hz)
    have h3 : m ≤ 2 * G.dist z y := by have := hY y hy; omega
    have h4 : (m : ℝ) ≤ 2 * G.dist z y := by exact_mod_cast h3
    have h5 : (1 + m : ℝ) ^ q ≤ 2 ^ q * (1 + G.dist z y : ℝ) ^ q := by
      rw [← mul_pow]; gcongr; linarith
    have h6 : exp (-(α * G.dist z y)) ≤ exp (-(α * (m : ℝ) / 2)) :=
      exp_le_exp.2 (by nlinarith)
    rw [decayWeight, pow_add, div_mul_eq_div_div, ← div_eq_mul_inv, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc exp (-(α * G.dist z y)) * (1 + m : ℝ) ^ q
        ≤ exp (-(α * (m : ℝ) / 2)) * (2 ^ q * (1 + G.dist z y : ℝ) ^ q) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum fun z hz => (sum_le_sum (hterm z hz)).trans (le_of_eq (mul_sum ..).symm)).trans
    ?_
  refine (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (sum_inv_one_add_dist_pow_le G le_rfl z Y) (by positivity)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : (X.card : ℝ) ≤ G.growth * (1 + m : ℝ) ^ G.dim := by
    refine ((Nat.cast_le.2 (card_le_card hX)).trans (G.card_ball_le x n)).trans ?_
    have : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
    gcongr
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine le_of_eq ?_
  rw [hq, pow_add (1 + m : ℝ) j G.dim]
  field_simp

end LatticeDynamics
