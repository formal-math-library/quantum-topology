/-
Averaged evolutions with the Hamiltonian restricted to balls.
-/
import Canon.Lemmas.LatticeDynamics.CommutingNet

/-!
# Averaged evolutions in balls

For a finite-range Hamiltonian the averaged evolution of a local element by the terms inside the
ball of radius `n` approximates the one by all terms up to any power of `1 / n`, with constants
uniform in the geometry.

* `LatticeDynamics.ballTerms`: the terms inside a ball.
* `LatticeDynamics.ballSmearing`: the averaged evolution by these terms.
* `LatticeDynamics.exists_norm_ballSmearing_sub_le`: the approximation.
-/

open Finset Real MeasureTheory

namespace LatticeDynamics

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A] (G : SiteGeometry V)
  {ι : Type*} [Fintype ι]

/-- The terms supported in a ball. -/
noncomputable def ballTerms (S : ι → Finset V) (x : V) (n : ℕ) : Finset ι :=
  univ.filter fun i => S i ⊆ G.ball x n

/-- A term is in a ball exactly when its support is. -/
theorem mem_ballTerms {S : ι → Finset V} {x : V} {n : ℕ} {i : ι} :
    i ∈ ballTerms G S x n ↔ S i ⊆ G.ball x n := by simp [ballTerms]

/-- The terms of a ball increase with the radius. -/
theorem ballTerms_mono (S : ι → Finset V) (x : V) : Monotone (ballTerms G S x) := fun _ _ h _ hi =>
  (mem_ballTerms G).2 (((mem_ballTerms G).1 hi).trans (G.ball_mono x h))

/-- Few terms are added to a ball when its radius grows by one. -/
theorem card_ballTerms_sdiff_le [DecidableEq ι] {S : ι → Finset V} {anchor : ι → V} {R Q : ℕ}
    (hS : ∀ i, S i ⊆ G.ball (anchor i) R)
    (hQ : ∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) (x : V) (n : ℕ) :
    ((ballTerms G S x (n + 1) \ ballTerms G S x n).card : ℝ) ≤
      Q * (G.growth * (1 + (n + 1 + R : ℕ) : ℝ) ^ G.dim) := by
  have h : (ballTerms G S x (n + 1) \ ballTerms G S x n).card ≤
      Q * (G.ball x (n + 1 + R)).card := by
    refine card_le_mul_card_image_of_maps_to (f := anchor) (fun i hi => ?_) Q fun z _ =>
      (card_le_card fun i hi => ?_).trans (hQ z)
    · simp only [Finset.mem_sdiff, mem_ballTerms] at hi
      obtain ⟨y, hy⟩ : (S i).Nonempty := by
        rw [nonempty_iff_ne_empty]
        exact fun h0 => hi.2 (by simp [h0])
      have h1 := (G.mem_ball _ _ _).1 (hi.1 hy)
      have h2 := (G.mem_ball _ _ _).1 (hS i hy)
      have h3 := G.dist_triangle x (anchor i) y
      rw [G.mem_ball]
      rw [G.dist_comm y] at h3
      omega
    · simpa using (Finset.mem_filter.1 hi).2
  refine (Nat.cast_le.2 h).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (by simpa using G.card_ball_le x (n + 1 + R)) (Nat.cast_nonneg Q)

/-- The averaged evolution of an element by the terms inside a ball. -/
noncomputable def ballSmearing (W : ℝ → ℝ) (S : ι → Finset V) (h : ι → A) (x : V) (n : ℕ) (a : A) :
    A :=
  smearedEvolution W (∑ i ∈ ballTerms G S x n, h i) a

/-- The averaged evolution by the terms of a ball is supported in it. -/
theorem ballSmearing_mem {P : Finset V → StarSubalgebra ℂ A} (hP : IsCommutingNet P) {W : ℝ → ℝ}
    (hW : Integrable W) {S : ι → Finset V} {h : ι → A} (hmem : ∀ i, h i ∈ P (S i))
    (hsa : ∀ i, IsSelfAdjoint (h i)) {x : V} {n : ℕ} {a : A} (ha : a ∈ P (G.ball x n)) :
    ballSmearing G W S h x n a ∈ P (G.ball x n) := by
  have hS : IsClosed (P (G.ball x n) : Set A) := hP.isClosed _
  set p : Submodule ℂ A := (P (G.ball x n)).toSubalgebra.toSubmodule
  have : IsClosed (p : Set A) := hS
  let q : A →L[ℂ] A ⧸ p := ⟨p.mkQ, p.continuous_mkQ⟩
  have hH : IsSelfAdjoint (∑ i ∈ ballTerms G S x n, h i) := by
    simp [isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  have hq : q (ballSmearing G W S h x n a) = 0 := by
    rw [ballSmearing, smearedEvolution, ← q.integral_comp_comm (integrable_heisenberg hW hH a)]
    refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
    exact (Submodule.Quotient.mk_eq_zero p).2 (by
      rw [← Complex.coe_smul]
      exact p.smul_mem _ (heisenberg_mem hS
        (hP.sum_mem' (fun i _ => hmem i) fun i hi => (mem_ballTerms G).1 hi) ha t))
  exact (Submodule.Quotient.mk_eq_zero p).1 hq

/-- A quantity bounded by two and by a time times an exponential decays like every power of the
radius at a polynomial cost in time. -/
theorem le_polynomial_of_le_exp {v : ℝ} (hv : 0 ≤ v) (k n : ℕ) (t x c : ℝ) (hc : 1 ≤ c)
    (h2 : x ≤ 2 * c) (hexp : x ≤ c * |t| * exp (v * |t| - n)) :
    x ≤ c * (2 * (1 + 2 * v) ^ k + exp 1 * 2 ^ k * k.factorial) * (1 + |t|) ^ (k + 1)
      / (1 + n : ℝ) ^ k := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have ht : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt (n : ℝ) (2 * v * |t|) with hn | hn
  · have h1 : (1 + n : ℝ) ^ k ≤ (1 + 2 * v) ^ k * (1 + |t|) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      nlinarith [abs_nonneg t]
    calc x * (1 + n : ℝ) ^ k ≤ 2 * c * (1 + n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 2 * c * ((1 + 2 * v) ^ k * (1 + |t|) ^ k) := by gcongr
      _ ≤ c * (2 * (1 + 2 * v) ^ k + 0) * (1 + |t|) ^ (k + 1) := by
          rw [add_zero, pow_succ]
          nlinarith [mul_nonneg (mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ (1 + 2 * v) ^ k))
            (by positivity : (0 : ℝ) ≤ (1 + |t|) ^ k), abs_nonneg t]
      _ ≤ _ := by gcongr; positivity
  · have h1 : exp (v * |t| - n) * (1 + n : ℝ) ^ k ≤ exp 1 * 2 ^ k * k.factorial := by
      have h3 := pow_div_factorial_le_exp (x := (1 + n : ℝ) / 2) (by positivity) k
      rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h3
      calc exp (v * |t| - n) * (1 + n : ℝ) ^ k
          ≤ exp (v * |t| - n) * (exp ((1 + n : ℝ) / 2) * (2 ^ k * k.factorial)) := by gcongr
        _ = exp (v * |t| - n + (1 + n : ℝ) / 2) * (2 ^ k * k.factorial) := by
            rw [exp_add]; ring
        _ ≤ exp 1 * (2 ^ k * k.factorial) := by gcongr; linarith
        _ = _ := by ring
    calc x * (1 + n : ℝ) ^ k ≤ c * |t| * (exp (v * |t| - n) * (1 + n : ℝ) ^ k) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hexp (by positivity)
      _ ≤ c * (1 + |t|) ^ (k + 1) * (exp 1 * 2 ^ k * k.factorial) := by
          gcongr
          exact (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ ht (Nat.succ_ne_zero k))
      _ ≤ _ := by
          rw [mul_add, add_mul]
          refine le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

/-- The powers of one plus the absolute time are integrable against a weight with all moments. -/
theorem integrable_one_add_abs_pow_mul {W : ℝ → ℝ} (hW : Integrable W)
    (hmom : ∀ k : ℕ, Integrable fun t => |t| ^ k * |W t|) (m : ℕ) :
    Integrable fun t => |W t| * (1 + |t|) ^ m := by
  refine (((hW.norm).add (hmom m)).const_mul (2 ^ m)).mono'
    (hW.norm.aestronglyMeasurable.mul
      (((continuous_const.add continuous_abs).pow m).aestronglyMeasurable))
    (.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := add_pow_le zero_le_one (abs_nonneg t) m
  rw [one_pow] at h
  calc |W t| * (1 + |t|) ^ m ≤ |W t| * (2 ^ m * (1 + |t| ^ m)) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (abs_nonneg _)
        gcongr
        · exact one_le_two
        · exact Nat.sub_le m 1
    _ = _ := by simp only [Pi.add_apply, Real.norm_eq_abs]; ring

/-- Terms of bounded range, number at a site and norm decay exponentially with the distance. -/
theorem pairSum_const_le_decayWeight {S : ι → Finset V} {anchor : ι → V} {R Q : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hS : ∀ i, S i ⊆ G.ball (anchor i) R)
    (hQ : ∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) (x y : V) :
    ∑ _i ∈ univ.filter (fun i => x ∈ S i ∧ y ∈ S i), M ≤
      Q * G.growth * 2 ^ (G.dim + 2) * inverseSquareSum *
        (M * exp (2 * R) * (1 + R : ℝ) ^ (G.dim + 2 + G.dim + 2)) *
        decayWeight G 1 (G.dim + 2) x y := by
  refine pairSum_le_decayWeight G (α := 1) zero_le_one (G.dim + 2) (Q := Q) (S := S)
    (anchor := anchor) (rad := fun _ => R) (b := fun _ => M) (by positivity) hS
    (fun z m => (card_le_card fun i hi => by simp only [mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩)
      |>.trans (hQ z)) (fun i => le_of_eq ?_) x y
  rw [mul_one, exp_neg]
  field_simp

/-- The evolutions of a local element by the terms of a ball and by more terms differ exponentially
little in the radius. -/
theorem norm_heisenberg_ballTerms_sub_le [DecidableEq ι] {P : Finset V → StarSubalgebra ℂ A}
    (hP : IsCommutingNet P) {S : ι → Finset V} {anchor : ι → V} {h : ι → A} {R Q : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hS : ∀ i, S i ⊆ G.ball (anchor i) R)
    (hQ : ∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) (hmem : ∀ i, h i ∈ P (S i))
    (hsa : ∀ i, IsSelfAdjoint (h i)) (hnorm : ∀ i, ‖h i‖ ≤ M) {x : V} {a : A}
    (ha : a ∈ P (G.ball x R)) {n : ℕ} (hn : 3 * R ≤ n) {I' : Finset ι}
    (hI' : ballTerms G S x n ⊆ I') (t : ℝ) {K : ℝ}
    (hK : K = Q * G.growth * 2 ^ (G.dim + 2) * inverseSquareSum *
      (M * exp (2 * R) * (1 + R : ℝ) ^ (G.dim + 2 + G.dim + 2))) :
    ‖heisenberg (∑ i ∈ I', h i) t a - heisenberg (∑ i ∈ ballTerms G S x n, h i) t a‖ ≤
      ‖a‖ * (2 * exp (3 * R) * (G.growth * (1 + R : ℝ) ^ G.dim) ^ 2 * M /
          convConst G.growth (G.dim + 2) *
        (1 + (I' \ ballTerms G S x n).card) * |t| *
        exp (2 * K * convConst G.growth (G.dim + 2) * |t| - n)) := by
  have hg := G.growth_nonneg
  have hI := inverseSquareSum_nonneg
  have hK0 : 0 ≤ K := hK ▸ by positivity
  have hpair := fun u w => hK ▸ pairSum_const_le_decayWeight G hM hS hQ u w
  have hD : ∀ i ∈ I', i ∉ ballTerms G S x n → ∀ z ∈ G.ball x R, ∀ y ∈ S i,
      n + 1 - 3 * R ≤ G.dist z y := by
    intro i _ hi z hz y hy
    rw [mem_ballTerms, Finset.not_subset] at hi
    obtain ⟨y₀, hy₀, hy₀'⟩ := hi
    rw [G.mem_ball] at hy₀'
    have h1 := (G.mem_ball _ _ _).1 (hS i hy₀)
    have h2 := (G.mem_ball _ _ _).1 (hS i hy)
    have h3 := (G.mem_ball _ _ _).1 hz
    have h4 := G.dist_triangle x y₀ z
    have h5 := G.dist_triangle z y₀ y
    have h6 := G.dist_triangle y y₀ (anchor i)
    rw [G.dist_comm y (anchor i)] at h6
    omega
  have hr := hP.norm_heisenberg_sub_restrict_le G hmem hsa hnorm zero_le_one (p := G.dim + 2)
    le_rfl hK0 hpair hI' ha (by omega : 0 < n + 1 - 3 * R) hD t
  refine hr.trans ?_
  have hC := convConst_pos hg (G.dim + 2)
  generalize convConst G.growth (G.dim + 2) = C at hC ⊢
  set N := G.growth * (1 + R : ℝ) ^ G.dim
  set c : ℝ := 1 + (I' \ ballTerms G S x n).card
  have hN : 0 ≤ N := by positivity
  have hXc : ((G.ball x R).card : ℝ) ≤ N := G.card_ball_le x R
  have hsumS : ∑ i ∈ I' \ ballTerms G S x n, M * ((S i).card : ℝ) ≤ c * (M * N) := by
    refine (sum_le_card_nsmul _ _ (M * N) fun i _ => mul_le_mul_of_nonneg_left
      ((Nat.cast_le.2 (card_le_card (hS i))).trans (G.card_ball_le _ R)) hM).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  have he : exp (-(1 * ((n + 1 - 3 * R : ℕ) : ℝ))) / (1 + ((n + 1 - 3 * R : ℕ) : ℝ)) ^ (G.dim + 2)
      ≤ exp (3 * R) * exp (-(n : ℝ)) := by
    refine (div_le_self (exp_pos _).le (one_le_pow₀ (by simp))).trans ?_
    rw [← exp_add, exp_le_exp]
    have : (n : ℝ) ≤ (n + 1 - 3 * R : ℕ) + 3 * R := by
      exact_mod_cast (by omega : n ≤ n + 1 - 3 * R + 3 * R)
    linarith
  calc _ ≤ |t| * (2 * ‖a‖ * (exp (2 * K * C * |t|) / C) *
          (N * (exp (3 * R) * exp (-(n : ℝ)))) * (c * (M * N))) := by gcongr
    _ = _ := by
        rw [sub_eq_add_neg (2 * K * C * |t|), exp_add]
        ring

/-- **Averaged evolutions in balls.**  The averaged evolution by the terms of a ball differs from
the one by a larger set of terms by `1 + ` the number of added terms times a constant over any
power of the radius; the constant depends only on the growth, the dimension, the range, the number
of terms at a site, their bound and the weight. -/
theorem exists_norm_ballSmearing_sub_le (growth : ℝ) (dim R Q : ℕ) (M : ℝ) {W : ℝ → ℝ}
    (hW : Integrable W) (hmom : ∀ k : ℕ, Integrable fun t => |t| ^ k * |W t|) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A]
      (G : SiteGeometry V), G.growth = growth → G.dim = dim →
      ∀ {P : Finset V → StarSubalgebra ℂ A}, IsCommutingNet P →
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (anchor : ι → V) (h : ι → A),
      (∀ i, S i ⊆ G.ball (anchor i) R) → (∀ x, (univ.filter fun i => anchor i = x).card ≤ Q) →
      (∀ i, h i ∈ P (S i)) → (∀ i, IsSelfAdjoint (h i)) → (∀ i, ‖h i‖ ≤ M) → 0 ≤ M →
      ∀ (x : V) (a : A), a ∈ P (G.ball x R) → ∀ (n : ℕ) (I' : Finset ι),
        ballTerms G S x n ⊆ I' →
        ‖smearedEvolution W (∑ i ∈ I', h i) a - ballSmearing G W S h x n a‖ ≤
          C * ‖a‖ * (1 + (I' \ ballTerms G S x n).card) / (1 + n : ℝ) ^ k := by
  set Cv := convConst growth (dim + 2) with hCv
  set K := Q * growth * 2 ^ (dim + 2) * inverseSquareSum *
    (M * exp (2 * R) * (1 + R : ℝ) ^ (dim + 2 + dim + 2)) with hK
  set c₀ := |2 * exp (3 * R) * (growth * (1 + R : ℝ) ^ dim) ^ 2 * M / Cv| + 1
  set B := |2 * (1 + 2 * (2 * K * Cv)) ^ k + exp 1 * 2 ^ k * k.factorial|
  set M₁ := ∫ t, |W t| * (1 + |t|) ^ (k + 1)
  refine ⟨(c₀ * B + 2 * (1 + 3 * R : ℝ) ^ k) * M₁, mul_nonneg (by positivity)
    (integral_nonneg fun t => by positivity), ?_⟩
  intro V _ A _ G hg hd P hP ι _ _ S anchor h hS hQ hmem hsa hnorm hM x a ha n I' hI'
  subst hg hd
  have hg := G.growth_nonneg
  have hI := inverseSquareSum_nonneg
  have hc0 : 1 ≤ c₀ := le_add_of_nonneg_left (abs_nonneg _)
  set c : ℝ := 1 + (I' \ ballTerms G S x n).card
  have hc : 1 ≤ c := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hsum : ∀ J : Finset ι, IsSelfAdjoint (∑ i ∈ J, h i) := fun J => by
    simp [isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  have hpt : ∀ t, ‖heisenberg (∑ i ∈ I', h i) t a -
      heisenberg (∑ i ∈ ballTerms G S x n, h i) t a‖ ≤
        (c₀ * B + 2 * (1 + 3 * R : ℝ) ^ k) * (1 + |t|) ^ (k + 1) *
          (‖a‖ * c / (1 + n : ℝ) ^ k) := by
    intro t
    have htriv : ‖heisenberg (∑ i ∈ I', h i) t a -
        heisenberg (∑ i ∈ ballTerms G S x n, h i) t a‖ ≤ 2 * ‖a‖ := by
      linarith [norm_sub_le (heisenberg (∑ i ∈ I', h i) t a)
        (heisenberg (∑ i ∈ ballTerms G S x n, h i) t a), norm_heisenberg_le (hsum I') t a,
        norm_heisenberg_le (hsum (ballTerms G S x n)) t a]
    have ht1 : (1 : ℝ) ≤ (1 + |t|) ^ (k + 1) :=
      one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t))
    rcases lt_or_ge n (3 * R) with hn | hn
    · have hn' : (n : ℝ) ≤ 3 * R := by exact_mod_cast hn.le
      refine htriv.trans ?_
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc 2 * ‖a‖ * (1 + n : ℝ) ^ k ≤ 2 * ‖a‖ * (1 + 3 * R : ℝ) ^ k := by gcongr
        _ = 2 * (1 + 3 * R : ℝ) ^ k * 1 * (‖a‖ * 1) := by ring
        _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (mul_nonneg (by positivity) (abs_nonneg _))
    rcases eq_or_lt_of_le (norm_nonneg a) with h0 | h0
    · exact (htriv.trans (by rw [← h0, mul_zero])).trans (by positivity)
    have hx := norm_heisenberg_ballTerms_sub_le G hP hM hS hQ hmem hsa hnorm ha hn hI' t hK
    have hy := le_polynomial_of_le_exp (v := 2 * K * Cv)
      (mul_nonneg (by positivity) (convConst_pos hg _).le) k n t
      (‖heisenberg (∑ i ∈ I', h i) t a - heisenberg (∑ i ∈ ballTerms G S x n, h i) t a‖ / ‖a‖)
      (c₀ * c) (one_le_mul_of_one_le_of_one_le hc0 hc)
      (by rw [div_le_iff₀ h0]
          nlinarith [one_le_mul_of_one_le_of_one_le hc0 hc])
      (by rw [div_le_iff₀' h0]
          refine hx.trans ?_
          gcongr
          exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    rw [div_le_iff₀' h0] at hy
    refine hy.trans ?_
    calc _ = c₀ * (2 * (1 + 2 * (2 * K * Cv)) ^ k + exp 1 * 2 ^ k * k.factorial) *
          (1 + |t|) ^ (k + 1) * (‖a‖ * c / (1 + n : ℝ) ^ k) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
            (by positivity)
  have hint1 := integrable_heisenberg hW (hsum I') a
  have hint2 := integrable_heisenberg hW (hsum (ballTerms G S x n)) a
  rw [ballSmearing, smearedEvolution, smearedEvolution, ← integral_sub hint1 hint2]
  refine (norm_integral_le_of_norm_le
    (g := fun t => (c₀ * B + 2 * (1 + 3 * R : ℝ) ^ k) * (‖a‖ * c / (1 + n : ℝ) ^ k) *
      (|W t| * (1 + |t|) ^ (k + 1)))
    ((integrable_one_add_abs_pow_mul hW hmom (k + 1)).const_mul _) (.of_forall fun t => ?_)).trans
    (le_of_eq ?_)
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hpt t) (abs_nonneg _)).trans_eq (by ring)
  · rw [integral_const_mul]
    ring

end LatticeDynamics
