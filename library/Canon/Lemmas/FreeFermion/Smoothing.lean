import Canon.Lemmas.FreeFermion.Estimate
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum

/-!
# Smoothing a family of Hamiltonians on a circle

The coefficients of the sampled binomial kernel turn a continuous symmetric family on `X × S¹`
into Laurent polynomial families with the same symmetry, uniformly close to it.
-/

namespace FreeFermion

open Matrix Finset Filter Topology

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)}
  {n : Type} [Fintype n] [DecidableEq n]

/-- A sign acts on the circle by inversion. -/
noncomputable def circAct (e : ℤˣ) : C(Circle, Circle) := ⟨fun z => z ^ (e : ℤ), continuous_zpow _⟩

/-- The action on the product with a circle. -/
noncomputable def loopAct (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) : G.ι → C(X × Circle, X × Circle) :=
  fun i => (τ i).prodMap (circAct (e i))

/-- The weight of the exponent `d` in the normalised binomial kernel of degree `N`. -/
noncomputable def kernelWeight (N : ℕ) (d : ℤ) : ℝ :=
  if |d| ≤ (N : ℤ) then
    ((2 * N).choose (N + d).toNat : ℝ) / ((2 * N + 1 : ℕ) * ((2 * N).choose N : ℝ))
  else 0

/-- The smoothed Fourier coefficient of degree `d`. -/
noncomputable def coef (N : ℕ) (F : X × Circle → Matrix n n ℂ) (d : ℤ) (x : X) : Matrix n n ℂ :=
  (kernelWeight N d : ℂ) •
    ∑ j : ZMod (2 * N + 1), ((ZMod.toCircle j : ℂ) ^ (-d)) • F (x, ZMod.toCircle j)

/-- The kernel weights are symmetric. -/
lemma kernelWeight_neg (N : ℕ) (d : ℤ) : kernelWeight N (-d) = kernelWeight N d := by
  simp only [kernelWeight, abs_neg]
  split_ifs with h
  · have h' := abs_le.1 h
    rw [show ((N : ℤ) + -d).toNat = 2 * N - ((N : ℤ) + d).toNat by omega,
      Nat.choose_symm (by omega)]
  · rfl

/-- The kernel weights are nonnegative. -/
lemma kernelWeight_nonneg (N : ℕ) (d : ℤ) : 0 ≤ kernelWeight N d := by
  unfold kernelWeight; split_ifs <;> positivity

/-- The kernel weights are at most `(2 N + 1)⁻¹`. -/
lemma kernelWeight_le (N : ℕ) (d : ℤ) : (2 * N + 1 : ℕ) * kernelWeight N d ≤ 1 := by
  unfold kernelWeight
  split_ifs with h
  · have hp : (0 : ℝ) < (2 * N).choose N := by exact_mod_cast Nat.choose_pos (by omega)
    have hq : (0 : ℝ) < (2 * N + 1 : ℕ) := by positivity
    rw [mul_div_assoc', div_le_one (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    have := Nat.choose_le_middle ((N : ℤ) + d).toNat (2 * N)
    rw [Nat.mul_div_cancel_left N two_pos] at this
    exact_mod_cast this
  · simp

/-- Conjugation respects finite sums. -/
lemma cj_sum {ι' : Type*} (s : Finset ι') (b : Bool) (f : ι' → Matrix n n ℂ) :
    cj b (∑ j ∈ s, f j) = ∑ j ∈ s, cj b (f j) :=
  map_sum (⟨⟨cj b, cj_zero b⟩, cj_add b⟩ : Matrix n n ℂ →+ Matrix n n ℂ) f s

/-- Smoothing keeps a common value. -/
lemma coef_congr (N : ℕ) {F F' : X × Circle → Matrix n n ℂ} (d : ℤ) {x : X}
    (h : ∀ z, F (x, z) = F' (x, z)) : coef N F d x = coef N F' d x := by
  simp [coef, h]

/-- The smoothed coefficients of a Hamiltonian on `X × S¹` are a band of coefficients. -/
lemma isCoef_coef {R : Rep G n} {e : G.ι → ℤˣ} {F : X × Circle → Matrix n n ℂ}
    (hF : IsHam R (loopAct τ e) F) (N : ℕ) : IsCoef R τ e N (coef N F) where
  continuous d := by
    show Continuous fun x : X => (kernelWeight N d : ℂ) •
      ∑ j : ZMod (2 * N + 1), ((ZMod.toCircle j : ℂ) ^ (-d)) • F (x, ZMod.toCircle j)
    refine continuous_matrix fun s t => ?_
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul
      ((hF.continuous.comp (continuous_id.prodMk continuous_const)).matrix_elem s t))
  band d x hd := by simp [coef, kernelWeight, not_le.2 hd]
  herm d x := by
    simp only [coef, conjTranspose_smul, conjTranspose_sum, kernelWeight_neg, neg_neg,
      Complex.star_def, Complex.conj_ofReal]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [(hF.herm _).eq, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, _root_.inv_zpow',
      neg_neg]
  equiv i d x := by
    set u : ℤˣ := e i
    set f : ℤˣ := G.phi i
    have hr : (G.refl e i : ℤ) = (u : ℤ) * f := by simp [Symm.refl, u, f]
    have hwr : kernelWeight N ((G.refl e i : ℤ) * d) = kernelWeight N d := by
      rcases Int.units_eq_one_or (G.refl e i) with h | h <;> simp [h, kernelWeight_neg]
    have hs : ∀ z : Circle, (bif G.anti i then (starRingEnd ℂ) ((z : ℂ) ^ (-d)) else (z : ℂ) ^ (-d)) =
        (z : ℂ) ^ (-((f : ℤ) * d)) := fun z => by
      cases h : G.anti i
      · simp [f, Symm.phi, h]
      · simp [f, Symm.phi, h, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    have hpt : ∀ j : ZMod (2 * N + 1),
        R.U i * cj (G.anti i) (((ZMod.toCircle j : ℂ) ^ (-d)) • F (x, ZMod.toCircle j)) =
          ((ZMod.toCircle j : ℂ) ^ (-((f : ℤ) * d))) •
            sgn (G.c i) • (F (τ i x, ZMod.toCircle ((u : ℤ) • j)) * R.U i) := fun j => by
      have := hF.equiv i (x, ZMod.toCircle j)
      simp only [EquivAt, loopAct] at this
      rw [cj_smul, hs, Matrix.mul_smul, this, AddChar.map_zsmul_eq_zpow]
      rfl
    have hbij : ∀ g : ZMod (2 * N + 1) → Matrix n n ℂ, ∑ j, g ((u : ℤ) • j) = ∑ j, g j := fun g =>
      Fintype.sum_equiv (Equiv.ofBijective (fun j => (u : ℤ) • j)
        (Function.Involutive.bijective fun j => by
          rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul])) _ _
        fun _ => rfl
    simp only [EquivAt, coef, hwr, cj_real_smul, Matrix.mul_smul]
    rw [cj_sum, Matrix.mul_sum, sum_congr rfl fun j _ => hpt j,
      Matrix.smul_mul, Matrix.sum_mul, smul_comm (sgn (G.c i)), smul_sum (r := sgn (G.c i))]
    congr 1
    refine Eq.trans ?_ (hbij _)
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, smul_comm]
    congr 1
    rw [hr, AddChar.map_zsmul_eq_zpow, Circle.coe_zpow, ← _root_.zpow_mul,
      show (u : ℤ) * -((u : ℤ) * f * d) = -((f : ℤ) * d) by
        rcases Int.units_eq_one_or u with h | h <;> simp [h]]


/-- The binomial kernel: `∑ d, w_N(d) z^d` is a nonnegative real number, at most
`(1 - ‖z - 1‖²/4)^N`. -/
lemma kernel_eq (N : ℕ) (z : Circle) :
    ∑ d ∈ Icc (-(N : ℤ)) N, (kernelWeight N d : ℂ) * (z : ℂ) ^ d =
      (((2 + 2 * (z : ℂ).re) ^ N / ((2 * N + 1 : ℕ) * ((2 * N).choose N : ℝ)) : ℝ) : ℂ) := by
  have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have hsq : ((2 + 2 * (z : ℂ).re : ℝ) : ℂ) = (1 + (z : ℂ)) ^ 2 * (z : ℂ)⁻¹ := by
    have h : (z : ℂ)⁻¹ = (starRingEnd ℂ) (z : ℂ) := by rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
    have h2 : (z : ℂ) * (z : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hz
    push_cast
    rw [Complex.re_eq_add_conj, ← h]
    linear_combination -((z : ℂ) + 2) * h2
  push_cast
  rw [show ((2 : ℂ) + 2 * ((z : ℂ).re : ℂ)) = ((2 + 2 * (z : ℂ).re : ℝ) : ℂ) by push_cast; ring, hsq,
    mul_pow, ← pow_mul, add_comm (1 : ℂ), add_pow, sum_mul, sum_div]
  refine sum_nbij' (fun d => ((N : ℤ) + d).toNat) (fun k => (k : ℤ) - N)
    (fun d hd => by simp at hd ⊢; omega) (fun k hk => by simp at hk ⊢; omega)
    (fun d hd => by simp at hd ⊢; omega) (fun k hk => by simp at hk ⊢) fun d hd => ?_
  simp only [mem_Icc] at hd
  rw [kernelWeight, if_pos (abs_le.2 hd)]
  have hd' : (z : ℂ) ^ d = (z : ℂ) ^ ((N : ℤ) + d).toNat * ((z : ℂ) ^ N)⁻¹ := by
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ hz]; congr 1; omega
  rw [hd', one_pow, inv_pow]
  push_cast
  ring

/-- The sampled kernel is a partition of unity. -/
lemma sum_kernel_eq_one (N : ℕ) (z : Circle) :
    ∑ j : ZMod (2 * N + 1), ∑ d ∈ Icc (-(N : ℤ)) N,
      (kernelWeight N d : ℂ) * ((z * (ZMod.toCircle j)⁻¹ : Circle) : ℂ) ^ d = 1 := by
  rw [sum_comm, sum_eq_single (0 : ℤ)]
  · have hp : ((2 * N).choose N : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hq : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * N + 1 ≠ 0)
    simp only [zpow_zero, mul_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [kernelWeight, if_pos (by simp), show ((N : ℤ) + 0).toNat = N by omega]
    push_cast at hq ⊢
    field_simp
  · intro d hd hne
    have hd' : |-d| < ((2 * N + 1 : ℕ) : ℤ) := by
      rw [mem_Icc] at hd; rw [abs_lt]; push_cast; omega
    rw [← mul_sum]
    have h : ∀ j : ZMod (2 * N + 1), ((z * (ZMod.toCircle j)⁻¹ : Circle) : ℂ) ^ d =
        (z : ℂ) ^ d * (ZMod.toCircle j : ℂ) ^ (-d) := fun j => by
      rw [Circle.coe_mul, Circle.coe_inv, mul_zpow, _root_.inv_zpow']
    simp only [h, ← mul_sum]
    rw [sum_toCircle_zpow, if_neg (fun h0 => hne (neg_eq_zero.1
      ((intCast_zmod_eq_zero_iff hd').1 h0)))]
    ring
  · simp

/-- The smoothed family, entrywise, is the kernel average of the samples. -/
lemma lau_coef (N : ℕ) (F : X × Circle → Matrix n n ℂ) (x : X) (z : Circle) (s t : n) :
    lau N (coef N F) x z s t = ∑ j : ZMod (2 * N + 1), (∑ d ∈ Icc (-(N : ℤ)) N,
      (kernelWeight N d : ℂ) * ((z * (ZMod.toCircle j)⁻¹ : Circle) : ℂ) ^ d) *
        F (x, ZMod.toCircle j) s t := by
  simp only [lau, coef, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d _ => ?_
  rw [Circle.coe_mul, Circle.coe_inv, mul_zpow, _root_.inv_zpow']
  ring

/-- The smoothed coefficients are bounded by the family. -/
lemma norm_coef_le (N : ℕ) {F : X × Circle → Matrix n n ℂ} {B : ℝ} {x : X} (s t : n)
    (hB : ∀ z, ‖F (x, z) s t‖ ≤ B) (d : ℤ) : ‖coef N F d x s t‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1)
  simp only [coef, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (kernelWeight_nonneg N d)]
  calc kernelWeight N d * ‖∑ j : ZMod (2 * N + 1),
        (ZMod.toCircle j : ℂ) ^ (-d) * F (x, ZMod.toCircle j) s t‖
      ≤ kernelWeight N d * ∑ _j : ZMod (2 * N + 1), B := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
          (kernelWeight_nonneg N d)
        rw [norm_mul, norm_zpow, Circle.norm_coe, _root_.one_zpow, one_mul]
        exact hB _
    _ = ((2 * N + 1 : ℕ) * kernelWeight N d) * B := by
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right (kernelWeight_le N d) hB0
    _ = B := one_mul B

/-- Smoothing approximates uniformly. -/
lemma tendsto_lau_coef [CompactSpace X] {F : X × Circle → Matrix n n ℂ} (hF : Continuous F) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x z s t, ‖lau N (coef N F) x z s t - F (x, z) s t‖ ≤ ε := by
  suffices h : ∀ s t, ∀ᶠ N in atTop, ∀ x z, ‖lau N (coef N F) x z s t - F (x, z) s t‖ ≤ ε by
    filter_upwards [eventually_all.2 fun s => eventually_all.2 (h s)] with N hN x z s t
    exact hN s t x z
  intro s t
  have hg : Continuous fun p : Circle × X => F (p.2, p.1) s t :=
    (hF.comp (continuous_snd.prodMk continuous_fst)).matrix_elem s t
  let g : C(Circle, C(X, ℂ)) := (⟨_, hg⟩ : C(Circle × X, ℂ)).curry
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := (isCompact_range (hF.matrix_elem s t).norm).bddAbove
  set B' : ℝ := max B 0
  have hB' : ∀ p, ‖F p s t‖ ≤ B' := fun p => (hB ⟨p, rfl⟩).trans (le_max_left _ _)
  set δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  set r : ℝ := 1 - δ' ^ 2 / 4
  have hr : 0 ≤ r ∧ r < 1 := by
    have h1 : δ' ≤ 1 := min_le_right _ _
    constructor <;> simp only [r] <;> nlinarith [pow_pos hδ' 2]
  have hlim : Tendsto (fun N : ℕ => 2 * B' * ((2 * (N : ℝ) + 1) * r ^ N)) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one hr.1 hr.2
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2
    have := ((h1.const_mul 2).add h2).const_mul (2 * B')
    simp only [mul_zero, add_zero] at this
    exact this.congr fun N => by ring
  filter_upwards [hlim.eventually (eventually_le_nhds (half_pos hε))] with N hN x z
  set Kf : ZMod (2 * N + 1) → ℂ := fun j => ∑ d ∈ Icc (-(N : ℤ)) N,
    (kernelWeight N d : ℂ) * ((z * (ZMod.toCircle j)⁻¹ : Circle) : ℂ) ^ d with hK
  set k : ZMod (2 * N + 1) → ℝ := fun j =>
    (2 + 2 * ((z * (ZMod.toCircle j)⁻¹ : Circle) : ℂ).re) ^ N /
      ((2 * N + 1 : ℕ) * ((2 * N).choose N : ℝ))
  have hKk : ∀ j, Kf j = (k j : ℂ) := fun j => kernel_eq N _
  have hre : ∀ w : Circle, 2 + 2 * (w : ℂ).re = 4 - ‖(w : ℂ) - 1‖ ^ 2 := fun w => by
    have := Complex.normSq_eq_norm_sq (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; nlinarith
  have hpos : ∀ w : Circle, 0 ≤ 2 + 2 * (w : ℂ).re := fun w => by
    have := Complex.abs_re_le_norm (w : ℂ)
    rw [Circle.norm_coe, abs_le] at this; linarith
  have hk0 : ∀ j, 0 ≤ k j := fun j => div_nonneg (pow_nonneg (hpos _) N) (by positivity)
  have hk1 : ∑ j, k j = 1 := by
    have := sum_kernel_eq_one N z
    simp only [kernel_eq] at this
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    exact this
  have hcentral : (4 : ℝ) ^ N ≤ (2 * N + 1 : ℕ) * ((2 * N).choose N : ℝ) := by
    have h := Nat.sum_range_choose (2 * N)
    have : 4 ^ N ≤ (2 * N + 1) * (2 * N).choose N := by
      calc 4 ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
        _ = ∑ m ∈ range (2 * N + 1), (2 * N).choose m := h.symm
        _ ≤ ∑ _m ∈ range (2 * N + 1), (2 * N).choose N := sum_le_sum fun m _ =>
            (Nat.choose_le_middle m (2 * N)).trans_eq (by rw [Nat.mul_div_cancel_left N two_pos])
        _ = _ := by simp
    exact_mod_cast this
  rw [lau_coef]
  change ‖∑ j, Kf j * F (x, ZMod.toCircle j) s t - F (x, z) s t‖ ≤ ε
  have hsplit : ∑ j, Kf j * F (x, ZMod.toCircle j) s t - F (x, z) s t =
      ∑ j, (k j : ℂ) * (F (x, ZMod.toCircle j) s t - F (x, z) s t) := by
    simp only [hKk, mul_sub, sum_sub_distrib, ← sum_mul]
    rw [show (∑ j, (k j : ℂ)) = 1 by exact_mod_cast hk1, one_mul]
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j, ‖(k j : ℂ) * (F (x, ZMod.toCircle j) s t - F (x, z) s t)‖ ≤
      k j * (ε / 2) + 2 * B' * r ^ N := fun j => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk0 j)]
    have hB0 : 0 ≤ B' := le_max_right _ _
    by_cases hj : dist (ZMod.toCircle j) z < δ
    · have h1 : ‖F (x, ZMod.toCircle j) s t - F (x, z) s t‖ ≤ ε / 2 := by
        rw [← dist_eq_norm]
        exact ((g (ZMod.toCircle j)).dist_apply_le_dist (g := g z) x).trans (hδg hj).le
      nlinarith [mul_le_mul_of_nonneg_left h1 (hk0 j), pow_nonneg hr.1 N]
    · have hfar : δ' ≤ ‖((z * (ZMod.toCircle j)⁻¹ : Circle) : ℂ) - 1‖ := by
        refine (min_le_left _ _).trans ((not_lt.1 hj).trans (le_of_eq ?_))
        rw [show dist (ZMod.toCircle j) z = ‖((ZMod.toCircle j : Circle) : ℂ) - (z : ℂ)‖ from
          dist_eq_norm (ZMod.toCircle j : ℂ) (z : ℂ), norm_sub_rev, Circle.coe_mul, Circle.coe_inv]
        rw [show (z : ℂ) * (ZMod.toCircle j : ℂ)⁻¹ - 1 =
          ((z : ℂ) - ZMod.toCircle j) * (ZMod.toCircle j : ℂ)⁻¹ by
            rw [sub_mul, mul_inv_cancel₀ (Circle.coe_ne_zero _)], norm_mul, norm_inv,
          Circle.norm_coe, inv_one, mul_one]
      have hkr : k j ≤ r ^ N := by
        refine (div_le_iff₀ (lt_of_lt_of_le (by positivity) hcentral)).2 ?_
        calc _ ≤ (4 * r) ^ N := by
              refine pow_le_pow_left₀ (hpos _) ?_ N
              rw [hre]
              simp only [r]
              nlinarith [pow_le_pow_left₀ hδ'.le hfar 2]
          _ = r ^ N * 4 ^ N := by rw [mul_pow, mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left hcentral (pow_nonneg hr.1 N)
      have h2 : ‖F (x, ZMod.toCircle j) s t - F (x, z) s t‖ ≤ 2 * B' :=
        (norm_sub_le _ _).trans (by linarith [hB' (x, ZMod.toCircle j), hB' (x, z)])
      nlinarith [mul_le_mul hkr h2 (norm_nonneg _) (pow_nonneg hr.1 N),
        mul_nonneg (hk0 j) (half_pos hε).le]
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [sum_add_distrib, ← sum_mul, hk1, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  linarith

end FreeFermion
