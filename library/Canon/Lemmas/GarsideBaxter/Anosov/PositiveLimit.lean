/-
Limit directions of infinite products of positive matrices.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.PositiveContraction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Limit directions of infinite products of positive matrices

For a sequence `T` of matrices with entries in an interval `[a, b]` of positive numbers, the
directions of `(T 0 * ⋯ * T (n - 1)) v`, `v` non-negative and non-zero, converge exponentially and
uniformly to one direction, which is carried from the shifted sequence by `T 0` and depends
continuously on the sequence.

## Main statements

* `GarsideBaxter.Anosov.exists_limitDirection`: that direction and its properties.
-/

open Matrix Finset Filter
open scoped Topology

namespace GarsideBaxter.Anosov

variable {ι : Type*} [Fintype ι]

/-- A vector divided by the sum of its coordinates. -/
noncomputable def share (v : ι → ℝ) : ι → ℝ :=
  (∑ i, v i)⁻¹ • v

/-- Scaling a vector does not change its shares. -/
theorem share_smul {c : ℝ} (hc : c ≠ 0) (v : ι → ℝ) : share (c • v) = share v := by
  ext i
  simp only [share, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- The shares depend continuously on a vector with non-zero sum of coordinates. -/
theorem continuousAt_share {v : ι → ℝ} (h : ∑ i, v i ≠ 0) : ContinuousAt share v :=
  (ContinuousAt.inv₀ (by fun_prop) h).smul continuousAt_id

/-- The images of two non-negative non-zero vectors under a matrix whose transpose is nearly of
rank one have nearby directions. -/
theorem sum_abs_share_sub_le {M : Matrix ι ι ℝ} {L D : ℝ} (h : IsNearRankOne Mᵀ L D)
    {v v' : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hv0 : 0 < ∑ i, v i) (hv' : ∀ i, 0 ≤ v' i)
    (hv'0 : 0 < ∑ i, v' i) :
    ∑ i, |share (M *ᵥ v) i - share (M *ᵥ v') i| ≤ D := by
  obtain ⟨hpos, -, hD⟩ := h
  set R := fun l => ∑ i, M i l
  have key : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → 0 < ∑ i, u i →
      ∃ w : ι → ℝ, (∀ l, 0 ≤ w l) ∧ ∑ l, w l = 1 ∧
        ∀ i, share (M *ᵥ u) i = ∑ l, w l * (M i l / R l) := by
    intro u hu hu0
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu0.ne'
    have hR : ∀ l, 0 < R l := fun l =>
      Finset.sum_pos (fun i _ => hpos l i) ⟨l₀, Finset.mem_univ _⟩
    have hsum : ∑ i, (M *ᵥ u) i = ∑ l, R l * u l := by
      simp only [mulVec, dotProduct, R, Finset.sum_mul]
      exact Finset.sum_comm
    have hS : 0 < ∑ l, R l * u l :=
      Finset.sum_pos' (fun l _ => mul_nonneg (hR l).le (hu l))
        ⟨l₀, Finset.mem_univ _, mul_pos (hR l₀) ((hu l₀).lt_of_ne' hl₀)⟩
    refine ⟨fun l => R l * u l / ∑ l, R l * u l,
      fun l => div_nonneg (mul_nonneg (hR l).le (hu l)) hS.le,
      by rw [← Finset.sum_div, div_self hS.ne'], fun i => ?_⟩
    simp only [share, Pi.smul_apply, smul_eq_mul, hsum]
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := (hR l).ne'
    field_simp
  obtain ⟨w, hw, hw1, hwe⟩ := key v hv hv0
  obtain ⟨w', hw', hw'1, hw'e⟩ := key v' hv' hv'0
  simpa [hwe, hw'e] using sum_abs_sub_le (r := fun l i => M i l / R l) hw hw' hw1 hw'1 one_pos hD

/-- The product of the first `n` terms of a sequence of matrices. -/
def partialProd [DecidableEq ι] (T : ℕ → Matrix ι ι ℝ) (n : ℕ) : Matrix ι ι ℝ :=
  ((List.range n).map T).prod

/-- A partial product splits into the first `n` terms and the following `k` ones. -/
theorem partialProd_add [DecidableEq ι] (T : ℕ → Matrix ι ι ℝ) (n k : ℕ) :
    partialProd T (n + k) = partialProd T n * partialProd (fun i => T (n + i)) k := by
  simp [partialProd, List.range_add, List.map_map, Function.comp_def]

/-- A partial product starts with the first term. -/
theorem partialProd_succ [DecidableEq ι] (T : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    partialProd T (n + 1) = T 0 * partialProd (fun i => T (i + 1)) n := by
  rw [add_comm n, partialProd_add]
  simp [partialProd, add_comm 1]

variable {a b : ℝ}

/-- The sequences of matrices with entries in `[a, b]`. -/
def boundedSeq (ι : Type*) (a b : ℝ) : Set (ℕ → Matrix ι ι ℝ) :=
  {T | ∀ n i j, a ≤ T n i j ∧ T n i j ≤ b}

/-- Products of matrices with positive bounded entries have non-negative entries and positive row
sums. -/
theorem partialProd_nonneg [DecidableEq ι] (ha : 0 < a) {T : ℕ → Matrix ι ι ℝ}
    (hT : T ∈ boundedSeq ι a b) : ∀ n i, 0 < ∑ j, partialProd T n i j ∧
      ∀ j, 0 ≤ partialProd T n i j := by
  intro n
  induction n generalizing T with
  | zero =>
    refine fun i => ⟨by simp [partialProd, Matrix.one_apply], fun j => ?_⟩
    simp only [partialProd, List.range_zero, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    intro i
    have h := ih (T := fun i => T (i + 1)) fun k => hT (k + 1)
    have hnn : ∀ j, 0 ≤ partialProd T (n + 1) i j := fun j => by
      rw [partialProd_succ, mul_apply]
      exact Finset.sum_nonneg fun l _ =>
        mul_nonneg (ha.le.trans (hT 0 i l).1) ((h l).2 j)
    refine ⟨?_, hnn⟩
    simp only [partialProd_succ, mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_pos (fun l _ => ?_) ⟨i, Finset.mem_univ _⟩
    rw [← Finset.mul_sum]
    exact mul_pos (ha.trans_le (hT 0 i l).1) (h l).1

/-- **Limit directions.**  On the sequences of matrices with entries in `[a, b]` there are a
continuous function `w` with values in the open simplex and constants `θ < 1`, `C` such that the
direction of `(T 0 * ⋯ * T (n - 1)) v`, `v` non-negative and non-zero, is within `C θ ^ n` of
`w T`, and `T 0` carries the direction of the shifted sequence to that of `T`. -/
theorem exists_limitDirection [DecidableEq ι] [Nonempty ι] (ha : 0 < a) (hab : a ≤ b) :
    ∃ (w : (ℕ → Matrix ι ι ℝ) → ι → ℝ) (θ C : ℝ), 0 < θ ∧ θ < 1 ∧
      ContinuousOn w (boundedSeq ι a b) ∧
      ∀ T ∈ boundedSeq ι a b, (∀ i, 0 < w T i) ∧ ∑ i, w T i = 1 ∧
        w T = share (T 0 *ᵥ w fun i => T (i + 1)) ∧
        ∀ (n : ℕ) (v : ι → ℝ), (∀ i, 0 ≤ v i) → 0 < ∑ i, v i →
          ∑ i, |share (partialProd T n *ᵥ v) i - w T i| ≤ C * θ ^ n := by
  obtain ⟨h0, h1⟩ := contraction_mem_Ioo ha hab
  set θ := contraction a b
  set C := 2 / θ
  -- all images of the positive cone are within `C θ ^ n` of each other
  have hclose : ∀ T ∈ boundedSeq ι a b, ∀ n (v v' : ι → ℝ), (∀ i, 0 ≤ v i) → 0 < ∑ i, v i →
      (∀ i, 0 ≤ v' i) → 0 < ∑ i, v' i →
      ∑ i, |share (partialProd T n *ᵥ v) i - share (partialProd T n *ᵥ v') i| ≤ C * θ ^ n := by
    intro T hT n v v' hv hv0 hv' hv'0
    rcases n with _ | n
    · refine (Finset.sum_le_sum fun i _ => abs_sub _ _).trans ?_
      have e : ∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → 0 < ∑ i, u i →
          ∑ i, |share (partialProd T 0 *ᵥ u) i| = 1 := by
        intro u hu hu0
        simp only [partialProd, List.range_zero, List.map_nil, List.prod_nil, one_mulVec, share,
          Pi.smul_apply, smul_eq_mul]
        simp_rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hu0.le) (hu _)), ← Finset.mul_sum,
          inv_mul_cancel₀ hu0.ne']
      rw [Finset.sum_add_distrib, e v hv hv0, e v' hv' hv'0, pow_zero, mul_one, le_div_iff₀ h0]
      linarith
    · have hne : (((List.range (n + 1)).map T).map transpose).reverse ≠ [] := by simp
      obtain ⟨A, l, hl⟩ := List.exists_cons_of_ne_nil hne
      have hrank : IsNearRankOne (partialProd T (n + 1))ᵀ (b / a) (2 * θ ^ n) := by
        have hlen : l.length = n := by
          simpa using (congrArg List.length hl).symm
        rw [partialProd, transpose_list_prod, hl, ← hlen]
        refine isNearRankOne_prod ha l A fun N hN i j => ?_
        rw [← hl] at hN
        simp only [List.mem_reverse, List.mem_map] at hN
        obtain ⟨_, ⟨k, -, rfl⟩, rfl⟩ := hN
        exact hT k j i
      refine (sum_abs_share_sub_le hrank hv hv0 hv' hv'0).trans_eq ?_
      rw [pow_succ, show C = 2 / θ from rfl]
      field_simp
  set s := fun (T : ℕ → Matrix ι ι ℝ) n => share (partialProd T n *ᵥ fun _ => (1 : ℝ))
  have hone : 0 < ∑ _i : ι, (1 : ℝ) := Finset.sum_pos (fun _ _ => one_pos) Finset.univ_nonempty
  have himage : ∀ T ∈ boundedSeq ι a b, ∀ n i, 0 < (partialProd T n *ᵥ fun _ => (1 : ℝ)) i :=
    fun T hT n i => by simpa [mulVec, dotProduct] using (partialProd_nonneg ha hT n i).1
  have hsum : ∀ T ∈ boundedSeq ι a b, ∀ n, 0 < ∑ i, (partialProd T n *ᵥ fun _ => (1 : ℝ)) i :=
    fun T hT n => Finset.sum_pos (fun i _ => himage T hT n i) Finset.univ_nonempty
  have hstep : ∀ T ∈ boundedSeq ι a b, ∀ n k i, |s T n i - s T (n + k) i| ≤ C * θ ^ n := by
    intro T hT n k i
    refine (Finset.single_le_sum (f := fun i => |s T n i - s T (n + k) i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans ?_
    have hT' : (fun i => T (n + i)) ∈ boundedSeq ι a b := fun j => hT (n + j)
    simp only [s, partialProd_add, ← mulVec_mulVec]
    exact hclose T hT n _ _ (fun _ => zero_le_one) hone
      (fun i => (himage _ hT' k i).le) (hsum _ hT' k)
  set w := fun (T : ℕ → Matrix ι ι ℝ) i => limUnder atTop fun n => s T n i
  have hlim : ∀ T ∈ boundedSeq ι a b, ∀ i, Tendsto (fun n => s T n i) atTop (𝓝 (w T i)) := by
    intro T hT i
    refine CauchySeq.tendsto_limUnder (cauchySeq_of_le_geometric θ C h1 fun n => ?_)
    rw [Real.dist_eq]
    exact hstep T hT n 1 i
  have hlimv : ∀ T ∈ boundedSeq ι a b, Tendsto (s T) atTop (𝓝 (w T)) := fun T hT =>
    tendsto_pi_nhds.2 (hlim T hT)
  have hone' : ∀ T ∈ boundedSeq ι a b, ∀ n, ∑ i, s T n i = 1 := by
    intro T hT n
    simp only [s, share, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      inv_mul_cancel₀ (hsum T hT n).ne']
  have hwsum : ∀ T ∈ boundedSeq ι a b, ∑ i, w T i = 1 := fun T hT =>
    tendsto_nhds_unique ((tendsto_finsetSum _ fun i _ => hlim T hT i).congr fun n => hone' T hT n)
      tendsto_const_nhds
  have hshift : ∀ T ∈ boundedSeq ι a b, w T = share (T 0 *ᵥ w fun i => T (i + 1)) ∧
      ∀ i, 0 < w T i := by
    intro T hT
    have hT' : (fun i => T (i + 1)) ∈ boundedSeq ι a b := fun n => hT (n + 1)
    have hw0 : ∀ i, 0 ≤ w (fun i => T (i + 1)) i := fun i =>
      ge_of_tendsto' (hlim _ hT' i) fun n =>
        mul_nonneg (inv_nonneg.2 (hsum _ hT' n).le) (himage _ hT' n i).le
    have hpos : ∀ i, 0 < (T 0 *ᵥ w fun i => T (i + 1)) i := by
      intro i
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((hwsum _ hT').trans_ne one_ne_zero)
      exact Finset.sum_pos' (fun l _ => mul_nonneg (ha.le.trans (hT 0 i l).1) (hw0 l))
        ⟨j, Finset.mem_univ _, mul_pos (ha.trans_le (hT 0 i j).1) ((hw0 j).lt_of_ne' hj)⟩
    have hS := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
    have heq : w T = share (T 0 *ᵥ w fun i => T (i + 1)) := by
      have hc : Tendsto (fun n => share (T 0 *ᵥ s (fun i => T (i + 1)) n)) atTop
          (𝓝 (share (T 0 *ᵥ w fun i => T (i + 1)))) :=
        ((continuousAt_share hS.ne').comp (f := fun v => T 0 *ᵥ v)
          (by fun_prop)).tendsto.comp (hlimv _ hT')
      refine tendsto_nhds_unique ((hlimv T hT).comp (tendsto_add_atTop_nat 1))
        (hc.congr fun n => ?_)
      simp only [Function.comp_def, s, partialProd_succ, ← mulVec_mulVec]
      set y := partialProd (fun i => T (i + 1)) n *ᵥ fun _ => (1 : ℝ)
      rw [show share y = (∑ i, y i)⁻¹ • y from rfl, mulVec_smul,
        share_smul (inv_ne_zero (hsum _ hT' n).ne')]
    refine ⟨heq, fun i => ?_⟩
    rw [heq]
    exact mul_pos (inv_pos.2 hS) (hpos i)
  have hbound : ∀ T ∈ boundedSeq ι a b, ∀ n i, |s T n i - w T i| ≤ C * θ ^ n := fun T hT n i =>
    le_of_tendsto' (((hlim T hT i).comp (tendsto_add_atTop_nat n)).const_sub _).abs fun k => by
      simpa [Function.comp_def, add_comm k] using hstep T hT n k i
  refine ⟨w, θ, Fintype.card ι * C + C, h0, h1, ?_, fun T hT =>
    ⟨(hshift T hT).2, hwsum T hT, (hshift T hT).1, fun n v hv hv0 => ?_⟩⟩
  · refine continuousOn_pi.2 fun i => TendstoUniformlyOn.continuousOn
      (F := fun n T => s T n i) (p := atTop) ?_ (Filter.Frequently.of_forall fun n => ?_)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht : Tendsto (fun n => C * θ ^ n) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul C
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn T hT
      rw [Real.dist_eq, abs_sub_comm]
      exact (hbound T hT n i).trans_lt hn
    · have hc : Continuous fun T : ℕ → Matrix ι ι ℝ => partialProd T n :=
        continuous_list_prod _ fun k _ => continuous_apply k
      simp only [s, share, Pi.smul_apply, smul_eq_mul]
      exact (ContinuousOn.inv₀ (by fun_prop) fun T hT => (hsum T hT n).ne').mul (by fun_prop)
  · calc ∑ i, |share (partialProd T n *ᵥ v) i - w T i|
        ≤ ∑ i, (|share (partialProd T n *ᵥ v) i - s T n i| + |s T n i - w T i|) :=
          Finset.sum_le_sum fun i _ => abs_sub_le _ _ _
      _ ≤ C * θ ^ n + ∑ _i : ι, C * θ ^ n := by
          rw [Finset.sum_add_distrib]
          exact add_le_add (hclose T hT n _ _ hv hv0 (fun _ => zero_le_one) hone)
            (Finset.sum_le_sum fun i _ => hbound T hT n i)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end GarsideBaxter.Anosov
