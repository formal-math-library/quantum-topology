/-
Limits of good elements of a Banach space in stronger sizes.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Seminorm

/-!
# Limits in stronger sizes

The good elements of a Banach space, for example the smooth sections in a space of square integrable
ones, may also have a stronger size, for example the norm of their derivatives.  The limits of
sequences of good elements which are Cauchy in this size are a subspace, with a size of their own.

Let a Fredholm operator map good elements to good ones, and let it gain regularity: the solutions
with good right sides are good, and their sizes of order `k + 1` are bounded by those of order `k`
and by the size of the right side of order `k`.  Then this holds for limits too, also after a
perturbation which loses no regularity, and with bounds that only depend on those of the
perturbation.

## Main definitions

* `FurtherProofs.Orbifold.TendsToBy`: limits of Cauchy sequences in a size.
* `FurtherProofs.Orbifold.limitSpace`: the space of these limits.
* `FurtherProofs.Orbifold.limitSize`: their size.
* `FurtherProofs.Orbifold.IsTame`: operators which lose no regularity.
* `FurtherProofs.Orbifold.IsGaining`: operators which gain regularity.

## Main results

* `FurtherProofs.Orbifold.exists_limitSize_map_le`: images of limits.
* `FurtherProofs.Orbifold.IsGaining.exists_limitSize_le`: solutions are regular.
-/

open Set Filter Topology
open scoped NNReal

noncomputable section

namespace FurtherProofs.Orbifold

variable {U V W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The good elements `u n` tend to `x`, and are a Cauchy sequence in the size `ν`. -/
structure TendsToBy (i : U →ₗ[ℝ] W) (ν : Seminorm ℝ U) (u : ℕ → U) (x : W) : Prop where
  tendsto : Tendsto (fun n => i (u n)) atTop (𝓝 x)
  tendsto_sub : Tendsto (fun n : ℕ × ℕ => ν (u n.1 - u n.2)) atTop (𝓝 0)

variable {i : U →ₗ[ℝ] W} {j : V →ₗ[ℝ] E} {ν ν' : Seminorm ℝ U} {μ : Seminorm ℝ V} {u v : ℕ → U}
  {x y : W}

theorem TendsToBy.zero : TendsToBy i ν 0 0 := ⟨by simp, by simp⟩

theorem TendsToBy.add (h : TendsToBy i ν u x) (h' : TendsToBy i ν v y) :
    TendsToBy i ν (u + v) (x + y) where
  tendsto := by simpa using h.tendsto.add h'.tendsto
  tendsto_sub := squeeze_zero (fun _ => apply_nonneg ν _)
    (fun n => (congrArg ν (add_sub_add_comm _ _ _ _)).trans_le (map_add_le_add ν _ _))
    (by simpa using h.tendsto_sub.add h'.tendsto_sub)

theorem TendsToBy.const_smul (h : TendsToBy i ν u x) (c : ℝ) : TendsToBy i ν (c • u) (c • x) where
  tendsto := by simpa using h.tendsto.const_smul c
  tendsto_sub := by
    simpa [← smul_sub, map_smul_eq_mul] using h.tendsto_sub.const_mul ‖c‖

/-- The sizes of a Cauchy sequence have a limit. -/
theorem TendsToBy.exists_tendsto (h : TendsToBy i ν u x) :
    ∃ c, Tendsto (fun n => ν (u n)) atTop (𝓝 c) :=
  cauchySeq_tendsto_of_complete <| cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_sub_map_le_sub ν _ _) h.tendsto_sub

/-- Elements which are small in the norm and in the size tend to zero. -/
private theorem tendsToBy_zero (h : Tendsto (fun n => i (u n)) atTop (𝓝 0))
    (h' : Tendsto (fun n => ν (u n)) atTop (𝓝 0)) : TendsToBy i ν u 0 where
  tendsto := h
  tendsto_sub := by
    rw [← prod_atTop_atTop_eq]
    exact squeeze_zero (fun _ => apply_nonneg ν _) (fun n => map_sub_le_add ν _ _)
      (by simpa using (h'.comp tendsto_fst).add (h'.comp tendsto_snd))

variable (i ν) in
/-- The limits of the good elements in the size `ν`. -/
def limitSpace : Submodule ℝ W where
  carrier := {x | ∃ u, TendsToBy i ν u x}
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  zero_mem' := ⟨_, TendsToBy.zero⟩
  smul_mem' := fun c _ ⟨_, h⟩ => ⟨_, h.const_smul c⟩

variable (i ν) in
/-- The limits of the sizes along the sequences which tend to `x`. -/
private def sizes (x : W) : Set ℝ :=
  {c | ∃ u, TendsToBy i ν u x ∧ Tendsto (fun n => ν (u n)) atTop (𝓝 c)}

private theorem bddBelow_sizes (x : W) : BddBelow (sizes i ν x) :=
  ⟨0, fun _ ⟨_, _, h⟩ => ge_of_tendsto' h fun _ => apply_nonneg ν _⟩

private theorem nonempty_sizes (x : limitSpace i ν) : (sizes i ν x).Nonempty := by
  obtain ⟨u, hu⟩ := x.2
  obtain ⟨c, hc⟩ := hu.exists_tendsto
  exact ⟨c, u, hu, hc⟩

variable (i ν) in
/-- The size of a limit: the least limit of the sizes along a sequence. -/
def limitSize : Seminorm ℝ (limitSpace i ν) :=
  .ofSMulLE (fun x => sInf (sizes i ν x))
    (le_antisymm (csInf_le (bddBelow_sizes _) ⟨0, .zero, by simp⟩) <| le_csInf (nonempty_sizes _)
      fun _ ⟨_, _, h⟩ => ge_of_tendsto' h fun _ => apply_nonneg ν _)
    (fun x y => by
      rw [← csInf_add (nonempty_sizes x) (bddBelow_sizes _) (nonempty_sizes y) (bddBelow_sizes _)]
      refine le_csInf ((nonempty_sizes x).add (nonempty_sizes y)) ?_
      rintro _ ⟨c, ⟨u, hu, hc⟩, d, ⟨v, hv, hd⟩, rfl⟩
      obtain ⟨e, he⟩ := (hu.add hv).exists_tendsto
      exact csInf_le_of_le (bddBelow_sizes _) ⟨_, hu.add hv, he⟩
        (le_of_tendsto_of_tendsto' he (hc.add hd) fun _ => map_add_le_add ν _ _))
    fun r x => by
      rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg (norm_nonneg r)]
      refine csInf_le_csInf (bddBelow_sizes _) (nonempty_sizes x).smul_set ?_
      rintro _ ⟨c, ⟨u, hu, hc⟩, rfl⟩
      exact ⟨_, hu.const_smul r, by simpa [map_smul_eq_mul] using hc.const_mul ‖r‖⟩

/-- The limit of the sizes along a sequence. -/
theorem limitSize_le (h : TendsToBy i ν u x) {c : ℝ} (hc : Tendsto (fun n => ν (u n)) atTop (𝓝 c)) :
    limitSize i ν ⟨x, u, h⟩ ≤ c := csInf_le (bddBelow_sizes _) ⟨u, h, hc⟩

/-- Bounds of the sizes bound the size of the limit. -/
private theorem limitSize_le_of_le (h : TendsToBy i ν u x) {b : ℕ → ℝ} {c : ℝ}
    (hb : ∀ᶠ n in atTop, ν (u n) ≤ b n) (hc : Tendsto b atTop (𝓝 c)) :
    limitSize i ν ⟨x, u, h⟩ ≤ c := by
  obtain ⟨d, hd⟩ := h.exists_tendsto
  exact (limitSize_le h hd).trans (le_of_tendsto_of_tendsto hd hc hb)

/-- Limits are approximated by good elements whose sizes are hardly larger. -/
theorem exists_tendsToBy {x : limitSpace i ν} {c : ℝ} (hc : limitSize i ν x < c) :
    ∃ u, TendsToBy i ν u x ∧ ∀ᶠ n in atTop, ν (u n) < c := by
  obtain ⟨d, ⟨u, hu, hd⟩, hdc⟩ := exists_lt_of_csInf_lt (nonempty_sizes x) hc
  exact ⟨u, hu, hd.eventually_lt_const hdc⟩

/-- Limits are limits of elements of a dense part of the good elements. -/
theorem exists_tendsToBy_of_dense {p : U → Prop} (h : ∀ u, ∃ v : ℕ → U, (∀ n, p (v n)) ∧
    Tendsto (fun n => i (v n)) atTop (𝓝 (i u)) ∧ Tendsto (fun n => ν (v n - u)) atTop (𝓝 0))
    (hx : x ∈ limitSpace i ν) : ∃ u, TendsToBy i ν u x ∧ ∀ n, p (u n) := by
  obtain ⟨u, hu⟩ := hx
  have key (n : ℕ) : ∃ v, p v ∧ ‖i (v - u n)‖ < 1 / ((n : ℝ) + 1) ∧
      ν (v - u n) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨v, hv, h1, h2⟩ := h (u n)
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨m, hm, hm'⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 h1).eventually_lt_const hn |>.and
      (h2.eventually_lt_const hn)).exists
    exact ⟨v m, hv m, by rwa [map_sub], hm'⟩
  choose v hv h1 h2 using key
  have h3 : TendsToBy i ν (v - u) 0 := tendsToBy_zero
    (squeeze_zero_norm (fun n => (h1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    (squeeze_zero (fun _ => apply_nonneg ν _) (fun n => (h2 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨v, by simpa using h3.add hu, hv⟩

/-- A bound for all larger numbers is a bound for the number. -/
private theorem le_of_forall_lt_mul {a b c d : ℝ} (h : ∀ r, c < r → a ≤ b * (d + r)) :
    a ≤ b * (d + c) := by
  have hc : Continuous fun r : ℝ => b * (d + r) := by fun_prop
  exact ge_of_tendsto ((hc.tendsto c).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Ioi c) h)

/-- **Images of limits** under an operator which maps good elements to good ones and is bounded in
the sizes. -/
theorem exists_limitSize_map_le (hj : Function.Injective j) {T : W →L[ℝ] E} {K : ℝ≥0}
    (hT : ∀ u, ∃ v, T (i u) = j v ∧ μ v ≤ K * ν u) (x : limitSpace i ν) :
    ∃ h : T x ∈ limitSpace j μ, limitSize j μ ⟨T x, h⟩ ≤ K * limitSize i ν x := by
  choose g hg hgν using hT
  have hsub (a b : U) : g a - g b = g (a - b) := hj <| by
    rw [map_sub, ← hg, ← hg, ← hg, map_sub, map_sub]
  have key {u : ℕ → U} (hu : TendsToBy i ν u x) : TendsToBy j μ (fun n => g (u n)) (T x) :=
    ⟨by simpa only [Function.comp_def, hg] using (T.continuous.tendsto _).comp hu.tendsto,
      squeeze_zero (fun _ => apply_nonneg μ _) (fun n => (congrArg μ (hsub _ _)).trans_le (hgν _))
        (by simpa using hu.tendsto_sub.const_mul (K : ℝ))⟩
  obtain ⟨u, hu⟩ := x.2
  refine ⟨⟨_, key hu⟩, ?_⟩
  have h := le_of_forall_lt_mul (a := limitSize j μ ⟨T x, _, key hu⟩) (b := K) (d := 0)
    (c := limitSize i ν x) fun r hr => by
      obtain ⟨v, hv, hv'⟩ := exists_tendsToBy hr
      refine limitSize_le_of_le (key hv) (b := fun _ => K * (0 + r)) ?_ tendsto_const_nhds
      filter_upwards [hv'] with n hn
      rw [zero_add]
      exact (hgν _).trans (mul_le_mul_of_nonneg_left hn.le K.coe_nonneg)
  rwa [zero_add] at h

/-- The operator `B` maps good elements to good ones, and is bounded by `K` in the sizes up to the
order `k`. -/
def IsTame (i : U →ₗ[ℝ] W) (j : V →ₗ[ℝ] E) (ν : ℕ → Seminorm ℝ U) (μ : ℕ → Seminorm ℝ V) (k : ℕ)
    (K : ℝ≥0) (B : W →L[ℝ] E) : Prop :=
  ∀ u, ∃ v, B (i u) = j v ∧ ∀ m ≤ k, μ m v ≤ K * ν m u

/-- The operator `L` maps good elements to good ones and gains regularity: its solutions with good
right sides are good, and the right sides bound one order more of the solutions. -/
structure IsGaining (i : U →ₗ[ℝ] W) (j : V →ₗ[ℝ] E) (ν : ℕ → Seminorm ℝ U)
    (μ : ℕ → Seminorm ℝ V) (L : W →L[ℝ] E) : Prop where
  denseRange_left : DenseRange i
  denseRange_right : DenseRange j
  injective : Function.Injective j
  monotone_left : Monotone ν
  monotone_right : Monotone μ
  isFredholm : L.IsFredholm
  exists_eq (u : U) : ∃ v, L (i u) = j v
  exists_solution {x : W} {v : V} : L x = j v → ∃ u, i u = x
  exists_le_norm : ∃ C, ∀ u, ν 0 u ≤ C * ‖i u‖
  exists_le (k : ℕ) : ∃ C, ∀ u v, L (i u) = j v → ν (k + 1) u ≤ C * (ν k u + μ k v)

/-- A size on a finite-dimensional space is small near zero. -/
private theorem tendsto_size (μ : Seminorm ℝ V) {p : ℕ} (t : (Fin p → ℝ) →ₗ[ℝ] V)
    {c : ℕ → Fin p → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    Tendsto (fun n => μ (t (c n))) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun n => ∑ l, |c n l| * μ (t fun m => if l = m then 1 else 0))
    (fun _ => apply_nonneg μ _) (fun n => ?_) ?_
  · rw [LinearMap.pi_apply_eq_sum_univ]
    refine (Finset.le_sum_of_subadditive μ (map_zero μ).le (map_add_le_add μ) _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun l _ => map_smul_eq_mul μ _ _
  · have h : Continuous fun c : Fin p → ℝ =>
        ∑ l, |c l| * μ (t fun m => if l = m then 1 else 0) := by fun_prop
    simpa [Function.comp_def] using (h.tendsto 0).comp hc

section Gain

variable {ν : ℕ → Seminorm ℝ U} {μ : ℕ → Seminorm ℝ V} {L : W →L[ℝ] E} (h : IsGaining i j ν μ L)
include h

/-- The norm and the right side bound all sizes of a solution. -/
private theorem IsGaining.exists_le_of_eq (k : ℕ) :
    ∃ C : ℝ≥0, ∀ u v, L (i u) = j v → ν (k + 1) u ≤ C * (‖i u‖ + μ k v) := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := h.exists_le 0
    obtain ⟨D, hD⟩ := h.exists_le_norm
    refine ⟨C.toNNReal * (D.toNNReal + 1), fun u v huv => (hC u v huv).trans ?_⟩
    have h1 := (hD u).trans (mul_le_mul_of_nonneg_right D.le_coe_toNNReal (norm_nonneg _))
    have h2 := apply_nonneg (μ 0) v
    have h3 := apply_nonneg (ν 0) u
    refine (mul_le_mul_of_nonneg_right C.le_coe_toNNReal (by positivity)).trans ?_
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.toNNReal.coe_nonneg
    nlinarith [norm_nonneg (i u), D.toNNReal.coe_nonneg, mul_nonneg D.toNNReal.coe_nonneg h2]
  | succ k ih =>
    obtain ⟨C, hC⟩ := h.exists_le (k + 1)
    obtain ⟨D, hD⟩ := ih
    refine ⟨C.toNNReal * (D + 1), fun u v huv => (hC u v huv).trans ?_⟩
    have h1 := hD u v huv
    have h2 := apply_nonneg (μ k) v
    have h3 := apply_nonneg (ν (k + 1)) u
    have h4 : μ k v ≤ μ (k + 1) v := h.monotone_right k.le_succ v
    refine (mul_le_mul_of_nonneg_right C.le_coe_toNNReal (by linarith)).trans ?_
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.toNNReal.coe_nonneg
    nlinarith [norm_nonneg (i u), D.coe_nonneg, mul_le_mul_of_nonneg_left h4 D.coe_nonneg]

/-- Good elements represent the cokernel. -/
private theorem IsGaining.exists_surjective : ∃ (p : ℕ) (t : (Fin p → ℝ) →ₗ[ℝ] V),
    Function.Surjective (L.coprod (j ∘ₗ t).toContinuousLinearMap) := by
  have : FiniteDimensional ℝ (E ⧸ L.range) := h.isFredholm.finite_coker
  have : IsClosed (L.range : Set E) := h.isFredholm.isClosed_range
  have h1 : IsClosed (LinearMap.range (L.range.mkQ ∘ₗ j) : Set (E ⧸ L.range)) :=
    Submodule.closed_of_finiteDimensional _
  have h2 : DenseRange (L.range.mkQ ∘ₗ j) :=
    L.range.mkQ_surjective.denseRange.comp h.denseRange_right continuous_quot_mk
  have h3 : Function.Surjective (L.range.mkQ ∘ₗ j) :=
    range_eq_univ.1 (h1.closure_eq.symm.trans h2.closure_range)
  let e := Module.finBasis ℝ (E ⧸ L.range)
  choose z hz using fun l => h3 (e l)
  refine ⟨_, Fintype.linearCombination ℝ z, fun y => ?_⟩
  have h4 : L.range.mkQ (j (Fintype.linearCombination ℝ z (e.repr (L.range.mkQ y)))) =
      L.range.mkQ y := by
    conv_rhs => rw [← e.sum_repr (L.range.mkQ y)]
    rw [Fintype.linearCombination_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, map_smul, ← hz l]; rfl
  obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 h4.symm
  exact ⟨(x, e.repr (L.range.mkQ y)), by simpa using eq_sub_iff_add_eq.1 hx⟩

variable [CompleteSpace W] [CompleteSpace E]

/-- The solutions of the operator itself are regular. -/
private theorem IsGaining.exists_limitSize_le_of_eq (k : ℕ) :
    ∃ C : ℝ≥0, ∀ (x : W) (hx : L x ∈ limitSpace j (μ k)), ∃ hx' : x ∈ limitSpace i (ν (k + 1)),
      limitSize i (ν (k + 1)) ⟨x, hx'⟩ ≤ C * (‖x‖ + limitSize j (μ k) ⟨L x, hx⟩) := by
  obtain ⟨C, hC⟩ := h.exists_le_of_eq k
  obtain ⟨p, t, ht⟩ := h.exists_surjective
  obtain ⟨D, -, hD⟩ := (L.coprod (j ∘ₗ t).toContinuousLinearMap).exists_preimage_norm_le ht
  choose S hS hSD using hD
  have key {x : W} {f : ℕ → V} (hf : TendsToBy j (μ k) f (L x)) : ∃ (u : ℕ → U) (g : ℕ → V),
      TendsToBy i (ν (k + 1)) u x ∧ (∀ n, L (i (u n)) = j (g n)) ∧
        Tendsto (fun n => μ k (g n - f n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => S (j (f n) - L x)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hSD _)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hf.tendsto).const_mul D)
    have h1 (n : ℕ) : L (x + (S (j (f n) - L x)).1) = j (f n - t (S (j (f n) - L x)).2) := by
      have h2 : L (S (j (f n) - L x)).1 + j (t (S (j (f n) - L x)).2) = j (f n) - L x :=
        hS (j (f n) - L x)
      rw [map_add, map_sub, eq_sub_iff_add_eq, add_assoc, h2, add_sub_cancel]
    choose u hu using fun n => h.exists_solution (h1 n)
    have h2 : Tendsto (fun n => μ k (t (S (j (f n) - L x)).2)) atTop (𝓝 0) :=
      tendsto_size _ t ((continuous_snd.tendsto (0 : W × (Fin p → ℝ))).comp h0)
    have h3 : Tendsto (fun n => i (u n)) atTop (𝓝 x) := by
      simp only [hu]
      simpa using ((continuous_fst.tendsto (0 : W × (Fin p → ℝ))).comp h0).const_add x
    have h4 : TendsToBy j (μ k) (fun n => f n - t (S (j (f n) - L x)).2) (L x) := by
      have h5 := (hf.add ((tendsToBy_zero (u := fun n => t (S (j (f n) - L x)).2) ?_ h2).const_smul
        (-1)))
      · simpa [sub_eq_add_neg, Pi.add_def, Pi.smul_def] using h5
      · exact ((j ∘ₗ t).continuous_of_finiteDimensional.tendsto' 0 0 (map_zero _)).comp
          ((continuous_snd.tendsto (0 : W × (Fin p → ℝ))).comp h0)
    have h5 (n : ℕ) : L (i (u n)) = j (f n - t (S (j (f n) - L x)).2) := by rw [hu, h1]
    refine ⟨u, _, ⟨h3, ?_⟩, h5, by simpa using h2⟩
    have h6 : Tendsto (fun n : ℕ × ℕ => ‖i (u n.1 - u n.2)‖) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using ((h3.comp tendsto_fst).sub (h3.comp tendsto_snd)).norm
    refine squeeze_zero (fun _ => apply_nonneg _ _) (fun n => hC _ _ ?_)
      (by simpa using (h6.add h4.tendsto_sub).const_mul (C : ℝ))
    rw [map_sub, map_sub, h5, h5, ← map_sub]
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨f, hf⟩ := hx
  obtain ⟨u, g, hu, -⟩ := key hf
  refine ⟨⟨u, hu⟩, le_of_forall_lt_mul fun r hr => ?_⟩
  obtain ⟨f, hf, hr⟩ := exists_tendsToBy hr
  obtain ⟨u, g, hu, hg, hfg⟩ := key hf
  refine limitSize_le_of_le hu (b := fun n => C * (‖i (u n)‖ + (r + μ k (g n - f n)))) ?_
    (by simpa using (hu.tendsto.norm.add (hfg.const_add r)).const_mul (C : ℝ))
  filter_upwards [hr] with n hn
  refine (hC _ _ (hg n)).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) C.coe_nonneg)
  have h1 := map_add_le_add (μ k) (f n) (g n - f n)
  rw [add_sub_cancel] at h1
  exact h1.trans (add_le_add_left hn.le _)

end Gain

/-- **Solutions are regular**, with uniform bounds, also after tame perturbations. -/
theorem IsGaining.exists_limitSize_le [CompleteSpace W] [CompleteSpace E] {ν : ℕ → Seminorm ℝ U}
    {μ : ℕ → Seminorm ℝ V} {L : W →L[ℝ] E} (h : IsGaining i j ν μ L) (k : ℕ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ B : W →L[ℝ] E, IsTame i j ν μ k K B →
      ∀ (x : W) (hx : (L + B) x ∈ limitSpace j (μ k)), ∃ hx' : x ∈ limitSpace i (ν (k + 1)),
        limitSize i (ν (k + 1)) ⟨x, hx'⟩ ≤ C * (‖x‖ + limitSize j (μ k) ⟨(L + B) x, hx⟩) := by
  suffices H : ∀ m ≤ k + 1, ∃ C : ℝ≥0, ∀ B : W →L[ℝ] E, IsTame i j ν μ k K B →
      ∀ (x : W) (hx : (L + B) x ∈ limitSpace j (μ k)), ∃ hx' : x ∈ limitSpace i (ν m),
        limitSize i (ν m) ⟨x, hx'⟩ ≤ C * (‖x‖ + limitSize j (μ k) ⟨(L + B) x, hx⟩) from
    H (k + 1) le_rfl
  intro m
  induction m with
  | zero =>
    obtain ⟨C, hC⟩ := h.exists_le_norm
    refine fun _ => ⟨C.toNNReal, fun B _ x hx => ?_⟩
    have hC' (u : U) : ν 0 u ≤ C.toNNReal * ‖i u‖ :=
      (hC u).trans (mul_le_mul_of_nonneg_right C.le_coe_toNNReal (norm_nonneg _))
    obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 (h.denseRange_left x)
    choose u hu using hy
    obtain rfl : y = fun n => i (u n) := funext fun n => (hu n).symm
    have h1 : Tendsto (fun n : ℕ × ℕ => ‖i (u n.1 - u n.2)‖) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using ((hyx.comp tendsto_fst).sub (hyx.comp tendsto_snd)).norm
    have h2 : TendsToBy i (ν 0) u x := ⟨hyx, squeeze_zero (fun _ => apply_nonneg _ _)
      (fun _ => hC' _) (by simpa using h1.const_mul (C.toNNReal : ℝ))⟩
    exact ⟨⟨u, h2⟩, (limitSize_le_of_le h2 (.of_forall fun _ => hC' _)
      (hyx.norm.const_mul _)).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (apply_nonneg _ _)) C.toNNReal.coe_nonneg)⟩
  | succ m ih =>
    intro hm
    obtain ⟨C, hC⟩ := ih (by lia)
    obtain ⟨D, hD⟩ := h.exists_limitSize_le_of_eq m
    refine ⟨D * (1 + K * C), fun B hB x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hC B hB x hx
    obtain ⟨h3, h4⟩ := exists_limitSize_map_le (ν := ν m) (μ := μ m) h.injective
      (fun u => (hB u).imp fun v hv => ⟨hv.1, hv.2 m (by lia)⟩) ⟨x, h1⟩
    obtain ⟨h5, h6⟩ := exists_limitSize_map_le (i := j) (ν := μ k) (μ := μ m) (K := 1)
      (T := .id ℝ E) h.injective (fun v => ⟨v, rfl, by
        simpa using h.monotone_right (show m ≤ k by lia) v⟩) ⟨(L + B) x, hx⟩
    have h7 : L x = (L + B) x - B x := by simp
    have h8 : L x ∈ limitSpace j (μ m) := h7 ▸ sub_mem h5 h3
    obtain ⟨h9, h10⟩ := hD x h8
    refine ⟨h9, h10.trans ?_⟩
    have e : (⟨L x, h8⟩ : limitSpace j (μ m)) = ⟨_, h5⟩ - ⟨_, h3⟩ := Subtype.ext h7
    have h11 := (map_sub_le_add (limitSize j (μ m)) ⟨_, h5⟩ ⟨_, h3⟩).trans (add_le_add h6 h4)
    rw [e, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ D.coe_nonneg
    refine (add_le_add_right h11 _).trans ?_
    have h12 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    rw [NNReal.coe_one, one_mul, add_mul, one_mul, mul_assoc]
    linarith

end FurtherProofs.Orbifold
