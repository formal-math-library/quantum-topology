/-
A contracted splitting of the flat bundle into lines gives singular value gaps.
-/
import Canon.Lemmas.FurtherNotions.Anosov.CodedFlow
import Canon.Lemmas.FurtherNotions.Anosov.CompoundGap

/-!
# Singular value gaps from a splitting into lines

If the flat bundle of a representation splits into continuous parallel lines, and the flow contracts
the quotients of the lengths in an earlier and a later line exponentially, then the singular values
of the representation separate exponentially along the flow.

## Main results

* `FurtherNotions.Anosov.ratio_le_of_split`
* `FurtherNotions.Anosov.CodedFlow.exists_ratio_le_of_split`
-/

open Matrix Module FockGoncharov
open scoped Matrix.Norms.L2Operator MatrixGroups

namespace FurtherNotions.Anosov

variable {m : ℕ}

/-- **A gap from a splitting.**  If the inverse of `A` stretches the first `p + 1` lines of a
splitting much less than the other ones, then `A` has a gap between its singular values. -/
theorem ratio_le_of_split (A : GL (Fin m) ℝ) {P : Fin m → Matrix (Fin m) (Fin m) ℝ}
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (hsum : ∑ i, P i = 1)
    (htr : ∀ i, (P i).trace = 1) {p : ℕ} (hp : p + 1 < m) {ε : ℝ}
    (hε : ∀ i j : Fin m, i < j → ‖A⁻¹.val * P i‖ * ‖P j * A.val‖ ≤ ε) :
    ratio A p ≤ m ^ 2 * ε := by
  classical
  set s : Finset (Fin m) := Finset.univ.filter fun i => (i : ℕ) < p + 1 with hs
  set Q := ∑ i ∈ s, P i with hQ
  have hQc : 1 - Q = ∑ i ∈ sᶜ, P i := by
    rw [← hsum, hQ, ← Finset.sum_add_sum_compl s P, add_sub_cancel_left]
  have hQQ : Q * Q = Q := by
    rw [hQ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_congr rfl fun j _ => hP i j, Finset.sum_ite_eq, if_pos hi]
  have hQt : Q.trace = (p + 1 : ℕ) := by
    rw [hQ, trace_sum, Finset.sum_congr rfl fun i _ => htr i, Finset.sum_const, nsmul_eq_mul,
      mul_one, hs, Fin.card_filter_val_lt, min_eq_right hp.le]
  have hrank := finrank_range_toEuclideanLin hQQ hQt
  set R := LinearMap.range (toEuclideanLin Q)
  have hRfix : ∀ z ∈ R, toEuclideanLin Q z = z := by
    rintro _ ⟨u, rfl⟩
    rw [← toEuclideanLin_mul_apply, hQQ]
  have hσ := singularValue_pos A (k := p) (by omega)
  -- the larger of the two singular values
  have h1 : 1 ≤ ‖A⁻¹.val * Q‖ * singularValue A.val p := by
    have hfix : ∀ u ∈ R.map (toEuclideanLin A⁻¹.val),
        ‖u‖ ≤ ‖A⁻¹.val * Q‖ * ‖toEuclideanLin A.val u‖ := by
      rintro _ ⟨z, hz, rfl⟩
      have h2 : toEuclideanLin A.val (toEuclideanLin A⁻¹.val z) = z := by
        rw [← toEuclideanLin_mul_apply, Units.mul_inv, toEuclideanLin_one_apply]
      rw [h2]
      conv_lhs => rw [← hRfix z hz, ← toEuclideanLin_mul_apply]
      exact norm_toEuclideanLin_le _ _
    have hN : 0 < ‖A⁻¹.val * Q‖ := by
      refine norm_pos_iff.2 fun h0 => ?_
      have : Q = 0 := by rw [← one_mul Q, ← Units.mul_inv A, mul_assoc, h0, mul_zero]
      rw [this, trace_zero] at hQt
      exact absurd hQt (by positivity)
    have h2 : ‖A⁻¹.val * Q‖⁻¹ ≤ singularValue A.val p := by
      refine le_singularValues _ (W := R.map (toEuclideanLin A⁻¹.val))
        (by rw [finrank_map_toEuclideanLin, hrank]; omega) fun u hu => ?_
      rw [inv_mul_le_iff₀ hN]
      exact hfix u hu
    rwa [inv_le_iff_one_le_mul₀ hN, mul_comm] at h2
  -- the smaller one
  have h2 : singularValue A.val (p + 1) ≤ ‖(1 - Q) * A.val‖ := by
    refine singularValues_le _ (W := LinearMap.ker (toEuclideanLin (Q * A.val))) ?_ (norm_nonneg _)
      fun u hu => ?_
    · have h3 := (toEuclideanLin (Q * A.val)).finrank_range_add_finrank_ker
      have h4 : finrank ℝ (LinearMap.range (toEuclideanLin (Q * A.val))) ≤ p + 1 := by
        rw [← hrank]
        refine Submodule.finrank_mono ?_
        rintro _ ⟨u, rfl⟩
        exact ⟨toEuclideanLin A.val u, (toEuclideanLin_mul_apply _ _ _).symm⟩
      omega
    · have h3 : toEuclideanLin A.val u = toEuclideanLin ((1 - Q) * A.val) u := by
        rw [sub_mul, one_mul, map_sub, LinearMap.sub_apply, LinearMap.mem_ker.1 hu, sub_zero]
      rw [h3]
      exact norm_toEuclideanLin_le _ _
  have h3 : ‖A⁻¹.val * Q‖ ≤ ∑ i ∈ s, ‖A⁻¹.val * P i‖ := by
    rw [hQ, Finset.mul_sum]
    exact norm_sum_le _ _
  have h4 : ‖(1 - Q) * A.val‖ ≤ ∑ j ∈ sᶜ, ‖P j * A.val‖ := by
    rw [hQc, Finset.sum_mul]
    exact norm_sum_le _ _
  have hε0 : 0 ≤ ε := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (hε ⟨p, by omega⟩ ⟨p + 1, hp⟩ (Fin.mk_lt_mk.2 (Nat.lt_succ_self p)))
  have h5 : (∑ i ∈ s, ‖A⁻¹.val * P i‖) * ∑ j ∈ sᶜ, ‖P j * A.val‖ ≤ m ^ 2 * ε := by
    rw [Finset.sum_mul_sum]
    have hcard : ∀ t : Finset (Fin m), t.card ≤ m := fun t =>
      t.card_le_univ.trans_eq (Fintype.card_fin m)
    calc _ ≤ ∑ i ∈ s, ∑ j ∈ sᶜ, ε := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          hε i j (Fin.lt_def.2 (by
            have a1 := (Finset.mem_filter.1 hi).2
            have a2 : ¬ (j : ℕ) < p + 1 := fun h => (Finset.mem_compl.1 hj)
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            omega))
      _ = (s.card : ℝ) * (sᶜ.card * ε) := by simp
      _ ≤ m * (m * ε) := by gcongr <;> exact hcard _
      _ = _ := by ring
  rw [ratio, div_le_iff₀ hσ]
  calc _ ≤ ‖(1 - Q) * A.val‖ * (‖A⁻¹.val * Q‖ * singularValue A.val p) :=
        h2.trans (le_mul_of_one_le_right (norm_nonneg _) h1)
    _ ≤ (∑ j ∈ sᶜ, ‖P j * A.val‖) * ((∑ i ∈ s, ‖A⁻¹.val * P i‖) * singularValue A.val p) :=
        mul_le_mul h4 (mul_le_mul_of_nonneg_right h3 hσ.le) (mul_nonneg (norm_nonneg _) hσ.le)
          ((norm_nonneg _).trans h4)
    _ = (∑ i ∈ s, ‖A⁻¹.val * P i‖) * (∑ j ∈ sᶜ, ‖P j * A.val‖) * singularValue A.val p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 hσ.le

theorem norm_le_of_forall {A : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ z, ‖toEuclideanLin A z‖ ≤ K * ‖z‖) : ‖A‖ ≤ K :=
  (toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A).opNorm_le_bound hK h

theorem norm_mul_norm_le_of_forall {A B : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ z u, ‖toEuclideanLin A z‖ * ‖toEuclideanLin B u‖ ≤ K * (‖z‖ * ‖u‖)) :
    ‖A‖ * ‖B‖ ≤ K := by
  rcases (norm_nonneg A).eq_or_lt with hA | hA
  · rwa [← hA, zero_mul]
  rw [mul_comm, ← le_div_iff₀ hA]
  refine norm_le_of_forall (by positivity) fun u => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  rcases (norm_nonneg (toEuclideanLin B u)).eq_or_lt with hu | hu
  · rw [← hu, zero_mul]
    positivity
  rw [mul_comm, ← le_div_iff₀ hu]
  refine norm_le_of_forall (by positivity) fun z => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hu]
  exact (h z u).trans_eq (by ring)

/-- If the lengths in each line grow less than those in the next one, they grow less than those in
every later line. -/
theorem mul_le_pow_mul_of_lt {P : Fin m → Matrix (Fin m) (Fin m) ℝ}
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (htr : ∀ i, (P i).trace = 1)
    {n₀ n₁ : (Fin m → ℝ) → ℝ} (h₀ : ∀ v, v ≠ 0 → 0 < n₀ v) (h₁ : ∀ v, v ≠ 0 → 0 < n₁ v)
    (h₀' : ∀ v, 0 ≤ n₀ v) (h₁' : ∀ v, 0 ≤ n₁ v) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j : Fin m, (i : ℕ) + 1 = j → ∀ v w, P i *ᵥ v = v → P j *ᵥ w = w →
      n₁ v * n₀ w ≤ K * (n₀ v * n₁ w)) (i j : Fin m) (hij : i < j) (v w : Fin m → ℝ)
    (hv : P i *ᵥ v = v) (hw : P j *ᵥ w = w) :
    n₁ v * n₀ w ≤ K ^ ((j : ℕ) - i) * (n₀ v * n₁ w) := by
  obtain ⟨j, hj⟩ := j
  have hij' : (i : ℕ) + 1 ≤ j := hij
  induction j, hij' using Nat.le_induction generalizing w with
  | base =>
    rw [add_tsub_cancel_left, pow_one]
    exact h i _ rfl v w hv hw
  | succ k hk ih =>
    have hk' : k < m := by omega
    obtain ⟨z, hz⟩ : ∃ z, P ⟨k, hk'⟩ *ᵥ z ≠ 0 := by
      by_contra! hz
      have h0 : P ⟨k, hk'⟩ = 0 := toLin'.injective (LinearMap.ext fun z => by simpa using hz z)
      have := htr ⟨k, hk'⟩
      rw [h0, trace_zero] at this
      exact zero_ne_one this
    set u := P ⟨k, hk'⟩ *ᵥ z
    have hu : P ⟨k, hk'⟩ *ᵥ u = u := by rw [mulVec_mulVec, hP, if_pos rfl]
    have a1 := ih u hk' (Fin.mk_lt_mk.2 hk) hu
    have a2 := h ⟨k, hk'⟩ ⟨k + 1, hj⟩ rfl u w hu hw
    have a3 := mul_le_mul a1 a2 (mul_nonneg (h₁' _) (h₀' _))
      (mul_nonneg (by positivity) (mul_nonneg (h₀' _) (h₁' _)))
    refine le_of_mul_le_mul_right ?_ (mul_pos (h₀ u hz) (h₁ u hz))
    have e : k + 1 - (i : ℕ) = k - i + 1 := by omega
    calc _ = n₁ v * n₀ u * (n₁ u * n₀ w) := by ring
      _ ≤ _ := a3
      _ = _ := by rw [e, pow_succ]; ring

namespace CodedFlow

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] (D : CodedFlow Γ X m)

/-- **Gaps from a contracted splitting.**  If the flat bundle splits into lines and for some metric
the flow contracts the quotients of the lengths in each line and in the next one exponentially, then
the singular values separate exponentially along the flow. -/
theorem exists_ratio_le_of_split {P : Fin m → X → Matrix (Fin m) (Fin m) ℝ}
    (hPc : ∀ i, Continuous (P i)) (hP : ∀ x i j, P i x * P j x = if i = j then P i x else 0)
    (hsum : ∀ x, ∑ i, P i x = 1) (htr : ∀ i x, (P i x).trace = 1)
    (hflow : ∀ i t x, P i (D.flow t x) = P i x)
    (hhol : ∀ i γ x, P i (D.hol γ x) = (D.mat γ).val * P i x * (D.mat γ)⁻¹.val)
    {N : X → (Fin m → ℝ) → ℝ} (hNc : Continuous fun q : X × (Fin m → ℝ) => N q.1 q.2)
    (hN0 : ∀ x v, v ≠ 0 → 0 < N x v) (hNs : ∀ x (r : ℝ) v, N x (r • v) = |r| * N x v)
    (hN : ∀ γ x v, N (D.hol γ x) ((D.mat γ).val *ᵥ v) = N x v) {c C : ℝ} (hc : 0 ≤ c)
    (h : ∀ x t, 0 ≤ t → ∀ i j : Fin m, (i : ℕ) + 1 = j → ∀ v w : Fin m → ℝ, P i x *ᵥ v = v →
      P j x *ᵥ w = w → N (D.flow t x) v * N x w ≤
        C * Real.exp (-c * t) * (N x v * N (D.flow t x) w)) :
    ∃ C', ∀ x ∈ D.core, ∀ t, 0 ≤ t → ∀ γ, D.flow t x ∈ D.tile γ →
      ∀ p, p + 1 < m → ratio (D.mat γ) p ≤ C' * Real.exp (-c * t) := by
  obtain ⟨a, ha0, ha⟩ := exists_norm_bounds
    (N := fun x (v : EuclideanSpace ℝ (Fin m)) => N x v.ofLp)
    (hNc.comp (continuous_fst.prodMk ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
    (fun x v hv => hN0 x _ fun h => hv (WithLp.ofLp_injective 2 h)) (fun x r v => hNs x r _)
    D.isCompact_core
  have hM : ∃ M, 0 ≤ M ∧ ∀ x ∈ D.core, ∀ i, ‖P i x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (D.isCompact_core.image (continuous_finsetSum Finset.univ fun i _ =>
      (hPc i).norm)).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun x hx i => (Finset.single_le_sum
      (f := fun i => ‖P i x‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
        ((hM ⟨x, hx, rfl⟩).trans (le_max_left _ _))⟩
  obtain ⟨M, hM0, hM⟩ := hM
  have hnn : ∀ x v, 0 ≤ N x v := fun x v => by
    rcases eq_or_ne v 0 with rfl | hv
    · have := hNs x 0 0
      rw [zero_smul, abs_zero, zero_mul] at this
      exact this.ge
    · exact (hN0 x v hv).le
  set B := max C 1
  have hB : 1 ≤ B := le_max_right _ _
  refine ⟨m ^ 2 * (a ^ 4 * B ^ m * M ^ 2), fun x hx t ht γ hγ p hp => ?_⟩
  set A := D.mat γ
  set y := (D.hol γ).symm (D.flow t x)
  set E := Real.exp (-c * t)
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h' := mul_le_pow_mul_of_lt (P := fun i => P i x) (fun i j => hP x i j)
    (fun i => htr i x) (fun v hv => hN0 x v hv) (fun v hv => hN0 (D.flow t x) v hv) (hnn x)
    (hnn (D.flow t x)) (K := B * E) (by positivity) fun i j hij v w hv hw =>
      (h x t ht i j hij v w hv hw).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le) (mul_nonneg (hnn _ _) (hnn _ _)))
  have hPy : ∀ j, P j y = A⁻¹.val * P j x * A.val := fun j => by
    have := hhol j γ⁻¹ (D.flow t x)
    rwa [map_inv, map_inv, hflow, _root_.inv_inv] at this
  have hNy : ∀ v : EuclideanSpace ℝ (Fin m),
      N (D.flow t x) v.ofLp = N y (toEuclideanLin A⁻¹.val v).ofLp := fun v => by
    have := hN γ⁻¹ (D.flow t x) v.ofLp
    rw [map_inv, map_inv] at this
    exact this.symm
  rw [mul_assoc]
  refine ratio_le_of_split A (hP x) (hsum x) (fun i => htr i x) hp fun i j hij =>
    norm_mul_norm_le_of_forall (by positivity) fun z u => ?_
  set v := toEuclideanLin (P i x) z
  set w := toEuclideanLin (P j x * A.val) u
  have hv : P i x *ᵥ v.ofLp = v.ofLp := by
    have : toEuclideanLin (P i x) v = v := by rw [← toEuclideanLin_mul_apply, hP, if_pos rfl]
    exact congrArg WithLp.ofLp this
  have hw : P j x *ᵥ w.ofLp = w.ofLp := by
    have : toEuclideanLin (P j x) w = w := by
      rw [← toEuclideanLin_mul_apply, ← mul_assoc, hP, if_pos rfl]
    exact congrArg WithLp.ofLp this
  have hAw : toEuclideanLin A⁻¹.val w = toEuclideanLin (P j y) u := by
    rw [hPy, ← toEuclideanLin_mul_apply, mul_assoc]
  have h1 := h' i j hij v.ofLp w.ofLp hv hw
  rw [hNy, hNy, hAw] at h1
  have hK : (B * E) ^ ((j : ℕ) - i) ≤ B ^ m * E := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hB (by omega))
      (pow_le_of_le_one hE.le hE1 (by omega)) (by positivity) (by positivity)
  have b1 := (ha y hγ (toEuclideanLin A⁻¹.val v)).1
  have b2 := (ha x hx w).1
  have b3 := (ha x hx v).2
  have b4 := (ha y hγ (toEuclideanLin (P j y) u)).2
  have n1 : ‖v‖ ≤ M * ‖z‖ := (norm_toEuclideanLin_le _ _).trans
    (mul_le_mul_of_nonneg_right (hM x hx i) (norm_nonneg z))
  have n2 : ‖toEuclideanLin (P j y) u‖ ≤ M * ‖u‖ := (norm_toEuclideanLin_le _ _).trans
    (mul_le_mul_of_nonneg_right (hM y hγ j) (norm_nonneg u))
  rw [toEuclideanLin_mul_apply]
  calc _ ≤ (a * _) * (a * _) := mul_le_mul b1 b2 (norm_nonneg _) (mul_nonneg ha0.le (hnn _ _))
    _ = a ^ 2 * (_ * _) := by ring
    _ ≤ a ^ 2 * (_ * _) := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    _ ≤ a ^ 2 * (B ^ m * E * ((a * (M * ‖z‖)) * (a * (M * ‖u‖)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hK (mul_le_mul (b3.trans ?_) (b4.trans ?_)
          (hnn _ _) (by positivity)) (mul_nonneg (hnn _ _) (hnn _ _)) (by positivity)) (sq_nonneg a)
        · gcongr
        · gcongr
    _ = _ := by ring

end CodedFlow

end FurtherNotions.Anosov
