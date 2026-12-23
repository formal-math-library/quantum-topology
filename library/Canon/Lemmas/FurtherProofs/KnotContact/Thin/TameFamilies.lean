/-
Common bounds for families of wavy strands.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Tame
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounds for families of wavy strands

## Main results

* `KnotContact.Thin.eventually_forall_isSteep`, `KnotContact.Thin.exists_forall_isTame`: compact
  families of wavy strands, and of sliced ones, have a common bound.
* `KnotContact.Thin.IsSliced.exists_isTame`: sliced strands have a bound.
-/

open Filter Set Asymptotics Function
open scoped Topology ContDiff

noncomputable section

namespace KnotContact.Thin

private theorem deriv_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ × ℝ) :
    deriv (fun θ => f (x.1, θ)) x.2 = fderiv ℝ f x (0, 1) := by
  have h : HasDerivAt (fun θ => (x.1, θ)) ((0, 1) : ℝ × ℝ) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact (HasFDerivAt.comp_hasDerivAt (f := fun θ => (x.1, θ)) x.2
    (hf.differentiable (by simp) x).hasFDerivAt h).deriv

/-- The derivative in the second variable is smooth. -/
private theorem contDiff_deriv_snd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => deriv (fun θ => f (x.1, θ)) x.2 := by
  simp_rw [deriv_snd hf]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Of two functions one is bounded by the other for the parameters of a compact set if the zeros of
the latter are simple, zeros of the former, and the same for all parameters. -/
private theorem eventually_abs_le {T : Set ℝ} (hT : IsCompact T) {P : ℝ} (hP : 0 < P)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfP : ∀ t ∈ T, Periodic (fun θ => f (t, θ)) P) (hgP : ∀ t ∈ T, Periodic (fun θ => g (t, θ)) P)
    (h0 : ∀ t ∈ T, ∀ θ, g (t, θ) = 0 → deriv (fun θ => g (t, θ)) θ ≠ 0 ∧
      ∀ t' ∈ T, f (t', θ) = 0 ∧ g (t', θ) = 0) :
    ∀ᶠ C in atTop, ∀ t ∈ T, ∀ θ, |f (t, θ)| ≤ C * |g (t, θ)| := by
  have h1 : f =O[𝓟 (T ×ˢ Icc 0 P)] g := by
    refine (hT.prod isCompact_Icc).induction_on (p := fun s => f =O[𝓟 s] g) (by simp)
      (fun s s' hs h => h.mono (principal_mono.2 hs)) (fun s s' h h' => ?_) fun x hx => ?_
    · rw [← sup_principal]
      exact h.sup h'
    suffices h : f =O[𝓝[T ×ˢ Icc 0 P] x] g by
      obtain ⟨C, hC⟩ := h.bound
      exact ⟨_, hC, .of_bound C (eventually_principal.2 fun x hx => hx)⟩
    by_cases hx0 : g x = 0
    · obtain ⟨h2, h3⟩ := h0 x.1 hx.1 x.2 hx0
      have hlim : Tendsto (fun y : ℝ × ℝ => (y, (y.1, x.2))) (𝓝[T ×ˢ Icc 0 P] x) (𝓝 (x, x)) :=
        ((show Continuous fun y : ℝ × ℝ => (y, (y.1, x.2)) by fun_prop).tendsto' x (x, x)
          rfl).mono_left nhdsWithin_le_nhds
      have hsub (y : ℝ × ℝ) : y - (y.1, x.2) = (y.2 - x.2) • (0, 1) := by ext <;> simp
      have hle : (fun y : ℝ × ℝ => (y.2 - x.2) • ((0, 1) : ℝ × ℝ)) =O[𝓝[T ×ˢ Icc 0 P] x]
          fun y => y.2 - x.2 := .of_bound 1 (.of_forall fun y => by simp)
      have hS : ∀ᶠ y in 𝓝[T ×ˢ Icc 0 P] x, f (y.1, x.2) = 0 ∧ g (y.1, x.2) = 0 :=
        eventually_nhdsWithin_of_forall fun y hy => h3 y.1 hy.1
      have h4 := ((hf.contDiffAt (x := x)).hasStrictFDerivAt (by simp)).isBigO_sub.comp_tendsto hlim
      have h5 := ((hg.contDiffAt (x := x)).hasStrictFDerivAt (by simp)).isLittleO.comp_tendsto hlim
      simp only [comp_def, hsub, map_smul, smul_eq_mul] at h4 h5
      rw [← deriv_snd hg x] at h5
      have h6 := isBigO_self_const_mul h2 (fun y : ℝ × ℝ => y.2 - x.2) (𝓝[T ×ˢ Icc 0 P] x)
      refine IsBigO.congr' (((h4.trans hle).trans h6).trans
        (h5.trans_isBigO (hle.trans h6)).right_isBigO_add) ?_ ?_
      · filter_upwards [hS] with y hy
        rw [hy.1, sub_zero]
      · filter_upwards [hS] with y hy
        simp only [hy.2]
        ring
    · exact (hf.continuous.continuousAt.isBigO_one ℝ |>.trans
        ((isBigO_const_left_iff_pos_le_norm one_ne_zero).2 ⟨_, half_pos (norm_pos_iff.2 hx0),
          (hg.continuous.continuousAt.norm.eventually_const_lt
            (half_lt_self (norm_pos_iff.2 hx0))).mono fun _ => le_of_lt⟩)).mono nhdsWithin_le_nhds
  obtain ⟨C₀, hC₀⟩ := h1.bound
  filter_upwards [eventually_ge_atTop C₀] with C hC t ht θ
  obtain ⟨y, hy, hxy⟩ := (show Periodic (fun θ => (f (t, θ), g (t, θ))) P from
    fun θ => Prod.ext (hfP t ht θ) (hgP t ht θ)).exists_mem_Ico₀ hP θ
  obtain ⟨h1, h2⟩ := Prod.mk_inj.1 hxy
  rw [h1, h2]
  exact (eventually_principal.1 hC₀ (t, y) ⟨ht, Ico_subset_Icc_self hy⟩).trans
    (mul_le_mul_of_nonneg_right hC (abs_nonneg _))

theorem sin_slice_add_pi (m : ℕ) (t : ℝ) :
    Real.sin (2 * m * (t + Real.pi)) = Real.sin (2 * m * t) := by
  refine (congrArg Real.sin ?_).trans (Real.sin_add_nat_mul_two_pi _ m)
  ring

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)}

section

variable {r z : Fin n → ℝ → ℝ}

theorem deriv_distance (h : Braid.IsConfLoop ρ r z) (i j : Fin n) :
    deriv (fun t => (r i t - r j t) ^ 2 + (z i t - z j t) ^ 2) = fun t =>
      2 * ((r i t - r j t) * (deriv (r i) t - deriv (r j) t) +
        (z i t - z j t) * (deriv (z i) t - deriv (z j) t)) := by
  funext t
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasDerivAt f (deriv f t) t :=
    fun hf => (hf.differentiable (by simp) t).hasDerivAt
  refine ((((hd (h.contDiff_r i)).sub (hd (h.contDiff_r j))).pow 2).add
    (((hd (h.contDiff_z i)).sub (hd (h.contDiff_z j))).pow 2)).deriv.trans ?_
  simp
  ring

theorem deriv_width (h : Braid.IsConfLoop ρ r z) (i j : Fin n) :
    deriv (fun t => r i t + r j (t + Real.pi)) = fun t =>
      deriv (r i) t + deriv (r j) (t + Real.pi) := by
  funext t
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt f (deriv f t) t :=
    fun hf t => (hf.differentiable (by simp) t).hasDerivAt
  exact ((hd (h.contDiff_r i) t).add ((hd (h.contDiff_r j) _).comp_add_const t Real.pi)).deriv

end

private theorem periodic_deriv {f : ℝ → ℝ} {P : ℝ} (hf : Periodic f P) :
    Periodic (deriv f) P := fun x => by
  rw [← deriv_comp_add_const, show (fun y => f (y + P)) = f from funext hf]

private theorem periodic_sin (m N : ℕ) :
    Periodic (fun θ => Real.sin (2 * m * θ)) (N * (2 * Real.pi)) := fun θ => by
  refine (congrArg Real.sin ?_).trans (Real.sin_add_nat_mul_two_pi _ (2 * m * N))
  push_cast
  ring

/-- The waves of a compact family are steep between the slices, with a common bound. -/
theorem eventually_abs_sin_le {T : Set ℝ} (hT : IsCompact T) {N : ℕ} (hN : 0 < N)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t ∈ T, Periodic (fun θ => f (t, θ)) (N * (2 * Real.pi)))
    (h0 : ∀ t ∈ T, ∀ θ, Real.sin (2 * m * θ) = 0 → deriv (fun θ => f (t, θ)) θ = 0)
    (hw : ∀ t ∈ T, IsWave m fun θ => f (t, θ)) :
    ∀ᶠ C in atTop, ∀ t ∈ T, ∀ θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (fun θ => f (t, θ)) θ| := by
  refine eventually_abs_le (f := fun x => Real.sin (2 * m * x.2)) hT (by positivity) (by fun_prop)
    (contDiff_deriv_snd hf) (fun _ _ => periodic_sin m N) (fun t ht => periodic_deriv (hp t ht))
      fun t ht θ h1 => ?_
  have h2 : Real.sin (2 * m * θ) = 0 := by
    by_contra h3
    have := (hw t ht).deriv_mul_neg θ h3
    simp only [h1, zero_mul, lt_irrefl] at this
  exact ⟨fun h3 => by
    have := (hw t ht).deriv_deriv_mul_neg θ h2
    simp_all, fun t' ht' => ⟨h2, h0 t' ht' θ h2⟩⟩

private theorem periodic_strand {f : Fin n → ℝ → ℝ}
    (hf : ∀ i θ, f i (θ + 2 * Real.pi) = f (ρ i) θ) (i : Fin n) :
    Periodic (f i) (orderOf ρ * (2 * Real.pi)) := fun θ => by
  rw [Braid.shift_nat_mul hf, pow_orderOf_eq_one, Equiv.Perm.one_apply]

section Family

variable {T : Set ℝ} {r z : Fin n → ℝ × ℝ → ℝ}

/-- **Compact families of wavy strands have a common bound.** -/
theorem eventually_forall_isSteep (hm : 0 < m) (hT : IsCompact T) (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (h : ∀ t ∈ T, IsWavy m ρ (fun i θ => r i (t, θ)) fun i θ => z i (t, θ)) :
    ∀ᶠ C in atTop, ∀ t ∈ T, IsSteep m C ρ (fun i θ => r i (t, θ)) fun i θ => z i (t, θ) := by
  have hN : 0 < orderOf ρ := orderOf_pos ρ
  have hP : 0 < orderOf ρ * (2 * Real.pi) := by positivity
  have hpr (i t) (ht : t ∈ T) := periodic_strand (f := fun i θ => r i (t, θ)) (h t ht).shift_r i
  have hpz (i t) (ht : t ∈ T) := periodic_strand (f := fun i θ => z i (t, θ)) (h t ht).shift_z i
  have hsin := periodic_sin m (orderOf ρ)
  have hsin' : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.sin (2 * m * x.2) := by fun_prop
  have hsin0 (θ : ℝ) (h1 : Real.sin (2 * m * θ) = 0) :
      deriv (fun θ => Real.sin (2 * m * θ)) θ ≠ 0 := by
    have h2 : HasDerivAt (fun θ => Real.sin (2 * m * θ)) (2 * m * Real.cos (2 * m * θ)) θ := by
      simpa [mul_comm] using ((hasDerivAt_id θ).const_mul (2 * m : ℝ)).sin
    have h3 : Real.cos (2 * m * θ) ≠ 0 := fun h => by
      simpa [h, h1] using Real.sin_sq_add_cos_sq (2 * m * θ)
    rw [h2.deriv]
    positivity
  -- a function with its first two derivatives
  have key {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
      (hp : ∀ t ∈ T, Periodic (fun θ => f (t, θ)) (orderOf ρ * (2 * Real.pi)))
      (h0 : ∀ t ∈ T, ∀ θ, Real.sin (2 * m * θ) = 0 → deriv (fun θ => f (t, θ)) θ = 0) :
      ∀ᶠ C in atTop, ∀ t ∈ T, ∀ θ, |f (t, θ)| ≤ C ∧
        |deriv (fun θ => f (t, θ)) θ| ≤ C * |Real.sin (2 * m * θ)| ∧
          |deriv (deriv fun θ => f (t, θ)) θ| ≤ C := by
    have hf' := contDiff_deriv_snd hf
    have hp' t ht := periodic_deriv (hp t ht)
    have h1 := eventually_abs_le (g := fun x => Real.sin (2 * m * x.2)) hT hP hf' hsin' hp'
      (fun _ _ => hsin) fun t ht θ h1 => ⟨hsin0 θ h1, fun t' ht' => ⟨h0 t' ht' θ h1, h1⟩⟩
    filter_upwards [h1, eventually_abs_le (g := fun _ => 1) hT hP hf contDiff_const hp
        (fun _ _ _ => rfl) (by simp),
      eventually_abs_le (g := fun _ => 1) hT hP (contDiff_deriv_snd hf') contDiff_const
        (fun t ht => periodic_deriv (hp' t ht)) (fun _ _ _ => rfl) (by simp)] with C h1 h2 h3 t ht θ
    exact ⟨by simpa using h2 t ht θ, h1 t ht θ, by simpa using h3 t ht θ⟩
  have hR := eventually_all.2 fun i => key (hr i) (hpr i) fun t ht => (h t ht).deriv_r i
  have hZ := eventually_all.2 fun i => key (hz i) (hpz i) fun t ht => (h t ht).deriv_z i
  have hD : ∀ᶠ C in atTop, ∀ i j, i ≠ j → ∀ t ∈ T, ∀ θ, |Real.sin (2 * m * θ)| ≤
      C * |deriv (fun θ => (r i (t, θ) - r j (t, θ)) ^ 2 + (z i (t, θ) - z j (t, θ)) ^ 2) θ| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2
      fun hij => eventually_abs_sin_le hT hN
        (f := fun x => (r i x - r j x) ^ 2 + (z i x - z j x) ^ 2)
        (((hr i).sub (hr j)).pow 2 |>.add (((hz i).sub (hz j)).pow 2)) (fun t ht θ => ?_)
        (fun t ht θ h1 => ?_) fun t ht => (h t ht).distance i j hij
    · simp only [hpr _ t ht θ, hpz _ t ht θ]
    · simp only [deriv_distance (h t ht).toIsConfLoop i j, (h t ht).deriv_r _ θ h1,
        (h t ht).deriv_z _ θ h1, sub_self, mul_zero, add_zero]
  have hW : ∀ᶠ C in atTop, ∀ i j, ∀ t ∈ T, ∀ θ, |Real.sin (2 * m * θ)| ≤
      C * |deriv (fun θ => r i (t, θ) + r j (t, θ + Real.pi)) θ| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_abs_sin_le hT hN (f := fun x => r i x + r j (x.1, x.2 + Real.pi))
        ((hr i).add ((hr j).comp (by fun_prop))) (fun t ht θ => ?_) (fun t ht θ h1 => ?_)
        fun t ht => (h t ht).width i j
    · simp only [hpr _ t ht θ, add_right_comm θ (orderOf ρ * (2 * Real.pi)),
        hpr _ t ht (θ + Real.pi)]
    · simp only [deriv_width (h t ht).toIsConfLoop i j, (h t ht).deriv_r _ θ h1,
        (h t ht).deriv_r _ _ ((sin_slice_add_pi m θ).trans h1), add_zero]
  filter_upwards [hR, hZ, hD, hW] with C h1 h2 h3 h4 t ht
  exact { h t ht with
    abs_le := fun i θ => ⟨(h1 i t ht θ).1, (h2 i t ht θ).1⟩
    abs_deriv_le := fun i θ => ⟨(h1 i t ht θ).2.1, (h2 i t ht θ).2.1⟩
    abs_deriv_deriv_le := fun i θ => ⟨(h1 i t ht θ).2.2, (h2 i t ht θ).2.2⟩
    le_deriv_distance := fun i j θ hij => h3 i j hij t ht θ
    le_deriv_width := fun i j θ => h4 i j t ht θ }

/-- **Compact families of sliced strands have a common bound.** -/
theorem exists_forall_isTame (hm : 0 < m) (hT : IsCompact T) (hr : ∀ i, ContDiff ℝ ∞ (r i))
    (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (h : ∀ t ∈ T, IsSliced m ρ (fun i θ => r i (t, θ)) fun i θ => z i (t, θ)) :
    ∃ C > 0, ∀ t ∈ T, IsTame m C ρ (fun i θ => r i (t, θ)) fun i θ => z i (t, θ) := by
  have hN : 0 < orderOf ρ := orderOf_pos ρ
  have hP : 0 < orderOf ρ * (2 * Real.pi) := by positivity
  have hsin' : ContDiff ℝ ∞ fun x : ℝ × ℝ => Real.sin (2 * m * x.2) := by fun_prop
  have hH : ∀ᶠ C in atTop, ∀ i j, i ≠ j → ∀ t ∈ T, ∀ θ,
      1 ≤ C * |(z i (t, θ) - z j (t, θ)) ^ 2 + Real.sin (2 * m * θ) ^ 2| := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2
      fun hij => (eventually_abs_le (f := fun _ => 1)
        (g := fun x => (z i x - z j x) ^ 2 + Real.sin (2 * m * x.2) ^ 2) hT hP contDiff_const
        ((((hz i).sub (hz j)).pow 2).add (hsin'.pow 2)) (fun _ _ _ => rfl) (fun t ht θ => ?_)
        fun t ht θ h1 => ?_).mono fun C hC t ht θ => by simpa using hC t ht θ
    · simp only [periodic_strand (f := fun i θ => z i (t, θ)) (h t ht).shift_z _ θ,
        periodic_sin m (orderOf ρ) θ]
    · obtain ⟨h2, h3⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h1
      exact absurd ((h t ht).general θ (pow_eq_zero_iff two_ne_zero |>.1 h3) |>.injective
        (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))) hij
  obtain ⟨C, hC, h1, h2⟩ := ((eventually_ge_atTop 1).and ((eventually_forall_isSteep hm hT hr hz
    fun t ht => (h t ht).toIsWavy).and hH)).exists
  refine ⟨C, one_pos.trans_le hC, fun t ht =>
    { h1 t ht, h t ht with le_height := fun i j θ hij h6 => ?_ }⟩
  have h7 := h2 i j hij t ht θ
  rw [h6, zero_pow two_ne_zero, add_zero, abs_of_nonneg (sq_nonneg _), ← sq_abs] at h7
  nlinarith [abs_nonneg (z i (t, θ) - z j (t, θ))]

end Family

/-- **Sliced strands have a bound.** -/
theorem IsSliced.exists_isTame (hm : 0 < m) {r z : Fin n → ℝ → ℝ} (h : IsSliced m ρ r z) :
    ∃ C > 0, IsTame m C ρ r z := by
  obtain ⟨C, hC, h1⟩ := exists_forall_isTame (T := {0}) hm isCompact_singleton
    (r := fun i x => r i x.2) (z := fun i x => z i x.2)
    (fun i => (h.contDiff_r i).comp contDiff_snd) (fun i => (h.contDiff_z i).comp contDiff_snd)
    fun t _ => h
  exact ⟨C, hC, h1 0 rfl⟩

end KnotContact.Thin
