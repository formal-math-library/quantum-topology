/-
Lines of the plane that are periodic along the imaginary axis.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.Theta
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Separation.Lemmas

/-!
# Periodic lines of the plane

The exponential carries a line of the plane with period `2 π i` whose points differ by periods
only at integral times to a Jordan curve around the origin. Hence such lines separate left from
right, a simple line has no proper multiple of the period as its period, and disjoint lines are
nested. If lines with labels have two sides for each label that change only at a line of that
label, and two lines share a label, then some real segment between two lines of one label meets no
line in its interior.

## Main results

* `Jordan.isJordanCurve_exp_line`: the curve of a periodic line.
* `Jordan.period_eq_one`: the period is primitive.
* `Jordan.exists_reparam_period`: the period is `2 π i` forwards or backwards.
* `Jordan.exists_exp_mem_of_unbounded`: what runs from left to right meets the line.
* `Jordan.exists_free_segment`: two lines of one label beside each other.
-/

noncomputable section

open Set Metric Function Filter Topology Complex ContinuousLog
open scoped Real

namespace Jordan

variable {J J' : Set ℂ}

/-- The exponential of a line with period `2 π i` that is injective modulo the period is a Jordan
curve around the origin, and only the line lies over it. -/
theorem isJordanCurve_exp_line {F : ℝ → ℂ} (hF : Continuous F)
    (hper : ∀ t, F (t + 1) = F t + 2 * π * I)
    (hinj : ∀ s t, cexp (F s) = cexp (F t) → ∃ n : ℤ, t = s + n) :
    IsJordanCurve (range fun t => cexp (F t)) ∧ 0 ∈ inside (range fun t => cexp (F t)) ∧
      cexp ⁻¹' (range fun t => cexp (F t)) = range F := by
  set g : ℝ → ℂ := fun t => cexp (F t)
  have hg : Periodic g 1 := fun t => by simp [g, hper, Complex.exp_add, exp_two_pi_mul_I]
  have hFn : ∀ (n : ℤ) (t : ℝ), F (t + n) = F t + n * (2 * π * I) := fun n t => by
    have h : Periodic (fun t : ℝ => F t - t * (2 * π * I)) 1 := fun t => by
      simp only [hper]
      push_cast
      ring
    have := h.int_mul n t
    simp only [mul_one] at this
    push_cast at this
    linear_combination this
  let f : AddCircle (1 : ℝ) → ℂ := hg.lift
  have hfg : ∀ t : ℝ, f t = g t := fun t => hg.lift_coe t
  have hfc : Continuous f := continuous_quot_lift _ hF.cexp
  have hfi : Injective f := fun x y hxy => by
    induction x using QuotientAddGroup.induction_on with
    | _ s =>
    induction y using QuotientAddGroup.induction_on with
    | _ t =>
    rw [hfg, hfg] at hxy
    obtain ⟨n, rfl⟩ := hinj s t hxy
    refine (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)).symm
    simp
  have hfr : range f = range g := by
    refine Subset.antisymm ?_ fun z ⟨t, ht⟩ => ⟨t, (hfg t).trans ht⟩
    rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | _ t => exact ⟨t, (hfg t).symm⟩
  have hJ : IsJordanCurve (range g) := ⟨f ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
    hfc.comp (Homeomorph.continuous _), hfi.comp (Homeomorph.injective _),
    by rw [range_comp, (Homeomorph.surjective _).range_eq, image_univ, hfr]⟩
  refine ⟨hJ, ?_, ?_⟩
  · have h0 : (0 : ℂ) ∉ range g := fun ⟨t, ht⟩ => exp_ne_zero _ ht
    refine (mem_inside_or_mem_outside h0).resolve_right fun hout => ?_
    obtain ⟨R, hR⟩ := hJ.isCompact.isBounded.subset_ball (0 : ℂ)
    set b : ℂ := ((|R| + 1 : ℝ) : ℂ)
    have hbR : ∀ z ∈ range g, ‖z‖ < ‖b‖ := fun z hz => by
      have := mem_ball_zero_iff.1 (hR hz)
      simp only [b, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)]
      linarith [le_abs_self R]
    have hb : b ∈ outside (range g) :=
      compl_closedBall_subset_outside (c := 0) (R := |R|) (hR.trans
        ((ball_subset_closedBall).trans (closedBall_subset_closedBall (le_abs_self R)))) (by
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, b, Complex.norm_real, not_le,
          Real.norm_eq_abs]
        rw [abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)]
        linarith)
    have h1 : HasLogOn (fun z => (z - 0) / (z - b)) (range g) :=
      hasLogOn_div_of_mem_connectedComponentIn hJ.isCompact.isClosed
        (outside_eq_connectedComponentIn hJ.isCompact hout ▸ hb)
    have h2 : HasLogOn (fun z => z - b) (range g) :=
      (hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) |R|) (convex_closedBall _ _)
        (f := fun z => z - b) (by fun_prop) fun z hz => sub_ne_zero.2 fun h => by
          rw [h, mem_closedBall_zero_iff] at hz
          simp only [b, Complex.norm_real, Real.norm_eq_abs] at hz
          rw [abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at hz
          linarith).mono (hR.trans
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (le_abs_self R))))
    obtain ⟨φ, hφ, hφe⟩ := (h1.mul h2).congr (g := fun z => z) fun z hz => by
      rw [sub_zero, div_mul_cancel₀ _ (sub_ne_zero.2 fun h => (hbR z hz).ne (congrArg norm h))]
    -- a logarithm of the exponential differs from the line by a constant
    have hd : IsLocallyConstant fun t => φ (g t) - F t := by
      refine IsLocallyConstant.of_constant _ ?_
      have hc : Continuous fun t => φ (g t) - F t :=
        (hφ.comp_continuous hF.cexp fun t => mem_range_self t).sub hF
      have hint : ∀ t, ∃ n : ℤ, φ (g t) - F t = n * (2 * π * I) := fun t => by
        obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
          (show cexp (φ (g t)) = cexp (F t) from (hφe (g t) (mem_range_self t)).symm)
        exact ⟨n, by rw [hn]; ring⟩
      intro s t
      exact (Set.countable_range fun n : ℤ => (n : ℂ) * (2 * π * I)).isTotallyDisconnected _
        (by rintro _ ⟨u, rfl⟩; exact ⟨_, (hint u).choose_spec.symm⟩)
        (isPreconnected_range hc) (mem_range_self s) (mem_range_self t)
    have h := hd.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (0 : ℝ)) (mem_univ 1)
    rw [← hg 0, zero_add, show F (1 : ℝ) = F 0 + 2 * π * I by simpa using hper 0] at h
    exact two_pi_I_ne_zero (by linear_combination h)
  · ext z
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, rfl⟩ := exp_eq_exp_iff_exists_int.1 (show cexp z = cexp (F t) from ht.symm)
      exact ⟨t + n, hFn n t⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩

/-- Of two disjoint Jordan curves around the origin one lies inside the other. -/
theorem subset_inside_or (hJ : IsJordanCurve J) (hJ' : IsJordanCurve J') (hd : Disjoint J J')
    (h : 0 ∈ inside J) (h' : 0 ∈ inside J') : J' ⊆ inside J ∨ J ⊆ inside J' := by
  have key : ∀ {A B : Set ℂ}, IsJordanCurve A → IsJordanCurve B → Disjoint A B →
      B ⊆ inside A ∨ B ⊆ outside A := fun {A B} hA hB hAB =>
    isPreconnected_iff_subset_of_disjoint.1 hB.isPreconnected _ _ hA.isOpen_inside
      hA.isOpen_outside (fun z hz => mem_inside_or_mem_outside (disjoint_right.1 hAB hz))
      (by rw [(disjoint_inside_outside A).inter_eq, inter_empty])
  rcases key hJ hJ' hd with h1 | h1
  · exact Or.inl h1
  rcases key hJ' hJ hd.symm with h2 | h2
  · exact Or.inr h2
  exfalso
  have heq : ∀ {A B : Set ℂ}, IsJordanCurve A → IsJordanCurve B → 0 ∈ inside A → 0 ∈ inside B →
      B ⊆ outside A → inside A ⊆ inside B := fun {A B} hA hB h0 h0' hBA z hz =>
    connectedComponentIn_subset_inside h0' (hA.isConnected_inside.isPreconnected
      |>.subset_connectedComponentIn h0 (fun w hw hwB =>
        (disjoint_inside_outside A).le_bot ⟨hw, hBA hwB⟩) hz)
  have := congrArg frontier (Subset.antisymm (heq hJ hJ' h h' h1) (heq hJ' hJ h' h h2))
  rw [hJ.frontier_inside, hJ'.frontier_inside] at this
  obtain ⟨γ, -, -, rfl⟩ := hJ
  exact hd.le_bot ⟨mem_range_self 1, this ▸ mem_range_self 1⟩

/-- A curve inside another has it outside and a smaller inside. -/
theorem subset_outside_of_subset_inside (hJ : IsJordanCurve J) (hJ' : IsJordanCurve J')
    (h : J' ⊆ inside J) :
    J ⊆ outside J' ∧ outside J ⊆ outside J' ∧ inside J' ⊆ inside J := by
  have hout : outside J ⊆ outside J' := by
    intro z hz
    rcases mem_inside_or_mem_outside (K := J') (a := z)
      (fun hz' => (disjoint_inside_outside J).le_bot ⟨h hz', hz⟩) with hin | hout
    · refine absurd ((isBounded_inside hJ'.isCompact).subset fun w hw => ?_)
        (not_isBounded_outside hJ.isCompact)
      exact connectedComponentIn_subset_inside hin
        ((isPreconnected_outside hJ.isCompact).subset_connectedComponentIn hz
          (fun v hv hv' => (disjoint_inside_outside J).le_bot ⟨h hv', hv⟩) hw)
    · exact hout
  have hJo : J ⊆ outside J' := fun z hz => by
    have hz' : z ∈ closure (outside J') :=
      closure_mono hout (frontier_subset_closure (hJ.frontier_outside.ge hz))
    rw [hJ'.closure_outside] at hz'
    exact hz'.resolve_right fun hz' => (h hz').1 hz
  refine ⟨hJo, hout, fun z hz => ?_⟩
  rcases mem_inside_or_mem_outside (K := J) (a := z)
    (fun hzJ => (disjoint_inside_outside J').le_bot ⟨hz, hJo hzJ⟩) with hin | hzo
  · exact hin
  · exact absurd (hout hzo) fun ho => (disjoint_inside_outside J').le_bot ⟨hz, ho⟩

/-- Off a compact set and not nearer to the origin than any of its points a point is outside. -/
theorem mem_outside_of_norm_le {K : Set ℂ} {z : ℂ} (hz : z ∉ K) (h0 : z ≠ 0)
    (h : ∀ w ∈ K, ‖w‖ ≤ ‖z‖) : z ∈ outside K := by
  refine ⟨hz, fun hb => ?_⟩
  have hray : (fun r : ℝ => (r : ℂ) * z) '' Ici 1 ⊆ connectedComponentIn Kᶜ z := by
    refine (isPreconnected_Ici.image _ (by fun_prop)).subset_connectedComponentIn
      ⟨1, self_mem_Ici, by simp⟩ ?_
    rintro _ ⟨r, hr, rfl⟩ hK
    rcases eq_or_lt_of_le (mem_Ici.1 hr) with rfl | hr'
    · exact hz (by simpa using hK)
    · have := h _ hK
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
      nlinarith [norm_pos_iff.2 h0]
  obtain ⟨R, hR⟩ := (hb.subset hray).subset_closedBall (0 : ℂ)
  have hn := norm_pos_iff.2 h0
  have := mem_closedBall_zero_iff.1
    (hR ⟨|R| / ‖z‖ + 1, le_add_of_nonneg_left (div_nonneg (abs_nonneg R) hn.le), rfl⟩)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul,
    div_mul_cancel₀ _ hn.ne'] at this
  linarith [le_abs_self R]

/-- **The period is primitive.** A line with period `2 π i N` whose points differ by periods
`2 π i` only at integral times has `N = 1`. -/
theorem period_eq_one {F : ℝ → ℂ} (hF : Continuous F) {N : ℕ} (hN : 0 < N)
    (hper : ∀ t, F (t + 1) = F t + N * (2 * π * I))
    (hinj : ∀ s t, cexp (F s) = cexp (F t) → ∃ n : ℤ, t = s + n) : N = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨hJ, h0, -⟩ := isJordanCurve_exp_line (F := fun t => F t / N) (hF.div_const _)
    (fun t => by rw [hper, add_div, mul_div_cancel_left₀ _ hNc])
    (fun s t h => hinj s t (by
      have := congrArg (· ^ N) h
      simpa only [← Complex.exp_nat_mul, mul_div_cancel₀ _ hNc] using this))
  set J := range fun t => cexp (F t / N) with hJdef
  have hFn : ∀ (n : ℤ) (t : ℝ), F (t + n) = F t + n * (N * (2 * π * I)) := fun n t => by
    have h : Periodic (fun t : ℝ => F t - t * (N * (2 * π * I))) 1 := fun t => by
      simp only [hper]
      push_cast
      ring
    have := h.int_mul n t
    simp only [mul_one] at this
    push_cast at this
    linear_combination this
  set ζ := cexp (2 * π * I / N)
  have hζn : ∀ z : ℂ, ‖ζ * z‖ = ‖z‖ := fun z => by
    rw [norm_mul, Complex.norm_exp]
    simp
  by_cases hmeet : ∃ a ∈ J, ζ * a ∈ J
  · obtain ⟨_, ⟨s, rfl⟩, t, ht⟩ := hmeet
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
      (show cexp (F t / N) = cexp (2 * π * I / N + F s / N) by
        rw [Complex.exp_add]; exact ht)
    have hF' : F t = F s + (1 + n * N) * (2 * π * I) := by
      field_simp at hn
      linear_combination hn
    obtain ⟨m, rfl⟩ := hinj s t (exp_eq_exp_iff_exists_int.2
      ⟨-(1 + n * N), by push_cast; linear_combination -hF'⟩)
    rw [hFn] at hF'
    have : ((m - n) * N : ℂ) = 1 := mul_right_cancel₀ two_pi_I_ne_zero (by linear_combination hF')
    have h1 : (m - n) * (N : ℤ) = 1 := by exact_mod_cast this
    have h2 := Int.eq_one_of_mul_eq_one_left (Int.natCast_nonneg N) h1
    exact_mod_cast h2
  push Not at hmeet
  exfalso
  obtain ⟨a, ha, hmax⟩ := hJ.isCompact.exists_isMaxOn ⟨_, mem_range_self 0⟩
    (f := fun z : ℂ => ‖z‖) continuous_norm.continuousOn
  have ha0 : a ≠ 0 := fun h => h0.1 (h ▸ ha)
  let R : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ζ (Complex.exp_ne_zero _)
  have hR : IsJordanCurve (R '' J) := by
    obtain ⟨γ, hγ, hγi, hγr⟩ := hJ
    exact ⟨R ∘ γ, R.continuous.comp hγ, R.injective.comp hγi, by rw [range_comp, hγr]⟩
  have hd : Disjoint J (R '' J) :=
    disjoint_right.2 fun z ⟨w, hw, hwz⟩ hz => hmeet w hw (by rw [← hwz] at hz; exact hz)
  have h0R : (0 : ℂ) ∈ inside (R '' J) := by
    refine ⟨fun ⟨w, hw, hw0⟩ => h0.1 ?_, ?_⟩
    · rwa [show w = 0 from (mul_eq_zero.1 hw0).resolve_left (Complex.exp_ne_zero _)] at hw
    have himg : connectedComponentIn (R '' J)ᶜ 0 = R '' connectedComponentIn Jᶜ 0 := by
      rw [R.image_connectedComponentIn h0.1, R.image_compl]
      simp [R]
    rw [himg]
    obtain ⟨B, hB⟩ := h0.2.subset_closedBall (0 : ℂ)
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := B)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    simpa [R, norm_mul, show ‖ζ‖ = 1 by simpa using hζn 1] using hB hw
  rcases subset_inside_or hJ hR hd h0 h0R with h | h
  · refine (disjoint_inside_outside J).le_bot ⟨h ⟨a, ha, rfl⟩, mem_outside_of_norm_le
      (hmeet a ha) (mul_ne_zero (Complex.exp_ne_zero _) ha0) fun w hw => ?_⟩
    exact (hmax hw).trans_eq (hζn a).symm
  · refine (disjoint_inside_outside (R '' J)).le_bot ⟨h ha, mem_outside_of_norm_le
      (disjoint_left.1 hd ha) ha0 ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa [R, norm_mul, show ‖ζ‖ = 1 by simpa using hζn 1] using hmax hw

/-- A line with period a non-zero multiple of `2 π i` whose points differ by periods `2 π i` only
at integral times is, possibly backwards, one with period `2 π i`. -/
theorem exists_reparam_period {F : ℝ → ℂ} (hF : Continuous F) {k : ℤ} (hk : k ≠ 0)
    (hper : ∀ t, F (t + 1) = F t + k * (2 * π * I))
    (hinj : ∀ s t, cexp (F s) = cexp (F t) → ∃ n : ℤ, t = s + n) :
    ∃ F' : ℝ → ℂ, Continuous F' ∧ range F' = range F ∧
      (∀ t, F' (t + 1) = F' t + 2 * π * I) ∧
      ∀ s t, cexp (F' s) = cexp (F' t) → ∃ n : ℤ, t = s + n := by
  rcases le_total 0 k with hk0 | hk0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    obtain rfl := period_eq_one hF (N := n) (Nat.pos_of_ne_zero fun h => hk (by simp [h]))
      (fun t => by simpa using hper t) hinj
    exact ⟨F, hF, rfl, fun t => by simpa using hper t, hinj⟩
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hk0
    have hper' : ∀ t, F (-(t + 1)) = F (-t) + n * (2 * π * I) := fun t => by
      have := hper (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at this
      rw [this]
      push_cast
      ring
    have hinj' : ∀ s t, cexp (F (-s)) = cexp (F (-t)) → ∃ m : ℤ, t = s + m := fun s t h => by
      obtain ⟨m, hm⟩ := hinj _ _ h
      exact ⟨-m, by push_cast; linarith⟩
    obtain rfl := period_eq_one (hF.comp continuous_neg) (N := n)
      (Nat.pos_of_ne_zero fun h => hk (by simp [h])) hper' hinj'
    exact ⟨fun t => F (-t), hF.comp continuous_neg, neg_surjective.range_comp F,
      fun t => by simpa using hper' t, hinj'⟩

/-- **What runs from left to right meets the line.** -/
theorem exists_exp_mem_of_unbounded (hJ : IsJordanCurve J) (h0 : 0 ∈ inside J) {s : Set ℂ}
    (hs : IsPreconnected s) (hl : ∀ R : ℝ, ∃ z ∈ s, z.re < R) (hr : ∀ R : ℝ, ∃ z ∈ s, R < z.re) :
    ∃ z ∈ s, cexp z ∈ J := by
  by_contra! hno
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside 0 h0
  obtain ⟨B, hB⟩ := hJ.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨z, hz, hzε⟩ := hl (Real.log ε)
  obtain ⟨w, hw, hwB⟩ := hr (max B 0)
  have hzin : cexp z ∈ inside J := hball (by
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact (Real.exp_lt_exp.2 hzε).trans_eq (Real.exp_log hε))
  have hwout : cexp w ∈ outside J := compl_closedBall_subset_outside hB (by
    rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_exp, not_le]
    linarith [Real.add_one_le_exp w.re, le_max_left B 0])
  rcases isPreconnected_iff_subset_of_disjoint.1 (hs.image cexp Complex.continuous_exp.continuousOn)
      _ _ hJ.isOpen_inside hJ.isOpen_outside
      (by rintro _ ⟨v, hv, rfl⟩; exact mem_inside_or_mem_outside (hno v hv))
      (by rw [(disjoint_inside_outside J).inter_eq, inter_empty]) with h | h
  · exact (disjoint_inside_outside J).le_bot ⟨h ⟨w, hw, rfl⟩, hwout⟩
  · exact (disjoint_inside_outside J).le_bot ⟨hzin, h ⟨z, hz, rfl⟩⟩

section Lines

variable {κ ι : Type*} {J : κ → Set ℂ} (hJ : ∀ k, IsJordanCurve (J k))
  (h0 : ∀ k, 0 ∈ inside (J k)) (hd : Pairwise fun k k' => Disjoint (J k) (J k'))
  (hfin : ∀ a b : ℝ, {k | ∃ x ∈ Icc a b, cexp x ∈ J k}.Finite)
  (hline : ∀ k, IsPreconnected (cexp ⁻¹' J k))
  {label : κ → ι} {σ : ι → ℂ → Prop}
  (hσ : ∀ i z, (∀ k, cexp z ∈ J k → label k ≠ i) → ∀ᶠ y in 𝓝 z, σ i y ↔ σ i z)
  (hflip : ∀ k z, cexp z ∈ J k → ∃ P : Prop, ∀ᶠ y in 𝓝 z,
    (cexp y ∈ inside (J k) → (σ (label k) y ↔ P)) ∧
      (cexp y ∈ outside (J k) → (σ (label k) y ↔ ¬ P)))
  (hsep : ∀ i k k' y z, label k ≠ i → label k' = label k → cexp y ∈ J k → cexp z ∈ J k' →
    (σ i y ↔ σ i z))

include hJ hline hflip in
/-- The side of the inside is the same all along a line. -/
theorem exists_inside_side (k : κ) : ∃ P : Prop, ∀ z, cexp z ∈ J k → ∀ᶠ y in 𝓝 z,
    (cexp y ∈ inside (J k) → (σ (label k) y ↔ P)) ∧
      (cexp y ∈ outside (J k) → (σ (label k) y ↔ ¬ P)) := by
  rcases (cexp ⁻¹' J k).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · exact ⟨True, fun z hz => (he.le hz).elim⟩
  choose P hP using hflip k
  have := isPreconnected_iff_preconnectedSpace.1 (hline k)
  refine ⟨P z₀ hz₀, fun z hz => ?_⟩
  have hconst : IsLocallyConstant fun w : cexp ⁻¹' J k => P w.1 w.2 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hP _ w.2).eventually_nhds]
      with v hv
    have hcl : v.1 ∈ closure (cexp ⁻¹' inside (J k)) :=
      Complex.isOpenMap_exp.preimage_closure_subset_closure_preimage
        (frontier_subset_closure ((hJ k).frontier_inside.ge v.2))
    obtain ⟨y, hy, hyin⟩ := (mem_closure_iff_nhds.1 hcl) _ (inter_mem hv (hP _ v.2))
    exact propext (((hy.2.1 hyin).symm.trans (hy.1.1 hyin)))
  exact (congrArg (fun Q : Prop => ∀ᶠ y in 𝓝 z,
    (cexp y ∈ inside (J k) → (σ (label k) y ↔ Q)) ∧
      (cexp y ∈ outside (J k) → (σ (label k) y ↔ ¬ Q)))
    (hconst.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨z₀, hz₀⟩)).mp (hP z hz)

include hJ h0 hd hfin hline hσ hflip hsep

/-- **Lines of one label beside each other.** If a label occurs twice, there is a real segment
between two lines of one label that meets no line in its interior. -/
theorem exists_free_segment {k₀ k₁ : κ} (hne : k₀ ≠ k₁) (hl : label k₀ = label k₁) :
    ∃ (a b : ℝ) (l l' : κ), a < b ∧ cexp a ∈ J l ∧ cexp b ∈ J l' ∧ l ≠ l' ∧
      label l = label l' ∧ ∀ x ∈ Ioo a b, ∀ k, cexp x ∉ J k := by
  wlog hin : J k₀ ⊆ inside (J k₁) generalizing k₀ k₁
  · exact this hne.symm hl.symm
      ((subset_inside_or (hJ k₁) (hJ k₀) (hd hne.symm) (h0 k₁) (h0 k₀)).resolve_left hin)
  let S : κ → κ → Set κ := fun a b => {k | J a ⊆ inside (J k) ∧ J k ⊆ inside (J b)}
  -- a real segment from inside the smaller to outside the larger curve meets all between
  have hseg : ∀ a b : κ, ∃ x y : ℝ, x < y ∧
      cexp x ∈ inside (J a) ∧ cexp y ∈ outside (J b) := fun a b => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hJ a).isOpen_inside 0 (h0 a)
    obtain ⟨B, hB⟩ := (hJ b).isCompact.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨min (Real.log ε) 0 - 1, max B 0, by
      linarith [min_le_right (Real.log ε) 0, le_max_right B 0], hball ?_,
      compl_closedBall_subset_outside hB ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_exp, ofReal_re]
      exact (Real.exp_lt_exp.2 (by linarith [min_le_left (Real.log ε) 0])).trans_eq
        (Real.exp_log hε)
    · rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_exp, ofReal_re, not_le]
      linarith [Real.add_one_le_exp (max B 0), le_max_left B 0]
  have hmeet : ∀ k (x y : ℝ), x ≤ y → cexp x ∈ inside (J k) → cexp y ∈ outside (J k) →
      ∃ z ∈ Icc x y, cexp z ∈ J k := fun k x y hxy hx hy => by
    by_contra! hno
    rcases isPreconnected_iff_subset_of_disjoint.1
        (isPreconnected_Icc.image (fun z : ℝ => cexp z) (by fun_prop)) _ _ (hJ k).isOpen_inside
        (hJ k).isOpen_outside
        (by rintro _ ⟨v, hv, rfl⟩; exact mem_inside_or_mem_outside (hno v hv))
        (by rw [(disjoint_inside_outside _).inter_eq, inter_empty]) with h | h
    · exact (disjoint_inside_outside _).le_bot ⟨h ⟨y, right_mem_Icc.2 hxy, rfl⟩, hy⟩
    · exact (disjoint_inside_outside _).le_bot ⟨hx, h ⟨x, left_mem_Icc.2 hxy, rfl⟩⟩
  have hSfin : ∀ a b, (S a b).Finite := fun a b => by
    obtain ⟨x, y, hxy, hx, hy⟩ := hseg a b
    refine (hfin x y).subset fun k hk => hmeet k x y hxy.le ?_ ?_
    · exact (subset_outside_of_subset_inside (hJ k) (hJ a) hk.1).2.2 hx
    · exact (subset_outside_of_subset_inside (hJ b) (hJ k) hk.2).2.1 hy
  induction hn : (S k₀ k₁).ncard using Nat.strong_induction_on generalizing k₀ k₁ with
  | _ n ih =>
  -- fewer lines between two of them
  have hlt : ∀ k k', k ∈ insert k₀ (S k₀ k₁) → k' ∈ insert k₁ (S k₀ k₁) →
      (k ≠ k₀ ∨ k' ≠ k₁) → J k ⊆ inside (J k') → (S k k').ncard < n := fun k k' hk hk' hor hkk => by
    have htrans : ∀ {a b c : κ}, J a ⊆ inside (J b) → J b ⊆ inside (J c) → J a ⊆ inside (J c) :=
      fun {a b c} h1 h2 => h1.trans (subset_outside_of_subset_inside (hJ c) (hJ b) h2).2.2
    have hsub : S k k' ⊆ S k₀ k₁ := fun m hm => ⟨by
        rcases hk with rfl | hk
        exacts [hm.1, htrans hk.1 hm.1], by
        rcases hk' with rfl | hk'
        exacts [hm.2, htrans hm.2 hk'.2]⟩
    have hirr : ∀ m, ¬ J m ⊆ inside (J m) := fun m h => by
      obtain ⟨γ, -, -, hγ⟩ := hJ m
      exact (h (hγ.le (mem_range_self 1))).1 (hγ.le (mem_range_self 1))
    rw [← hn]
    refine ncard_lt_ncard (hsub.ssubset_of_ne fun heq => ?_) (hSfin k₀ k₁)
    rcases hor with h | h
    · exact hirr k (heq.ge (hk.resolve_left h)).1
    · exact hirr k' (heq.ge (hk'.resolve_left h)).2
  have hrec : ∀ k k', k ∈ insert k₀ (S k₀ k₁) → k' ∈ insert k₁ (S k₀ k₁) →
      (k ≠ k₀ ∨ k' ≠ k₁) → k ≠ k' → label k = label k' → J k ⊆ inside (J k') →
      ∃ (a b : ℝ) (l l' : κ), a < b ∧ cexp a ∈ J l ∧ cexp b ∈ J l' ∧ l ≠ l' ∧
        label l = label l' ∧ ∀ x ∈ Ioo a b, ∀ k, cexp x ∉ J k :=
    fun k k' hk hk' hor hkk hlab hsub => ih _ (hlt k k' hk hk' hor hsub) hkk hlab hsub rfl
  -- the last time on the smaller curve and the first time after it on the larger one
  obtain ⟨x, y, hxy, hx, hy⟩ := hseg k₀ k₁
  have hy0 : cexp y ∈ outside (J k₀) :=
    (subset_outside_of_subset_inside (hJ k₁) (hJ k₀) hin).2.1 hy
  have hclosed : ∀ k (u v : ℝ), IsCompact (Icc u v ∩ (fun z : ℝ => cexp z) ⁻¹' J k) :=
    fun k u v => isCompact_Icc.inter_right ((hJ k).isCompact.isClosed.preimage (by fun_prop))
  obtain ⟨a, ⟨ha, haJ⟩, hamax⟩ := (hclosed k₀ x y).exists_isMaxOn
    (hmeet k₀ x y hxy.le hx hy0) continuousOn_id
  have hain : cexp a ∈ inside (J k₁) := hin haJ
  obtain ⟨b, ⟨hb, hbJ⟩, hbmin⟩ := (hclosed k₁ a y).exists_isMinOn
    (hmeet k₁ a y ha.2 hain hy) continuousOn_id
  have hab : a < b := hb.1.lt_of_ne fun h => (hd hne).le_bot ⟨haJ, h ▸ hbJ⟩
  have hk₀ : ∀ z ∈ Ioc a y, cexp z ∈ outside (J k₀) := fun z hz => by
    refine (mem_inside_or_mem_outside fun h => ?_).resolve_left fun h => ?_
    · exact absurd (hamax (show z ∈ Icc x y ∩ _ from ⟨⟨ha.1.trans hz.1.le, hz.2⟩, h⟩))
        (not_le.2 hz.1)
    obtain ⟨w, hw, hwJ⟩ := hmeet k₀ z y hz.2 h hy0
    exact absurd (hamax (show w ∈ Icc x y ∩ _ from
      ⟨⟨ha.1.trans (hz.1.le.trans hw.1), hw.2⟩, hwJ⟩)) (not_le.2 (hz.1.trans_le hw.1))
  have hk₁ : ∀ z ∈ Ico a b, cexp z ∈ inside (J k₁) := fun z hz => by
    refine (mem_inside_or_mem_outside fun h => ?_).resolve_right fun h => ?_
    · exact absurd (hbmin (show z ∈ Icc a y ∩ _ from ⟨⟨hz.1, hz.2.le.trans hb.2⟩, h⟩))
        (not_le.2 hz.2)
    obtain ⟨w, hw, hwJ⟩ := hmeet k₁ a z hz.1 hain h
    exact absurd (hbmin (show w ∈ Icc a y ∩ _ from
      ⟨⟨hw.1, hw.2.trans (hz.2.le.trans hb.2)⟩, hwJ⟩)) (not_le.2 (hw.2.trans_lt hz.2))
  -- a line met between is between
  have hbetween : ∀ z ∈ Ioo a b, ∀ k, cexp z ∈ J k → k ∈ S k₀ k₁ := fun z hz k hk => by
    have h0k : k ≠ k₀ := fun h =>
      (disjoint_outside _).le_bot ⟨hk₀ z ⟨hz.1, hz.2.le.trans hb.2⟩, h ▸ hk⟩
    have h1k : k ≠ k₁ := fun h => (disjoint_inside _).le_bot ⟨hk₁ z ⟨hz.1.le, hz.2⟩, h ▸ hk⟩
    constructor
    · refine (subset_inside_or (hJ k) (hJ k₀) (hd h0k) (h0 k) (h0 k₀)).resolve_right fun h => ?_
      exact (disjoint_inside_outside _).le_bot ⟨h hk, hk₀ z ⟨hz.1, hz.2.le.trans hb.2⟩⟩
    · refine (subset_inside_or (hJ k₁) (hJ k) (hd h1k.symm) (h0 k₁) (h0 k)).resolve_right
        fun h => ?_
      exact (disjoint_inside_outside _).le_bot
        ⟨hk₁ z ⟨hz.1.le, hz.2⟩, (subset_outside_of_subset_inside (hJ k) (hJ k₁) h).1 hk⟩
  rcases (S k₀ k₁).eq_empty_or_nonempty with hS | ⟨k, hk⟩
  · exact ⟨a, b, k₀, k₁, hab, haJ, hbJ, hne, hl, fun z hz k hk => (hS.le (hbetween z hz k hk))⟩
  have hk0 : k ≠ k₀ := fun h => by
    obtain ⟨γ, -, -, hγ⟩ := hJ k
    exact ((h ▸ hk.1 : J k ⊆ inside (J k)) (hγ.le (mem_range_self 1))).1 (hγ.le (mem_range_self 1))
  by_cases hlk : label k = label k₀
  · exact hrec k₀ k (mem_insert _ _) (mem_insert_of_mem _ hk) (Or.inr fun h => by
      obtain ⟨γ, -, -, hγ⟩ := hJ k
      exact ((h ▸ hk.2 : J k ⊆ inside (J k)) (hγ.le (mem_range_self 1))).1
        (hγ.le (mem_range_self 1))) hk0.symm hlk.symm hk.1
  by_cases hrep : ∃ k' ∈ S k₀ k₁, k' ≠ k ∧ label k' = label k
  · obtain ⟨k', hk', hne', hlab⟩ := hrep
    have hk'0 : k' ≠ k₀ := fun h => hlk (hlab.symm.trans (congrArg label h))
    rcases subset_inside_or (hJ k) (hJ k') (hd hne'.symm) (h0 k) (h0 k') with h | h
    · exact hrec k' k (mem_insert_of_mem _ hk') (mem_insert_of_mem _ hk) (Or.inl hk'0) hne' hlab h
    · exact hrec k k' (mem_insert_of_mem _ hk) (mem_insert_of_mem _ hk') (Or.inl hk0) hne'.symm
        hlab.symm h
  exfalso
  push Not at hrep
  set i := label k
  obtain ⟨P, hP⟩ := exists_inside_side hJ hline hflip k
  have hleft : cexp a ∈ inside (J k) := hk.1 haJ
  have hright : cexp b ∈ outside (J k) :=
    (subset_outside_of_subset_inside (hJ k₁) (hJ k) hk.2).1 hbJ
  have hother : ∀ z ∈ Icc a b, cexp z ∉ J k → ∀ m, cexp z ∈ J m → label m ≠ i := by
    intro z hz hzk m hm hmi
    rcases hz.1.eq_or_lt with rfl | hza
    · rw [show m = k₀ from by_contra fun h => (hd h).le_bot ⟨hm, haJ⟩] at hmi
      exact hlk hmi.symm
    rcases hz.2.eq_or_lt with rfl | hzb
    · rw [show m = k₁ from by_contra fun h => (hd h).le_bot ⟨hm, hbJ⟩] at hmi
      exact hlk (hmi.symm.trans hl.symm)
    exact hrep m (hbetween z ⟨hza, hzb⟩ m hm) (fun h => hzk (h ▸ hm)) hmi
  have hconst : ∀ u v, Icc u v ⊆ Icc a b → (∀ z ∈ Icc u v, cexp z ∉ J k) → u ≤ v →
      (σ i u ↔ σ i v) := fun u v hsub hno huv => by
    have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Icc (a := u) (b := v))
    have hlc : IsLocallyConstant fun z : Icc u v => σ i (z.1 : ℂ) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
        ((Complex.continuous_ofReal.comp continuous_subtype_val).continuousAt.eventually
          (hσ i _ fun m hm => hother _ (hsub z.2) (hno _ z.2) m hm)).mono fun _ h => propext h
    exact iff_of_eq (hlc.apply_eq_of_preconnectedSpace ⟨u, left_mem_Icc.2 huv⟩
      ⟨v, right_mem_Icc.2 huv⟩)
  obtain ⟨c, ⟨hc, hcJ⟩, hcmin⟩ := (hclosed k a b).exists_isMinOn
    (hmeet k a b hab.le hleft hright) continuousOn_id
  obtain ⟨d, ⟨hdab, hdJ⟩, hdmax⟩ := (hclosed k a b).exists_isMaxOn
    ⟨c, hc, hcJ⟩ continuousOn_id
  have hac : a < c := hc.1.lt_of_ne fun h => hleft.1 (h ▸ hcJ)
  have hdb : d < b := hdab.2.lt_of_ne fun h => hright.1 (h ▸ hdJ)
  obtain ⟨u, hu, huP⟩ : ∃ u ∈ Ioo a c, (cexp u ∈ inside (J k) → (σ i (u : ℂ) ↔ P)) ∧
      (cexp u ∈ outside (J k) → (σ i (u : ℂ) ↔ ¬ P)) :=
    Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT hac)
      (nhdsWithin_le_nhds (Complex.continuous_ofReal.continuousAt.eventually (hP _ hcJ))))
  obtain ⟨v, hv, hvP⟩ : ∃ v ∈ Ioo d b, (cexp v ∈ inside (J k) → (σ i (v : ℂ) ↔ P)) ∧
      (cexp v ∈ outside (J k) → (σ i (v : ℂ) ↔ ¬ P)) :=
    Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsGT hdb)
      (nhdsWithin_le_nhds (Complex.continuous_ofReal.continuousAt.eventually (hP _ hdJ))))
  have hfree₁ : ∀ z ∈ Icc a u, cexp z ∉ J k := fun z hz h => not_le.2 (hz.2.trans_lt hu.2)
    (hcmin (show z ∈ Icc a b ∩ _ from ⟨⟨hz.1, hz.2.trans (hu.2.le.trans hc.2)⟩, h⟩))
  have hfree₂ : ∀ z ∈ Icc v b, cexp z ∉ J k := fun z hz h => not_le.2 (hv.1.trans_le hz.1)
    (hdmax (show z ∈ Icc a b ∩ _ from ⟨⟨hdab.1.trans (hv.1.le.trans hz.1), hz.2⟩, h⟩))
  have huin : cexp u ∈ inside (J k) :=
    (mem_inside_or_mem_outside (hfree₁ u ⟨hu.1.le, le_rfl⟩)).resolve_right fun h => by
      obtain ⟨w, hw, hwJ⟩ := hmeet k a u hu.1.le hleft h
      exact hfree₁ w hw hwJ
  have hvout : cexp v ∈ outside (J k) :=
    (mem_inside_or_mem_outside (hfree₂ v ⟨le_rfl, hv.2.le⟩)).resolve_left fun h => by
      obtain ⟨w, hw, hwJ⟩ := hmeet k v b hv.2.le h hright
      exact hfree₂ w hw hwJ
  have h1 := hconst a u (Icc_subset_Icc le_rfl (hu.2.le.trans hc.2)) hfree₁ hu.1.le
  have h2 := hconst v b (Icc_subset_Icc (hdab.1.trans hv.1.le) le_rfl) hfree₂ hv.2.le
  have h3 := hsep i k₀ k₁ a b (fun h => hlk h.symm) hl.symm haJ hbJ
  have h4 := huP.1 huin
  have h5 := hvP.2 hvout
  tauto

end Lines

end Jordan
