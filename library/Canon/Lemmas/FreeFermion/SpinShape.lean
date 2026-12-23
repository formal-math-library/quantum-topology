import Canon.Lemmas.FreeFermion.SpinLocalizer
import Canon.Lemmas.FreeFermion.LocalizerMoves

/-!
# The spin weights as a slowly varying shape

At a large spin the spin weights are close to the standard cut-off, up to a multiple of the
position, so the localizer may be deformed from the standard weights to the spin weights.
-/

namespace FreeFermion

open Matrix Finset Filter Topology

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {n : Type} [Fintype n]
  [DecidableEq n] {R : Rep G n} {e : G.ι → ℤˣ} {N M : ℕ}

/-- The coefficients of a family on a compact space are uniformly bounded. -/
lemma IsCoef.exists_bound [CompactSpace X] {a : ℤ → X → Matrix n n ℂ} (ha : IsCoef R τ e N a) :
    ∃ C, 0 ≤ C ∧ ∀ d x s t, ‖a d x s t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_finsetSum (Icc (-(N : ℤ)) N) fun k _ =>
    continuous_finsetSum univ fun s _ => continuous_finsetSum univ fun t _ =>
      ((ha.continuous k).matrix_elem s t).norm)).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun d x s t => ?_⟩
  by_cases hd : d ∈ Icc (-(N : ℤ)) N
  · refine (le_max_left _ _).trans' (le_trans ?_ (hC ⟨x, rfl⟩))
    refine (single_le_sum (f := fun t => ‖a d x s t‖) (fun _ _ => norm_nonneg _) (mem_univ t)).trans ?_
    refine (single_le_sum (f := fun s => ∑ t, ‖a d x s t‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ s)).trans ?_
    exact single_le_sum (f := fun k => ∑ s, ∑ t, ‖a k x s t‖)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) hd
  · rw [ha.band d x (by rw [mem_Icc, ← abs_le] at hd; omega), Matrix.zero_apply, norm_zero]
    exact le_max_right _ _

/-- The interpolation between the standard weights and the spin weights. -/
noncomputable def spinMix (j : ℕ) (t : ℝ) (i l : Site M) : ℝ :=
  (1 - t) * stdWeight (j : ℝ) i l + t * spinWeight j i l

/-- Square roots are half-Hölder. -/
lemma abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have h : |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
    conv_lhs => rw [← Real.sq_sqrt ha, ← Real.sq_sqrt hb, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    ring
  rw [h, sq, ← abs_mul_abs_self]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [Real.sqrt_nonneg a], by
    linarith [Real.sqrt_nonneg b]⟩) (abs_nonneg _)

/-- The spin weight of a neighbouring pair is close to the cut-off. -/
lemma abs_spinWeight_sub_le {j : ℕ} (hj : 0 < j) {i l : Site M} (hil : |i.pos - l.pos| ≤ 1) :
    |spinWeight j i l - siteCut (j : ℝ) l| ≤
      if i.pos = l.pos then |prof (j : ℝ) l| else Real.sqrt (2 / j) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hout : (j : ℤ) ≤ |l.pos| → siteCut (j : ℝ) l = 0 := fun h => by
    refine cut_eq_zero ?_
    rw [prof, abs_div, abs_of_pos hj', one_le_div hj']
    exact_mod_cast h
  by_cases hw : |i.pos| ≤ (j : ℤ) ∧ |l.pos| ≤ (j : ℤ)
  · rw [spinWeight, if_pos hw]
    have hl : |prof (j : ℝ) l| ≤ 1 := by
      rw [prof, abs_div, abs_of_pos hj', div_le_one hj']
      exact_mod_cast hw.2
    have hl2 : 0 ≤ 1 - prof (j : ℝ) l ^ 2 := by
      nlinarith [sq_abs (prof (j : ℝ) l), abs_nonneg (prof (j : ℝ) l)]
    have hcut : siteCut (j : ℝ) l = Real.sqrt (1 - prof (j : ℝ) l ^ 2) := by
      rw [siteCut, cut, max_eq_right hl2]
    split_ifs with h
    · rw [abs_le]
      have h1 := one_le_cut_add_abs (prof (j : ℝ) l)
      have h2 := cut_mem (prof (j : ℝ) l)
      rw [abs_of_nonneg h2.1] at h1
      simp only [siteCut]
      constructor <;> linarith [abs_nonneg (prof (j : ℝ) l)]
    · set p := min i.pos l.pos with hp
      have hd : max i.pos l.pos = p + 1 := by
        rw [abs_le] at hil; simp only [hp, min_def, max_def]; split_ifs <;> omega
      have hpl : p = l.pos ∨ p + 1 = l.pos := by
        rw [abs_le] at hil; simp only [hp, min_def]; split_ifs <;> omega
      have hb1 : -(j : ℤ) ≤ p ∧ p + 1 ≤ j := by
        obtain ⟨h1, h2⟩ := hw; rw [abs_le] at h1 h2; rw [← hd]
        simp only [hp, min_def, max_def]; split_ifs <;> omega
      have q1 : -(j : ℝ) ≤ p := by exact_mod_cast hb1.1
      have q2 : (p : ℝ) + 1 ≤ j := by exact_mod_cast hb1.2
      have hlad : ladder j i.pos l.pos / j =
          Real.sqrt ((((j : ℝ) - p) * ((j : ℝ) + p + 1)) / (j : ℝ) ^ 2) := by
        rw [ladder, hd, ← hp, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hj'.le]
        push_cast; ring_nf
      rw [hlad, hcut]
      refine (abs_sqrt_sub_sqrt_le (div_nonneg (mul_nonneg (by linarith) (by linarith))
        (sq_nonneg _)) hl2).trans (Real.sqrt_le_sqrt ?_)
      have hlp : (l.pos : ℝ) = p ∨ (l.pos : ℝ) = p + 1 := by
        rcases hpl with h' | h'
        · exact Or.inl (by exact_mod_cast h'.symm)
        · exact Or.inr (by exact_mod_cast h'.symm)
      rw [prof, div_pow, one_sub_div (by positivity), ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) ^ 2), div_le_iff₀ (by positivity)]
      have : 2 / (j : ℝ) * (j : ℝ) ^ 2 = 2 * j := by field_simp
      rw [this, abs_le]
      rcases hlp with h' | h' <;> rw [h'] <;> constructor <;> nlinarith
  · rw [spinWeight, if_neg hw, zero_sub, abs_neg]
    have hl : siteCut (j : ℝ) l = 0 := hout (by
      rcases le_or_gt |i.pos| (j : ℤ) with h | h
      · have := not_and.1 hw h; omega
      · have := abs_sub_abs_le_abs_sub i.pos l.pos; omega)
    rw [hl, abs_zero]
    split_ifs <;> positivity

/-- The interpolated weights are symmetric and even. -/
lemma isWeight_spinMix (j : ℕ) (t : ℝ) : IsWeight (spinMix j t (M := M)) :=
  ⟨fun i l => by
      simp only [spinMix, (isWeight_stdWeight _).symm i l, (isWeight_spinWeight j).symm i l],
    fun r i l => by
      simp only [spinMix, (isWeight_stdWeight _).refl r i l, (isWeight_spinWeight j).refl r i l]⟩

/-- The interpolated weights on a cylinder form a shape. -/
lemma isShape_spinMix (τ : G.ι → C(X, X)) (j : ℕ) :
    IsShape (M := M) (cylinderAct τ) (fun p => spinMix j p.2) (fun _ => prof (j : ℝ)) where
  continuous_weight i l := by unfold spinMix; fun_prop
  continuous_profile i := continuous_const
  weight p := isWeight_spinMix j _
  odd _ r i := prof_siteAct _ r i
  weight_invariant _ _ := rfl
  profile_invariant _ _ := rfl

/-- The interpolation varies slowly at a large spin. -/
lemma eventually_spinMix_slow {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ (M : ℕ) (t : unitInterval) (i l : Site M), |i.pos - l.pos| ≤ (1 : ℤ) →
      |spinMix j t i l - siteCut (j : ℝ) l| ≤ η + 1 * |prof (j : ℝ) l| ∧
        |(prof (j : ℝ) i - prof (j : ℝ) l) * spinMix j t i l| ≤ η := by
  have hsq : Tendsto (fun j : ℕ => Real.sqrt (2 / (j : ℝ))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    rw [Real.sqrt_zero] at this
    exact this
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_slow 1 hη),
    hsq.eventually_le_const (lt_min hη one_pos), eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (3 / η)] with j hstd hroot hj hjη
    M t i l hil
  obtain ⟨hs1, hs2⟩ := hstd M i l (by exact_mod_cast hil)
  have hspin := abs_spinWeight_sub_le hj hil
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hcut := cut_mem (prof (j : ℝ) l)
  have ht := t.2
  have hsplit : |spinWeight j i l - siteCut (j : ℝ) l| ≤ η + 1 * |prof (j : ℝ) l| := by
    refine hspin.trans ?_
    split_ifs <;> linarith [hη.le, abs_nonneg (prof (j : ℝ) l), hroot.trans (min_le_left η 1)]
  constructor
  · calc |spinMix j t i l - siteCut (j : ℝ) l|
        = |(1 - (t : ℝ)) * (stdWeight (j : ℝ) i l - siteCut (j : ℝ) l) +
            t * (spinWeight j i l - siteCut (j : ℝ) l)| := by rw [spinMix]; ring_nf
      _ ≤ (1 - (t : ℝ)) * η + t * (η + 1 * |prof (j : ℝ) l|) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
            exact mul_le_mul_of_nonneg_left hs1 (sub_nonneg.2 ht.2)
          · rw [abs_of_nonneg ht.1]
            exact mul_le_mul_of_nonneg_left hsplit ht.1
      _ ≤ _ := by nlinarith [ht.1, ht.2, abs_nonneg (prof (j : ℝ) l)]
  · by_cases h : i.pos = l.pos
    · simp [prof, h, hη.le]
    rw [if_neg h] at hspin
    have hw : |spinWeight j i l| ≤ 3 := by
      have : siteCut (j : ℝ) l ≤ 1 := hcut.2
      have h0 : 0 ≤ siteCut (j : ℝ) l := hcut.1
      rw [abs_le] at hspin ⊢
      constructor <;> linarith [hroot.trans (min_le_right η 1)]
    calc |(prof (j : ℝ) i - prof (j : ℝ) l) * spinMix j t i l|
        = |(1 - (t : ℝ)) * ((prof (j : ℝ) i - prof (j : ℝ) l) * stdWeight (j : ℝ) i l) +
            t * ((prof (j : ℝ) i - prof (j : ℝ) l) * spinWeight j i l)| := by
          rw [spinMix]; ring_nf
      _ ≤ (1 - (t : ℝ)) * η + t * η := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · rw [abs_of_nonneg (sub_nonneg.2 ht.2)]
            exact mul_le_mul_of_nonneg_left hs2 (sub_nonneg.2 ht.2)
          · rw [abs_of_nonneg ht.1, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ ht.1
            have hd : |prof (j : ℝ) i - prof (j : ℝ) l| ≤ 1 / j := by
              rw [prof, prof, ← sub_div, abs_div, abs_of_pos hj']
              gcongr
              exact_mod_cast hil
            refine (mul_le_mul hd hw (abs_nonneg _) (by positivity)).trans ?_
            rw [div_le_iff₀ hη] at hjη
            rw [div_mul_eq_mul_div, div_le_iff₀ hj']
            linarith
      _ = η := by ring

/-- The localizers of the interpolation are invertible at a large spin. -/
lemma eventually_isUnit_spinMix [CompactSpace X] {a : ℤ → X → Matrix n n ℂ}
    (ha : IsCoef R τ e 1 a) (hu : ∀ p : X × Circle, IsUnit (lau 1 a p.1 p.2)) :
    ∀ᶠ j : ℕ in atTop, ∀ (x : X) (t : unitInterval),
      IsUnit (localizer a (fun _ => spinMix (M := j + 1) j t) (fun _ => prof (j : ℝ)) x) := by
  have hcont : Continuous fun p : X × Circle => lau 1 a p.1 p.2 := by
    unfold lau
    refine continuous_finsetSum _ fun d _ => ?_
    exact ((continuous_subtype_val.comp continuous_snd).zpow₀ d fun p => Or.inl
      (Circle.coe_ne_zero _)).smul ((ha.continuous d).comp continuous_fst)
  obtain ⟨m, hm, hlow⟩ := exists_lower_bound hcont hu
  obtain ⟨C, hC0, hC⟩ := ha.exists_bound
  set ρ : ℝ := Fintype.card n * (2 * ((1 : ℕ) : ℝ) + 1) * C with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set A : ℝ := 2 * ((2 / m) ^ 2 + (2 * (ρ * 1 + m) / m) ^ 2) with hA
  have hA0 : 0 ≤ A := by positivity
  set η : ℝ := min (m / 2 / (ρ + 1)) (1 / 2 / ((A + 1) * (ρ + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [eventually_spinMix_slow hη0, eventually_gt_atTop 0] with j hj hj0 x t
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
  refine isUnit_localizer (θ := siteCut (j : ℝ)) ha hm hη0.le zero_le_one
    (fun z v => hlow (x, z) v) (fun d s u => hC d x s u) (isWeight_spinMix j _)
    (fun i hi => siteCut_eq_zero (N := 1) hj' (by push_cast; linarith) i hi)
    (fun i l h => (hj _ t i l (by exact_mod_cast h)).1)
    (fun i l h => (hj _ t i l (by exact_mod_cast h)).2) (fun i => one_le_cut_add_abs _) hρ ?_ ?_
  · calc ρ * η ≤ (ρ + 1) * (m / 2 / (ρ + 1)) :=
          mul_le_mul (by linarith) (min_le_left _ _) hη0.le (by linarith)
      _ = m / 2 := by field_simp
  · calc A * (ρ * η) ≤ (A + 1) * ((ρ + 1) * (1 / 2 / ((A + 1) * (ρ + 1)))) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
          exact mul_le_mul (by linarith) (min_le_right _ _) hη0.le (by linarith)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num

end FreeFermion
