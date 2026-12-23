/-
The sphere of a handle step and its mirror image do not separate.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Collar
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The complement of the spheres over the slits

Vertical segments away from the axis and short horizontal ones join every point of the domain of a
configuration off the two slits to two arcs of the unit circle and a vertical chord, so that part
of the domain is connected, and so is what is spun from it.

## Main results

* `HandleCalculus.isPreconnected_offSlits`
* `HandleCalculus.isPreconnected_over_offSlits`
-/

open Set Metric Filter Function Topology Manifold.SpunDomain
open scoped ContDiff

noncomputable section

namespace HandleCalculus

/-- The domain of the configuration off the slit and its mirror image. -/
def offSlits (m : ℕ) : Set Plane :=
  {p | stepFun m p ≤ 0 ∧ p ∉ slit m ∧ flipX p ∉ slit m}

variable {m : ℕ}

/-- A point of the domain off the axis, or between the holes on the axis, is off the slits. -/
theorem mem_offSlits {p : Plane} (hn : ‖p‖ ≤ 1)
    (hh : ∀ i, stepRadius m ≤ ‖p - stepCentre m i‖) (hs : p 1 ≠ 0 ∨ |p 0| < 1 / 2) :
    p ∈ offSlits m := by
  refine ⟨(isRound_step m).roundFun_nonpos_iff.2 ⟨hn, hh⟩, fun h => ?_, fun h => ?_⟩
  · have := hs.resolve_left (not_not.2 h.1)
    linarith [(abs_lt.1 this).2, h.2.1, stepRadius_pos m]
  · simp only [slit, mem_ofPred_eq, flipX_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have := hs.resolve_left (not_not.2 h.1)
    linarith [(abs_lt.1 this).1, h.2.1, stepRadius_pos m]

/-- The centres lie on one of the axes. -/
theorem stepCentre_on_axes (i : Fin (m + 1)) :
    stepCentre m i 1 = 0 ∧ |stepCentre m i 0| = 1 / 2 ∨
      stepCentre m i 0 = 0 ∧ |stepCentre m i 1| ≤ 1 / 10 := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact .inl (by norm_num [stepCentre])
  · have h := (stepCentre_bound hi).2
    unfold stepCentre at h ⊢
    split_ifs with h0 h1
    · exact .inl (by norm_num)
    · exact .inl (by norm_num)
    · rw [if_neg h0, if_neg h1] at h
      exact .inr ⟨rfl, h⟩

/-- Moving vertically away from the horizontal axis keeps the holes away. -/
theorem le_norm_sub_of_vertical {p q : Plane} (hq0 : q 0 = p 0) (hq1 : |p 1| ≤ |q 1|)
    (hcase : stepRadius m ≤ |p 0| ∨ 1 / 5 ≤ |p 1|)
    (hp : ∀ i, stepRadius m ≤ ‖p - stepCentre m i‖) (i : Fin (m + 1)) :
    stepRadius m ≤ ‖q - stepCentre m i‖ := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [plane_norm_sq]
  simp only [PiLp.sub_apply]
  rcases stepCentre_on_axes i with ⟨h1, -⟩ | ⟨h0, h1⟩
  · have h2 := pow_le_pow_left₀ hr.le (hp i) 2
    rw [plane_norm_sq] at h2
    simp only [PiLp.sub_apply, h1, sub_zero] at h2 ⊢
    rw [hq0]
    nlinarith [sq_abs (p 1), sq_abs (q 1), abs_nonneg (p 1)]
  · rw [h0, hq0, sub_zero]
    rcases hcase with h | h
    · nlinarith [sq_abs (p 0), sq_nonneg (q 1 - stepCentre m i 1)]
    · have h2 : stepRadius m ≤ |q 1 - stepCentre m i 1| := by
        linarith [abs_sub_abs_le_abs_sub (q 1) (stepCentre m i 1)]
      nlinarith [sq_abs (q 1 - stepCentre m i 1), sq_nonneg (p 0)]

variable (m)

/-- The upper arc, the lower arc and the chord which joins them. -/
def skeleton : Set Plane :=
  (fun x => !₂[x, Real.sqrt (1 - x ^ 2)]) '' Ioo (-1) 1 ∪
    (fun y => !₂[1 / 5, y]) '' Icc (-Real.sqrt (24 / 25)) (Real.sqrt (24 / 25)) ∪
      (fun x => !₂[x, -Real.sqrt (1 - x ^ 2)]) '' Ioo (-1) 1

/-- The skeleton is connected. -/
theorem isPreconnected_skeleton : IsPreconnected skeleton := by
  have hc : ∀ s : ℝ, Continuous fun x : ℝ => (!₂[x, s * Real.sqrt (1 - x ^ 2)] : Plane) :=
    fun s => by fun_prop
  have e : Real.sqrt (1 - (1 / 5 : ℝ) ^ 2) = Real.sqrt (24 / 25) := by norm_num
  refine IsPreconnected.union' ⟨!₂[1 / 5, -Real.sqrt (24 / 25)], .inr ?_, ⟨1 / 5, ?_, ?_⟩⟩
    (IsPreconnected.union' ⟨!₂[1 / 5, Real.sqrt (24 / 25)], ⟨1 / 5, ?_, ?_⟩, ?_⟩
      (isPreconnected_Ioo.image _ ?_) (isPreconnected_Icc.image _ ?_))
    (isPreconnected_Ioo.image _ ?_)
  · exact ⟨_, ⟨le_rfl, neg_le_self (Real.sqrt_nonneg _)⟩, rfl⟩
  · norm_num
  · simp only [e]
  · norm_num
  · simp only [e]
  · exact ⟨_, ⟨neg_le_self (Real.sqrt_nonneg _), le_rfl⟩, rfl⟩
  · simpa using (hc 1).continuousOn
  · exact (by fun_prop : Continuous fun y : ℝ => (!₂[1 / 5, y] : Plane)).continuousOn
  · simpa using (hc (-1)).continuousOn

/-- The skeleton is off the slits. -/
theorem skeleton_subset : skeleton ⊆ offSlits m := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  have harc : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y : ℝ, |y| = Real.sqrt (1 - x ^ 2) →
      !₂[x, y] ∈ offSlits m := fun x hx y hy => by
    have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hn : ‖(!₂[x, y] : Plane)‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [plane_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← sq_abs y, hy, Real.sq_sqrt hx2.le]
      ring
    refine mem_offSlits hn.le (fun i => ((isRound_step m).lt_norm_sub_of_one_le hn.ge i).le)
      (.inl fun h => ?_)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    rw [h, abs_zero] at hy
    exact (Real.sqrt_pos.2 hx2).ne hy
  rintro _ ((⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨x, hx, rfl⟩)
  · exact harc x hx _ (abs_of_nonneg (Real.sqrt_nonneg _))
  · refine mem_offSlits ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_) (fun i => ?_) (.inr (by norm_num))
    · rw [plane_norm_sq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24 / 25)
      nlinarith [hy.1, hy.2]
    · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [plane_norm_sq]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases stepCentre_on_axes i with ⟨-, h⟩ | ⟨h, -⟩
      · rcases abs_cases (stepCentre m i 0) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h <;>
          nlinarith [sq_nonneg (y - stepCentre m i 1)]
      · rw [h]
        nlinarith [sq_nonneg (y - stepCentre m i 1)]
  · exact harc x hx _ (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)])

/-- **The domain off the two slits is connected.** -/
theorem isPreconnected_offSlits : IsPreconnected (offSlits m) := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  have hcl : ∀ a : ℝ, Continuous fun t : ℝ => (!₂[a, t] : Plane) := fun a => by fun_prop
  have hch : ∀ b : ℝ, Continuous fun t : ℝ => (!₂[t, b] : Plane) := fun b => by fun_prop
  -- a vertical segment to the skeleton
  have vert : ∀ p ∈ offSlits m, (stepRadius m ≤ |p 0| ∨ 1 / 5 ≤ |p 1|) →
      ∃ S ⊆ offSlits m, IsPreconnected S ∧ p ∈ S ∧ (S ∩ skeleton).Nonempty := by
    intro p hp hcase
    obtain ⟨hn, hh⟩ := (isRound_step m).roundFun_nonpos_iff.1 hp.1
    have hn2 := pow_le_one₀ (n := 2) (norm_nonneg _) hn
    rw [plane_norm_sq] at hn2
    have hp0 : p 0 ∈ Ioo (-1 : ℝ) 1 := by
      by_contra h
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
      have hp1 : p 1 = 0 := by
        rcases h with h | h <;> nlinarith [sq_nonneg (p 1)]
      rcases h with h | h
      · exact hp.2.2 ⟨by simp [flipX_apply, hp1], by simp [flipX_apply]; linarith,
          by simp [flipX_apply]; nlinarith [sq_nonneg (p 1)]⟩
      · exact hp.2.1 ⟨hp1, by linarith, by nlinarith [sq_nonneg (p 1)]⟩
    have hx2 : 0 ≤ 1 - p 0 ^ 2 := by nlinarith [hp0.1, hp0.2]
    set R := Real.sqrt (1 - p 0 ^ 2)
    have hpR : |p 1| ≤ R := Real.abs_le_sqrt (by linarith)
    have hmem : ∀ t : ℝ, |p 1| ≤ |t| → |t| ≤ R → (t ≠ 0 ∨ t = p 1) →
        !₂[p 0, t] ∈ offSlits m := fun t h1 h2 h3 => by
      rcases h3 with h3 | rfl
      · refine mem_offSlits ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_)
          (le_norm_sub_of_vertical (by simp) (by simpa using h1) hcase hh)
            (.inl (by simpa using h3))
        rw [plane_norm_sq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [Real.sq_sqrt hx2, sq_abs t, abs_nonneg t]
      · rw [show !₂[p 0, p 1] = p by ext i; fin_cases i <;> rfl]
        exact hp
    rcases le_or_gt 0 (p 1) with h | h
    · refine ⟨(fun t => !₂[p 0, t]) '' Icc (p 1) R, ?_, isPreconnected_Icc.image _
        (hcl _).continuousOn, ⟨p 1, ⟨le_rfl, (le_abs_self _).trans hpR⟩,
          by ext i; fin_cases i <;> rfl⟩,
        ⟨!₂[p 0, R], ⟨R, ⟨(le_abs_self _).trans hpR, le_rfl⟩, rfl⟩, .inl (.inl ⟨_, hp0, rfl⟩)⟩⟩
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine hmem t ?_ ?_ ?_
      · rw [abs_of_nonneg h, abs_of_nonneg (h.trans ht1)]
        exact ht1
      · rwa [abs_of_nonneg (h.trans ht1)]
      · rcases ht1.lt_or_eq with h' | h'
        · exact .inl (by linarith)
        · exact .inr h'.symm
    · refine ⟨(fun t => !₂[p 0, t]) '' Icc (-R) (p 1), ?_, isPreconnected_Icc.image _
        (hcl _).continuousOn, ⟨p 1, ⟨(abs_le.1 hpR).1, le_rfl⟩,
          by ext i; fin_cases i <;> rfl⟩,
        ⟨!₂[p 0, -R], ⟨-R, ⟨le_rfl, (abs_le.1 hpR).1⟩, rfl⟩, .inr ⟨_, hp0, rfl⟩⟩⟩
      rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have ht : t < 0 := lt_of_le_of_lt ht2 h
      exact hmem t (by rw [abs_of_neg h, abs_of_neg ht]; linarith)
        (by rw [abs_of_neg ht]; linarith) (.inl ht.ne)
  refine isPreconnected_of_forall (!₂[1 / 5, 0] : Plane) fun p hp => ?_
  have hb : (!₂[1 / 5, 0] : Plane) ∈ skeleton := .inl (.inr ⟨0,
    ⟨neg_nonpos.2 (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩, rfl⟩)
  obtain ⟨S, hS, hSc, hpS, hSn⟩ :
      ∃ S ⊆ offSlits m, IsPreconnected S ∧ p ∈ S ∧ (S ∩ skeleton).Nonempty := by
    by_cases hcase : stepRadius m ≤ |p 0| ∨ 1 / 5 ≤ |p 1|
    · exact vert p hp hcase
    -- first a short horizontal segment
    push Not at hcase
    obtain ⟨h0, h1⟩ := hcase
    obtain ⟨-, hh⟩ := (isRound_step m).roundFun_nonpos_iff.1 hp.1
    obtain ⟨h0l, h0r⟩ := abs_lt.1 h0
    set e : ℝ := if 0 ≤ p 0 then stepRadius m else -stepRadius m with he
    have hseg : ∀ t ∈ uIcc (p 0) e, !₂[t, p 1] ∈ offSlits m := fun t ht => by
      have ht' : |p 0| ≤ |t| ∧ |t| ≤ stepRadius m := by
        rcases le_or_gt 0 (p 0) with h | h
        · rw [he, if_pos h, uIcc_of_le h0r.le] at ht
          rw [abs_of_nonneg h, abs_of_nonneg (h.trans ht.1)]
          exact ht
        · rw [he, if_neg h.not_ge, uIcc_of_ge h0l.le] at ht
          rw [abs_of_neg h, abs_of_neg (lt_of_le_of_lt ht.2 h)]
          exact ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
      refine mem_offSlits ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_) (fun i => ?_)
        (.inr (by simp; linarith [ht'.2]))
      · rw [plane_norm_sq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [sq_abs t, sq_abs (p 1), abs_nonneg t, abs_nonneg (p 1)]
      · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        rw [plane_norm_sq]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases stepCentre_on_axes i with ⟨-, h⟩ | ⟨h, -⟩
        · have : stepRadius m ≤ |t - stepCentre m i 0| := by
            linarith [abs_sub_abs_le_abs_sub (stepCentre m i 0) t,
              abs_sub_comm (stepCentre m i 0) t]
          nlinarith [sq_abs (t - stepCentre m i 0), sq_nonneg (p 1 - stepCentre m i 1)]
        · have h2 := pow_le_pow_left₀ hr.le (hh i) 2
          rw [plane_norm_sq] at h2
          simp only [PiLp.sub_apply, h, sub_zero] at h2 ⊢
          nlinarith [sq_abs t, sq_abs (p 0), abs_nonneg (p 0)]
    obtain ⟨S, hS, hSc, hqS, hSn⟩ := vert !₂[e, p 1] (hseg e right_mem_uIcc)
      (.inl (by simp [he]; split_ifs <;> simp [abs_of_pos hr]))
    refine ⟨(fun t => !₂[t, p 1]) '' uIcc (p 0) e ∪ S, union_subset ?_ hS,
      IsPreconnected.union' ⟨_, ⟨e, right_mem_uIcc, rfl⟩, hqS⟩
        (isPreconnected_uIcc.image _ (hch _).continuousOn) hSc,
      .inl ⟨p 0, left_mem_uIcc, by ext i; fin_cases i <;> rfl⟩,
      hSn.mono (inter_subset_inter_left _ subset_union_right)⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hseg t ht
  exact ⟨S ∪ skeleton, union_subset hS (skeleton_subset m), .inr hb, .inl hpS,
    hSc.union' hSn isPreconnected_skeleton⟩

/-- **The part of the boundary over the domain off the two slits is connected.** -/
theorem isPreconnected_over_offSlits :
    IsPreconnected {y : (isDefining_step m).Carrier |
      ((isDefining_step m).val y).1 ∈ offSlits m} := by
  set hf := isDefining_step m
  rw [← hf.isEmbedding_val.isInducing.isPreconnected_image]
  have himage : hf.val '' {y | (hf.val y).1 ∈ offSlits m} =
      (fun z : Plane × Plane => ((z.1, Real.sqrt (-stepFun m z.1) • z.2) : Ambient)) ''
        (offSlits m ×ˢ sphere (0 : Plane) 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      have h0 : stepFun m (hf.val y).1 + ‖(hf.val y).2‖ ^ 2 = 0 := hf.spinFun_val y
      have hw : Real.sqrt (-stepFun m (hf.val y).1) = ‖(hf.val y).2‖ := by
        rw [show -stepFun m (hf.val y).1 = ‖(hf.val y).2‖ ^ 2 by linarith,
          Real.sqrt_sq (norm_nonneg _)]
      rcases eq_or_ne (hf.val y).2 0 with h | h
      · refine ⟨((hf.val y).1, !₂[1, 0]), ⟨hy, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm]
          refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
          rw [plane_norm_sq]
          simp
        · simp only [hw, h, norm_zero, zero_smul]
          exact Prod.ext rfl h.symm
      · refine ⟨((hf.val y).1, ‖(hf.val y).2‖⁻¹ • (hf.val y).2), ⟨hy, ?_⟩, ?_⟩
        · simp [norm_smul, h]
        · simp only [hw, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul, Prod.mk.eta]
    · rintro _ ⟨⟨p, u⟩, ⟨hp, hu⟩, rfl⟩
      refine ⟨hf.point (p, Real.sqrt (-stepFun m p) • u) ?_, hp, rfl⟩
      rw [spinFun, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (neg_nonneg.2 hp.1), add_neg_cancel]
  rw [himage]
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact ((isPreconnected_offSlits m).prod (isPreconnected_sphere hrank 0 1)).image _
    (continuous_fst.prodMk (((isDefining_step m).contDiff.continuous.comp
      continuous_fst).neg.sqrt.smul continuous_snd)).continuousOn

end HandleCalculus
