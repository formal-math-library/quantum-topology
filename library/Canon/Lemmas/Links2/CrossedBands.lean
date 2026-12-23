/-
Two straight bands of the cylinder that cross over the centre of the disc.
-/
import Canon.Lemmas.Skein.Punctured.Planar
import Canon.Lemmas.Skein.RelKauffman.StackBand
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two crossing bands

The cylinder over the unit disc contains two straight bands over the two axes of the disc, at
different heights, each of which makes some full turns about its core. They form a framed tangle
with four end points and one crossing.

## Main definitions and results

* `Published2.CrossedBands.bar z k j`: the two bands, at the heights `z`, with `k` full turns.
* `Published2.CrossedBands.barEnd z`: their ends.
* `Published2.CrossedBands.isRelLinkParam_bar`: they are a framed tangle of the cylinder.
* `Published2.CrossedBands.injOn_bar_zero`: without turns they lie flat.
* `Published2.CrossedBands.exists_crossing`: any two curves with these ends have a crossing.
-/

namespace Published2.CrossedBands

open Set Skein
open scoped Manifold ContDiff

/-- The angle of a band that makes `k` full turns between the times `1 / 3` and `2 / 3`. -/
noncomputable def turn (k : ℤ) (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s - 1) * (k * (2 * Real.pi))

/-- The distance of a point of a band from the plane through the core and the third axis. -/
noncomputable def side (k : ℤ) (q : ℝ × ℝ) : ℝ :=
  q.2 / 10 * Real.cos (turn k q.1)

/-- The position of a point of a band along its core. -/
noncomputable def along (k : ℤ) (q : ℝ × ℝ) : ℝ :=
  (2 * q.1 - 1) * √(1 - side k q ^ 2)

/-- A straight band over a diameter of the disc, at the height `z j`, with `k j` full turns: over
the first axis for `j = 0` and over the second for `j = 1`. -/
noncomputable def bar (z : Fin 2 → ℝ) (k : Fin 2 → ℤ) (j : Fin 2) (q : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[if j = 0 then along (k j) q else -side (k j) q, if j = 0 then side (k j) q else along (k j) q,
    z j + q.2 / 10 * Real.sin (turn (k j) q.1)]

/-- The ends of the two bands: the first band joins the outer two of them, the second band the
inner two. They do not depend on the turns. -/
noncomputable def barEnd (z : Fin 2 → ℝ) : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![fun t ↦ bar z 0 0 (0, -t), fun t ↦ bar z 0 1 (0, -t), fun t ↦ bar z 0 1 (1, t),
    fun t ↦ bar z 0 0 (1, t)]

/-- The angle of a band is smooth. -/
theorem contDiff_turn (k : ℤ) : ContDiff ℝ ∞ (turn k) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_const

/-- At its two ends a band has made full turns only. -/
theorem turn_end {s : ℝ} (h : s ≤ 1 / 3 ∨ 2 / 3 ≤ s) (k : ℤ) :
    Real.sin (turn k s) = 0 ∧ Real.cos (turn k s) = 1 := by
  rcases h with h | h
  · simp [turn, Real.smoothTransition.zero_of_nonpos (show 3 * s - 1 ≤ 0 by linarith)]
  · rw [turn, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    exact ⟨by simpa using Real.sin_add_int_mul_two_pi 0 k, Real.cos_int_mul_two_pi k⟩

/-- A band that makes some full turns stands upright at some time. -/
theorem exists_cos_turn_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, Real.cos (turn k s) = 0 := by
  have h0 : turn k 0 = 0 := by simp [turn, Real.smoothTransition.zero_of_nonpos]
  have h1 : turn k 1 = k * (2 * Real.pi) := by
    rw [turn, Real.smoothTransition.one_of_one_le (by norm_num), one_mul]
  have key := intermediate_value_uIcc (a := 0) (b := 1) (contDiff_turn k).continuous.continuousOn
  rw [h0, h1, uIcc_of_le zero_le_one] at key
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hk with hk | hk
  · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    obtain ⟨s, hs, he⟩ := key (a := -(Real.pi / 2)) (mem_uIcc.2 (.inr ⟨by nlinarith, by linarith⟩))
    exact ⟨s, hs, by rw [he, Real.cos_neg, Real.cos_pi_div_two]⟩
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk
    obtain ⟨s, hs, he⟩ := key (a := Real.pi / 2) (mem_uIcc.2 (.inl ⟨by linarith, by nlinarith⟩))
    exact ⟨s, hs, by rw [he, Real.cos_pi_div_two]⟩

/-- The bands are narrow. -/
theorem abs_mul_le {t r : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (hr : |r| ≤ 1) : |t / 10 * r| ≤ 1 / 10 := by
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  have := abs_le.2 ht
  nlinarith [abs_nonneg t, abs_nonneg r]

/-- The points of a band are close to the plane through its core and the third axis. -/
theorem side_sq_le (k : ℤ) {q : ℝ × ℝ} (hq : q.2 ∈ Icc (-1 : ℝ) 1) : side k q ^ 2 ≤ 1 / 100 := by
  have := abs_le.1 (abs_mul_le hq (Real.abs_cos_le_one (turn k q.1)))
  rw [side]
  nlinarith

/-- The heights of the points of the bands. -/
theorem abs_bar_two_sub_le (z : Fin 2 → ℝ) (k : Fin 2 → ℤ) (j : Fin 2) {q : ℝ × ℝ}
    (hq : q.2 ∈ Icc (-1 : ℝ) 1) : |bar z k j q 2 - z j| ≤ 1 / 10 := by
  simpa [bar] using abs_mul_le hq (Real.abs_sin_le_one (turn (k j) q.1))

/-- The bands are smooth. -/
theorem contDiffOn_bar (z : Fin 2 → ℝ) (k : Fin 2 → ℤ) (j : Fin 2) :
    ContDiffOn ℝ ∞ (bar z k j) (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ turn (k j) q.1 := (contDiff_turn _).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (side (k j)) := (contDiff_snd.div_const _).mul h1.cos
  have h3 : ContDiffOn ℝ ∞ (along (k j)) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    ((contDiff_const.mul contDiff_fst).sub contDiff_const).contDiffOn.mul
      ((contDiff_const.sub (h2.pow 2)).contDiffOn.sqrt fun q hq ↦ by
        linarith [side_sq_le (k j) hq.2])
  rw [contDiffOn_piLp]
  intro l
  fin_cases l
  · fin_cases j
    · exact h3
    · exact h2.neg.contDiffOn
  · fin_cases j
    · exact h2.contDiffOn
    · exact h3
  · exact (contDiff_const.add ((contDiff_snd.div_const _).mul h1.sin)).contDiffOn

/-- The parameters of a point of a band. -/
noncomputable def barInv (z : Fin 2 → ℝ) (k : Fin 2 → ℤ) (j : Fin 2)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  let x := if j = 0 then p 0 else p 1
  let y := if j = 0 then p 1 else -p 0
  let s := (x / √(1 - y ^ 2) + 1) / 2
  (s, 10 * (y * Real.cos (turn (k j) s) + (p 2 - z j) * Real.sin (turn (k j) s)))

/-- The parameters of a point of a band are determined. -/
theorem barInv_bar (z : Fin 2 → ℝ) (k : Fin 2 → ℤ) (j : Fin 2) {q : ℝ × ℝ}
    (hq : q.2 ∈ Icc (-1 : ℝ) 1) : barInv z k j (bar z k j q) = q := by
  have h0 : √(1 - side (k j) q ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by linarith [side_sq_le (k j) hq])).ne'
  have hx : (if j = 0 then bar z k j q 0 else bar z k j q 1) = along (k j) q := by
    fin_cases j <;> rfl
  have hy : (if j = 0 then bar z k j q 1 else -bar z k j q 0) = side (k j) q := by
    fin_cases j
    · rfl
    · exact neg_neg _
  have hs : (along (k j) q / √(1 - side (k j) q ^ 2) + 1) / 2 = q.1 := by
    rw [along, mul_div_cancel_right₀ _ h0]
    ring
  have h2 : bar z k j q 2 - z j = q.2 / 10 * Real.sin (turn (k j) q.1) := add_sub_cancel_left _ _
  simp only [barInv, hx, hy, hs, h2]
  refine Prod.ext rfl ?_
  simp only [side]
  linear_combination q.2 * Real.sin_sq_add_cos_sq (turn (k j) q.1)

/-- The bands are immersed. -/
theorem injective_mfderivWithin_bar (z : Fin 2 → ℝ) (k : Fin 2 → ℤ) (j : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (bar z k j)
        (Icc 0 1 ×ˢ Icc (-1) 1) q) := by
  refine injective_mfderivWithin_of_leftInvOn hq
    ((contDiffOn_bar z k j).contMDiffOn.mdifferentiableOn (by simp) q hq) ?_
    (fun p hp ↦ barInv_bar z k j hp.2) (((uniqueDiffOn_Icc (by norm_num)).prod
      (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn q hq)
  rw [mdifferentiableAt_iff_differentiableAt]
  let X (p : EuclideanSpace ℝ (Fin 3)) : ℝ := if j = 0 then p 0 else p 1
  let Y (p : EuclideanSpace ℝ (Fin 3)) : ℝ := if j = 0 then p 1 else -p 0
  have hX : Differentiable ℝ X := by
    dsimp only [X]
    split_ifs <;> fun_prop
  have hY : Differentiable ℝ Y := by
    dsimp only [Y]
    split_ifs <;> fun_prop
  have h1 : Y (bar z k j q) = side (k j) q := by
    fin_cases j
    · rfl
    · exact neg_neg _
  have h2 : 0 < 1 - Y (bar z k j q) ^ 2 := by
    rw [h1]
    linarith [side_sq_le (k j) hq.2]
  have hr : DifferentiableAt ℝ (fun p ↦ √(1 - Y p ^ 2)) (bar z k j q) :=
    (((hY _).fun_pow 2).const_sub 1).sqrt h2.ne'
  have hs : DifferentiableAt ℝ (fun p ↦ (X p / √(1 - Y p ^ 2) + 1) / 2) (bar z k j q) := by
    simp only [div_eq_mul_inv]
    exact (((hX _).fun_mul (hr.fun_inv (Real.sqrt_pos.2 h2).ne')).add_const 1).mul_const _
  have ht : DifferentiableAt ℝ (fun p ↦ turn (k j) ((X p / √(1 - Y p ^ 2) + 1) / 2))
      (bar z k j q) := ((contDiff_turn (k j)).differentiable (by simp) _).comp _ hs
  exact hs.prodMk ((((hY _).fun_mul ht.cos).fun_add
    (DifferentiableAt.fun_mul (by fun_prop) ht.sin)).const_mul 10)

/-- The two bands are a framed tangle of the cylinder. -/
theorem isRelLinkParam_bar {z : Fin 2 → ℝ} (hz : ∀ j, 1 / 10 < z j ∧ z j < 9 / 10)
    (h : 1 / 5 < |z 0 - z 1|) (k : Fin 2 → ℤ) : IsRelLinkParam 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      {p : EuclideanSpace ℝ (Fin 3) | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ 1} (barEnd z)
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (bar z k) := by
  have hend (j : Fin 2) (t : ℝ) : bar z k j (0, t) = bar z 0 j (0, t) ∧
      bar z k j (1, t) = bar z 0 j (1, t) := by
    have h0 (k : ℤ) := turn_end (s := 0) (.inl (by norm_num)) k
    have h1 (k : ℤ) := turn_end (s := 1) (.inr (by norm_num)) k
    simp [bar, along, side, h0, h1]
  refine ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
    fun i ↦ i.elim0, fun j ↦ (contDiffOn_bar z k j).contMDiffOn,
    fun j q hq ↦ injective_mfderivWithin_bar z k j hq, fun j j' q hq q' hq' e ↦ ?_,
    fun i ↦ i.elim0, fun j q hq ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have hj : j = j' := by
      by_contra hne
      have h1 := abs_le.1 (abs_bar_two_sub_le z k j hq.2)
      have h2 := abs_le.1 (abs_bar_two_sub_le z k j' hq'.2)
      rw [e] at h1
      rcases lt_abs.1 h with h | h <;> fin_cases j <;> fin_cases j' <;> simp at * <;> linarith
    subst hj
    exact ⟨rfl, by rw [← barInv_bar z k j hq.2, e, barInv_bar z k j hq'.2]⟩
  · have h1 := side_sq_le (k j) hq.2
    have h2 := abs_le.1 (abs_bar_two_sub_le z k j hq.2)
    have hsq : bar z k j q 0 ^ 2 + bar z k j q 1 ^ 2 = along (k j) q ^ 2 + side (k j) q ^ 2 := by
      fin_cases j
      · rfl
      · exact (add_comm _ _).trans (congrArg _ (neg_sq _))
    rw [along, mul_pow, Real.sq_sqrt (by linarith)] at hsq
    have hmem : bar z k j q 0 ^ 2 + bar z k j q 1 ^ 2 ≤ 1 ∧ 0 ≤ bar z k j q 2 ∧
        bar z k j q 2 ≤ 1 := by
      refine ⟨?_, by linarith [hz j], by linarith [hz j]⟩
      rw [hsq]
      nlinarith [mul_nonneg hq.1.1 (sub_nonneg.2 hq.1.2)]
    refine ⟨hmem, ?_⟩
    rw [StackBand.mem_regionBoundary_cyl_iff]
    constructor
    · rintro ⟨-, h | h | h⟩
      · have h3 : q.1 * (q.1 - 1) * (1 - side (k j) q ^ 2) = 0 := by
          rw [hsq] at h
          linarith
        rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by linarith)) with h | h
        · exact .inl h
        · exact .inr (by linarith)
      · linarith [hz j]
      · linarith [hz j]
    · intro h
      refine ⟨hmem, .inl ?_⟩
      rw [hsq]
      rcases h with h | h <;> rw [h] <;> ring
  · fin_cases j
    · exact ⟨0, 3, fun t _ ↦ ⟨by simpa [barEnd] using (hend 0 t).1, (hend 0 t).2⟩⟩
    · exact ⟨1, 2, fun t _ ↦ ⟨by simpa [barEnd] using (hend 1 t).1, (hend 1 t).2⟩⟩
  · fin_cases i
    · exact ⟨0, .inl (by simpa [barEnd] using (hend 0 0).1)⟩
    · exact ⟨1, .inl (by simpa [barEnd] using (hend 1 0).1)⟩
    · exact ⟨1, .inr (hend 1 0).2⟩
    · exact ⟨0, .inr (hend 0 0).2⟩

/-- The ends of the bands lie on the side of the cylinder. -/
theorem barEnd_sq_add_sq (z : Fin 2 → ℝ) (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    barEnd z i t 0 ^ 2 + barEnd z i t 1 ^ 2 = 1 := by
  have h1 : 0 ≤ 1 - (t / 10) ^ 2 := by nlinarith [ht.1, ht.2]
  fin_cases i <;> simp [barEnd, bar, along, side, turn, neg_div, Real.sq_sqrt h1, mul_pow] <;> ring

/-- The cores of the bands are diameters, whatever the turns are. -/
theorem bar_core (z : Fin 2 → ℝ) (k : Fin 2 → ℤ) (j : Fin 2) (s : ℝ) :
    bar z k j (s, 0) = !₂[if j = 0 then 2 * s - 1 else 0, if j = 0 then 0 else 2 * s - 1, z j] := by
  simp [bar, along, side]

/-- Without turns the bands lie flat over the disc. -/
theorem injOn_bar_zero (z : Fin 2 → ℝ) (j : Fin 2) :
    InjOn (fun p ↦ (bar z 0 j p 0, bar z 0 j p 1)) (Icc 0 1 ×ˢ Icc (-1) 1) := fun p hp q hq e ↦ by
  rw [← barInv_bar z 0 j hp.2, ← barInv_bar z 0 j hq.2]
  simp only [Prod.mk.injEq] at e
  simp [barInv, turn, e]

/-- Two curves over the disc have a crossing if the ends of the first are opposite points of the
first axis and those of the second are opposite points of the second axis. -/
theorem exists_crossing {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContinuousOn a (Icc 0 1))
    (hb : ContinuousOn b (Icc 0 1)) (ha1 : ∀ s ∈ Icc (0 : ℝ) 1, a s 0 ^ 2 + a s 1 ^ 2 ≤ 1)
    (hb1 : ∀ t ∈ Icc (0 : ℝ) 1, b t 0 ^ 2 + b t 1 ^ 2 ≤ 1) (ha2 : a 0 0 * a 1 0 = -1)
    (hb2 : b 0 1 * b 1 1 = -1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, (a s 0, a s 1) = (b t 0, b t 1) := by
  have hpath {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContinuousOn c (Icc 0 1)) :
      IsPathConnected ((fun s ↦ (c s 0, c s 1)) '' Icc 0 1) := by
    have h (l : Fin 3) : ContinuousOn (fun s ↦ c s l) (Icc 0 1) :=
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn hc
    exact ((convex_Icc 0 1).isPathConnected ⟨0, by simp⟩).image' ((h 0).prodMk (h 1))
  have hends {f : ℝ → ℝ} (h0 : f 0 ^ 2 ≤ 1) (h1 : f 1 ^ 2 ≤ 1) (h : f 0 * f 1 = -1) :
      ∃ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, f s = -1 ∧ f s' = 1 := by
    have h2 : f 1 = -f 0 := by nlinarith [sq_nonneg (f 0 + f 1)]
    rcases sq_eq_one_iff.1 (show f 0 ^ 2 = 1 by rw [h2] at h; linarith) with h3 | h3
    · exact ⟨1, by simp, 0, by simp, by rw [h2, h3], h3⟩
    · exact ⟨0, by simp, 1, by simp, h3, by rw [h2, h3, neg_neg]⟩
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨s, hs, s', hs', e, e'⟩ := hends (f := fun s ↦ a s 0)
    (by nlinarith [ha1 0 hzero]) (by nlinarith [ha1 1 hone]) ha2
  obtain ⟨t, ht, t', ht', f, f'⟩ := hends (f := fun t ↦ b t 1)
    (by nlinarith [hb1 0 hzero]) (by nlinarith [hb1 1 hone]) hb2
  obtain ⟨_, ⟨u, hu, rfl⟩, v, hv, h⟩ := Punctured.exists_mem_inter_of_crossing (hpath ha)
    (hpath hb) ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩ ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩
    (by
      rintro _ ⟨v, hv, rfl⟩
      have := hb1 v hv
      simp only at e e' ⊢
      rw [e, e']
      constructor <;> nlinarith)
    (by
      rintro _ ⟨u, hu, rfl⟩
      have := ha1 u hu
      simp only at f f' ⊢
      rw [f, f']
      constructor <;> nlinarith)
  exact ⟨u, hu, v, hv, h.symm⟩

/-- The heights of different bands are far apart. -/
theorem lt_abs_sub {z : Fin 2 → ℝ} (h : 1 / 5 < |z 0 - z 1|) {i j : Fin 2} (hij : i ≠ j) :
    1 / 5 < |z i - z j| := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :=
    (by decide : ∀ i j : Fin 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) i j hij
  · exact h
  · exact abs_sub_comm (z 0) (z 1) ▸ h

/-- A height is near that of at most one of the two bands. -/
theorem eq_of_abs_sub_le {z : Fin 2 → ℝ} (h : 1 / 5 < |z 0 - z 1|) {i j : Fin 2} {x : ℝ}
    (hi : |x - z i| ≤ 1 / 10) (hj : |x - z j| ≤ 1 / 10) : i = j := by
  by_contra hij
  have := abs_sub_le (z i) x (z j)
  rw [abs_sub_comm] at hi
  linarith [lt_abs_sub h hij]

/-- A connected part of the union of the two bands stays near the height of one of them. -/
theorem abs_sub_le_of_isPreconnected {z : Fin 2 → ℝ} (h : 1 / 5 < |z 0 - z 1|) {k : Fin 2 → ℤ}
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPreconnected S) (hL : S ⊆ arcSet (bar z k))
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ S) (hy : y ∈ S) {j : Fin 2} (hj : x 2 = z j) :
    |y 2 - z j| ≤ 1 / 10 := by
  have hnear {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ S) : ∃ i, |w 2 - z i| ≤ 1 / 10 := by
    obtain ⟨i, s, t, -, -, ht, rfl⟩ := hL hw
    exact ⟨i, abs_bar_two_sub_le z k i (q := (s, t)) (abs_le.1 ht)⟩
  obtain ⟨i, hi⟩ := hnear hy
  obtain rfl | hij := eq_or_ne i j
  · exact hi
  have hI : ((fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) '' S).OrdConnected :=
    (hS.image _ (by fun_prop)).ordConnected
  have hm : (z i + z j) / 2 ∈ uIcc (x 2) (y 2) := by
    rw [hj, mem_uIcc]
    have hi := abs_le.1 hi
    rcases lt_abs.1 (lt_abs_sub h hij) with hd | hd
    · exact .inl ⟨by linarith, by linarith⟩
    · exact .inr ⟨by linarith, by linarith⟩
  obtain ⟨w, hw, he⟩ := hI.uIcc_subset ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hm
  obtain ⟨l, hl⟩ := hnear hw
  replace he : w 2 = (z i + z j) / 2 := he
  rw [he] at hl
  have hl := abs_le.1 hl
  rcases (by decide : ∀ i j l : Fin 2, i ≠ j → l = i ∨ l = j) i j l hij with rfl | rfl <;>
    rcases lt_abs.1 (lt_abs_sub h hij) with hd | hd <;> linarith

end Published2.CrossedBands
