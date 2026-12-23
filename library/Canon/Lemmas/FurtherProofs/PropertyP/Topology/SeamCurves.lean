/-
Closed curves next to a seam of the double of a map to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Laws

/-!
# Closed curves next to a seam

Next to a seam the double of a map to the circle is a product of the fibre and an interval of
angles.  A map that is there a crossing map times `κ` times the `n`-th power of the angle, for some
`κ` on the circle, is `1` on the levels where the power is `κ⁻¹`, off the band of the crossing map.
So a handle off this band gives, for large `n`, as many dual curves in the fibre as one likes.

## Main results

* `FurtherProofs.PropertyP.IsCollar.continuousOn_foot`
* `FurtherProofs.PropertyP.IsCollar.exists_hasDualCurves`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

/-- Every interval contains, for large `n`, many consecutive `n`-th parts of the circle, wherever
the parts begin. -/
theorem exists_levels {A B : ℝ} (h : A < B) (M : ℕ) : ∃ K : ℕ, ∀ n ≥ K, 0 < n ∧ ∀ α : ℝ, ∃ m : ℤ,
    A < (2 * Real.pi * m - α) / n - Real.pi / n ∧
      (2 * Real.pi * (m + M) - α) / n + Real.pi / n < B := by
  have hp := Real.pi_pos
  refine ⟨⌈(2 * M + 5) * Real.pi / (B - A)⌉₊ + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine ⟨hn0, fun α => ⟨⌈(A * n + α) / (2 * Real.pi)⌉ + 1, ?_, ?_⟩⟩
  · have h1 := Int.le_ceil ((A * n + α) / (2 * Real.pi))
    rw [div_le_iff₀ (by positivity)] at h1
    rw [← sub_div, lt_div_iff₀ hn1]
    push_cast
    linarith
  · have h1 := Int.ceil_lt_add_one ((A * n + α) / (2 * Real.pi))
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h1
    have h2 : (2 * M + 5) * Real.pi / (B - A) < n :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    rw [div_lt_iff₀ (sub_pos.2 h)] at h2
    rw [← add_div, div_lt_iff₀ hn1]
    push_cast
    linarith

/-- A point of the circle near `exp (iθ)` by its angle. -/
theorem exists_angle {z : ℂ} (hz : ‖z‖ = 1) {θ δ : ℝ} (hδ : δ ∈ Icc 0 Real.pi)
    (h : Real.cos δ ≤ (z * exp (-θ * I)).re) : ∃ φ, |φ - θ| ≤ δ ∧ z = exp (φ * I) ∧
      (Real.cos δ = (z * exp (-θ * I)).re → |φ - θ| = δ) := by
  have h1 : ‖z * exp (-θ * I)‖ = 1 := by
    rw [norm_mul, hz, one_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  have h2 : Real.cos |arg (z * exp (-θ * I))| = (z * exp (-θ * I)).re := by
    rw [Real.cos_abs, cos_arg (norm_pos_iff.1 (h1 ▸ one_pos)), h1, div_one]
  have h3 : |arg (z * exp (-θ * I))| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, abs_arg_le_pi _⟩
  refine ⟨θ + arg (z * exp (-θ * I)), ?_, ?_, fun he => ?_⟩
  · rw [add_sub_cancel_left]
    exact (Real.strictAntiOn_cos.le_iff_ge hδ h3).1 (h2 ▸ h)
  · have h4 := norm_mul_exp_arg_mul_I (z * exp (-θ * I))
    rw [h1, ofReal_one, one_mul] at h4
    rw [ofReal_add, add_mul, exp_add, h4, mul_comm, mul_assoc, ← exp_add]
    simp
  · rw [add_sub_cancel_left]
    exact (Real.injOn_cos hδ h3 (he.trans h2.symm)).symm

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E : N → ℂ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N}
  {ρ : ℝ}

namespace IsCollar

variable (hJ : IsCollar E J ρ)
include hJ

/-- The angle and the foot of a point of a collar. -/
theorem arg_eq {σ : N → S} (hσ : ∀ x, |arg (E x)| < ρ → J (σ x, arg (E x)) = x) (s : S) {t : ℝ}
    (ht : t ∈ Ioo (-ρ) ρ) (ht' : t ∈ Ioc (-Real.pi) Real.pi) :
    arg (E (J (s, t))) = t ∧ σ (J (s, t)) = s := by
  have h5 : arg (E (J (s, t))) = t := by
    rw [hJ.apply_eq s t ht, arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨ht'.1, by linarith [ht'.2]⟩
  have h6 := hσ (J (s, t)) (by rw [h5]; exact abs_lt.2 ht)
  rw [h5] at h6
  exact ⟨h5, congrArg Prod.fst (hJ.injOn ⟨mem_univ _, ht⟩ ⟨mem_univ _, ht⟩ h6)⟩

/-- The foot of a point of a collar depends continuously on it. -/
theorem continuousOn_foot [T2Space N] [CompactSpace S] {σ : N → S}
    (hσ : ∀ x, |arg (E x)| < ρ → J (σ x, arg (E x)) = x) {t₁ t₂ : ℝ} (h1 : -ρ < t₁) (h2 : t₂ < ρ)
    (h3 : -Real.pi < t₁) (h4 : t₂ ≤ Real.pi) : ContinuousOn σ {x | arg (E x) ∈ Icc t₁ t₂} := by
  refine continuousOn_iff_isClosed.2 fun A hA => ⟨J '' (A ×ˢ Icc t₁ t₂),
    ((hA.isCompact.prod isCompact_Icc).image hJ.contMDiff.continuous).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hx1⟩
    exact ⟨⟨(σ x, arg (E x)), ⟨hx, hx1⟩,
      hσ x (abs_lt.2 ⟨h1.trans_le hx1.1, hx1.2.trans_lt h2⟩)⟩, hx1⟩
  · rintro ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, hx1⟩
    refine ⟨?_, hx1⟩
    rw [mem_preimage, (hJ.arg_eq hσ s ⟨h1.trans_le ht.1, ht.2.trans_lt h2⟩
      ⟨h3.trans_le ht.1, ht.2.trans h4⟩).2]
    exact hs

end IsCollar

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace S] {r : ℝ}

/-- **Handles at several levels.** A map of the double that next to a seam is a crossing map times a
large power of the angle, up to a constant factor, has dual curves in its fibre. -/
theorem IsCollar.exists_hasDualCurves (hJ : IsCollar E J ρ) (H : IsFold 3 E r)
    (hr : Real.pi - ρ < r) {g b : S → ℂ} (hg : IsCrossing g b) (M : ℕ) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ κ : ℂ, ‖κ‖ = 1 → ∀ G : H.Double → ℂ,
      (∀ y s, ∀ t ∈ Ioo 0 ρ, H.proj y = J (s, t) → G y = κ * g s * H.angle y ^ n) →
      HasDualCurves {y | G y = 1} M := by
  obtain ⟨w, c, hwc, hw1, hwg, hc, hcw⟩ := hg.exists_handle
  have hr0 := H.mem_Ioo.1
  have hp := Real.pi_pos
  -- the foot of a point of the collar
  have : ∀ x, ∃ s, |arg (E x)| < ρ → J (s, arg (E x)) = x := fun x => by
    by_cases hx : |arg (E x)| < ρ
    · exact (hJ.exists_eq x hx).imp fun _ h _ => h
    · exact ⟨c 0, fun h => absurd h hx⟩
  choose σ hσ using this
  -- levels next to the seam
  have hρ : -1 < (min ρ Real.pi - Real.pi) / r := by
    rw [lt_div_iff₀ hr0]
    rcases min_cases ρ Real.pi with h | h <;> rw [h.1] <;> linarith
  obtain ⟨K, hK⟩ := exists_levels (Real.neg_pi_div_two_lt_arcsin.2 hρ) M
  refine ⟨K, fun n hn κ hκ G hG => ?_⟩
  obtain ⟨hn0, hm⟩ := hK n hn
  obtain ⟨m, hA, hB⟩ := hm (arg κ)
  have hn1 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hπn : Real.pi / n ∈ Icc 0 Real.pi :=
    ⟨by positivity, div_le_self hp.le (Nat.one_le_cast.2 hn0)⟩
  set A := (2 * Real.pi * m - arg κ) / n - Real.pi / n
  set B := (2 * Real.pi * (m + M) - arg κ) / n + Real.pi / n
  let lev : ℝ → ℝ := fun φ => Real.pi + r * Real.sin φ
  have hlev : ∀ φ ∈ Icc A B, φ < Real.pi / 2 ∧ lev φ ∈ Ioo (Real.pi - r) (min ρ Real.pi) ∧
      lev φ ∈ Icc (lev A) (lev B) := fun φ hφ => by
    have h1 : -(Real.pi / 2) < φ := hA.trans_le hφ.1
    have h2 := hφ.2.trans_lt hB
    have h3 : φ < Real.pi / 2 := h2.trans_le (Real.arcsin_le_pi_div_two _)
    have h4 := (Real.lt_arcsin_iff_sin_lt' ⟨h1.le, h3⟩).1 h2
    rw [lt_div_iff₀ hr0] at h4
    have h5 := Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl h3.le h1
    rw [Real.sin_neg, Real.sin_pi_div_two] at h5
    have h6 := Real.sin_le_sin_of_le_of_le_pi_div_two hA.le h3.le hφ.1
    have h7 := Real.sin_le_sin_of_le_of_le_pi_div_two h1.le
      (hB.le.trans (Real.arcsin_le_pi_div_two _)) hφ.2
    refine ⟨h3, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [lev]
    · nlinarith
    · linarith
    · nlinarith
    · nlinarith
  have hpos : 0 < Real.pi - r := sub_pos.2 H.mem_Ioo.2
  -- the levels
  let θ : Fin M → ℝ := fun i => (2 * Real.pi * (m + i) - arg κ) / n
  have hθ : ∀ i φ, |φ - θ i| ≤ Real.pi / n → φ ∈ Icc A B := fun i φ h => by
    have h1 : (2 * Real.pi * m - arg κ) / n ≤ θ i := div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (by simp) (by positivity)) _) hn1.le
    have h2 : θ i ≤ (2 * Real.pi * (m + M) - arg κ) / n := div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (by simp [i.2.le]) (by positivity)) _) hn1.le
    exact ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
  have hθ' : ∀ i, θ i ∈ Icc A B := fun i => hθ i _ (by rw [sub_self, abs_zero]; exact hπn.1)
  have hexp : ∀ i, κ * exp (θ i * I) ^ n = 1 := fun i => by
    have h1 : arg κ * I + (n : ℂ) * (θ i * I) = (m + i : ℤ) * (2 * Real.pi * I) := by
      have h2 : arg κ + (n : ℝ) * θ i = (m + i) * (2 * Real.pi) := by
        simp only [θ]
        field_simp
        ring
      have h3 : (arg κ : ℂ) + n * θ i = (m + i) * (2 * Real.pi) := by
        exact_mod_cast congrArg ofReal h2
      push_cast
      linear_combination I * h3
    have h4 : exp (arg κ * I) = κ := by simpa [hκ] using norm_mul_exp_arg_mul_I κ
    rw [← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (m + i), ← h1, exp_add, h4]
  -- the points of the double next to the levels
  have hfoot : ∀ (y : H.Double) φ, φ ∈ Icc A B → H.angle y = exp (φ * I) →
      arg (E (H.proj y)) = lev φ ∧ J (σ (H.proj y), lev φ) = H.proj y := fun y φ hφ hy => by
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := hlev φ hφ
    have h3 : arg (E (H.proj y)) = lev φ := by
      rw [H.apply_proj, hy, exp_ofReal_mul_I_im, ← neg_one_mul, ← exp_pi_mul_I, ← exp_add,
        show (Real.pi * I + r * Real.sin φ * I : ℂ) = (lev φ : ℝ) * I by
          simp only [lev]; push_cast; ring, arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨by linarith, by linarith [h2.trans_le (min_le_right _ _)]⟩
    have h4 := hσ (H.proj y) (by
      rw [h3, abs_of_pos (hpos.trans h1)]
      exact h2.trans_le (min_le_left _ _))
    exact ⟨h3, h3 ▸ h4⟩
  have harg : ∀ s, ∀ φ ∈ Icc A B, arg (-E (J (s, lev φ))) = r * Real.sin φ := fun s φ hφ => by
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := hlev φ hφ
    rw [hJ.apply_eq s _ ⟨by linarith [hJ.pos], h2.trans_le (min_le_left _ _)⟩, ← neg_one_mul,
      ← exp_neg_pi_mul_I, ← exp_add,
      show (-(Real.pi * I) + (lev φ : ℝ) * I : ℂ) = (r * Real.sin φ : ℝ) * I by
        simp only [lev]; push_cast; ring, arg_exp_mul_I, toIocMod_eq_self]
    simp only [lev] at h1 h2
    exact ⟨by linarith [H.mem_Ioo.2], by linarith [h2.trans_le (min_le_right _ _)]⟩
  have hlift : ∀ s, ∀ φ ∈ Icc A B, (r * Real.cos φ) ^ 2 + arg (-E (J (s, lev φ))) ^ 2 = r ^ 2 :=
    fun s φ hφ => by
    rw [harg s φ hφ]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  let u : Fin M → H.Double → ℂ := fun i y =>
    if Real.cos (Real.pi / n) ≤ (H.angle y * exp (-θ i * I)).re then w (σ (H.proj y)) else 1
  let d : Fin M → ℝ → H.Double := fun i t =>
    H.pointOf (J (c t, lev (θ i))) (r * Real.cos (θ i)) (hlift _ _ (hθ' i))
  have hd : ∀ i t, H.angle (d i t) = exp (θ i * I) := fun i t =>
    Complex.ext ((mul_div_cancel_left₀ _ hr0.ne').trans (exp_ofReal_mul_I_re _).symm)
      ((congrArg (· / r) (harg _ _ (hθ' i))).trans
        ((mul_div_cancel_left₀ _ hr0.ne').trans (exp_ofReal_mul_I_im _).symm))
  have hval : ∀ (y : H.Double) i, Real.cos (Real.pi / n) ≤ (H.angle y * exp (-θ i * I)).re →
      ∃ φ ∈ Icc A B, H.angle y = exp (φ * I) ∧ (Real.cos (Real.pi / n) =
        (H.angle y * exp (-θ i * I)).re → κ * H.angle y ^ n = -1) := fun y i h => by
    obtain ⟨φ, h1, h2, h3⟩ := exists_angle (H.norm_angle y) hπn h
    refine ⟨φ, hθ i φ h1, h2, fun he => ?_⟩
    have h4 : κ * H.angle y ^ n = exp ((n * (φ - θ i) : ℝ) * I) := by
      rw [h2, ← exp_nat_mul, ← mul_one (exp ((n * (φ - θ i) : ℝ) * I)), ← hexp i, ← exp_nat_mul,
        mul_left_comm _ κ, ← exp_add]
      congr 2
      push_cast
      ring
    have h5 : n * |φ - θ i| = Real.pi := by rw [h3 he, mul_div_cancel₀ _ hn1.ne']
    rw [h4]
    rcases abs_choice (φ - θ i) with h6 | h6
    · rw [← h6, h5, exp_pi_mul_I]
    · rw [show n * (φ - θ i) = -Real.pi by rw [← h5, h6]; ring, ofReal_neg, neg_mul,
        exp_neg_pi_mul_I]
  have hJσ : ∀ s i, σ (J (s, lev (θ i))) = s := fun s i => by
    have h1 := (hlev _ (hθ' i)).2.1
    exact (hJ.arg_eq hσ s ⟨by linarith [hJ.pos, h1.1], h1.2.trans_le (min_le_left _ _)⟩
      ⟨by linarith [h1.1], (h1.2.trans_le (min_le_right _ _)).le⟩).2
  refine ⟨u, d, fun i => ⟨?_, fun y _ => ?_, ?_, fun t => ?_, fun t => ?_⟩, fun i j => ?_⟩
  · have hq : Continuous fun y => (H.angle y * exp (-θ i * I)).re :=
      continuous_re.comp (H.contMDiff_angle.continuous.mul continuous_const)
    refine ContinuousOn.if (fun y hy => ?_) ?_ continuousOn_const
    · have h1 := frontier_le_subset_eq continuous_const hq hy.2
      obtain ⟨φ, h2, h3, h4⟩ := hval y i h1.le
      have h5 := (hlev φ h2).2.1
      have h6 := hG y _ _ ⟨hpos.trans h5.1, h5.2.trans_le (min_le_left _ _)⟩
        (hfoot y φ h2 h3).2.symm
      rw [show G y = 1 from hy.1, mul_right_comm, h4 h1] at h6
      refine not_not.1 fun h7 => ?_
      rw [hwg _ h7] at h6
      norm_num at h6
    · rw [closure_le_eq continuous_const hq]
      have h1 := (hlev A ⟨le_rfl, (hθ' i).1.trans (hθ' i).2⟩).2.1
      have h2 := (hlev B ⟨(hθ' i).1.trans (hθ' i).2, le_rfl⟩).2.1
      refine hwc.comp_continuousOn ((hJ.continuousOn_foot hσ (t₁ := lev A) (t₂ := lev B)
        (by linarith [hJ.pos, h1.1]) (h2.2.trans_le (min_le_left _ _)) (by linarith [h1.1])
        (h2.2.trans_le (min_le_right _ _)).le).comp
          H.regularZero.contMDiff_proj.continuous.continuousOn fun y hy => ?_)
      obtain ⟨φ, h3, h4, -⟩ := hval y i hy.2
      show arg (E (H.proj y)) ∈ Icc (lev A) (lev B)
      rw [(hfoot y φ h3 h4).1]
      exact (hlev φ h3).2.2
  · simp only [u]
    split_ifs
    exacts [hw1 _, norm_one]
  · exact H.regularZero.isClosedEmbedding_incl.isInducing.continuous_iff.2
      ((hJ.contMDiff.continuous.comp (hc.continuous.prodMk continuous_const)).prodMk
        continuous_const)
  · exact H.regularZero.ext_double (congrArg (fun s => J (s, lev (θ i))) (hc.periodic t)) rfl
  · have h1 := (hlev _ (hθ' i)).2.1
    show G (d i t) = 1
    rw [hG (d i t) (c t) (lev (θ i)) ⟨hpos.trans h1.1, h1.2.trans_le (min_le_left _ _)⟩ rfl, hd,
      show g (c t) = 1 from hc.mem t, mul_one, hexp]
  · have h1 : ∀ t, (H.angle (d j t) * exp (-θ i * I)).re = Real.cos (θ j - θ i) := fun t => by
      rw [hd, ← exp_add, show (θ j * I + -θ i * I : ℂ) = (θ j - θ i : ℝ) * I by push_cast; ring,
        exp_ofReal_mul_I_re]
    split_ifs with hij
    · subst hij
      obtain ⟨α, hα, hα1, hα2⟩ := hcw
      refine ⟨α, hα, hα1, fun t => ?_⟩
      have h2 : u i (d i t) = w (σ (H.proj (d i t))) := if_pos (by
        rw [h1, sub_self, Real.cos_zero]
        exact Real.cos_le_one _)
      rw [h2, ← hα2]
      exact congrArg w (hJσ _ _)
    · refine ⟨fun _ => 0, continuous_const, by simp, fun t => ?_⟩
      have h2 : u i (d j t) = 1 := if_neg (by
        rw [h1, not_le, ← Real.cos_abs (θ j - θ i)]
        have h3 := (hlev _ (hθ' i)).1
        have h4 := (hlev _ (hθ' j)).1
        refine Real.cos_lt_cos_of_nonneg_of_le_pi hπn.1 (abs_le.2 ⟨?_, ?_⟩) ?_
        · linarith [hA.trans_le (hθ' j).1]
        · linarith [hA.trans_le (hθ' i).1]
        · have h5 : θ j - θ i = Real.pi / n * (2 * ((j : ℤ) - (i : ℤ) : ℤ)) := by
            simp only [θ]
            push_cast
            field_simp
            ring
          have h6 := (Int.cast_le (R := ℝ)).2 (Int.one_le_abs (z := (j : ℤ) - (i : ℤ))
            (sub_ne_zero.2 fun h => hij (Fin.ext (Int.ofNat.inj h).symm)))
          rw [Int.cast_one, Int.cast_abs] at h6
          rw [h5, abs_mul, abs_mul, abs_of_pos (div_pos hp hn1), abs_two]
          nlinarith [div_pos hp hn1])
      rw [h2]
      simp

end FurtherProofs.PropertyP
