/-
Windows about the crossings of a winding link in general position.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Winding
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Windows about crossings

A winding link in general position has windows about the parameters of its crossings, of one
width: inside, the two branches keep the sign of their slope and of their heights, and windows of
different crossings are apart; outside, points at one angle are radially apart by a fixed gap.

## Main definitions

* `Lasagna.CableBraid.Winding.IsWindows`: the properties of the windows.

## Main results

* `Lasagna.CableBraid.Winding.exists_isWindows`: small windows exist.
-/

open scoped ContDiff Topology
open Diagram Set Filter

noncomputable section

namespace Lasagna.CableBraid.Winding

variable {n : ℕ} (W : Winding n)

/-- The parameters are in the windows of width `η` of a crossing, at one angle. -/
def NearMeet (η : ℝ) (i j : Fin n) (s t : ℝ) : Prop :=
  ∃ s₀ t₀, W.Meets i j s₀ t₀ ∧ |s - s₀| < η ∧ |t - t₀| < η ∧
    (W.turns i : ℝ) * (s - s₀) = W.turns j * (t - t₀)

/-- **Windows.**  In the windows of width `η` the slopes and the differences of height are at
least `σ` with the signs they have at the crossing; outside, the radial gap is at least `γ`; and
crossings in one window are one. -/
structure IsWindows (η σ γ : ℝ) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < η
  /-- The bound is positive. -/
  bound_pos : 0 < σ
  /-- The gap is positive. -/
  gap_pos : 0 < γ
  /-- Windows are short in the angle. -/
  turns_mul_lt : ∀ i, |(W.turns i : ℝ)| * η < Real.pi / 4
  /-- The slope keeps its sign. -/
  slope : ∀ i j s₀ t₀, W.Meets i j s₀ t₀ → ∀ s t, |s - s₀| ≤ η → |t - t₀| ≤ η →
    σ ≤ W.slope i j s t ∧ 0 < W.slope i j s₀ t₀ ∨ W.slope i j s t ≤ -σ ∧ W.slope i j s₀ t₀ < 0
  /-- The heights keep their order. -/
  height : ∀ i j s₀ t₀, W.Meets i j s₀ t₀ → ∀ s t, |s - s₀| ≤ η → |t - t₀| ≤ η →
    σ ≤ W.height i s - W.height j t ∧ W.height j t₀ < W.height i s₀ ∨
      W.height i s - W.height j t ≤ -σ ∧ W.height i s₀ < W.height j t₀
  /-- Outside the windows the radii are apart. -/
  gap : ∀ i j s t, W.SameFibre i j s t → |W.radius i s - W.radius j t| < γ →
    SameParam i j s t ∨ W.NearMeet η i j s t
  /-- Crossings in one window are one. -/
  unique : ∀ i j k s₀ t₀ s₁ u₁, W.Meets i j s₀ t₀ → W.Meets i k s₁ u₁ → |s₀ - s₁| ≤ 4 * η →
    s₀ = s₁ ∧ SameParam j k t₀ u₁

variable {W}

theorem Meets.symm {i j : Fin n} {s t : ℝ} (h : W.Meets i j s t) : W.Meets j i t s := by
  obtain ⟨⟨k, hk⟩, hr, hne⟩ := h
  exact ⟨⟨-k, by push_cast; linarith⟩, hr.symm, fun ⟨e, m, hm⟩ =>
    hne ⟨e.symm, -m, by push_cast; linarith⟩⟩

/-- Whole turns may be added to the parameters of a point over another. -/
theorem Meets.add_turns {i j : Fin n} {s t : ℝ} (h : W.Meets i j s t) (a b : ℤ) :
    W.Meets i j (s + a * (2 * Real.pi)) (t + b * (2 * Real.pi)) := by
  obtain ⟨⟨k, hk⟩, hr, hne⟩ := h
  refine ⟨⟨k + W.turns i * a - W.turns j * b, by push_cast; linarith⟩, ?_, fun ⟨e, m, hm⟩ =>
    hne ⟨e, m - a + b, by push_cast; linarith⟩⟩
  rwa [(W.periodic_radius i).int_mul a s, (W.periodic_radius j).int_mul b t]

/-- Nearby parameters of one component at one angle are equal. -/
theorem SameFibre.eq {i : Fin n} {s t : ℝ} (h : W.SameFibre i i s t)
    (hd : |(W.turns i : ℝ)| * |s - t| < 2 * Real.pi) : s = t := by
  obtain ⟨k, hk⟩ := h
  rw [← mul_sub] at hk
  rw [← abs_mul, hk, abs_mul, abs_of_pos Real.two_pi_pos] at hd
  have : |(k : ℝ)| < 1 := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hd
  obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [Int.cast_zero, zero_mul, mul_eq_zero, sub_eq_zero] at hk
  exact hk.resolve_left (Int.cast_ne_zero.2 (W.turns_ne i))

/-- A window of width `η` about a crossing, at one angle, reads one turn. -/
theorem turns_sub_eq {i j : Fin n} {s t s₀ t₀ η : ℝ} (h : W.SameFibre i j s t)
    (h₀ : W.SameFibre i j s₀ t₀) (hN : ∀ l, |(W.turns l : ℝ)| * η < Real.pi / 4)
    (hs : |s - s₀| ≤ 2 * η) (ht : |t - t₀| ≤ 2 * η) :
    (W.turns i : ℝ) * (s - s₀) = W.turns j * (t - t₀) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := h₀
  have e : (W.turns i : ℝ) * (s - s₀) - W.turns j * (t - t₀) =
      ((k - l : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
  have hb : |(W.turns i : ℝ) * (s - s₀) - W.turns j * (t - t₀)| < 2 * Real.pi := by
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, abs_mul]
    nlinarith [hN i, hN j, abs_nonneg (W.turns i : ℝ), abs_nonneg (W.turns j : ℝ), Real.pi_pos]
  rw [e, abs_mul, abs_of_pos Real.two_pi_pos] at hb
  have : |((k - l : ℤ) : ℝ)| < 1 := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hb
  have hkl : k - l = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hkl, Int.cast_zero, zero_mul, sub_eq_zero] at e
  exact e

/-- The parameters of the crossings form a compact set. -/
theorem isCompact_meets (i j : Fin n) (a b : ℝ) :
    IsCompact {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ W.Meets i j p.1 p.2} := by
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ fun p hp => hp.1
  set U : Set (ℝ × ℝ) := {p | i = j ∧ ∃ k : ℤ,
    |p.1 - p.2 - k * (2 * Real.pi)| < Real.pi / |(W.turns i : ℝ)|} with hU
  have hUo : IsOpen U := by
    rcases em (i = j) with e | e
    · simp only [hU, e, true_and, Set.ofPred_exists]
      exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
    · simp [hU, e]
  set Z : Set (ℝ × ℝ) := {p | Real.sin ((W.turns i * p.1 - W.turns j * p.2) / 2) = 0 ∧
    W.radius i p.1 = W.radius j p.2}
  have hZ : IsClosed Z := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq ((W.contDiff_radius i).continuous.comp continuous_fst)
      ((W.contDiff_radius j).continuous.comp continuous_snd))
  have hN : 0 < |(W.turns i : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (W.turns_ne i))
  convert ((isClosed_Icc.prod isClosed_Icc).inter (hZ.inter hUo.isClosed_compl)) using 1
  ext ⟨s, t⟩
  refine and_congr_right fun _ => ⟨fun ⟨⟨k, hk⟩, hr, hne⟩ => ⟨⟨?_, hr⟩, ?_⟩, ?_⟩
  · show Real.sin _ = 0
    rw [hk, show (k : ℝ) * (2 * Real.pi) / 2 = k * Real.pi by ring, Real.sin_int_mul_pi]
  · rintro ⟨rfl, m, hm⟩
    have h : W.SameFibre i i s (t + m * (2 * Real.pi)) :=
      ⟨k - W.turns i * m, by push_cast; linarith⟩
    refine hne ⟨rfl, m, ?_⟩
    have := h.eq ?_
    · linarith
    rw [← sub_sub]
    calc |(W.turns i : ℝ)| * |s - t - m * (2 * Real.pi)|
        < |(W.turns i : ℝ)| * (Real.pi / |(W.turns i : ℝ)|) := by gcongr
      _ = Real.pi := mul_div_cancel₀ _ hN.ne'
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  · rintro ⟨⟨hs, hr⟩, hnU⟩
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    refine ⟨⟨k, by linarith⟩, hr, fun ⟨e, m, hm⟩ => hnU ⟨e, m, ?_⟩⟩
    rw [hm, sub_self, abs_zero]
    positivity

/-- Values of a positive function on the crossings of all pairs have a positive bound. -/
theorem exists_pos_le_of_meets {f : Fin n → Fin n → ℝ × ℝ → ℝ}
    (hf : ∀ i j, Continuous (f i j))
    (hpos : ∀ i j s t, W.Meets i j s t → 0 < f i j (s, t)) (a b : ℝ) :
    ∃ σ > 0, ∀ i j, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, W.Meets i j s t → σ ≤ f i j (s, t) := by
  have : ∀ q : Fin n × Fin n, ∃ σ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      W.Meets q.1 q.2 s t → σ ≤ f q.1 q.2 (s, t) := fun q => by
    rcases {p : ℝ × ℝ | p ∈ Icc a b ×ˢ Icc a b ∧ W.Meets q.1 q.2 p.1 p.2}.eq_empty_or_nonempty
      with h | h
    · exact ⟨1, one_pos, fun s hs t ht hm => (h.subset ⟨⟨hs, ht⟩, hm⟩ : (s, t) ∈ (∅ : Set _)).elim⟩
    · obtain ⟨p, hp, hmin⟩ := (W.isCompact_meets q.1 q.2 a b).exists_isMinOn h
        (hf q.1 q.2).continuousOn
      exact ⟨_, hpos _ _ _ _ hp.2, fun s hs t ht hm => hmin ⟨⟨hs, ht⟩, hm⟩⟩
  choose σ hσ hle using this
  obtain ⟨ε, hε, hε0⟩ := ((eventually_all.2 fun q => eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (hσ q))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, hε0, fun i j s hs t ht hm => (hε (i, j)).trans (hle (i, j) s hs t ht hm)⟩

theorem periodic_deriv_radius (i : Fin n) :
    Function.Periodic (deriv (W.radius i)) (2 * Real.pi) := fun t => by
  rw [← deriv_comp_add_const, show (fun x => W.radius i (x + 2 * Real.pi)) = W.radius i from
    funext (W.periodic_radius i)]

/-- Whole turns may be added in the slope. -/
theorem slope_add_turns (i j : Fin n) (s t : ℝ) (a b : ℤ) :
    W.slope i j (s + a * (2 * Real.pi)) (t + b * (2 * Real.pi)) = W.slope i j s t := by
  simp only [slope, (periodic_deriv_radius (W := W) i).int_mul a s,
    (periodic_deriv_radius (W := W) j).int_mul b t]

theorem continuous_slope (i j : Fin n) : Continuous fun p : ℝ × ℝ => W.slope i j p.1 p.2 := by
  have h : ∀ l, Continuous (deriv (W.radius l)) := fun l =>
    (W.contDiff_radius l).continuous_deriv (by simp)
  exact (((h i).comp continuous_fst).mul continuous_const).sub
    (((h j).comp continuous_snd).mul continuous_const)

/-- A parameter may be brought into `[0, 2π]` by whole turns. -/
theorem exists_turns_mem (s : ℝ) : ∃ a : ℤ, s + a * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  refine ⟨-⌊s / (2 * Real.pi)⌋, ?_, ?_⟩ <;> push_cast
  · nlinarith [Int.floor_le (s / (2 * Real.pi)),
      mul_div_cancel₀ s Real.two_pi_pos.ne', Real.two_pi_pos]
  · nlinarith [Int.lt_floor_add_one (s / (2 * Real.pi)),
      mul_div_cancel₀ s Real.two_pi_pos.ne', Real.two_pi_pos]

/-- A function of one sign at the crossings keeps it in windows of some width. -/
theorem exists_width_of_meets {f : Fin n → Fin n → ℝ × ℝ → ℝ} (hf : ∀ i j, Continuous (f i j))
    (hper : ∀ i j (p : ℝ × ℝ) (a b : ℤ),
      f i j (p.1 + a * (2 * Real.pi), p.2 + b * (2 * Real.pi)) = f i j p)
    (hne : ∀ i j s t, W.Meets i j s t → f i j (s, t) ≠ 0) :
    ∃ η > 0, ∃ σ > 0, ∀ i j s₀ t₀, W.Meets i j s₀ t₀ → ∀ s t, |s - s₀| ≤ η → |t - t₀| ≤ η →
      σ ≤ f i j (s, t) ∧ 0 < f i j (s₀, t₀) ∨ f i j (s, t) ≤ -σ ∧ f i j (s₀, t₀) < 0 := by
  obtain ⟨σ, hσ, hle⟩ := exists_pos_le_of_meets (W := W) (f := fun i j p => |f i j p|)
    (fun i j => (hf i j).abs) (fun i j s t h => abs_pos.2 (hne i j s t h)) 0 (2 * Real.pi)
  have hK : IsCompact (Icc (-1 : ℝ) 8 ×ˢ Icc (-1 : ℝ) 8) := isCompact_Icc.prod isCompact_Icc
  have hd : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q : Fin n × Fin n, ∀ p ∈ Icc (-1 : ℝ) 8 ×ˢ Icc (-1 : ℝ) 8,
      ∀ p' ∈ Icc (-1 : ℝ) 8 ×ˢ Icc (-1 : ℝ) 8, dist p p' ≤ η →
        |f q.1 q.2 p - f q.1 q.2 p'| < σ / 2 := by
    refine eventually_all.2 fun q => ?_
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous (hf q.1 q.2).continuousOn) (σ / 2) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη p hp p' hp' he using
      h p hp p' hp' (he.trans_lt hη.2)
  obtain ⟨η, hη, hη0, hη1⟩ := (hd.and (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨η, hη0, σ / 2, by linarith, fun i j s₀ t₀ hm s t hs ht => ?_⟩
  obtain ⟨a, ha⟩ := exists_turns_mem s₀
  obtain ⟨b, hb⟩ := exists_turns_mem t₀
  have hmem : ∀ x y : ℝ, x ∈ Icc 0 (2 * Real.pi) → |y - x| ≤ η → y ∈ Icc (-1 : ℝ) 8 :=
    fun x y hx h => by
      constructor <;>
        linarith [hx.1, hx.2, (abs_le.1 h).1, (abs_le.1 h).2, Real.pi_lt_d2]
  have hs' : |s + a * (2 * Real.pi) - (s₀ + a * (2 * Real.pi))| ≤ η := by simpa using hs
  have ht' : |t + b * (2 * Real.pi) - (t₀ + b * (2 * Real.pi))| ≤ η := by simpa using ht
  have h1 := hη (i, j) (s + a * (2 * Real.pi), t + b * (2 * Real.pi))
    ⟨hmem _ _ ha hs', hmem _ _ hb ht'⟩ (s₀ + a * (2 * Real.pi), t₀ + b * (2 * Real.pi))
    ⟨hmem _ _ ha (by simpa using hη0.le), hmem _ _ hb (by simpa using hη0.le)⟩
    (by simpa [Prod.dist_eq, Real.dist_eq] using max_le hs ht)
  have h2 := hle i j _ ha _ hb (hm.add_turns a b)
  simp only at h1 h2
  rw [hper i j (s, t) a b, hper i j (s₀, t₀) a b] at h1
  rw [hper i j (s₀, t₀) a b] at h2
  rcases abs_lt.1 h1 with ⟨h3, h4⟩
  rcases le_abs'.1 h2 with h5 | h5
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

/-- Outside windows of any width the radii at one angle are apart. -/
theorem exists_gap {η : ℝ} (hη : 0 < η) (hN : ∀ l, |(W.turns l : ℝ)| * η < Real.pi / 4) :
    ∃ γ > 0, ∀ i j s t, W.SameFibre i j s t → |W.radius i s - W.radius j t| < γ →
      SameParam i j s t ∨ W.NearMeet η i j s t := by
  have key : ∀ q : Fin n × Fin n, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ s t, W.SameFibre q.1 q.2 s t →
      |W.radius q.1 s - W.radius q.2 t| < γ →
        SameParam q.1 q.2 s t ∨ W.NearMeet η q.1 q.2 s t := by
    rintro ⟨i, j⟩
    have hNi : 0 < |(W.turns i : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (W.turns_ne i))
    set U : Set (ℝ × ℝ) := {p | i = j ∧ ∃ k : ℤ,
      |p.1 - p.2 - k * (2 * Real.pi)| < Real.pi / |(W.turns i : ℝ)|} ∪
      {p | ∃ s₀ t₀, W.Meets i j s₀ t₀ ∧ |p.1 - s₀| < η ∧ |p.2 - t₀| < η}
    have hUo : IsOpen U := by
      refine IsOpen.union ?_ ?_
      · rcases em (i = j) with e | e
        · simp only [e, true_and, Set.ofPred_exists]
          exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
        · simp [e]
      · simp only [Set.ofPred_exists]
        exact isOpen_iUnion fun s₀ => isOpen_iUnion fun t₀ => isOpen_const.and
          ((isOpen_lt (by fun_prop) continuous_const).and
            (isOpen_lt (by fun_prop) continuous_const))
    have hfin : ∀ s t, W.SameFibre i j s t → (s, t) ∈ U →
        SameParam i j s t ∨ W.NearMeet η i j s t := by
      rintro s t hf (⟨rfl, k, hk⟩ | ⟨s₀, t₀, hm, hs, ht⟩)
      · obtain ⟨l, hl⟩ := hf
        have h : W.SameFibre i i s (t + k * (2 * Real.pi)) :=
          ⟨l - W.turns i * k, by push_cast; linarith⟩
        refine Or.inl ⟨rfl, k, ?_⟩
        have := h.eq ?_
        · linarith
        rw [← sub_sub]
        calc |(W.turns i : ℝ)| * |s - t - k * (2 * Real.pi)|
            < |(W.turns i : ℝ)| * (Real.pi / |(W.turns i : ℝ)|) := by gcongr
          _ = Real.pi := mul_div_cancel₀ _ hNi.ne'
          _ < 2 * Real.pi := by linarith [Real.pi_pos]
      · exact Or.inr ⟨s₀, t₀, hm, hs, ht,
          turns_sub_eq hf hm.1 hN (by linarith) (by linarith)⟩
    set F : ℝ × ℝ → ℝ := fun p => |W.radius i p.1 - W.radius j p.2| +
      |Real.sin ((W.turns i * p.1 - W.turns j * p.2) / 2)|
    have hF : Continuous F :=
      (((W.contDiff_radius i).continuous.comp continuous_fst).sub
        ((W.contDiff_radius j).continuous.comp continuous_snd)).abs.add (by fun_prop)
    have hpos : ∀ p, p ∉ U → 0 < F p := fun p hp => by
      refine lt_of_le_of_ne (by positivity) fun h => hp ?_
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).1 h.symm
      rw [abs_eq_zero, sub_eq_zero] at h1
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (abs_eq_zero.1 h2)
      by_cases hne : SameParam i j p.1 p.2
      · obtain ⟨e, m, hm⟩ := hne
        exact Or.inl ⟨e, m, by rw [hm, sub_self, abs_zero]; positivity⟩
      · exact Or.inr ⟨p.1, p.2, ⟨⟨k, by linarith⟩, h1, hne⟩, by simpa, by simpa⟩
    have hcover : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
        p ∉ U → γ ≤ F p := by
      rcases ((Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) ∩ Uᶜ).eq_empty_or_nonempty with h | h
      · exact Eventually.of_forall fun γ p hp hp' =>
          (h.subset ⟨hp, hp'⟩ : p ∈ (∅ : Set _)).elim
      · obtain ⟨p₀, hp₀, hmin⟩ := ((isCompact_Icc.prod isCompact_Icc).inter_right
          hUo.isClosed_compl).exists_isMinOn h hF.continuousOn
        filter_upwards [Ioc_mem_nhdsGT (hpos _ hp₀.2)] with γ hγ p hp hp' using
          hγ.2.trans (hmin ⟨hp, hp'⟩)
    filter_upwards [hcover] with γ hγ s t hf hd
    obtain ⟨a, ha⟩ := exists_turns_mem s
    obtain ⟨b, hb⟩ := exists_turns_mem t
    obtain ⟨k, hk⟩ := hf
    set s' := s + a * (2 * Real.pi) with hs'
    set t' := t + b * (2 * Real.pi) with ht'
    have hf' : W.SameFibre i j s' t' :=
      ⟨k + W.turns i * a - W.turns j * b, by rw [hs', ht']; push_cast; linarith⟩
    have hin : (s', t') ∈ U := by
      by_contra hU
      have h0 : Real.sin ((W.turns i * s' - W.turns j * t') / 2) = 0 := by
        obtain ⟨m, hm⟩ := hf'
        rw [hm, show (m : ℝ) * (2 * Real.pi) / 2 = m * Real.pi by ring, Real.sin_int_mul_pi]
      have := hγ (s', t') ⟨ha, hb⟩ hU
      simp only [F, h0, abs_zero, add_zero] at this
      rw [hs', ht', (W.periodic_radius i).int_mul a s, (W.periodic_radius j).int_mul b t] at this
      linarith
    rcases hfin s' t' hf' hin with ⟨e, m, hm⟩ | ⟨s₀, t₀, hm, h1, h2, h3⟩
    · exact Or.inl ⟨e, m - a + b, by rw [hs', ht'] at hm; push_cast; linarith⟩
    · refine Or.inr ⟨_, _, hm.add_turns (-a) (-b), ?_, ?_, ?_⟩
      · convert h1 using 2; rw [hs']; push_cast; ring
      · convert h2 using 2; rw [ht']; push_cast; ring
      · convert h3 using 2 <;> first | (rw [hs']; push_cast; ring) | (rw [ht']; push_cast; ring)
  obtain ⟨γ, hγ, hγ0⟩ :=
    ((eventually_all.2 key).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨γ, hγ0, fun i j => hγ (i, j)⟩

/-- Crossings close along one branch are one. -/
theorem exists_width_unique (hW : W.IsGeneric) {η₀ σ : ℝ} (hη₀ : 0 < η₀) (hσ : 0 < σ)
    (hN : ∀ l, |(W.turns l : ℝ)| * η₀ < Real.pi / 4)
    (hslope : ∀ i j s₀ t₀, W.Meets i j s₀ t₀ → ∀ s t, |s - s₀| ≤ η₀ → |t - t₀| ≤ η₀ →
      σ ≤ |W.slope i j s t|) :
    ∃ η > 0, ∀ i j k s₀ t₀ s₁ u₁, W.Meets i j s₀ t₀ → W.Meets i k s₁ u₁ → |s₀ - s₁| ≤ η →
      s₀ = s₁ ∧ SameParam j k t₀ u₁ := by
  have key : ∀ q : Fin n × Fin n × Fin n, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s₀ t₀ s₁ u₁,
      W.Meets q.1 q.2.1 s₀ t₀ → W.Meets q.1 q.2.2 s₁ u₁ → s₀ ∈ Icc 0 (2 * Real.pi) →
      t₀ ∈ Icc 0 (2 * Real.pi) → u₁ ∈ Icc 0 (2 * Real.pi) → |s₀ - s₁| ≤ η →
        s₀ = s₁ ∧ SameParam q.2.1 q.2.2 t₀ u₁ := by
    rintro ⟨i, j, k⟩
    set V : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      {p | j = k ∧ ∃ m : ℤ, |p.1.2 - p.2.2 - m * (2 * Real.pi)| < η₀}
    have hVo : IsOpen V := by
      rcases em (j = k) with e | e
      · simp only [V, e, true_and, Set.ofPred_exists]
        exact isOpen_iUnion fun m => isOpen_lt (by fun_prop) continuous_const
      · simp [V, e]
    set P : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
      ({p : ℝ × ℝ | p ∈ Icc (-1 : ℝ) 8 ×ˢ Icc (-1 : ℝ) 8 ∧ W.Meets i j p.1 p.2} ×ˢ
        {p : ℝ × ℝ | p ∈ Icc (-1 : ℝ) 8 ×ˢ Icc (-1 : ℝ) 8 ∧ W.Meets i k p.1 p.2}) ∩ Vᶜ
    have hP : IsCompact P :=
      ((W.isCompact_meets i j _ _).prod (W.isCompact_meets i k _ _)).inter_right hVo.isClosed_compl
    have hfar : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ P, η < |p.1.1 - p.2.1| := by
      rcases P.eq_empty_or_nonempty with h | h
      · simp [h]
      obtain ⟨p, hp, hmin⟩ := hP.exists_isMinOn h (f := fun p => |p.1.1 - p.2.1|)
        (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => |p.1.1 - p.2.1|).continuousOn
      have hp0 : 0 < |p.1.1 - p.2.1| := abs_pos.2 fun h => by
        obtain ⟨⟨⟨-, h1⟩, -, h2⟩, hV⟩ := hp
        rw [← sub_eq_zero.1 h] at h2
        obtain ⟨e, m, hm⟩ := hW.2 j i k _ _ _ h1.symm h2
        exact hV ⟨e, m, by rw [hm, sub_self, abs_zero]; exact hη₀⟩
      filter_upwards [Ioo_mem_nhdsGT hp0] with η hη x hx using hη.2.trans_le (hmin hx)
    filter_upwards [hfar, Ioo_mem_nhdsGT one_pos, Ioc_mem_nhdsGT hη₀] with η hη h1 h0 s₀ t₀ s₁ u₁ hm
      hm' hs ht hu hd
    have hs1 : s₁ ∈ Icc (-1 : ℝ) 8 := by
      constructor <;>
        linarith [hs.1, hs.2, (abs_le.1 hd).1, (abs_le.1 hd).2, Real.pi_lt_d2, h1.2]
    have hbox : ∀ {x : ℝ}, x ∈ Icc 0 (2 * Real.pi) → x ∈ Icc (-1 : ℝ) 8 := fun hx =>
      ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_lt_d2]⟩
    by_cases hV : ((s₀, t₀), (s₁, u₁)) ∈ V
    swap
    · exact absurd (hη ((s₀, t₀), (s₁, u₁))
        ⟨⟨⟨⟨hbox hs, hbox ht⟩, hm⟩, ⟨hs1, hbox hu⟩, hm'⟩, hV⟩) (not_lt.2 hd)
    obtain ⟨rfl, m, hmu⟩ := hV
    dsimp only at hmu
    rw [sub_sub] at hmu
    set u := u₁ + m * (2 * Real.pi) with hu'
    have hm'' : W.Meets i j s₁ u := by simpa using hm'.add_turns 0 m
    have hd0 : |s₀ - s₁| ≤ η₀ := hd.trans h0.2
    have hfib := turns_sub_eq hm.1 hm''.1 hN (hd0.trans (by linarith))
      (hmu.le.trans (by linarith))
    have hNj : (W.turns j : ℝ) ≠ 0 := Int.cast_ne_zero.2 (W.turns_ne j)
    set x₁ := (s₁ - s₀) / W.turns j with hx₁
    have e1 : s₀ + W.turns j * x₁ = s₁ := by rw [hx₁, mul_div_cancel₀ _ hNj]; ring
    have e2 : t₀ + W.turns i * x₁ = u := by
      rw [hx₁, mul_div_assoc', show (W.turns i : ℝ) * (s₁ - s₀) = W.turns j * (u - t₀) by linarith,
        mul_div_cancel_left₀ _ hNj]
      ring
    set g : ℝ → ℝ := fun x =>
      W.radius i (s₀ + W.turns j * x) - W.radius j (t₀ + W.turns i * x) with hg
    have hgd : ∀ x, HasDerivAt g (W.slope i j (s₀ + W.turns j * x) (t₀ + W.turns i * x)) x :=
      fun x => (((W.contDiff_radius i).differentiable (by simp) _).hasDerivAt.comp x
        (((hasDerivAt_id x).const_mul (W.turns j : ℝ)).const_add s₀)).sub
        (((W.contDiff_radius j).differentiable (by simp) _).hasDerivAt.comp x
          (((hasDerivAt_id x).const_mul (W.turns i : ℝ)).const_add t₀)) |>.congr_deriv (by
            simp [slope])
    have hg0 : g 0 = 0 := by simp [hg, hm.2.1]
    have hg1 : g x₁ = 0 := by simp [hg, e1, e2, hm''.2.1]
    have hx0 : x₁ = 0 := by
      by_contra hne
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Set.uIcc 0 x₁, deriv g x = 0 := by
        rcases lt_or_gt_of_ne hne with hl | hl
        · obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_zero hl
            (fun x _ => (hgd x).continuousAt.continuousWithinAt) (hg1.trans hg0.symm)
          exact ⟨x, by rw [uIcc_of_ge hl.le]; exact Ioo_subset_Icc_self hx, hx'⟩
        · obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_zero hl
            (fun x _ => (hgd x).continuousAt.continuousWithinAt) (hg0.trans hg1.symm)
          exact ⟨x, by rw [uIcc_of_le hl.le]; exact Ioo_subset_Icc_self hx, hx'⟩
      have hle : |x| ≤ |x₁| := by simpa using abs_sub_left_of_mem_uIcc hx
      have := hslope i j s₀ t₀ hm (s₀ + W.turns j * x) (t₀ + W.turns i * x)
        (by rw [add_sub_cancel_left, abs_mul]
            calc _ ≤ |(W.turns j : ℝ)| * |x₁| := by gcongr
              _ = |s₁ - s₀| := by rw [← abs_mul]; congr 1; linarith
              _ ≤ η₀ := by rw [abs_sub_comm]; exact hd0)
        (by rw [add_sub_cancel_left, abs_mul]
            calc _ ≤ |(W.turns i : ℝ)| * |x₁| := by gcongr
              _ = |u - t₀| := by rw [← abs_mul]; congr 1; linarith
              _ ≤ η₀ := by rw [abs_sub_comm]; exact hmu.le)
      rw [← (hgd x).deriv, hx', abs_zero] at this
      linarith
    rw [hx0] at e1 e2
    refine ⟨by linarith, rfl, m, ?_⟩
    rw [hu'] at e2
    linarith
  obtain ⟨η, hη, hη0⟩ := ((eventually_all.2 key).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨η, hη0, fun i j k s₀ t₀ s₁ u₁ hm hm' hd => ?_⟩
  obtain ⟨a, ha⟩ := exists_turns_mem s₀
  obtain ⟨b, hb⟩ := exists_turns_mem t₀
  obtain ⟨c, hc⟩ := exists_turns_mem u₁
  obtain ⟨e, hje, m, hmm⟩ := hη (i, j, k) _ _ _ _ (hm.add_turns a b) (hm'.add_turns a c) ha hb hc
    (by simpa using hd)
  exact ⟨by linarith, hje, m - b + c, by push_cast; linarith⟩

/-- **Small windows exist.** -/
theorem exists_isWindows (hW : W.IsGeneric) (hemb : W.IsEmbedded) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ η σ γ, η ≤ η₁ ∧ W.IsWindows η σ γ := by
  obtain ⟨a, ha, σ, hσ, hslope⟩ := exists_width_of_meets (W := W)
    (f := fun i j p => W.slope i j p.1 p.2) (fun i j => continuous_slope i j)
    (fun i j p a b => slope_add_turns i j p.1 p.2 a b) (fun i j s t h => hW.1 i j s t h)
  obtain ⟨b, hb, τ, hτ, hheight⟩ := exists_width_of_meets (W := W)
    (f := fun i j p => W.height i p.1 - W.height j p.2)
    (fun i j => ((W.contDiff_height i).continuous.comp continuous_fst).sub
      ((W.contDiff_height j).continuous.comp continuous_snd))
    (fun i j p a b => by
      simp only [(W.periodic_height i).int_mul a p.1, (W.periodic_height j).int_mul b p.2])
    (fun i j s t h => sub_ne_zero.2 (hemb i j s t h))
  obtain ⟨c, hc, hc0⟩ : ∃ c, (∀ l, |(W.turns l : ℝ)| * c < Real.pi / 4) ∧ 0 < c := by
    refine (Filter.Eventually.and (p := fun c : ℝ => ∀ l, |(W.turns l : ℝ)| * c < Real.pi / 4)
      (f := 𝓝[>] (0 : ℝ)) (eventually_all.2 fun l => ?_) self_mem_nhdsWithin).exists
    exact eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _) |>.eventually
        (eventually_lt_nhds (by positivity)))
  set η₀ := min (min a b) c with hη₀
  have h0 : 0 < η₀ := lt_min (lt_min ha hb) hc0
  have hN : ∀ {x}, x ≤ c → ∀ l, |(W.turns l : ℝ)| * x < Real.pi / 4 := fun hx l =>
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_lt (hc l)
  obtain ⟨d, hd, huniq⟩ := exists_width_unique hW h0 hσ (hN (min_le_right _ _))
    (fun i j s₀ t₀ hm s t hs ht => by
      have hle : η₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
      rcases hslope i j s₀ t₀ hm s t (hs.trans hle) (ht.trans hle) with h | h
      · exact h.1.trans (le_abs_self _)
      · exact (le_neg.1 h.1).trans (neg_le_abs _))
  set η := min (min η₀ η₁) (d / 4)
  have hη : 0 < η := lt_min (lt_min h0 hη₁) (by linarith)
  have hηle : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hηa : η ≤ a := hηle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηb : η ≤ b := hηle.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨γ, hγ, hgap⟩ := exists_gap (W := W) hη (hN (hηle.trans (min_le_right _ _)))
  refine ⟨η, min σ τ, γ, (min_le_left _ _).trans (min_le_right _ _), hη, lt_min hσ hτ, hγ,
    hN (hηle.trans (min_le_right _ _)), fun i j s₀ t₀ hm s t hs ht => ?_,
    fun i j s₀ t₀ hm s t hs ht => ?_, hgap,
    fun i j k s₀ t₀ s₁ u₁ hm hm' h => huniq i j k s₀ t₀ s₁ u₁ hm hm' (h.trans ?_)⟩
  · exact (hslope i j s₀ t₀ hm s t (hs.trans hηa) (ht.trans hηa)).imp
      (fun h => ⟨(min_le_left _ _).trans h.1, h.2⟩)
      fun h => ⟨h.1.trans (neg_le_neg (min_le_left _ _)), h.2⟩
  · refine (hheight i j s₀ t₀ hm s t (hs.trans hηb) (ht.trans hηb)).imp
      (fun h => ⟨(min_le_right _ _).trans h.1, sub_pos.1 h.2⟩)
      fun h => ⟨h.1.trans (neg_le_neg (min_le_right _ _)), sub_neg.1 h.2⟩
  · linarith [min_le_right (min η₀ η₁) (d / 4)]

end Lasagna.CableBraid.Winding

end
