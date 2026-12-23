/-
A ring and finitely many circles about it form a key-chain link.
-/
import Canon.Knot.SeifertLink
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Knot.RingKeys.Flow
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Key chains

The great circle `z₁ = 0` together with circles `z₂ = c`, for finitely many `c` in the open unit
disc, is moved onto the key-chain link by turns of `z₂` and by motions of the disc along its
vertical chords, which fix the boundary circle.

## Main results

* `Knot.ambientIsotopic_ringKeys_keyChainLink`.
-/

open Set Filter Topology

noncomputable section

namespace Knot

/-- The great circle `z₁ = 0` and the circles `z₂ = c j`. -/
def ringKeys {ι : Type*} (c : ι → ℂ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | p.1 0 = 0 ∧ p.1 1 = 0} ∪ {p | ∃ j, (⟨p.1 2, p.1 3⟩ : ℂ) = c j}

/-- The point `(√(1 - x²) √(1 - t²) u, x + i √(1 - x²) t)` of the sphere, `t = 2 b - 1`. -/
def chordMap (a : Icc (-1 : ℝ) 1 × unitInterval × Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  sphereMk (√(1 - (a.1 : ℝ) ^ 2) * √(1 - (2 * (a.2.1 : ℝ) - 1) ^ 2) * (a.2.2 : ℂ).re)
    (√(1 - (a.1 : ℝ) ^ 2) * √(1 - (2 * (a.2.1 : ℝ) - 1) ^ 2) * (a.2.2 : ℂ).im)
    a.1 (√(1 - (a.1 : ℝ) ^ 2) * (2 * (a.2.1 : ℝ) - 1)) (by
      have h1 : √(1 - (a.1 : ℝ) ^ 2) ^ 2 = 1 - (a.1 : ℝ) ^ 2 :=
        Real.sq_sqrt (by nlinarith [a.1.2.1, a.1.2.2])
      have h2 : √(1 - (2 * (a.2.1 : ℝ) - 1) ^ 2) ^ 2 = 1 - (2 * (a.2.1 : ℝ) - 1) ^ 2 :=
        Real.sq_sqrt (by nlinarith [a.2.1.2.1, a.2.1.2.2])
      have h3 : (a.2.2 : ℂ).re ^ 2 + (a.2.2 : ℂ).im ^ 2 = 1 := by
        have h := Circle.normSq_coe a.2.2
        rw [Complex.normSq_apply] at h
        linarith
      linear_combination (√(1 - (a.1 : ℝ) ^ 2) ^ 2 * √(1 - (2 * (a.2.1 : ℝ) - 1) ^ 2) ^ 2) * h3 +
        √(1 - (a.1 : ℝ) ^ 2) ^ 2 * h2 + h1)

/-- The chord coordinates are continuous. -/
theorem continuous_chordMap : Continuous chordMap := by
  have hu : Continuous fun a : Icc (-1 : ℝ) 1 × unitInterval × Circle => (a.2.2 : ℂ) := by
    fun_prop
  exact continuous_sphereMk (.mul (by fun_prop) (Complex.continuous_re.comp hu))
    (.mul (by fun_prop) (Complex.continuous_im.comp hu)) (by fun_prop) (by fun_prop) _

/-- A complex number is its norm times a point of the circle. -/
theorem exists_circle_mul_norm (z : ℂ) : ∃ u : Circle, z = (‖z‖ : ℂ) * (u : ℂ) :=
  ⟨Circle.exp (Complex.arg z), by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩

/-- Every point of the sphere has chord coordinates. -/
theorem surjective_chordMap : Function.Surjective chordMap := by
  intro p
  have hs := sum_sq_apply_sphere p
  have hx : p.1 2 ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 3)]
  have hc : √(1 - p.1 2 ^ 2) ^ 2 = p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 3 ^ 2 := by
    rw [Real.sq_sqrt] <;> nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1), sq_nonneg (p.1 3)]
  obtain ⟨t, ht, ht'⟩ : ∃ t, t ^ 2 ≤ 1 ∧ p.1 3 = √(1 - p.1 2 ^ 2) * t := by
    rcases eq_or_ne √(1 - p.1 2 ^ 2) 0 with h | h
    · refine ⟨0, by norm_num, ?_⟩
      rw [h] at hc ⊢
      nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
    · refine ⟨p.1 3 / √(1 - p.1 2 ^ 2), ?_, by field_simp⟩
      rw [div_pow, div_le_one (by positivity), hc]
      nlinarith [sq_nonneg (p.1 0), sq_nonneg (p.1 1)]
  obtain ⟨u, hu⟩ := exists_circle_mul_norm ⟨p.1 0, p.1 1⟩
  have hn : ‖(⟨p.1 0, p.1 1⟩ : ℂ)‖ = √(1 - p.1 2 ^ 2) * √(1 - t ^ 2) := by
    rw [Complex.norm_def, ← Real.sqrt_mul (by nlinarith [hx.1, hx.2]), Complex.normSq_mk]
    congr 1
    rw [ht'] at hs
    rw [Real.sq_sqrt (by nlinarith [hx.1, hx.2])] at hc
    have : (√(1 - p.1 2 ^ 2) * t) ^ 2 = (1 - p.1 2 ^ 2) * t ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
    linarith
  refine ⟨(⟨p.1 2, hx⟩, ⟨(1 + t) / 2, ⟨by nlinarith, by nlinarith⟩⟩, u), ?_⟩
  have ht2 : 2 * ((1 + t) / 2) - 1 = t := by ring
  have h0 := congrArg Complex.re hu
  have h1 := congrArg Complex.im hu
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, hn] at h0 h1
  apply sphere_ext_apply <;> simp [chordMap, ht2, ← h0, ← h1, ← ht']

/-- Motion of the keys along the vertical chords of the disc. -/
theorem ambientIsotopic_ringKeys_shear {ι : Type*} [Finite ι] {c d : ι → ℂ}
    (hc : ∀ j, ‖c j‖ < 1) (hd : ∀ j, ‖d j‖ < 1) (hre : Function.Injective fun j => (c j).re)
    (heq : ∀ j, (d j).re = (c j).re) : AmbientIsotopic (ringKeys c) (ringKeys d) := by
  have hsq : ∀ z : ℂ, ‖z‖ < 1 → 0 < 1 - z.re ^ 2 ∧ (z.im / √(1 - z.re ^ 2)) ^ 2 < 1 := by
    intro z hz
    have h2 : z.re ^ 2 + z.im ^ 2 < 1 := by
      have := Complex.sq_norm z
      rw [Complex.normSq_apply] at this
      nlinarith [norm_nonneg z]
    have h0 : 0 < 1 - z.re ^ 2 := by nlinarith
    refine ⟨h0, ?_⟩
    rw [div_pow, Real.sq_sqrt h0.le, div_lt_one h0]
    linarith
  let B : (z : ℂ) → ‖z‖ < 1 → unitInterval := fun z hz =>
    ⟨(1 + z.im / √(1 - z.re ^ 2)) / 2, by nlinarith [(hsq z hz).2], by nlinarith [(hsq z hz).2]⟩
  have hB : ∀ z hz, B z hz ≠ 0 ∧ B z hz ≠ 1 := fun z hz =>
    ⟨fun h => by
      have h : (1 + z.im / √(1 - z.re ^ 2)) / 2 = (0 : ℝ) := congrArg Subtype.val h
      nlinarith [(hsq z hz).2],
    fun h => by
      have h : (1 + z.im / √(1 - z.re ^ 2)) / 2 = (1 : ℝ) := congrArg Subtype.val h
      nlinarith [(hsq z hz).2]⟩
  choose L hL using fun j => exists_intervalFlow_eq (hB _ (hc j)).1 (hB _ (hc j)).2
    (hB _ (hd j)).1 (hB _ (hd j)).2
  obtain ⟨e, he⟩ := exists_continuousMap_eq hre L
  let Φ : ℝ × (Icc (-1 : ℝ) 1 × unitInterval × Circle) → Icc (-1 : ℝ) 1 × unitInterval × Circle :=
    fun p => (p.2.1, intervalFlow (p.1 * e p.2.1) p.2.2.1, p.2.2.2)
  have hΦ : Continuous Φ := by
    refine .prodMk (by fun_prop) (.prodMk ?_ (by fun_prop))
    exact continuous_intervalFlow.comp (f := fun p : ℝ × (Icc (-1 : ℝ) 1 × unitInterval × Circle) =>
      (p.1 * e p.2.1, p.2.2.1)) (by fun_prop)
  have hend : ∀ (t : ℝ) (b : unitInterval), √(1 - (2 * (intervalFlow t b : ℝ) - 1) ^ 2) = 0 ↔
      √(1 - (2 * (b : ℝ) - 1) ^ 2) = 0 := by
    have h : ∀ b : unitInterval, √(1 - (2 * (b : ℝ) - 1) ^ 2) = 0 ↔ b = 0 ∨ b = 1 := by
      intro b
      rw [Real.sqrt_eq_zero (by nlinarith [b.2.1, b.2.2]), Subtype.ext_iff, Subtype.ext_iff]
      constructor
      · intro h
        have : (b : ℝ) * (1 - b) = 0 := by nlinarith
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [Icc.coe_one]; linarith)
      · rintro (h | h) <;> rw [h] <;> norm_num
    intro t b
    rw [h, h, intervalFlow_eq_zero_iff, intervalFlow_eq_one_iff]
  have key : ∀ (z : ℂ) (hz : ‖z‖ < 1) (a : Icc (-1 : ℝ) 1 × unitInterval × Circle),
      (⟨(chordMap a).1 2, (chordMap a).1 3⟩ : ℂ) = z ↔ (a.1 : ℝ) = z.re ∧ a.2.1 = B z hz := by
    intro z hz a
    simp only [chordMap, sphereMk_apply_two, sphereMk_apply_three, Complex.ext_iff]
    refine and_congr_right fun h => ?_
    rw [Subtype.ext_iff, h]
    have h0 : √(1 - z.re ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hsq z hz).1).ne'
    simp only [B]
    constructor
    · intro h2
      rw [← h2]
      field_simp
      ring
    · intro h2
      rw [h2]
      field_simp
      ring
  have hkey : ∀ a, chordMap (Φ (1, a)) ∈ ringKeys d ↔ chordMap a ∈ ringKeys c := by
    intro a
    refine or_congr ?_ (exists_congr fun j => ?_)
    · have := hend (1 * e a.1) a.2.1
      simp only [mem_ofPred_eq, chordMap, Φ, sphereMk_apply_zero, sphereMk_apply_one, mul_eq_zero,
        this]
    · rw [key _ (hd j), key _ (hc j), heq j]
      refine and_congr_right fun h => ?_
      have hj : (1 : ℝ) * e (a.1 : ℝ) = L j := by rw [one_mul, h]; exact he j
      constructor
      · intro h2
        have h3 := congrArg (intervalFlow (-(L j))) h2
        simp only [Φ, hj, intervalFlow_neg] at h3
        rw [h3, ← hL j, intervalFlow_neg]
      · intro h2
        simp only [Φ, hj]
        rw [h2, hL]
  have main := ambientIsotopic_image_of_flow continuous_chordMap surjective_chordMap (Φ := Φ) hΦ
    (fun a => by simp [Φ, intervalFlow_zero])
    (fun t a => by simp [Φ, neg_mul, intervalFlow_neg]) ?_ (S := chordMap ⁻¹' ringKeys c)
    (S' := chordMap ⁻¹' ringKeys d) hkey
  · rwa [image_preimage_eq _ surjective_chordMap, image_preimage_eq _ surjective_chordMap] at main
  · intro t a a' h
    have h2 : (a.1 : ℝ) = a'.1 := congrArg (fun p => p.1 2) h
    have ha : a.1 = a'.1 := Subtype.ext h2
    have h3 : √(1 - (a.1 : ℝ) ^ 2) * (2 * (a.2.1 : ℝ) - 1) =
        √(1 - (a'.1 : ℝ) ^ 2) * (2 * (a'.2.1 : ℝ) - 1) := congrArg (fun p => p.1 3) h
    have h0 : _ * (a.2.2 : ℂ).re = _ := congrArg (fun p => p.1 0) h
    have h1 : _ * (a.2.2 : ℂ).im = _ := congrArg (fun p => p.1 1) h
    simp only [chordMap, sphereMk_apply_zero, sphereMk_apply_one] at h0 h1
    rcases eq_or_ne √(1 - (a.1 : ℝ) ^ 2) 0 with hz | hz
    · apply sphere_ext_apply <;> simp [chordMap, Φ, ha ▸ hz, h2]
    · rw [← h2, mul_right_inj' hz] at h3
      have hb : a.2.1 = a'.2.1 := Subtype.ext (by linarith)
      rw [← ha, ← hb] at h0 h1
      rcases eq_or_ne √(1 - (2 * (a.2.1 : ℝ) - 1) ^ 2) 0 with hz' | hz'
      · have := (hend (t * e a.1) a.2.1).2 hz'
        apply sphere_ext_apply <;> simp [chordMap, Φ, ← ha, ← hb, this]
      · have hu : a.2.2 = a'.2.2 := Circle.ext (Complex.ext
          (mul_left_cancel₀ (mul_ne_zero hz hz') h0) (mul_left_cancel₀ (mul_ne_zero hz hz') h1))
        apply sphere_ext_apply <;> simp [chordMap, Φ, ha, hb, hu]

/-- Turning the coordinate `z₂`. -/
theorem ambientIsotopic_ringKeys_rotate {ι : Type*} (c : ι → ℂ) (s : ℝ) :
    AmbientIsotopic (ringKeys c) (ringKeys fun j => (Circle.exp s : ℂ) * c j) := by
  let Φ : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    sphereMk (p.2.1 0) (p.2.1 1) (Real.cos (p.1 * s) * p.2.1 2 - Real.sin (p.1 * s) * p.2.1 3)
      (Real.sin (p.1 * s) * p.2.1 2 + Real.cos (p.1 * s) * p.2.1 3) (by
        linear_combination sum_sq_apply_sphere p.2 +
          (p.2.1 2 ^ 2 + p.2.1 3 ^ 2) * Real.sin_sq_add_cos_sq (p.1 * s))
  have hx : ∀ i : Fin 4, Continuous fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      p.2.1 i := fun i => (continuous_apply_sphere i).comp continuous_snd
  have hΦ : Continuous Φ := continuous_sphereMk (hx 0) (hx 1) (by fun_prop) (by fun_prop) _
  have main := ambientIsotopic_image_of_flow (q := id) continuous_id Function.surjective_id
    (Φ := Φ) hΦ ?_ ?_ (fun t x y h => congrArg (fun z => Φ (t, z)) h) (S := ringKeys c)
    (S' := ringKeys fun j => (Circle.exp s : ℂ) * c j) ?_
  · simpa using main
  · intro x
    apply sphere_ext_apply <;> simp [Φ]
  · intro t x
    apply sphere_ext_apply <;> simp only [Φ, sphereMk_apply_zero, sphereMk_apply_one,
      sphereMk_apply_two, sphereMk_apply_three, neg_mul, Real.cos_neg, Real.sin_neg]
    · linear_combination x.1 2 * Real.sin_sq_add_cos_sq (t * s)
    · linear_combination x.1 3 * Real.sin_sq_add_cos_sq (t * s)
  · intro x
    refine or_congr (by simp [Φ]) (exists_congr fun j => ?_)
    have h : (⟨(Φ (1, x)).1 2, (Φ (1, x)).1 3⟩ : ℂ) = (Circle.exp s : ℂ) * ⟨x.1 2, x.1 3⟩ := by
      rw [Circle.coe_exp]
      apply Complex.ext
      · simp [Φ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      · simp [Φ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        ring
    simp only [h]
    exact mul_right_inj' (Circle.coe_ne_zero _)

/-- Turned suitably, finitely many complex numbers get distinct real parts. -/
theorem exists_exp_mul_re_injective {ι : Type*} [Finite ι] {c : ι → ℂ}
    (hc : Function.Injective c) :
    ∃ s : ℝ, Function.Injective fun j => ((Circle.exp s : ℂ) * c j).re := by
  have hbad : (⋃ q : {q : ι × ι // q.1 ≠ q.2},
      {s : ℝ | ((Circle.exp s : ℂ) * (c q.1.1 - c q.1.2)).re = 0}).Countable := by
    refine countable_iUnion fun q => ?_
    have hv : c q.1.1 - c q.1.2 ≠ 0 := sub_ne_zero.2 fun h => q.2 (hc h)
    obtain ⟨a, ha⟩ := exists_circle_mul_norm (c q.1.1 - c q.1.2)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
    refine (countable_range fun k : ℤ => (2 * (k : ℝ) + 1) * Real.pi / 2 - θ).mono
      fun s hs => ?_
    rw [mem_ofPred_eq, ha, mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add,
      Complex.re_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, mul_eq_zero,
      or_iff_right (norm_ne_zero_iff.2 hv), Real.cos_eq_zero_iff] at hs
    obtain ⟨k, hk⟩ := hs
    exact ⟨k, by simp only; linarith⟩
  by_contra! h
  refine Cardinal.not_countable_real (hbad.mono fun s _ => ?_)
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 (h s)
  refine mem_iUnion.2 ⟨⟨(i, j), hne⟩, ?_⟩
  simp only [mem_ofPred_eq, mul_sub, Complex.sub_re]
  exact sub_eq_zero.2 hij

/-- **The great circle `z₁ = 0` with `k` circles `z₂ = c`, `|c| < 1`, is the key chain with `k`
keys.** -/
theorem ambientIsotopic_ringKeys_keyChainLink {k : ℕ} {c : Fin k → ℂ} (hc : Function.Injective c)
    (hc1 : ∀ j, ‖c j‖ < 1) : AmbientIsotopic (ringKeys c) (keyChainLink k) := by
  have hT : ∀ j : Fin k, ((j : ℝ) / (j + 1)) ^ 2 < 1 := fun j => by
    rw [div_pow, div_lt_one (by positivity)]
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  obtain ⟨s, hs⟩ := exists_exp_mul_re_injective hc
  let x : Fin k → ℝ := fun j => ((Circle.exp s : ℂ) * c j).re
  have hx : ∀ j, x j ^ 2 < 1 := fun j => by
    have h : |x j| ≤ ‖(Circle.exp s : ℂ) * c j‖ := Complex.abs_re_le_norm _
    rw [norm_mul, Circle.norm_coe, one_mul] at h
    nlinarith [hc1 j, abs_nonneg (x j), sq_abs (x j)]
  obtain ⟨η, hη, hηx, hηT⟩ : ∃ η : ℝ, 0 < η ∧ (∀ j, x j ^ 2 + (((j : ℕ) + 1) * η) ^ 2 < 1) ∧
      ∀ j : Fin k, ((j : ℝ) / (j + 1)) ^ 2 + (((j : ℕ) + 1) * η) ^ 2 < 1 := by
    have hev : ∀ a : ℝ, a < 1 → ∀ b : ℝ, ∀ᶠ η in 𝓝[>] (0 : ℝ), a + (b * η) ^ 2 < 1 := by
      intro a ha b
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt ?_ continuousAt_const (by simpa))
      fun_prop
    have h := (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
    exact (((eventually_mem_set.2 h).and ((eventually_all.2 fun j => hev _ (hx j) _).and
      (eventually_all.2 fun j => hev _ (hT j) _))).exists)
  let t : Fin k → ℝ := fun j => ((j : ℕ) + 1) * η
  have ht : Function.Injective t := fun i j h => by
    have := mul_right_cancel₀ hη.ne' h
    exact Fin.ext (by exact_mod_cast (add_left_injective (1 : ℝ)) this)
  have hTi : Function.Injective fun j : Fin k => (j : ℝ) / (j + 1) := fun i j h => by
    simp only at h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    exact Fin.ext (by exact_mod_cast (show (i : ℝ) = j by linarith))
  have hn : ∀ {a b : ℝ}, a ^ 2 + b ^ 2 < 1 → ‖(⟨a, b⟩ : ℂ)‖ < 1 := fun {a b} h => by
    rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_lt' one_pos]
    linarith
  have hquarter : ∀ z : ℂ, (Circle.exp (Real.pi / 2) : ℂ) * z = ⟨-z.im, z.re⟩ := fun z => by
    apply Complex.ext <;> simp [Circle.coe_exp]
  have hback : ∀ z : ℂ, (Circle.exp (-(Real.pi / 2)) : ℂ) * z = ⟨z.im, -z.re⟩ := fun z => by
    apply Complex.ext <;> simp [Circle.coe_exp]
  have e1 := ambientIsotopic_ringKeys_rotate c s
  have e2 := ambientIsotopic_ringKeys_shear (c := fun j => (Circle.exp s : ℂ) * c j)
    (d := fun j => ⟨x j, t j⟩) (fun j => by simpa using hc1 j) (fun j => hn (hηx j)) hs
    fun j => rfl
  have e3 := ambientIsotopic_ringKeys_rotate (fun j => (⟨x j, t j⟩ : ℂ)) (Real.pi / 2)
  simp only [hquarter] at e3
  have e4 := ambientIsotopic_ringKeys_shear (c := fun j => (⟨-t j, x j⟩ : ℂ))
    (d := fun j => ⟨-t j, (j : ℝ) / (j + 1)⟩) (fun j => hn (by nlinarith [hηx j]))
    (fun j => hn (by nlinarith [hηT j])) (neg_injective.comp ht) fun j => rfl
  have e5 := ambientIsotopic_ringKeys_rotate (fun j : Fin k => (⟨-t j, (j : ℝ) / (j + 1)⟩ : ℂ))
    (-(Real.pi / 2))
  simp only [hback, neg_neg] at e5
  have e6 := ambientIsotopic_ringKeys_shear (c := fun j : Fin k => (⟨(j : ℝ) / (j + 1), t j⟩ : ℂ))
    (d := fun j => ⟨(j : ℝ) / (j + 1), 0⟩) (fun j => hn (hηT j))
    (fun j => hn (by simpa using hT j)) hTi fun j => rfl
  have hend : keyChainLink k = ringKeys fun j : Fin k => (⟨(j : ℝ) / (j + 1), 0⟩ : ℂ) := by
    ext p
    simp only [keyChainLink, ringKeys, mem_union, mem_ofPred_eq, Fin.exists_iff, Complex.ext_iff,
      exists_prop]
  rw [hend]
  exact ((((e1.trans e2).trans e3).trans e4).trans e5).trans e6

/-- The great circle `z₁ = 0` with finitely many circles `z₂ = c`, `|c| < 1`, is a key chain. -/
theorem exists_ambientIsotopic_keyChainLink {C : Set ℂ} (hC : C.Finite) (h1 : ∀ c ∈ C, ‖c‖ < 1) :
    ∃ k : ℕ, AmbientIsotopic
      ({p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | p.1 0 = 0 ∧ p.1 1 = 0} ∪
        {p | (⟨p.1 2, p.1 3⟩ : ℂ) ∈ C}) (keyChainLink k) := by
  obtain ⟨k, c, hc, rfl⟩ := hC.fin_param
  refine ⟨k, ?_⟩
  convert ambientIsotopic_ringKeys_keyChainLink hc fun j => h1 _ (mem_range_self j) using 1
  ext p
  simp [ringKeys, eq_comm]

end Knot
