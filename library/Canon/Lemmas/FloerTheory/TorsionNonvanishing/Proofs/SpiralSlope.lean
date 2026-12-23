/-
The slope of the wound angle of a small translate between two crossings of the rising piece.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Diagram
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.SmallTranslates

/-!
# Falling wound angles

For a negative winding and all small translates the wound angle falls on the rising piece
wherever the turns are at least one away from those of its ends, also inside the gap.  So it
falls all the way between the dual circle and a crossing at such a level.

## Main results

* `FloerTheory.TorsionNonvanishing.abs_turns_le_of_mem_uIcc`: towards the middle of the rising
  piece there are fewer turns.
* `FloerTheory.TorsionNonvanishing.WindFrame.eventually_deriv_windAngle_neg`: the slope.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.deriv_neg_of_mem_uIcc_crossingHeight`:
  the slope up to a crossing at a level below `-n - 2`.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery

/-- **Towards the middle of the rising piece there are fewer turns.** -/
theorem abs_turns_le_of_mem_uIcc {n : ℤ} {t u : ℝ} (ht : t ∈ Icc Piece.rise.lo Piece.rise.hi)
    (hu : u ∈ uIcc (-3 / 4) t) : |turns n u| ≤ |turns n t| := by
  have h₀ : (-3 / 4 : ℝ) ∈ Icc Piece.rise.lo Piece.rise.hi := by
    norm_num [Piece.lo, Piece.hi]
  have hu' := uIcc_subset_Icc h₀ ht hu
  have hm := Piece.rise.strictMonoOn_sign_mul_turns.monotoneOn
  have e : (Piece.rise.sign : ℝ) = 1 := by simp [Piece.sign]
  rw [turns_eq_mul n u, turns_eq_mul n t, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases mem_uIcc.1 hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have a := hm h₀ hu' h₁
    have b := hm hu' ht h₂
    simp only [e, one_mul, turns_half] at a b
    rwa [abs_of_nonneg a, abs_of_nonneg (a.trans b)]
  · have a := hm ht hu' h₁
    have b := hm hu' h₀ h₂
    simp only [e, one_mul, turns_half] at a b
    rw [abs_of_nonpos b, abs_of_nonpos (a.trans b)]
    linarith

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- **The wound angle falls on the rising piece away from its ends**, for all small translates. -/
theorem eventually_deriv_windAngle_neg {n : ℤ} (hn : n < 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ h : Fin d → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (h j)) →
      (∀ j, Periodic (h j) (2 * π)) → (∀ j s, |h j s| ≤ δ) → (∀ j s, |deriv (h j) s| ≤ δ) →
      ∀ (i : Fin k), ∀ t ∈ Icc Piece.rise.lo Piece.rise.hi, |turns n t| ≤ -n - 1 →
        deriv (F.windAngle n h i) t < 0 := by
  set K := Icc Piece.rise.lo Piece.rise.hi ∩ {t | |turns n t| ≤ -n - 1}
  have hKc : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le (contDiff_turns n).continuous.abs continuous_const)
  have hend : ∀ t ∈ K, ∀ m : ℤ, turns n t = m → |m| < -n := fun t ht m hm => by
    have h : |(m : ℝ)| ≤ -n - 1 := hm ▸ ht.2
    exact_mod_cast (show |(m : ℝ)| < -n by linarith)
  have hK : K ⊆ Piece.rise.heights := fun t ht => by
    refine ⟨lt_of_le_of_ne ht.1.1 fun e => ?_, lt_of_le_of_ne ht.1.2 fun e => ?_⟩
    · have := hend t ht (-n) (by rw [← e, Piece.turns_lo, Piece.first])
      rw [abs_neg, abs_of_neg hn] at this
      omega
    · have := hend t ht n (by rw [e, Piece.turns_hi, Piece.last])
      rw [abs_of_neg hn] at this
      omega
  obtain ⟨m, hm, hle⟩ := hKc.exists_forall_le'
    (continuous_const.mul ((contDiff_turns 1).continuous_deriv (by simp))).continuousOn
    fun t ht => Piece.rise.sign_mul_deriv_turns_pos (hK ht)
  filter_upwards [eventually_all.2 fun i => F.eventually_radius_bounds i hm] with δ hb h
    hsm hper hlt
    hslope i t ht htn
  obtain ⟨-, -, hcd, -, hρ⟩ := (hb i h (hsm _) (hper _) (hlt _) (hslope _)).1 t
    (Piece.abs_lt_of_mem_Icc ht)
  have e : F.windAngle n h i = fun u => F.translateRadius h i u + 2 * π * n * turns 1 u :=
    funext fun u => by rw [windAngle, turnShift, turns_eq_mul]; ring
  have hd : HasDerivAt (fun u => F.translateRadius h i u + 2 * π * n * turns 1 u)
      (deriv (F.translateRadius h i) t + 2 * π * n * deriv (turns 1) t) t :=
    (hcd.differentiableAt (by simp)).hasDerivAt.add
      ((((contDiff_turns 1).differentiable (by simp)) t).hasDerivAt.const_mul _)
  rw [e, hd.deriv]
  have h1 := hle t ⟨ht, htn⟩
  simp only [Pi.mul_apply, Piece.sign, Int.cast_one, one_mul] at h1
  have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  have h3 : 2 * π * n * deriv (turns 1) t ≤ -(2 * π * m) := by
    have : (n : ℝ) * deriv (turns 1) t ≤ -m := by
      nlinarith [mul_le_mul_of_nonneg_right h2 (hm.le.trans h1)]
    nlinarith [Real.pi_pos]
  have h4 := (abs_le.1 hρ).2
  nlinarith [Real.pi_gt_three]

variable {F} {n : ℤ} {h : Fin d → ℝ → ℝ}

omit [RiemannSurface X] in
/-- **The wound angle falls up to a crossing at a low level.** -/
theorem IsSmallTranslate.deriv_neg_of_mem_uIcc_crossingHeight (hh : F.IsSmallTranslate n h)
    {i : Fin k} (hneg : ∀ t ∈ Icc Piece.rise.lo Piece.rise.hi, |turns n t| ≤ -n - 1 →
      deriv (F.windAngle n h i) t < 0) {a : Fin d} {x : ℝ} {l : ℤ} (hx : x ∈ Ico 0 (2 * π))
    (hxP : x ∈ F.pieceLevel Piece.rise i a) (hl : l ∈ Piece.rise.levels n) (hlow : |l| + 3 ≤ -n)
    {u : ℝ} (hu : u ∈ uIcc (-3 / 4) (F.crossingHeight n h i Piece.rise x l)) :
    deriv (F.windAngle n h i) u < 0 := by
  obtain ⟨htP, htw⟩ := hh.crossingHeight_spec hx hxP hl
  set t := F.crossingHeight n h i Piece.rise x l
  have ht := Ioo_subset_Icc_self htP
  refine hneg u (uIcc_subset_Icc (by norm_num [Piece.lo, Piece.hi]) ht hu)
    ((abs_turns_le_of_mem_uIcc ht hu).trans ?_)
  have hw := _root_.abs_lt.1 (hh.abs_windAngle_sub_lt (i := i) (Piece.abs_lt_of_mem_Icc ht))
  rw [htw, turnShift] at hw
  have hl' : |(l : ℝ)| + 3 ≤ -n := by exact_mod_cast hlow
  obtain ⟨hl₁, hl₂⟩ := abs_le.1 (le_refl |(l : ℝ)|)
  rw [abs_le]
  constructor <;> nlinarith [hx.1, hx.2, F.gap_lt, Real.pi_pos]

end WindFrame

end FloerTheory.TorsionNonvanishing

end
