/-
The triangles that the falling longitude cuts off.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CutTriangle
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Bump

/-!
# The triangles of the falling longitude

The wound longitude falls between the core and the height `1 / 2` from the angle `s₀` to
`s₀ - 2 π n`.  So at each generator of the lower circles and the cores, and each angle of its point
on the meridian in this interval, it cuts off a triangle, which winds about the band as often as
the angle says.

## Main definitions

* `FloerAnalysis.Surgery.fallLevel`: the falling graph.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.isCutPosition_wound`: the cut position.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Real Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (bandDeriv)

/-- The graph of the falling longitude: from `s` it falls by `n` periods. -/
def fallLevel (s : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  s - 2 * π * (n * smoothStep 0 (1 / 2) t)

/-- In the middle half of the band the shifted radius is the falling graph. -/
theorem add_bumpShift (s : ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 1 / 2) :
    s + bumpShift n t = fallLevel s n t := by
  rw [bumpShift, bumpTurns_of_le n ht, fallLevel, sub_eq_add_neg]

/-- So is its velocity. -/
theorem deriv_bumpShift_of_le (s : ℝ) (n : ℕ) {t : ℝ} (ht : t ≤ 1 / 2) :
    deriv (bumpShift n) t = deriv (fallLevel s n) t := by
  have h1 := ((contDiff_smoothStep 0 (1 / 2)).differentiable (by simp)) t
  have h2 := ((contDiff_smoothStep (1 / 2) (7 / 8)).differentiable (by simp)) t
  have h0 : deriv (smoothStep (1 / 2) (7 / 8)) t = 0 := by
    refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun r => ?_)
    rw [smoothStep_of_le (by norm_num) ht]
    exact smoothTransition.nonneg _
  have e1 : HasDerivAt (bumpShift n) (-(2 * π * (n * (deriv (smoothStep 0 (1 / 2)) t -
      deriv (smoothStep (1 / 2) (7 / 8)) t)))) t :=
    (((h1.hasDerivAt.sub h2.hasDerivAt).const_mul (n : ℝ)).const_mul (2 * π)).neg
  have e2 : HasDerivAt (fallLevel s n) (-(2 * π * (n * deriv (smoothStep 0 (1 / 2)) t))) t :=
    ((h1.hasDerivAt.const_mul (n : ℝ)).const_mul (2 * π)).const_sub s
  rw [e1.deriv, e2.deriv, h0, sub_zero]

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d) {n : ℕ} {σ : Fin d → Circle} {L : ℝ}

/-- **The cut position.**  The falling longitude cuts off a triangle at each angle of a generator
between its two ends. -/
theorem isCutPosition_wound (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hL : Circle.exp L = σ F.μ) (hLn : L ∈ Ioo (F.s₀ - 2 * π * n) F.s₀) :
    F.IsCutPosition (F.wound (bumpShift n)) σ (fallLevel F.s₀ n) L
      (fallHeight n ((F.s₀ - L) / (2 * π))) := by
  have hπ := Real.two_pi_pos
  have hv : (F.s₀ - L) / (2 * π) ∈ Ioo (0 : ℝ) n :=
    ⟨div_pos (by linarith [hLn.2]) hπ, (div_lt_iff₀ hπ).2 (by linarith [hLn.1])⟩
  have hn : 0 < n := by exact_mod_cast hv.1.trans hv.2
  obtain ⟨hθ, he⟩ := fallHeight_spec hv
  set θ := fallHeight n ((F.s₀ - L) / (2 * π))
  have hsm := contDiff_smoothStep 0 (1 / 2)
  have hval : ∀ t, fallLevel F.s₀ n t = L ↔ n * smoothStep 0 (1 / 2) t = (F.s₀ - L) / (2 * π) := by
    intro t
    rw [fallLevel, eq_div_iff hπ.ne']
    constructor <;> intro h <;> linarith
  have hs := isShift_bumpShift n
  have hfall : ContDiff ℝ ∞ (fallLevel F.s₀ n) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_const.mul hsm))
  refine ⟨hσ, hL, hfall.of_le (by simp), fun t r htr => ?_, fun t => ⟨fun h => ?_, ?_⟩, ?_,
    hθ.1.ne', abs_lt.2 ⟨by linarith [hθ.1], hθ.2⟩, fun j hj s => F.wound_exp _ hj s,
    fun j hj p hp u h => ?_, ⟨range fun k : ℤ => k * (2 * π), countable_range _, fun p hp h => ?_⟩,
    fun t ht => ⟨Circle.exp t, 1, one_ne_zero, ?_, ?_⟩⟩
  · have := monotone_smoothStep (show (0 : ℝ) < 1 / 2 by norm_num) htr
    simp only [fallLevel]
    gcongr
  · rw [hval] at h
    have h0 : 0 < t := by
      by_contra hle
      rw [smoothStep_of_le (by norm_num) (not_lt.1 hle), mul_zero] at h
      exact hv.1.ne h
    have h1 : t < 1 / 2 := by
      by_contra hle
      rw [smoothStep_of_ge (by norm_num) (not_lt.1 hle), mul_one] at h
      exact hv.2.ne' h
    refine (strictMonoOn_bumpTurns hn).injOn ⟨h0.le, h1.le⟩ (Ioo_subset_Icc_self hθ) ?_
    rw [he, bumpTurns_of_le n h1.le, h]
  · rintro rfl
    rw [hval, ← bumpTurns_of_le n hθ.2.le, he]
  · rw [← deriv_bumpShift_of_le F.s₀ n hθ.2.le, deriv_bumpShift]
    exact neg_neg_of_pos (mul_pos hπ (deriv_bumpTurns_pos hn hθ))
  · rcases F.wound_cases hs F.μ u with ⟨h', -⟩ | ⟨-, t, ht, -, hw⟩ | ⟨-, -, hw⟩
    · exact h' rfl
    · exact hj (F.band_disjoint F.μ j _ _ ht (hp.trans_lt (by norm_num)) (hw.symm.trans h)).symm
    · exact F.long_notMem_band j p u hj (hp.trans_lt (by norm_num)) (hw.symm.trans h)
  · obtain ⟨k, hk⟩ := (F.band_mem_wound_iff hs (hp.trans_lt (by norm_num))).1
      (mem_iUnion.2 ⟨F.μ, h⟩)
    refine ⟨k, ?_⟩
    rw [hk, add_bumpShift F.s₀ n (abs_le.1 hp).2]
    ring
  · rw [F.wound_self_exp _ (ht.trans_lt (by norm_num)), add_bumpShift F.s₀ n (abs_le.1 ht).2]
  · rw [F.velocity_wound hs (ht.trans_lt (by norm_num)), add_bumpShift F.s₀ n (abs_le.1 ht).2,
      deriv_bumpShift_of_le F.s₀ n (abs_le.1 ht).2, Complex.ofReal_one, one_mul]

end WindingFrame

end FloerAnalysis.Surgery

end
