/-
The time of a loop with given speeds at its ends.
-/
import Canon.Lemmas.Analysis.LineGluing
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The time of a loop

A bounded smooth time runs from `-L` to `L` in the unit interval.  It has given speeds at the ends
and unit speed in the middle.

## Main results

* `FurtherProofs.ContactClass.exists_loopTime`: the time.
-/

open Set Filter Topology
open scoped ContDiff

namespace FurtherProofs.ContactClass

/-- A growing time is squashed into an interval about a given one. -/
theorem exists_squash_both {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ u, 0 < deriv f u) : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ u, 0 < deriv τ u) ∧
      (∀ u, |τ u| < L + ε) ∧ ∀ u, |f u| ≤ L → τ u = f u := by
  obtain ⟨q, hq, hq', hqL, hqm⟩ := Real.exists_squash (lt_add_of_pos_right L hε)
  have hd : ∀ x, DifferentiableAt ℝ q x := fun x => (hq.differentiable (by simp)) x
  have hfd : ∀ x, DifferentiableAt ℝ f x := fun x => (hf.differentiable (by simp)) x
  have h1 : ∀ u, HasDerivAt (fun u => -q (-f u)) (deriv q (-f u) * deriv f u) u := fun u => by
    have h2 := ((hd (-f u)).hasDerivAt.comp u (hfd u).hasDerivAt.neg).neg
    exact h2.congr_deriv (by ring)
  have h3 : ∀ u, HasDerivAt (fun u => q (-q (-f u)))
      (deriv q (-q (-f u)) * (deriv q (-f u) * deriv f u)) u := fun u =>
    (hd (-q (-f u))).hasDerivAt.comp u (h1 u)
  have hup : ∀ x, -(L + ε) < x → -(L + ε) < q x := fun x hx => by
    rcases le_total x L with h | h
    · rwa [hqL x h]
    · have h4 := (strictMono_of_deriv_pos hq').monotone h
      rw [hqL L le_rfl] at h4
      linarith
  refine ⟨fun u => q (-q (-f u)), hq.comp (hq.comp hf.neg).neg, fun u => ?_, fun u => ?_,
    fun u hu => ?_⟩
  · rw [(h3 u).deriv]
    exact mul_pos (hq' _) (mul_pos (hq' _) (hf' u))
  · exact abs_lt.2 ⟨hup _ (neg_lt_neg (hqm _)), hqm _⟩
  · have h4 := abs_le.1 hu
    change q (-q (-f u)) = f u
    rw [hqL (-f u) (by linarith), neg_neg, hqL _ h4.2]

/-- **The time of a loop.** -/
theorem exists_loopTime {L ε l r : ℝ} (hL : 0 < L) (hε : 0 < ε) (hl : 0 < l) (hr : 0 < r) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ u, 0 < deriv τ u) ∧ (∀ u, |τ u| < L + ε) ∧
      ∀ᶠ u in 𝓝 0, τ u = l * u - L ∧ τ (1 - u) = L - r * u ∧ τ (1 / 2 + u) = u := by
  have hlin : ∀ a b : ℝ, 0 < a → ContDiff ℝ ∞ (fun u : ℝ => a * u + b) ∧
      ∀ u, 0 < deriv (fun u : ℝ => a * u + b) u := fun a b ha => by
    refine ⟨by fun_prop, fun u => ?_⟩
    have h1 : HasDerivAt (fun u : ℝ => a * u + b) a u :=
      (((hasDerivAt_id u).const_mul a).add_const b).congr_deriv (mul_one a)
    rwa [h1.deriv]
  -- the times at which the speeds change
  obtain ⟨δ, hδ, hδl, hδr, hδL, hδ8⟩ : ∃ δ > 0, l * δ ≤ L / 4 ∧ r * δ ≤ L / 4 ∧ δ ≤ L / 4 ∧
      δ ≤ 1 / 8 := by
    refine ⟨min (min (L / (4 * l)) (L / (4 * r))) (min (L / 4) (1 / 8)), by positivity, ?_, ?_,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    · calc _ ≤ l * (L / (4 * l)) :=
            mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hl.le
        _ = L / 4 := by field_simp
    · calc _ ≤ r * (L / (4 * r)) :=
            mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hr.le
        _ = L / 4 := by field_simp
  obtain ⟨f, hf, hf', hfl, hfm⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (hlin l (-L) hl).1 (hlin 1 (-(1 / 2)) one_pos).1 (hlin l (-L) hl).2
    (hlin 1 (-(1 / 2)) one_pos).2 (a := δ) (b := 1 / 2 - δ) (by linarith) (by linarith)
  obtain ⟨k, hk, hk', hkl, hkr⟩ := RibbonGraphB.exists_smooth_increasing_glue hf
    (hlin r (L - r) hr).1 hf' (hlin r (L - r) hr).2 (a := 1 / 2 + δ) (b := 1 - δ) (by linarith)
    (by rw [hfm _ (by linarith)]; linarith)
  obtain ⟨τ, hτ, hτ', hτL, hτk⟩ := exists_squash_both (L := L + ε / 2) (by positivity)
    (half_pos hε) hk hk'
  refine ⟨τ, hτ, hτ', fun u => (hτL u).trans_eq (by ring), ?_⟩
  obtain ⟨e, he, heδ, hel, her, heL⟩ : ∃ e > 0, e ≤ δ ∧ l * e ≤ ε / 2 ∧ r * e ≤ ε / 2 ∧ e ≤ L := by
    refine ⟨min (min (ε / (2 * l)) (ε / (2 * r))) δ, by positivity, min_le_right _ _, ?_, ?_,
      (min_le_right _ _).trans (by linarith)⟩
    · calc _ ≤ l * (ε / (2 * l)) :=
            mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hl.le
        _ = ε / 2 := by field_simp
    · calc _ ≤ r * (ε / (2 * r)) :=
            mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hr.le
        _ = ε / 2 := by field_simp
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 he) he] with u hu
  have hul : |l * u| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos hl]
    exact (mul_le_mul_of_nonneg_left (abs_lt.2 hu).le hl.le).trans hel
  have hur : |r * u| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (abs_lt.2 hu).le hr.le).trans her
  have hul' : |l * u| ≤ L / 4 := by
    rw [abs_mul, abs_of_pos hl]
    exact (mul_le_mul_of_nonneg_left ((abs_lt.2 hu).le.trans heδ) hl.le).trans hδl
  have hur' : |r * u| ≤ L / 4 := by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left ((abs_lt.2 hu).le.trans heδ) hr.le).trans hδr
  rw [abs_le] at hul hur hul' hur'
  have h1 : k u = l * u - L := by
    rw [hkl u (by linarith [hu.2]), hfl u (by linarith [hu.2])]
    ring
  have h2 : k (1 - u) = L - r * u := by
    rw [hkr _ (by linarith [hu.2])]
    ring
  have h3 : k (1 / 2 + u) = u := by
    rw [hkl _ (by linarith [hu.2]), hfm _ (by linarith [hu.1])]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hτk u (by rw [h1, abs_le]; constructor <;> linarith), h1]
  · rw [hτk _ (by rw [h2, abs_le]; constructor <;> linarith), h2]
  · rw [hτk _ (by rw [h3]; linarith [abs_lt.2 hu]), h3]

end FurtherProofs.ContactClass
