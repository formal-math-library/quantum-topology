import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Arcs of radii

Two points of a band on one radius of a circle are joined by a short arc of the circle along the
radius.

## Main results

* `FloerAnalysis.Surgery.IsRadialFamily.exists_arc`: the arc.
-/

open Set Function HeegaardFloer FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
  {c : ι → Circle → S} {L : ι → Set ℝ}

/-- **The arc of a circle along a radius.** -/
theorem IsRadialFamily.exists_arc (h : IsRadialFamily G c L) (hG : IsBand G) {i : ι} {s : ℝ}
    (hs : s ∈ L i) {v w : ℝ} (hv : |v| < 1) (hw : |w| < 1) :
    ∃ a b : ℝ, c i (Circle.exp a) = G (s, v) ∧ c i (Circle.exp b) = G (s, w) ∧
      |a - b| < 2 * π ∧ ∀ θ ∈ uIcc a b, ∃ u ∈ uIcc v w, c i (Circle.exp θ) = G (s, u) := by
  have he := (h.isSmoothEmbedding i).isEmbedding
  rcases eq_or_ne v w with rfl | hvw
  · obtain ⟨u, hu⟩ := (h.mem_iff i (s, v) hv).2 hs
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    refine ⟨a, a, hu, hu, by simp [Real.pi_pos], fun θ hθ => ⟨v, left_mem_uIcc, ?_⟩⟩
    rw [uIcc_self, mem_singleton_iff] at hθ
    rw [hθ, hu]
  set P : ℝ → ℝ := fun r => v + (projIcc (0 : ℝ) 1 zero_le_one r : ℝ) * (w - v) with hP
  have hPc : Continuous P := by fun_prop
  have hPm : ∀ r, P r ∈ uIcc v w := fun r => by
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one r).2
    rw [← segment_eq_uIcc]
    exact ⟨1 - _, _, sub_nonneg.2 h1, h0, sub_add_cancel _ _, by simp only [hP, smul_eq_mul]; ring⟩
  have hu1 : ∀ u ∈ uIcc v w, |u| < 1 := fun u hu => abs_lt.2
    ⟨(lt_min (abs_lt.1 hv).1 (abs_lt.1 hw).1).trans_le hu.1,
      hu.2.trans_lt (max_lt (abs_lt.1 hv).2 (abs_lt.1 hw).2)⟩
  choose g hg using fun r : ℝ => (h.mem_iff i (s, P r) (hu1 _ (hPm r))).2 hs
  have hgc : Continuous g := he.continuous_iff.2 <|
    (hG.contMDiff.continuous.comp (continuous_const.prodMk hPc)).congr fun r => (hg r).symm
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (g 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨g, hgc⟩ 0 a₀ ha₀
  have hθg : ∀ r, c i (Circle.exp (θ r)) = G (s, P r) := fun r => by
    rw [← hg r]
    exact congrArg (c i) (congrFun hθ r)
  have h0 : P 0 = v := by simp [hP]
  have h1 : P 1 = w := by simp [hP]
  have hivt : ∀ x ∈ uIcc (θ 0) (θ 1), ∃ r ∈ Icc (0 : ℝ) 1, θ r = x := fun x hx => by
    obtain ⟨r, hr, e⟩ := intermediate_value_uIcc θ.continuous.continuousOn hx
    exact ⟨r, uIcc_of_le (zero_le_one (α := ℝ)) ▸ hr, e⟩
  refine ⟨θ 0, θ 1, by rw [hθg, h0], by rw [hθg, h1], lt_of_not_ge fun hle => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx, k, hk, e⟩ : ∃ x ∈ uIcc (θ 0) (θ 1), ∃ k : ℤ, k ≠ 0 ∧ x = θ 0 + k * (2 * π) := by
      have hπ := Real.two_pi_pos
      rcases le_abs'.1 hle with h | h
      · exact ⟨θ 0 + 2 * π, mem_uIcc_of_le (by linarith) (by linarith), 1, one_ne_zero, by simp⟩
      · exact ⟨θ 0 - 2 * π, mem_uIcc_of_ge (by linarith) (by linarith), -1, by norm_num, by
          push_cast
          ring⟩
    obtain ⟨r, hr1, hr⟩ := hivt x hx
    have h2 : G (s, P r) = G (s, P 0) := by
      rw [← hθg, ← hθg, hr, e, Circle.exp_eq_exp.2 ⟨k, rfl⟩]
    have h3 := (hG.injective _ _ (hu1 _ (hPm r)) (hu1 _ (hPm 0)) h2).1
    have h4 : r = 0 := by
      simpa [hP, sub_ne_zero.2 hvw.symm, projIcc_of_mem zero_le_one hr1] using h3
    rw [e, h4, left_eq_add, mul_eq_zero, Int.cast_eq_zero] at hr
    exact hr.elim hk Real.two_pi_pos.ne'
  · obtain ⟨r, -, rfl⟩ := hivt x hx
    exact ⟨_, hPm r, hθg r⟩

end FloerAnalysis.Surgery

end
