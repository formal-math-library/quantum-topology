/-
Extension of a germ of the plane that keeps a line.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Germs that keep a line

The germ of a map of the plane at a fixed point that keeps the vertical line through it and its two
sides, and moves along the line in its direction, is the end of a family of diffeomorphisms with
support near the point that keeps the line.

## Main results

* `FurtherProofs.ContactClass.exists_supportedFamily_lineGerm`: the family.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Extension of a germ that keeps the vertical line.** -/
theorem exists_supportedFamily_lineGerm {O : Set (ℝ × ℝ)} (hO : IsOpen O) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ O) {G : ℝ × ℝ → ℝ × ℝ} (hG : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ G p) (hG0 : G p₀ = p₀)
    (hline : ∀ᶠ u in 𝓝 p₀.2, (G (p₀.1, u)).1 = p₀.1) (h1 : 0 < (fderiv ℝ G p₀ (1, 0)).1)
    (h2 : 0 < (fderiv ℝ G p₀ (0, 1)).2) :
    ∃ Θ : ℝ → ℝ × ℝ → ℝ × ℝ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t y, (Θ t y).1 = p₀.1 ↔ y.1 = p₀.1) ∧ ∀ᶠ y in 𝓝 p₀, Θ 1 y = G y := by
  have hGd : HasFDerivAt G (fderiv ℝ G p₀) p₀ :=
    (hG.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hpos : ∀ᶠ p in 𝓝 p₀, 0 < (fderiv ℝ G p (1, 0)).1 :=
    ((hG.self_of_nhds.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).fst.eventually
      (lt_mem_nhds h1)
  obtain ⟨ε, hε, hW⟩ := Metric.eventually_nhds_iff_ball.1
    (hG.and (hpos.and (continuousAt_snd.eventually hline)))
  have hbox : ∀ p : ℝ × ℝ, p ∈ ball p₀ ε ↔ |p.1 - p₀.1| < ε ∧ |p.2 - p₀.2| < ε := fun p => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  -- the germ keeps the two sides of the line
  have hmono : ∀ v, |v - p₀.2| < ε →
      StrictMonoOn (fun x => (G (x, v)).1) (Ioo (p₀.1 - ε) (p₀.1 + ε)) := fun v hv => by
    have hm : ∀ x ∈ Ioo (p₀.1 - ε) (p₀.1 + ε), (x, v) ∈ ball p₀ ε := fun x hx =>
      (hbox _).2 ⟨abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, hv⟩
    have hd : ∀ x ∈ Ioo (p₀.1 - ε) (p₀.1 + ε),
        HasDerivAt (fun x => (G (x, v)).1) (fderiv ℝ G (x, v) (1, 0)).1 x := fun x hx => by
      have h3 : HasDerivAt (fun x : ℝ => (x, v)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x v)
      have h4 := ((hW (x, v) (hm x hx)).1.differentiableAt (by simp)).hasFDerivAt
      exact hasFDerivAt_fst.comp_hasDerivAt x (h4.comp_hasDerivAt x h3)
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hd x hx).deriv]
    exact (hW (x, v) (hm x hx)).2.1
  have hside : ∀ y ∈ ball p₀ ε, ((G y).1 < p₀.1 ↔ y.1 < p₀.1) ∧ (p₀.1 < (G y).1 ↔ p₀.1 < y.1) :=
    fun y hy => by
      obtain ⟨hy1, hy2⟩ := (hbox y).1 hy
      have ha : y.1 ∈ Ioo (p₀.1 - ε) (p₀.1 + ε) :=
        ⟨by linarith [(abs_lt.1 hy1).1], by linarith [(abs_lt.1 hy1).2]⟩
      have hb : p₀.1 ∈ Ioo (p₀.1 - ε) (p₀.1 + ε) := ⟨by linarith, by linarith⟩
      have h3 := (hmono y.2 hy2).lt_iff_lt ha hb
      have h4 := (hmono y.2 hy2).lt_iff_lt hb ha
      simp only [(hW y hy).2.2] at h3 h4
      exact ⟨h3, h4⟩
  -- the differential is triangular
  have h0 : (fderiv ℝ G p₀ (0, 1)).1 = 0 := by
    have h3 : HasDerivAt (fun u : ℝ => (p₀.1, u)) ((0 : ℝ), (1 : ℝ)) p₀.2 :=
      (hasDerivAt_const p₀.2 p₀.1).prodMk (hasDerivAt_id p₀.2)
    have h5 : HasDerivAt (fun u : ℝ => G (p₀.1, u)) (fderiv ℝ G p₀ (0, 1)) p₀.2 :=
      HasFDerivAt.comp_hasDerivAt p₀.2 (show HasFDerivAt G _ (p₀.1, p₀.2) from hGd) h3
    have h4 : HasDerivAt (fun u => (G (p₀.1, u)).1) (fderiv ℝ G p₀ (0, 1)).1 p₀.2 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p₀.2 h5
    exact h4.unique ((hasDerivAt_const p₀.2 p₀.1).congr_of_eventuallyEq hline)
  have hD : ∀ v : ℝ × ℝ, fderiv ℝ G p₀ v =
      (v.1 * (fderiv ℝ G p₀ (1, 0)).1, v.1 * (fderiv ℝ G p₀ (1, 0)).2 +
        v.2 * (fderiv ℝ G p₀ (0, 1)).2) := fun v => by
    conv_lhs => rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul]
    ext <;> simp [h0]
  -- the straight path of germs
  let f : ℝ → ℝ × ℝ → ℝ × ℝ := fun s y => (1 - s) • y + s • G y
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ ball p₀ ε) := fun p hp =>
    (((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_snd).add
      (contDiffAt_fst.smul ((hW p.2 hp.2).1.comp p contDiffAt_snd))).contDiffWithinAt
  have hf0 : ∀ s, f s p₀ = p₀ := fun s => by
    simp only [f, hG0]
    rw [← add_smul, sub_add_cancel, one_smul]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, Bijective (fderiv ℝ (f s) p₀) := fun s hs => by
    have hd : HasFDerivAt (f s) ((1 - s) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + s • fderiv ℝ G p₀)
        p₀ := ((hasFDerivAt_id p₀).const_smul (1 - s)).add (hGd.const_smul s)
    rw [hd.fderiv]
    set D := (1 - s) • ContinuousLinearMap.id ℝ (ℝ × ℝ) + s • fderiv ℝ G p₀
    have hc : ∀ a : ℝ, 0 < a → 0 < 1 - s + s * a := fun a ha => by
      rcases eq_or_lt_of_le hs.1 with rfl | h
      · simp
      · linarith [mul_pos h ha, hs.2]
    have hinj : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
      have h3 : (1 - s) * v.1 + s * (fderiv ℝ G p₀ v).1 = 0 := congrArg Prod.fst hv
      have h4 : (1 - s) * v.2 + s * (fderiv ℝ G p₀ v).2 = 0 := congrArg Prod.snd hv
      rw [hD] at h3 h4
      have h5 : v.1 = 0 := (mul_eq_zero.1 (show v.1 * (1 - s + s * (fderiv ℝ G p₀ (1, 0)).1) = 0 by
        linear_combination h3)).resolve_right (hc _ h1).ne'
      have h6 : v.2 = 0 := (mul_eq_zero.1 (show v.2 * (1 - s + s * (fderiv ℝ G p₀ (0, 1)).2) = 0 by
        simp only [h5] at h4
        linear_combination h4)).resolve_right (hc _ h2).ne'
      exact Prod.ext h5 h6
    exact ⟨hinj, LinearMap.injective_iff_surjective (f := (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)).1 hinj⟩
  obtain ⟨Θ, τ, hΘ, hkeep, -, -, -, hτ1, -, hev⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (K := {p₀}) (V := ∅) isCompact_singleton
      isOpen_ball (singleton_subset_iff.2 (mem_ball_self hε)) hf (fun y _ => by simp [f]) hO
      isOpen_empty (fun s y hy => hy.1.elim) (fun s _ => injOn_singleton _ _)
      (fun s hs y hy => by rw [mem_singleton_iff.1 hy]; exact hder s hs)
      fun s _ y hy => Or.inl (by rw [mem_singleton_iff.1 hy, hf0]; exact hp₀)
  refine ⟨Θ, hΘ, fun t y => ?_, ?_⟩
  · have h3 := hkeep (ContinuousLinearMap.fst ℝ ℝ ℝ) p₀.1 (1, 0) rfl ?_ (fun s hs y hy => ?_) t y
    · rw [← sub_eq_zero, ← sign_eq_zero_iff, ← sub_eq_zero (a := y.1),
        ← sign_eq_zero_iff (a := y.1 - p₀.1)]
      exact iff_of_eq (congrArg (· = 0) h3)
    · refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
        (norm_nonneg _)).trans ?_
      simp [Prod.norm_def]
    · show (1 - s) * y.1 + s * (G y).1 = p₀.1 ↔ y.1 = p₀.1
      obtain ⟨h4, h5⟩ := hside y hy
      rcases lt_trichotomy y.1 p₀.1 with h | h | h
      · refine iff_of_false (ne_of_lt ?_) h.ne
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simpa using h
        · nlinarith [mul_pos hs0 (sub_pos.2 (h4.2 h)), mul_nonneg (sub_nonneg.2 hs.2)
            (sub_nonneg.2 h.le)]
      · have h6 : (G y).1 = p₀.1 := le_antisymm (not_lt.1 fun h' => (h5.1 h').ne' h)
          (not_lt.1 fun h' => (h4.1 h').ne h)
        rw [h, h6]
        exact iff_of_true (by ring) rfl
      · refine iff_of_false (ne_of_gt ?_) h.ne'
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simpa using h
        · nlinarith [mul_pos hs0 (sub_pos.2 (h5.2 h)), mul_nonneg (sub_nonneg.2 hs.2)
            (sub_nonneg.2 h.le)]
  · rw [nhdsSet_singleton] at hev
    filter_upwards [hev] with y hy
    rw [hy 1, hτ1]
    simp [f]

end FurtherProofs.ContactClass
