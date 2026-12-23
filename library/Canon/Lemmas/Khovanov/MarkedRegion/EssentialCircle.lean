/-
The core of an annulus does not bound a surface over the annulus.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface

/-!
# The core of an annulus bounds no surface

A compact surface over the punctured plane, with levels `0` and higher, does not have a circle about
the puncture as its whole boundary, at the level `0`.  Prolonged downwards by the cylinder over the
circle, the surface would be a closed hypersurface and so have two sides.  But a path up along the
axis, above the surface and down outside it joins the two sides of the cylinder.

## Main result

* `Supplements.MarkedRegion.false_of_boundary_eq_circle`
-/

open Set Topology FurtherNotions
open scoped ContDiff

noncomputable section

namespace Supplements.MarkedRegion

/-- A continuous function without zeros on a convex set has one sign there. -/
theorem pos_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ} {K : Set E}
    (hG : Continuous G) (hK : Convex ℝ K) (h0 : ∀ p ∈ K, G p ≠ 0) {p q : E} (hp : p ∈ K)
    (hq : q ∈ K) (h : 0 < G p) : 0 < G q := by
  by_contra! h'
  obtain ⟨x, hx, hx'⟩ := hK.isPreconnected.intermediate_value hq hp hG.continuousOn ⟨h', h.le⟩
  exact h0 x hx hx'

variable {C : Set (ℂ × ℝ)} {r : ℝ}

/-- **A circle about a puncture of the plane is not the boundary of a surface over the punctured
plane.** -/
theorem false_of_boundary_eq_circle (hr : 0 < r) (hc : IsCompact C) (hC0 : ∀ p ∈ C, p.1 ≠ 0)
    (hC : ∀ p ∈ C, 0 ≤ p.2)
    (hbot : ∃ ε > 0, ∀ (z : ℂ) (t : ℝ), 0 ≤ t → t < ε → ((z, t) ∈ C ↔ ‖z‖ = r))
    (hsmooth : ∀ p ∈ C, 0 < p.2 → ∃ g : ℂ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      ∀ᶠ q in 𝓝 p, q ∈ C ↔ g q = 0) : False := by
  obtain ⟨ε, hε, hbot⟩ := hbot
  let S : Set (ℂ × ℝ) := {p | p ∈ C ∨ ‖p.1‖ = r ∧ p.2 ≤ 0}
  have hlow : ∀ p : ℂ × ℝ, p.2 < ε → (p ∈ S ↔ ‖p.1‖ = r) := fun p hp => by
    rcases le_total 0 p.2 with h | h
    · exact ⟨fun h' => h'.elim (hbot p.1 p.2 h hp).1 And.left, fun h' =>
        Or.inl ((hbot p.1 p.2 h hp).2 h')⟩
    · refine ⟨fun h' => h'.elim (fun h' => ?_) And.left, fun h' => Or.inr ⟨h', h⟩⟩
      exact (hbot p.1 p.2 (hC p h') hp).1 h'
  have hhigh : ∀ p : ℂ × ℝ, 0 < p.2 → (p ∈ S ↔ p ∈ C) := fun p hp =>
    or_iff_left fun h => hp.not_ge h.2
  have hS : IsHypersurface S := fun p hp => by
    rcases lt_or_ge p.2 ε with h | h
    · have hpr : ‖p.1‖ = r := (hlow p h).1 hp
      refine ⟨{q | q.2 < ε}, fun q => ‖q.1‖ ^ 2 - r ^ 2, isOpen_lt continuous_snd continuous_const,
        h, ((contDiff_fst.norm_sq ℝ).sub contDiff_const).contDiffOn, fun q hq => ?_, fun h' => ?_⟩
      · rw [hlow q hq, sub_eq_zero, sq_eq_sq₀ (norm_nonneg _) hr.le]
      · have h2 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).norm_sq.sub_const (r ^ 2)).fderiv
        rw [h'] at h2
        have h3 := DFunLike.congr_fun h2 (p.1, 0)
        simp [hpr, hr.ne'] at h3
    · obtain ⟨g, hg, hgp, hgC⟩ := hsmooth p ((hhigh p (hε.trans_le h)).1 hp) (hε.trans_le h)
      obtain ⟨U, hUC, hU, hpU⟩ := eventually_nhds_iff.1 hgC
      exact ⟨U ∩ {q | 0 < q.2}, g, hU.inter (isOpen_lt continuous_const continuous_snd),
        ⟨hpU, hε.trans_le h⟩, hg.contDiffOn, fun q hq => (hhigh q hq.2).trans (hUC q hq.1), hgp⟩
  obtain ⟨G, hG⟩ := hS.exists_isSubmersiveLevelSet (hc.isClosed.union ((isClosed_eq
    continuous_fst.norm continuous_const).inter (isClosed_le continuous_snd continuous_const)))
  -- normalised so that it is positive on the axis
  let F : ℂ × ℝ → ℝ := fun q => G q * G (0, -1)
  have hax : G (0, -1) ≠ 0 := by
    rw [ne_eq, ← hG.mem_iff, hlow _ (by linarith)]
    simpa using hr.ne
  have hF1 : 0 < F (0, -1) := mul_self_pos.2 hax
  have hF : ∀ K : Set (ℂ × ℝ), Convex ℝ K → (∀ p ∈ K, p ∉ S) → ∀ p ∈ K, ∀ q ∈ K,
      0 < F p → 0 < F q := fun K hK hKS p hp q hq => pos_of_convex
    (hG.contDiff.continuous.mul continuous_const) hK
    (fun x hx => mul_ne_zero (mt (hG.mem_iff x).2 (hKS x hx)) hax) hp hq
  obtain ⟨M, hrM, hM⟩ := hc.isBounded.subset_ball_lt r 0
  have hM' : ∀ p ∈ C, ‖p.1‖ < M ∧ p.2 < M := fun p hp => by
    have := max_lt_iff.1 (mem_ball_zero_iff.1 (hM hp))
    exact ⟨this.1, (le_abs_self _).trans_lt this.2⟩
  have hM0 : 0 < M := hr.trans hrM
  -- the two sides of the cylinder below the surface
  have hpos : ∀ q : ℂ × ℝ, q.2 < 0 → 0 ≤ F q := fun q hq => by
    rcases lt_trichotomy ‖q.1‖ r with h | h | h
    · refine (hF (Metric.ball 0 r ×ˢ Iio 0) ((convex_ball 0 r).prod (convex_Iio 0)) (fun p hp => ?_)
        (0, -1) ⟨by simpa, by simp⟩ q ⟨by simpa, hq⟩ hF1).le
      rw [hlow p (hp.2.trans hε)]
      exact (mem_ball_zero_iff.1 hp.1).ne
    · exact (mul_eq_zero_of_left ((hG.mem_iff q).1 ((hlow q (hq.trans hε)).2 h)) _).ge
    · -- up along the axis, out above the surface, down outside it and back
      have hq0 : 0 < ‖q.1‖ := hr.trans h
      let L : ℂ × ℝ →L[ℝ] ℝ := (innerSL ℝ q.1).comp (.fst ℝ ℂ ℝ)
      have hL : ∀ (a : ℝ) (p : ℂ × ℝ), a * ‖q.1‖ < L p → a < ‖p.1‖ := fun a p hp =>
        lt_of_mul_lt_mul_right (hp.trans_le ((real_inner_le_norm q.1 p.1).trans_eq (mul_comm _ _)))
          hq0.le
      have hLq : ∀ (a t b : ℝ), b < a * ‖q.1‖ → b * ‖q.1‖ < L (a • q.1, t) := fun a t b hab => by
        show _ < inner ℝ q.1 (a • q.1)
        rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hab hq0
      obtain ⟨l, hl⟩ : ∃ l, M < l * ‖q.1‖ := ⟨(M + 1) / ‖q.1‖, by
        rw [div_mul_cancel₀ _ hq0.ne']; exact lt_add_one M⟩
      have h1 : 0 < F (0, M) := hF ({0} ×ˢ univ) ((convex_singleton 0).prod convex_univ)
        (fun p hp h' => h'.elim (fun h' => hC0 p h' hp.1) fun h' => hr.ne (by
          rw [← h'.1, hp.1, norm_zero])) (0, -1) ⟨rfl, trivial⟩ _ ⟨rfl, trivial⟩ hF1
      have h2 : 0 < F (l • q.1, M) := hF (univ ×ˢ {M}) (convex_univ.prod (convex_singleton M))
        (fun p hp h' => h'.elim (fun h' => (hM' p h').2.ne hp.2) fun h' =>
          hM0.not_ge (hp.2.symm.trans_le h'.2)) (0, M) ⟨trivial, rfl⟩ _ ⟨trivial, rfl⟩ h1
      have h3 : 0 < F (l • q.1, q.2) := hF (L ⁻¹' Ioi (M * ‖q.1‖))
        ((convex_Ioi _).linear_preimage L.toLinearMap)
        (fun p hp h' => h'.elim (fun h' => (hM' p h').1.not_gt (hL M p hp)) fun h' =>
          (hrM.trans (hL M p hp)).ne' h'.1) (l • q.1, M) (hLq _ _ _ hl) _ (hLq _ _ _ hl) h2
      refine (hF (L ⁻¹' Ioi (r * ‖q.1‖) ∩ univ ×ˢ Iio 0)
        (((convex_Ioi _).linear_preimage L.toLinearMap).inter (convex_univ.prod (convex_Iio 0)))
        (fun p hp => ?_) (l • q.1, q.2) ⟨hLq _ _ _ (hrM.trans hl), trivial, hq⟩ q ⟨?_, trivial, hq⟩
        h3).le
      · rw [hlow p (hp.2.2.trans hε)]
        exact (hL r p hp.1).ne'
      · simpa using hLq 1 q.2 r (by simpa)
  -- so the equation is extremal on the cylinder
  have hp : ((r : ℂ), (-1 : ℝ)) ∈ S := (hlow _ (by linarith)).2 (by simp [abs_of_pos hr])
  have hmin : IsLocalMin F ((r : ℂ), (-1 : ℝ)) := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
      (show ((r : ℂ), (-1 : ℝ)).2 < 0 by simp)] with q hq
    exact (mul_eq_zero_of_left ((hG.mem_iff _).1 hp) _).trans_le (hpos q hq)
  have h := hmin.fderiv_eq_zero
  rw [fderiv_mul_const (hG.contDiff.differentiable (by simp) _), smul_eq_zero_iff_right hax] at h
  obtain ⟨v, hv⟩ := hG.surjective_fderiv _ hp 1
  simp [h] at hv

end Supplements.MarkedRegion

end
