/-
Equivariant maps whose zeros at fixed points are moved together.
-/
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Zeros of equivariant maps

Let a family of isometries act on a Euclidean space and linearly on a second space, and let `r` be a
smooth map which commutes with them.  If the fixed vectors of the second space have no smaller
dimension than those of the first one, then `r` can be changed in a ball such that all its zeros at
fixed points near `b` come as close to `b` as one likes.  A small constant moves the map away from
zero on a sphere about `b`, and inside the sphere the new map is constant along the rays, up to
scaling.

## Main results

* `FurtherProofs.Orbifold.exists_norm_lt_add_ne_zero`: no zeros on a sphere.
* `FurtherProofs.Orbifold.exists_equivariant_ne_zero`: the new map.
-/

open scoped ContDiff Topology
open Module Metric Set MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- A map to a space of no smaller dimension can be moved away from zero on a sphere by a constant
as small as one likes. -/
theorem exists_norm_lt_add_ne_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : finrank ℝ E ≤ finrank ℝ F) {f : E → F} {s : ℝ} (hs : 0 < s)
    (hf : ∀ x, ‖x‖ = s → DifferentiableAt ℝ f x) {m : ℝ} (hm : 0 < m) :
    ∃ p, ‖p‖ < m ∧ ∀ x, ‖x‖ = s → f x + p ≠ 0 := by
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.1 h
  obtain ⟨q, hq⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hj)
  have hq' (x : E) : q (j x) = x := LinearMap.congr_fun hq x
  borelize F
  let S : Set F := {w | ‖q w‖ = s}
  have hS : Measure.addHaar S = 0 := by
    have hc : Convex ℝ {w | ‖q w‖ ≤ s} := by
      simpa [preimage, closedBall] using (convex_closedBall (0 : E) s).linear_preimage q
    refine measure_mono_null ?_ (hc.addHaar_frontier Measure.addHaar)
    refine fun w (hw : ‖q w‖ = s) => ⟨subset_closure hw.le, fun h' => ?_⟩
    have h₁ : Tendsto (fun t : ℝ => t • w) (𝓝[>] 1) (𝓝 w) :=
      ((continuous_id.smul continuous_const).tendsto' (1 : ℝ) w (one_smul ℝ w)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨t, ht, ht'⟩ := ((h₁.eventually (mem_interior_iff_mem_nhds.1 h')).and
      self_mem_nhdsWithin).exists
    have ht₁ : 1 < t := ht'
    have h₂ : ‖q (t • w)‖ ≤ s := ht
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by linarith), hw] at h₂
    nlinarith
  have hfS : DifferentiableOn ℝ (fun w => f (q w)) S := fun w hw =>
    ((hf _ hw).comp w (LinearMap.toContinuousLinearMap q).differentiableAt).differentiableWithinAt
  obtain ⟨p, hp, hp'⟩ := (Measure.dense_of_ae (compl_mem_ae_iff.2
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar hfS hS))
      ).exists_mem_open isOpen_ball ⟨(0 : F), mem_ball_self hm⟩
  exact ⟨-p, by simpa using hp', fun x hx h' => hp ⟨j x, by simpa [S, hq'] using hx, by
    simpa [hq'] using add_neg_eq_zero.1 h'⟩⟩

/-- **The zeros of an equivariant map are moved** near a given fixed point `b`, if there are at
least as many fixed values as fixed points.  The map is changed in a ball, and no zeros appear in
the closed set `L`. -/
theorem exists_equivariant_ne_zero {ι U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : ι → U →ₗᵢ[ℝ] U} {B : ι → V →L[ℝ] V}
    (hAB : finrank ℝ (⨅ i, LinearMap.eqLocus (A i).toLinearMap LinearMap.id : Submodule ℝ U) ≤
      finrank ℝ (⨅ i, LinearMap.eqLocus (B i).toLinearMap LinearMap.id : Submodule ℝ V))
    {R : ℝ} {r : U → V} (hr : ContDiffOn ℝ ∞ r (ball 0 R))
    (hrA : ∀ i, ∀ u ∈ ball 0 R, r (A i u) = B i (r u)) {L : Set U} (hL : IsClosed L)
    (hrL : ∀ u ∈ L ∩ ball 0 R, (∀ i, A i u = u) → r u ≠ 0) {b : U} (hb : ∀ i, A i b = b)
    (hbR : ‖b‖ < R / 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r' : U → V) (ρ : ℝ), ρ < R ∧ ContDiffOn ℝ ∞ r' (ball 0 R) ∧
      (∀ i, ∀ u ∈ ball 0 R, r' (A i u) = B i (r' u)) ∧ (∀ u, ρ ≤ ‖u‖ → r' u = r u) ∧
      ∀ u ∈ ball 0 R, u ∈ L ∨ ‖u‖ ≤ R / 4 → (∀ i, A i u = u) → ε ≤ ‖u - b‖ → r' u ≠ 0 := by
  have hR : 0 < R := by linarith [norm_nonneg b]
  have hball {u : U} {s : ℝ} (hu : ‖u - b‖ ≤ s) (hs : s ≤ 5 * R / 8) : u ∈ ball 0 R := by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add u b]
  have hrc : ContinuousOn r (closedBall b (5 * R / 8)) := hr.continuousOn.mono fun u hu =>
    hball (by simpa [dist_eq_norm] using hu) le_rfl
  have hfix : IsClosed {u | ∀ i, A i u = u} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (A i).continuous continuous_id
  -- the map has no small values on the closed set
  obtain ⟨m, hm, hmL⟩ : ∃ m > 0, ∀ u ∈ L, (∀ i, A i u = u) → ‖u - b‖ ≤ 5 * R / 8 → m ≤ ‖r u‖ := by
    obtain ⟨m, hm, h⟩ := (((isCompact_closedBall b (5 * R / 8)).inter_right
      (hL.inter hfix))).exists_forall_le' (hrc.norm.mono inter_subset_left) (a := 0) fun u hu =>
        norm_pos_iff.2 (hrL u ⟨hu.2.1, hball (by simpa [dist_eq_norm] using hu.1) le_rfl⟩ hu.2.2)
    exact ⟨m, hm, fun u hu hu' hub => h u ⟨by simpa [dist_eq_norm] using hub, hu, hu'⟩⟩
  -- a small constant moves the map away from zero on a sphere
  obtain ⟨p, hp, hpm, hpr⟩ : ∃ p : V, (∀ i, B i p = p) ∧ ‖p‖ < m ∧
      ∀ u, (∀ i, A i u = u) → ‖u - b‖ = R / 2 → r u + p ≠ 0 := by
    obtain ⟨P, hP⟩ := (Submodule.subtype (⨅ i, LinearMap.eqLocus (B i).toLinearMap LinearMap.id :
      Submodule ℝ V)).exists_leftInverse_of_injective (Submodule.ker_subtype _)
    obtain ⟨p, hp, h⟩ := exists_norm_lt_add_ne_zero hAB (f := fun x => P (r (b + x)))
      (half_pos hR) (fun x hx => (LinearMap.toContinuousLinearMap P).differentiableAt.comp x
        (((hr.contDiffAt (isOpen_ball.mem_nhds (hball (s := R / 2) (by simpa using hx.le)
          (by linarith)))).differentiableAt (by simp)).comp x
            ((Submodule.subtypeL _).differentiableAt.const_add b))) hm
    refine ⟨p, fun i => (Submodule.mem_iInf _).1 p.2 i, hp, fun u hu hub h' =>
      h ⟨u - b, by simp [Submodule.mem_iInf, hu, hb]⟩ hub ?_⟩
    have h₁ : P p = p := LinearMap.congr_fun hP p
    rw [add_sub_cancel, ← h₁, ← map_add, h', map_zero]
  -- the same in a shell
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ u, (∀ i, A i u = u) → R / 2 - δ ≤ ‖u - b‖ → ‖u - b‖ ≤ R / 2 →
      r u + p ≠ 0 := by
    have h₁ : IsClosed (closedBall b (R / 2) ∩ {u | r u + p = 0}) :=
      ((hrc.mono (closedBall_subset_closedBall (by linarith))).add
        continuousOn_const).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
    obtain ⟨δ, hδ, h⟩ := ((isCompact_closedBall b (R / 2)).inter_right
      (h₁.inter hfix)).exists_forall_le' (f := fun u => R / 2 - ‖u - b‖) (a := 0) (by fun_prop)
        fun u hu => sub_pos.2 (lt_of_le_of_ne (by simpa [dist_eq_norm] using hu.1)
          fun h => hpr u hu.2.2 h hu.2.1.2)
    refine ⟨δ / 2, half_pos hδ, fun u hu h₂ h₃ h₄ => ?_⟩
    have h₅ : u ∈ closedBall b (R / 2) := by simpa [dist_eq_norm] using h₃
    linarith [h u ⟨h₅, ⟨h₅, h₄⟩, hu⟩]
  let σ := Real.smoothTransition
  let κ (s : ℝ) : ℝ := s + (R / 2 - s) * σ ((R / 2 - s) / δ)
  have hκ₁ {s : ℝ} (hs : R / 2 ≤ s) : κ s = s := by
    have h : σ ((R / 2 - s) / δ) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    simp [κ, h]
  have hκ₂ {s : ℝ} (hs : s ≤ R / 2) : s ≤ κ s ∧ R / 2 - δ ≤ κ s ∧ κ s ≤ R / 2 := by
    have h₀ : 0 ≤ σ ((R / 2 - s) / δ) := Real.smoothTransition.nonneg _
    have h₁ : σ ((R / 2 - s) / δ) ≤ 1 := Real.smoothTransition.le_one _
    have h₂ : s ≤ κ s := le_add_of_nonneg_right (mul_nonneg (by linarith) h₀)
    have h₃ := mul_le_of_le_one_right (sub_nonneg.2 hs) h₁
    refine ⟨h₂, ?_, by simp only [κ]; linarith⟩
    rcases le_total (R / 2 - s) δ with h | h
    · linarith
    · have h₄ : σ ((R / 2 - s) / δ) = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div₀ hδ).2 h)
      simp [κ, h₄, hδ.le]
  let ψ (u : U) : U := b + (κ ‖u - b‖ / ‖u - b‖) • (u - b)
  have hA (i : ι) (u : U) : A i (u - b) = A i u - b := by rw [map_sub, hb]
  have hAN (i : ι) (u : U) : ‖A i u - b‖ = ‖u - b‖ := by rw [← hA, (A i).norm_map]
  have hAψ (i : ι) (u : U) : ψ (A i u) = A i (ψ u) := by
    simp only [ψ]
    rw [hAN, map_add, hb, map_smul, hA]
  have hψ₁ {u : U} (hu : R / 2 ≤ ‖u - b‖) : ψ u = u := by
    have : ‖u - b‖ ≠ 0 := by linarith
    simp only [ψ]
    rw [hκ₁ hu, div_self this, one_smul, add_sub_cancel]
  have hψ₂ {u : U} (hu : u ≠ b) (h : ‖u - b‖ ≤ R / 2) : ‖ψ u - b‖ = κ ‖u - b‖ := by
    have h₁ : 0 < ‖u - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hu)
    have h₂ : 0 ≤ κ ‖u - b‖ := h₁.le.trans (hκ₂ h).1
    simp only [ψ]
    rw [add_sub_cancel_left, norm_smul, norm_div, norm_norm, Real.norm_of_nonneg h₂,
      div_mul_cancel₀ _ h₁.ne']
  have hψ₃ {u : U} (hu : u ∈ ball 0 R) : ψ u ∈ ball 0 R := by
    rcases le_total (R / 2) ‖u - b‖ with h | h
    · rwa [hψ₁ h]
    · rcases eq_or_ne u b with rfl | h'
      · simpa [ψ] using hu
      · exact hball ((hψ₂ h' h).trans_le (hκ₂ h).2.2) (by linarith)
  obtain ⟨c, hc, hcε, hcR⟩ : ∃ c > 0, 2 * c ≤ ε ∧ 2 * c ≤ R / 2 :=
    ⟨min ε (R / 2) / 2, by positivity, by linarith [min_le_left ε (R / 2)],
      by linarith [min_le_right ε (R / 2)]⟩
  let β (s : ℝ) : ℝ := σ ((s - c) / c)
  let χ (s : ℝ) : ℝ := σ (5 - 8 * s / R)
  have hβ {s : ℝ} (hs : 2 * c ≤ s) : β s = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div₀ hc).2 (by linarith))
  have hχ₁ {s : ℝ} (hs : s ≤ R / 2) : χ s = 1 := Real.smoothTransition.one_of_one_le (by
    have : 8 * s / R ≤ 4 := (div_le_iff₀ hR).2 (by linarith)
    linarith)
  have hχ₀ {s : ℝ} (hs : 5 * R / 8 ≤ s) : χ s = 0 := Real.smoothTransition.zero_of_nonpos (by
    have : 5 ≤ 8 * s / R := (le_div_iff₀ hR).2 (by linarith)
    linarith)
  refine ⟨fun u => β ‖u - b‖ • (r (ψ u) + χ ‖u - b‖ • p), 7 * R / 8, by linarith, fun u hu => ?_,
    fun i u hu => ?_, fun u hu => ?_, fun u hu hu' hA hub => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    rcases eq_or_ne u b with rfl | hub
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds u hc] with v hv
      have h : β ‖v - u‖ = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_ball_iff_norm.1 hv]) hc.le)
      simp [h]
    · have h₁ : ContDiffAt ℝ ∞ (fun v => ‖v - b‖) u :=
        (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hub)
      have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
      have h₂ : ContDiffAt ℝ ∞ ψ u := contDiffAt_const.add
        ((((show ContDiff ℝ ∞ κ by fun_prop).contDiffAt.comp u h₁).div h₁
          (norm_ne_zero_iff.2 (sub_ne_zero.2 hub))).smul (contDiffAt_id.sub contDiffAt_const))
      exact ((show ContDiff ℝ ∞ β by fun_prop).contDiffAt.comp u h₁).smul
        (((hr.contDiffAt (isOpen_ball.mem_nhds (hψ₃ hu))).comp u h₂).add
          (((show ContDiff ℝ ∞ χ by fun_prop).contDiffAt.comp u h₁).smul contDiffAt_const))
  · simp only
    rw [hAN, hAψ, hrA i _ (hψ₃ hu), map_smul, map_add, map_smul, hp]
  · have h : 5 * R / 8 ≤ ‖u - b‖ := by linarith [norm_le_norm_sub_add u b]
    simp only
    rw [hβ (by linarith), hψ₁ (by linarith), hχ₀ h, zero_smul, add_zero, one_smul]
  · simp only
    rw [hβ (by linarith), one_smul]
    rcases le_or_gt ‖u - b‖ (R / 2) with h | h
    · have h₁ := hψ₂ (u := u) (by
        rintro rfl
        simp at hub
        linarith) h
      rw [hχ₁ h, one_smul]
      exact hδr _ (fun i => by rw [← hAψ, hA]) (h₁ ▸ (hκ₂ h).2.1) (h₁ ▸ (hκ₂ h).2.2)
    · have hL' : u ∈ L := hu'.resolve_right fun h' => by linarith [norm_sub_le u b]
      rw [hψ₁ h.le]
      rcases le_total ‖u - b‖ (5 * R / 8) with h' | h'
      · intro h₀
        have h₁ : ‖χ ‖u - b‖ • p‖ ≤ ‖p‖ := by
          rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) (by
            rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
            exact Real.smoothTransition.le_one _)
        have h₂ := hmL u hL' hA h'
        rw [eq_neg_of_add_eq_zero_left h₀, norm_neg] at h₂
        linarith
      · rw [hχ₀ h', zero_smul, add_zero]
        exact hrL u ⟨hL', hu⟩ hA

end FurtherProofs.Orbifold
