/-
Sections off a small hole in an orbifold give sections off a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LinearFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# From holes to points

Let a section of norm one of a bundle of quaternion algebras over an orbifold be defined near a
point, but not in a small hole around it.  A change near the hole gives a section which is defined
off the point.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isSmoothAt_off_point`
-/

open scoped ContDiff Quaternion Topology
open Set Metric Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The ball without its centre is pushed off a smaller ball, along the rays. -/
private theorem exists_clamp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ c : V → ℝ, (∀ z ≠ 0, ContDiffAt ℝ ∞ c z) ∧ (∀ z, ρ ≤ ‖z‖ → c z = 1) ∧
      (∀ z ≠ 0, ρ / 2 ≤ ‖c z • z‖ ∧ ‖c z • z‖ ≤ max ‖z‖ ρ) ∧ ∀ z z', ‖z‖ = ‖z'‖ → c z = c z' := by
  let s (z : V) : ℝ := Real.smoothTransition ((‖z‖ ^ 2 - (ρ / 2) ^ 2) / (ρ ^ 2 - (ρ / 2) ^ 2))
  have hd : 0 < ρ ^ 2 - (ρ / 2) ^ 2 := by nlinarith
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hs0 (z : V) : 0 ≤ s z := Real.smoothTransition.nonneg _
  have hs1 (z : V) : s z ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨fun z => s z + (1 - s z) * (ρ / 2 / ‖z‖), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z z' h => by simp only [s, h]⟩
  · exact hs.contDiffAt.add ((contDiffAt_const.sub hs.contDiffAt).mul
      (contDiffAt_const.div (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.2 hz)))
  · have h1 : s z = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by nlinarith))
    simp [h1]
  · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : ‖(s z + (1 - s z) * (ρ / 2 / ‖z‖)) • z‖ = s z * ‖z‖ + (1 - s z) * (ρ / 2) := by
      rw [norm_smul, Real.norm_of_nonneg (add_nonneg (hs0 z) (mul_nonneg (sub_nonneg.2 (hs1 z))
        (by positivity)))]
      field_simp
    rw [h1]
    refine ⟨?_, ?_⟩
    · by_cases h2 : ρ / 2 ≤ ‖z‖
      · nlinarith [hs0 z, hs1 z]
      · have h3 : s z = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd.le)
        simp [h3]
    · nlinarith [hs0 z, hs1 z, le_max_left ‖z‖ ρ, le_max_right ‖z‖ ρ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] {n : ℕ} {T : MetricFrame I X n}

/-- **From holes to points.**  A section of norm one which is defined near `x` off a small hole is,
off a compact set, equal to one which is defined off `x`. -/
theorem QuaternionBundle.exists_isSmoothAt_off_point (F : QuaternionBundle T) {x : X} {N : Set X}
    (hN : N ∈ 𝓝 x) : ∃ B ∈ 𝓝 x, ∃ K ⊆ N, IsCompact K ∧ B ⊆ K ∧ ∀ w : X → ℍ[ℝ],
      (∀ y ∈ N \ B, F.IsSmoothAt w y ∧ ‖w y‖ = 1) → ∃ u : X → ℍ[ℝ],
        (∀ y ∈ N \ {x}, F.IsSmoothAt u y ∧ ‖u y‖ = 1) ∧ ∀ y ∉ K, u y = w y := by
  obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, hp, hp0, hpN⟩ := T.exists_isLinearChart hk
    (continuous_proj.continuousAt.preimage_mem_nhds (by rwa [proj_lift])) one_pos
  obtain ⟨G, C, h⟩ := hp.exists_isLinearFrame F
  let q (z : EuclideanSpace ℝ (Fin n)) : X := proj (p z : Cover I X)
  have hq0 : q 0 = x := (congrArg proj hp0).trans (proj_lift x)
  have hR := hp.pos
  have hqN {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) : q z ∈ N := hpN ⟨z, hz, rfl⟩
  have hqc : ContinuousOn q (ball 0 R) := fun z hz =>
    (continuous_proj.continuousAt.comp (hp.contMDiffAt_val hz).continuousAt).continuousWithinAt
  have hqn {z z' : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) (hz' : z' ∈ ball 0 R)
      (e : q z' = q z) : ‖z'‖ = ‖z‖ := by
    obtain ⟨m, -, rfl, -⟩ := h.exists_apply_eq hz hz' e
    exact (L m).norm_map z
  have hqL {m : Move I X} (hm : m ∈ s) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) :
      q (L m z) = q z := by
    show proj (p (L m z) : Cover I X) = _
    rw [hp.apply_isometry hm hz, proj_move _ (hp.isUniformized.subset_source hm ⟨z, hz, rfl⟩)]
  have hρ : 0 < R / 2 := half_pos hR
  have hb : closedBall (0 : EuclideanSpace ℝ (Fin n)) (R / 2) ⊆ ball 0 R :=
    closedBall_subset_ball (half_lt_self hR)
  obtain ⟨c, hc, hc1, hcn, hcc⟩ := exists_clamp (V := EuclideanSpace ℝ (Fin n)) hρ
  have hφ {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) (h0 : z ≠ 0) :
      c z • z ∈ ball 0 R ∧ q (c z • z) ∉ q '' ball 0 (R / 2 / 2) := by
    have h1 : c z • z ∈ ball 0 R := mem_ball_zero_iff.2 ((hcn z h0).2.trans_lt
      (max_lt (mem_ball_zero_iff.1 hz) (half_lt_self hR)))
    refine ⟨h1, ?_⟩
    rintro ⟨y, hy, e⟩
    have h2 := hqn h1 (ball_subset_ball (by linarith) hy) e
    exact ((hcn z h0).1.trans_eq h2.symm).not_gt (mem_ball_zero_iff.1 hy)
  have hK : IsCompact (q '' closedBall 0 (R / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hqc.mono hb)
  refine ⟨q '' ball 0 (R / 2 / 2), ?_, q '' closedBall 0 (R / 2), ?_, hK,
    image_mono ((ball_subset_ball (by linarith)).trans ball_subset_closedBall), fun w hw => ?_⟩
  · rw [← hq0, ← hp.map_nhds (mem_ball_self hR)]
    exact image_mem_map (ball_mem_nhds _ (by positivity))
  · rintro _ ⟨z, hz, rfl⟩
    exact hqN (hb hz)
  obtain ⟨u, hu, huw⟩ := h.exists_section (fun z => G (c z • z) (w (q (c z • z)))) w
  have hws {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) (h0 : z ≠ 0) :
      F.IsSmoothAt w (q (c z • z)) ∧ ‖w (q (c z • z))‖ = 1 :=
    hw _ ⟨hqN (hφ hz h0).1, (hφ hz h0).2⟩
  have hGu {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) (h0 : z ≠ 0) :
      G z (u (q z)) = G (c z • z) (w (q (c z • z))) := hu z hz fun m hm => by
    have h1 : c (L m z) • L m z = L m (c z • z) := by
      rw [hcc _ _ ((L m).norm_map z), map_smul]
    simp only [h1, hqL hm (hφ hz h0).1]
    exact h.apply_section (hφ hz h0).1 hp (hws hz h0).1.isDiffAt hm
  have huw' {y : X} (hy : y ∉ q '' closedBall 0 (R / 2)) : u y = w y := by
    by_cases hy' : y ∈ q '' ball 0 R
    · obtain ⟨z, hz, rfl⟩ := hy'
      have hz' : R / 2 < ‖z‖ := not_le.1 fun h1 => hy ⟨z, mem_closedBall_zero_iff.2 h1, rfl⟩
      have h1 := hGu hz (norm_pos_iff.1 (hρ.trans hz'))
      rw [hc1 z hz'.le, one_smul] at h1
      exact (G z).injective h1
    · exact huw y hy'
  refine ⟨u, fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hy' : y ∈ q '' ball 0 R
    · obtain ⟨z, hz, rfl⟩ := hy'
      have h0 : z ≠ 0 := fun h0 => hy.2 (h0 ▸ hq0)
      refine ⟨(h.isSmoothAt_iff hz).2 ?_, ?_⟩
      · refine (ContDiffAt.comp (f := fun z => c z • z) z ((h.isSmoothAt_iff (hφ hz h0).1).1
          (hws hz h0).1) ((hc z h0).smul contDiffAt_id)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds h0] with z' hz' h0'
          using hGu hz' h0'
      · rw [← (G z).norm_map, hGu hz h0, LinearIsometryEquiv.norm_map, (hws hz h0).2]
    · have h1 : y ∉ q '' closedBall 0 (R / 2) := fun h1 => hy' (image_mono hb h1)
      have h2 := hw y ⟨hy.1, fun h2 => hy' (image_mono (ball_subset_ball (by linarith)) h2)⟩
      exact ⟨MetricBundle.IsSmoothAt.congr_of_eventuallyEq h2.1
        (mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds h1) fun _ => huw'),
        (congrArg norm (huw' h1)).trans h2.2⟩
  · exact huw' hy

end FurtherProofs.Orbifold
