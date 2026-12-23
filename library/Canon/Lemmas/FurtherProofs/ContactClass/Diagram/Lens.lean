/-
The convex body over a disc that is flat over a closed set of the circle.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Lenses

Over the closed unit disc stands a convex body whose height is zero exactly over a given closed
set of the circle: the points between the disc and its tangent planes at half slope.  Like every
convex body it is a ball.

## Main definitions

* `FurtherProofs.ContactClass.lensHeight C`: half the height over a point.
* `FurtherProofs.ContactClass.lens C`: the body.

## Main results

* `FurtherProofs.ContactClass.exists_lensHomeomorph`: the lens is a ball, and its sphere is the
  union of the top, the bottom and the wall.
-/

open Set Metric Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- Half the height of the lens over a point. -/
def lensHeight (C : Set ℂ) (x : ℂ) : ℝ :=
  (infDist x C ^ 2 + 1 - ‖x‖ ^ 2) / 2

/-- The points over the closed disc at most as high or low as the height. -/
def lens (C : Set ℂ) : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ lensHeight C p.1}

variable {C : Set ℂ}

/-- The height is continuous. -/
theorem continuous_lensHeight (C : Set ℂ) : Continuous (lensHeight C) := by
  have := continuous_infDist_pt C
  unfold lensHeight
  fun_prop

/-- Over the disc the height is not negative. -/
theorem lensHeight_nonneg {x : ℂ} (hx : ‖x‖ ≤ 1) : 0 ≤ lensHeight C x := by
  have h : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  have := sq_nonneg (infDist x C)
  unfold lensHeight
  linarith

/-- Over the disc the height is zero just over the given set. -/
theorem lensHeight_eq_zero_iff (hC : IsClosed C) (hne : C.Nonempty) (hC1 : ∀ z ∈ C, ‖z‖ = 1)
    {x : ℂ} (hx : ‖x‖ ≤ 1) : lensHeight C x = 0 ↔ x ∈ C := by
  constructor
  · intro h
    have h1 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
    have h2 := sq_nonneg (infDist x C)
    have h3 : infDist x C ^ 2 = 0 := by
      unfold lensHeight at h
      linarith
    exact (hC.mem_iff_infDist_zero hne).2 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  · intro h
    rw [lensHeight, infDist_zero_of_mem h, hC1 x h]
    norm_num

/-- The square of the distance to a point of the circle. -/
theorem dist_sq_eq {x z : ℂ} (hz : ‖z‖ = 1) :
    (dist x z ^ 2 + 1 - ‖x‖ ^ 2) / 2 = 1 - inner ℝ x z := by
  rw [dist_eq_norm, norm_sub_sq_real, hz]
  ring

/-- The lens lies below the planes through the points of the given set. -/
theorem mem_lens_iff (hC : IsCompact C) (hne : C.Nonempty) (hC1 : ∀ z ∈ C, ‖z‖ = 1) {p : ℂ × ℝ} :
    p ∈ lens C ↔ ‖p.1‖ ≤ 1 ∧ ∀ z ∈ C, |p.2| ≤ 1 - inner ℝ p.1 z := by
  refine and_congr_right fun _ => ⟨fun h z hz => h.trans ?_, fun h => ?_⟩
  · rw [← dist_sq_eq (hC1 z hz), lensHeight]
    have := pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem (x := p.1) hz) 2
    linarith
  · obtain ⟨z, hz, he⟩ := hC.exists_infDist_eq_dist hne p.1
    refine (h z hz).trans_eq ?_
    rw [← dist_sq_eq (hC1 z hz), lensHeight, he]

/-- The lens is convex. -/
theorem convex_lens (hC : IsCompact C) (hne : C.Nonempty) (hC1 : ∀ z ∈ C, ‖z‖ = 1) :
    Convex ℝ (lens C) := by
  intro p hp q hq s t hs ht hst
  rw [mem_lens_iff hC hne hC1] at hp hq ⊢
  refine ⟨?_, fun z hz => ?_⟩
  · calc ‖s • p.1 + t • q.1‖ ≤ s * ‖p.1‖ + t * ‖q.1‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      _ ≤ s * 1 + t * 1 := by nlinarith [hp.1, hq.1]
      _ = 1 := by linarith
  · have h1 := hp.2 z hz
    have h2 := hq.2 z hz
    show |s * p.2 + t * q.2| ≤ 1 - inner ℝ (s • p.1 + t • q.1) z
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    nlinarith

/-- The lens is compact. -/
theorem isCompact_lens (C : Set ℂ) : IsCompact (lens C) := by
  have hcl : IsClosed (lens C) := (isClosed_le continuous_fst.norm continuous_const).inter
    (isClosed_le continuous_snd.abs ((continuous_lensHeight C).comp continuous_fst))
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_lensHeight C).continuousOn
  have hK := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := -m) (b := m))
  refine hK.of_isClosed_subset hcl fun p hp =>
    ⟨mem_closedBall_zero_iff.2 hp.1, abs_le.1 (hp.2.trans ?_)⟩
  exact (le_abs_self _).trans (hm p.1 (mem_closedBall_zero_iff.2 hp.1))

/-- The boundary of the lens is the wall over the circle with the top and the bottom. -/
theorem mem_frontier_lens_iff {p : ℂ × ℝ} (hp : p ∈ lens C) :
    p ∈ frontier (lens C) ↔ ‖p.1‖ = 1 ∨ |p.2| = lensHeight C p.1 := by
  have hcl : IsClosed (lens C) := (isCompact_lens C).isClosed
  rw [hcl.frontier_eq, mem_sdiff, and_iff_right hp]
  constructor
  · intro h
    by_contra! hne
    refine h (mem_interior.2 ⟨{q | ‖q.1‖ < 1 ∧ |q.2| < lensHeight C q.1},
      fun q hq => ⟨hq.1.le, hq.2.le⟩, ?_, lt_of_le_of_ne hp.1 hne.1, lt_of_le_of_ne hp.2 hne.2⟩)
    exact (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs ((continuous_lensHeight C).comp continuous_fst))
  · intro h hint
    -- stretching leaves the lens
    have hstretch : ∀ f : ℝ → ℂ × ℝ, Continuous f → f 0 = p → ∃ ε > 0, f ε ∈ lens C := by
      intro f hf h0
      have := hf.continuousAt.preimage_mem_nhds (h0.symm ▸ mem_interior_iff_mem_nhds.1 hint)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 this
      refine ⟨ε / 2, half_pos hε, hball ?_⟩
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (half_pos hε).le]
      linarith
    by_cases h1 : ‖p.1‖ = 1
    · obtain ⟨ε, hε, hm⟩ := hstretch (fun ε => ((1 + ε) • p.1, p.2)) (by fun_prop) (by simp)
      have := hm.1
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (by linarith)] at this
      linarith
    · have h2 := h.resolve_left h1
      have hw : 0 < lensHeight C p.1 := by
        have := pow_lt_one₀ (norm_nonneg p.1) (lt_of_le_of_ne hp.1 h1) two_ne_zero
        have := sq_nonneg (infDist p.1 C)
        unfold lensHeight
        linarith
      obtain ⟨ε, hε, hm⟩ := hstretch (fun ε => (p.1, (1 + ε) * p.2)) (by fun_prop) (by simp)
      have := hm.2
      rw [abs_mul, h2, abs_of_pos (by linarith : 0 < 1 + ε)] at this
      nlinarith

/-- **The lens is a ball**, whose sphere is the wall with the top and the bottom. -/
theorem exists_lensHomeomorph (hC : IsCompact C) (hne : C.Nonempty) (hC1 : ∀ z ∈ C, ‖z‖ = 1) :
    ∃ Θ : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3), Θ '' lens C = closedBall 0 1 ∧
      ∀ p ∈ lens C, Θ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
        ‖p.1‖ = 1 ∨ |p.2| = lensHeight C p.1 := by
  let e := FarFloer.Contact.spaceCoord
  let s : Set (EuclideanSpace ℝ (Fin 3)) := e ⁻¹' lens C
  have hcomp : IsCompact s := e.toHomeomorph.isCompact_preimage.2 (isCompact_lens C)
  have hint : interior s = e ⁻¹' interior (lens C) := (e.toHomeomorph.preimage_interior _).symm
  have hfront : frontier s = e ⁻¹' frontier (lens C) := (e.toHomeomorph.preimage_frontier _).symm
  have h0 : (0 : ℂ × ℝ) ∈ interior (lens C) := by
    have hz : (0 : ℂ × ℝ) ∈ lens C := by
      refine ⟨by simp, ?_⟩
      rw [Prod.snd_zero, abs_zero]
      exact lensHeight_nonneg (by simp)
    by_contra hint
    have := (mem_frontier_lens_iff hz).1 (by
      rw [(isCompact_lens C).isClosed.frontier_eq]
      exact ⟨hz, hint⟩)
    have hw : 0 < lensHeight C 0 := by
      have := sq_nonneg (infDist (0 : ℂ) C)
      rw [lensHeight, norm_zero]
      linarith
    rcases this with h | h
    · simp at h
    · rw [Prod.snd_zero, abs_zero] at h
      exact hw.ne h
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := s) ((convex_lens hC hne hC1).linear_preimage e.toLinearMap)
    ⟨e.symm 0, by
      rw [hint]
      show e (e.symm 0) ∈ interior (lens C)
      rwa [e.apply_symm_apply]⟩ hcomp.isBounded
  rw [hcomp.isClosed.closure_eq] at hcl
  have himage : ∀ t : Set (ℂ × ℝ), (e.symm.toHomeomorph.trans h) '' t = h '' (e ⁻¹' t) := by
    intro t
    rw [show ⇑(e.symm.toHomeomorph.trans h) = h ∘ e.symm from rfl, image_comp]
    exact congrArg _ (e.toEquiv.symm.image_eq_preimage_symm t)
  refine ⟨e.symm.toHomeomorph.trans h, (himage _).trans hcl, fun p hp => ?_⟩
  rw [← mem_frontier_lens_iff hp, ← hfr, hfront]
  exact ⟨fun ⟨y, hy, he⟩ => by
      have : y = e.symm p := h.injective he
      rw [this] at hy
      simpa using hy,
    fun hy => ⟨e.symm p, by simpa using hy, rfl⟩⟩

end FurtherProofs.ContactClass
