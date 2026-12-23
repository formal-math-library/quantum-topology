/-
A closed disc embedded in the plane, with three marked boundary points, as a triangular region.
-/
import Canon.Lemmas.FloerAnalysis.HS.BoundaryTurn
import Canon.Lemmas.FloerAnalysis.HS.TriangleDiscChart
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Models.FloerAnalysis.JordanDisc

/-!
# Triangular regions of the plane

An injective continuous map of the closed disc into the plane that is orientation preserving at
the centre and has an open image of the open disc gives, by the theorems of Riemann and
Carathéodory for closed Jordan domains, a conformal map of the closed disc onto the same region with the same
vertices at `-i`, `i` and `-1` and the same three sides.

## Main results

* `FloerTheory.exists_discChart_plane`: the disc chart of the region.
* `FloerTheory.exists_isTriangleRegion_plane`: the region with its conformal map.
-/

noncomputable section

open Set Metric Filter Complex HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis FloerAnalysis.NICE
open scoped Manifold Topology Real

namespace FloerTheory

variable {e : ℂ → ℂ} (he : ContinuousOn e (closedBall 0 1)) (hi : InjOn e (closedBall 0 1))
  (ho : IsOpen (e '' ball 0 1))

include he hi ho in
/-- The embedded disc has a disc chart with the same closed disc and circle. -/
theorem exists_discChart_plane :
    ∃ C : DiscChart ℂ, IsParametrisationOf C e := by
  obtain ⟨G, F, -, hFc, hG, hF, hlt, heq, hGd, hFd⟩ := exists_riemann_of_convex
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos) he hi
    (by rw [interior_closedBall _ one_ne_zero]; exact ho)
  simp only [interior_closedBall _ one_ne_zero, frontier_closedBall _ one_ne_zero]
    at hlt heq hGd
  set r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hr : EqOn (fun z => F (r z)) F (closedBall 0 1) := fun z hz => by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  have hrm : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  have hrc : Continuous r := ((continuous_const.max continuous_norm).inv₀
    fun z => (lt_max_of_lt_left (one_pos : (0 : ℝ) < 1)).ne').smul continuous_id
  have him : F '' closedBall 0 1 = e '' closedBall 0 1 :=
    Subset.antisymm (image_subset_iff.2 fun z hz => (hF z hz).1)
      fun w hw => ⟨G w, (hG w hw).1, (hG w hw).2⟩
  have hball : F '' ball 0 1 = e '' ball 0 1 := by
    refine Subset.antisymm ?_ fun w hw => ⟨G w, mem_ball_zero_iff.2 (hlt w hw),
      (hG w (image_mono ball_subset_closedBall hw)).2⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hxe⟩ := (hF z (ball_subset_closedBall hz)).1
    rcases (mem_closedBall_zero_iff.1 hx).eq_or_lt with h | h
    · have := heq _ (mem_image_of_mem e (mem_sphere_zero_iff_norm.2 h))
      rw [hxe, (hF z (ball_subset_closedBall hz)).2] at this
      exact absurd this (mem_ball_zero_iff.1 hz).ne
    · exact hxe ▸ mem_image_of_mem e (mem_ball_zero_iff.2 h)
  have hsph : F '' sphere 0 1 = e '' sphere 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxe⟩ := (hF z (sphere_subset_closedBall hz)).1
      rcases (mem_closedBall_zero_iff.1 hx).eq_or_lt with h | h
      · exact hxe ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.2 h)
      · have := hlt _ (mem_image_of_mem e (mem_ball_zero_iff.2 h))
        rw [hxe, (hF z (sphere_subset_closedBall hz)).2] at this
        exact absurd (mem_sphere_zero_iff_norm.1 hz) this.ne
    · rintro w hw
      exact ⟨G w, mem_sphere_zero_iff_norm.2 (heq w hw),
        (hG w (image_mono sphere_subset_closedBall hw)).2⟩
  have hb : (fun z => F (r z)) '' ball 0 1 = e '' ball 0 1 :=
    ((hr.mono ball_subset_closedBall).image_eq).trans hball
  refine ⟨⟨fun z => F (r z), G, hFc.comp_continuous hrc hrm,
    (hFd.congr (hr.mono ball_subset_closedBall)).mdifferentiableOn,
    fun z hz => ?_, hb.symm ▸ ho, hb.symm ▸ hGd.mdifferentiableOn⟩, he, hi, ?_,
    ((hr.mono sphere_subset_closedBall).image_eq).trans hsph⟩
  · show G (F (r z)) = z
    rw [show F (r z) = F z from hr hz]
    exact (hF z hz).2
  · show (fun z => F (r z)) '' closedBall 0 1 = _
    rw [hr.image_eq, him]

include he hi ho in
/-- **A triangular region of the plane**: the conformal map keeps the three marked points and the
three arcs between them. -/
theorem exists_isTriangleRegion_plane (hint : interior (e '' closedBall 0 1) ⊆ e '' ball 0 1)
    {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt e L 0) (hdet : 0 < L.det) {A B : Set ℂ}
    (hA : e '' closedBall 0 1 ∩ A ⊆ e '' arc (-(π / 2)) (π / 2))
    (hB : e '' closedBall 0 1 ∩ B ⊆ e '' arc (π / 2) (3 * π / 2)) :
    ∃ Φ Ψ : ℂ → ℂ, IsTriangleRegion (e '' closedBall 0 1) A B Φ Ψ ∧
      Ψ (-I) = e (-I) ∧ Ψ I = e I ∧ Ψ (-1) = e (-1) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ e '' arc (-(π / 2)) (π / 2)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → Ψ z ∈ e '' arc (π / 2) π) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → Ψ z ∈ e '' arc π (3 * π / 2) := by
  obtain ⟨C, hp⟩ := exists_discChart_plane he hi ho
  set h : ℂ → ℂ := C.coord ∘ e
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hhb : MapsTo h (ball 0 1) (ball 0 1) := fun z hz => by
    obtain ⟨c, hc, hce⟩ := hp.image_ball.symm ▸ mem_image_of_mem e hz
    show C.coord (e z) ∈ ball 0 1
    rwa [← hce, C.coord_param c (ball_subset_closedBall hc)]
  obtain ⟨c, hc, hce⟩ := hp.image_ball.symm ▸ mem_image_of_mem e h0
  have hd1 : DifferentiableAt ℂ C.coord (e 0) := mdifferentiableAt_iff_differentiableAt.1
    ((C.mdifferentiableOn_coord _ (hce ▸ ⟨c, hc, rfl⟩)).mdifferentiableAt
      (C.isOpen_image.mem_nhds (hce ▸ ⟨c, hc, rfl⟩)))
  have hne : deriv C.coord (e 0) ≠ 0 := fun hz0 => by
    have hd2 : DifferentiableAt ℂ C.param c := mdifferentiableAt_iff_differentiableAt.1
      ((C.mdifferentiableOn_param c hc).mdifferentiableAt (isOpen_ball.mem_nhds hc))
    have hev : C.coord ∘ C.param =ᶠ[𝓝 c] id :=
      eventuallyEq_of_mem (isOpen_ball.mem_nhds hc) fun z hz =>
        C.coord_param z (ball_subset_closedBall hz)
    have := ((hce ▸ hd1.hasDerivAt : HasDerivAt C.coord (deriv C.coord (e 0)) (C.param c)).comp c
      hd2.hasDerivAt).unique ((hasDerivAt_id c).congr_of_eventuallyEq hev)
    rw [hz0, zero_mul] at this
    exact zero_ne_one this
  have hd : HasFDerivAt h (deriv C.coord (e 0) • L) 0 :=
    ((hd1.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp 0 hL).congr_fderiv
      (by ext v; simp [mul_comm])
  obtain ⟨ψ, hψ, hmono, hend⟩ := exists_increasing_boundary hp.continuousOn_coord hp.injOn_coord
    hp.mapsTo_sphere hhb (by simp) hd
    (by rw [clm_det_smul]; exact mul_pos (normSq_pos.2 hne) hdet)
  have hπ := Real.pi_pos
  have hm : ∀ t, -(π / 2) ≤ t → t ≤ 3 * π / 2 → t ∈ Icc (-(π / 2)) (3 * π / 2) :=
    fun t h1 h2 => ⟨h1, h2⟩
  have m0 := hm _ le_rfl (by linarith)
  have m1 := hm (π / 2) (by linarith) (by linarith)
  have m2 := hm π (by linarith) (by linarith)
  have m3 := hm _ (by linarith) (le_refl (3 * π / 2))
  have l01 := hmono m0 m1 (by linarith)
  have l12 := hmono m1 m2 (by linarith)
  have l23 := hmono m2 m3 (by linarith)
  have hsub : ∀ {s t : ℝ}, -(π / 2) ≤ s → t ≤ 3 * π / 2 →
      Icc s t ⊆ Icc (-(π / 2)) (3 * π / 2) := fun h1 h2 => Icc_subset_Icc h1 h2
  have himg : ∀ {s t : ℝ}, -(π / 2) ≤ s → s ≤ t → t ≤ 3 * π / 2 → ψ t < ψ s + 2 * π →
      C.param '' arc (ψ s) (ψ t) = e '' arc s t := by
    intro s t h1 hst h2 hlt
    rw [← image_arc_of_mono (hp.continuousOn_coord.mono sphere_subset_closedBall)
      (fun u hu => hψ u (hsub h1 h2 hu)) (hmono.monotoneOn.mono (hsub h1 h2)) hst hlt,
      image_image]
    exact image_congr fun z hz =>
      (hp.param_coord (mem_closedBall_zero_iff.2 (norm_of_mem_arc hz).le)).2
  have hpt : ∀ t ∈ Icc (-(π / 2)) (3 * π / 2), C.param (circlePoint (ψ t)) = e (circlePoint t) :=
    fun t ht => by
      rw [hψ t ht]
      exact (hp.param_coord (by simp [norm_circlePoint])).2
  have hfull := hp.image_closedBall
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, s0, s1, s2⟩ :=
    exists_isTriangleRegion C l01 l12 (by linarith)
      (by rw [hfull, hp.image_ball]; exact hint) (A := A) (B := B)
      (by rw [hfull, himg le_rfl (by linarith) m1.2 (by linarith)]; exact hA)
      (by rw [hfull, ← hend, himg m1.1 (by linarith) le_rfl (by linarith)]; exact hB)
  refine ⟨Φ, Ψ, hfull ▸ hR, ?_, ?_, ?_, fun z hz hre => ?_,
    fun z hz hre him => ?_, fun z hz hre him => ?_⟩
  · rw [v0, hpt _ m0]
    exact congrArg e exp_neg_pi_div_two_mul_I
  · rw [v1, hpt _ m1]
    refine congrArg e ?_
    simp [circlePoint, Complex.exp_pi_div_two_mul_I]
  · rw [v2, hpt _ m2]
    exact congrArg e Complex.exp_pi_mul_I
  · exact (himg le_rfl (by linarith) m1.2 (by linarith)).le (s0 z hz hre)
  · exact (himg m1.1 (by linarith) m2.2 (by linarith)).le (s1 z hz hre him)
  · have := s2 z hz hre him
    rw [← hend] at this
    exact (himg m2.1 (by linarith) le_rfl (by linarith)).le this

end FloerTheory

end
