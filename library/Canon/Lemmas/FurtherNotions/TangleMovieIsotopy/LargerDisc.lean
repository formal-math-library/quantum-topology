/-
Slightly larger discs around the same crossings.
-/
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Can
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Slightly larger discs around the same crossings

A disc around some crossings of two diagrams lies in the interior of a larger disc around the same
crossings, as a disc is compact and the crossings are finitely many.  By Sard's theorem the strands
of a link cross the rim of such a disc.

## Main results

* `FurtherNotions.exists_regular_value`: common regular values of functions on the line.
* `FurtherNotions.exists_larger_disc`: the larger disc.
-/

open Knot Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace FurtherNotions

/-- Sard's theorem for finitely many functions on the line: every interval has a common regular
value. -/
theorem exists_regular_value {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    {a b : ℝ} (hab : a < b) : ∃ c ∈ Ioo a b, ∀ i s, f i s = c → deriv (f i) s ≠ 0 := by
  have h0 : volume (⋃ i, f i '' {s | deriv (f i) s = 0}) = 0 := by
    refine measure_iUnion_null fun i => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun s _ => (hf i s).hasDerivAt.hasFDerivAt.hasFDerivWithinAt) fun s hs => ?_
    replace hs : deriv (f i) s = 0 := hs
    simp [hs, ContinuousLinearMap.det]
  by_contra! h
  refine (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne' (Real.volume_Ioo (a := a) (b := b) ▸
    measure_mono_null (fun c hc => ?_) h0)
  obtain ⟨i, s, hs, hd⟩ := h c hc
  exact mem_iUnion.2 ⟨i, s, hd, hs⟩

/-- At a regular point a function on the line crosses its value. -/
theorem exists_sign_of_deriv_ne_zero {f : ℝ → ℝ} {s : ℝ} (h : deriv f s ≠ 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ r in 𝓝[>] 0, f (s + σ * r) < f s ∧ f s < f (s - σ * r) := by
  have key : ∀ (f : ℝ → ℝ) (σ : ℝ), σ * deriv f s < 0 → ∀ᶠ r in 𝓝[>] 0, f (s + σ * r) < f s := by
    intro f σ hσ
    have h1 : HasDerivAt (fun r => s + σ * r) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add s
    have h2 := (differentiableAt_of_deriv_ne_zero (right_ne_zero_of_mul hσ.ne)).hasDerivAt
    have h3 : HasDerivAt (fun r => f (s + σ * r)) (deriv f s * σ) 0 :=
      HasDerivAt.comp (0 : ℝ) (by simpa using h2) h1
    have h4 := (hasDerivAt_iff_tendsto_slope.1 h3).eventually (gt_mem_nhds (mul_comm σ _ ▸ hσ))
    filter_upwards [h4.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin]
      with r hr (hr0 : 0 < r)
    rw [slope_def_field, div_lt_iff₀ (by simpa)] at hr
    simpa using hr
  have h1 : ∀ σ : ℝ, σ * deriv f s < 0 →
      ∀ᶠ r in 𝓝[>] 0, f (s + σ * r) < f s ∧ f s < f (s - σ * r) :=
    fun σ hσ => (key f σ hσ).and (by
      simpa [sub_eq_add_neg] using key (-f) (-σ) (by simpa [deriv.neg'] using hσ))
  rcases h.lt_or_gt with h | h
  · exact ⟨1, .inl rfl, h1 1 (by linarith)⟩
  · exact ⟨-1, .inr rfl, h1 (-1) (by linarith)⟩

/-- **A larger disc around the same crossings** of two diagrams.  The strands of a link cross its
rim. -/
theorem exists_larger_disc {X Y : BarNatan.OrientedTangleDiagram []} {F₀ : Frame X.toCode}
    {F₁ : Frame Y.toCode} {P : Set (Fin X.numCrossings)} {Q : Set (Fin Y.numCrossings)}
    {D : Set (EuclideanSpace ℝ (Fin 2))} (h₀ : IsDiscAround F₀ P D) (h₁ : IsDiscAround F₁ Q D)
    {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ D', D ⊆ interior D' ∧ IsDiscAround F₀ P D' ∧ IsDiscAround F₁ Q D' ∧ CrossesRim D' L := by
  obtain ⟨⟨g, rfl⟩, hP⟩ := h₀
  have hmem : ∀ (A : Set (EuclideanSpace ℝ (Fin 2))) p, p ∈ g '' A ↔ g.symm p ∈ A := fun A p =>
    ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ (g.symm_apply_apply q).symm ▸ hq,
      fun h => ⟨_, h, g.apply_symm_apply p⟩⟩
  -- all slightly larger radii have the same crossings
  let z : Fin X.numCrossings ⊕ Fin Y.numCrossings → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim (fun c => F₀.dartPoint (c, 0)) fun c => F₁.dartPoint (c, 0)
  have hz : ∀ᶠ r in 𝓝[>] (1 : ℝ), ∀ i, ‖g.symm (z i)‖ ≤ r → ‖g.symm (z i)‖ ≤ 1 := by
    refine eventually_all.2 fun i => ?_
    rcases le_or_gt ‖g.symm (z i)‖ 1 with h | h
    · exact .of_forall fun _ _ => h
    · filter_upwards [Ioo_mem_nhdsGT h] with r hr h' using absurd h' hr.2.not_ge
  obtain ⟨R, hR : 1 < R, hRz⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hz
  -- one of them is regular for the distances of the strands
  let f : Fin n → ℝ → ℝ := fun i s => ‖g.symm (Diagram.vertProj (L i s))‖ ^ 2
  have hf : ∀ i, Differentiable ℝ (f i) := fun i => ((g.symm.contMDiff.contDiff.comp
    (Diagram.contDiff_vertProj.comp (L.contDiff i))).norm_sq ℝ).differentiable (by simp)
  obtain ⟨c, ⟨hc1, hcR⟩, hc⟩ := exists_regular_value hf (one_lt_pow₀ hR two_ne_zero)
  let r := √c
  have hr : r ^ 2 = c := Real.sq_sqrt (by linarith)
  have hr1 : 1 < r := Real.lt_sqrt_of_sq_lt (by simpa)
  have hrR : r < R := Real.sqrt_lt' (by linarith) |>.2 hcR
  have hr0 : r ≠ 0 := by positivity
  let s : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 r hr0)
  have hs : (s.toDiffeomorph.trans g) '' closedBall 0 1 = g '' closedBall 0 r := by
    have h : s '' closedBall 0 1 = closedBall 0 r := by
      have h1 := _root_.smul_closedBall r (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one
      rwa [smul_zero, mul_one, Real.norm_of_nonneg (by positivity)] at h1
    rw [← h, image_image]
    rfl
  have hi : interior (g '' closedBall 0 r) = g '' ball 0 r := by
    rw [← interior_closedBall _ hr0]
    exact (g.toHomeomorph.image_interior _).symm
  have hfr : frontier (g '' closedBall 0 r) = g '' sphere 0 r := by
    rw [← frontier_closedBall _ hr0]
    exact (g.toHomeomorph.image_frontier _).symm
  have hdisc : ∀ i, z i ∈ g '' closedBall 0 r ↔ z i ∈ g '' closedBall 0 1 := fun i => by
    rw [hmem, hmem, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    exact ⟨hRz ⟨hr1, hrR⟩ i, fun h => h.trans hr1.le⟩
  refine ⟨g '' closedBall 0 r, hi ▸ image_mono (closedBall_subset_ball hr1),
    ⟨⟨_, hs⟩, fun c => (hdisc (.inl c)).trans (hP c)⟩,
    ⟨⟨_, hs⟩, fun c => (hdisc (.inr c)).trans (h₁.2 c)⟩, fun i s hs => ?_⟩
  have hs' : f i s = c := by
    have h1 : g.symm (Diagram.vertProj (L i s)) ∈ sphere 0 r := (hmem _ _).1 (hfr ▸ hs)
    rw [← hr, ← mem_sphere_zero_iff_norm.1 h1]
  obtain ⟨σ, hσ, h⟩ := exists_sign_of_deriv_ne_zero (hc i s hs')
  refine ⟨σ, hσ, h.mono fun u hu => ?_⟩
  rw [hs', ← hr] at hu
  refine ⟨hi ▸ (hmem _ _).2 (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 (by positivity) hu.1)),
    fun h => ?_⟩
  have h1 := mem_closedBall_zero_iff.1 ((hmem _ _).1 h)
  exact h1.not_gt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hu.2)

end FurtherNotions
