/-
The trace of a slice knot inside the trace of the unknot.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Concordance.PushedHandle
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The trace of a slice knot in the trace of the unknot

For a slice knot with framing `n` the interior of the trace embeds as an open subset of the
interior of the `n`-trace of the unknot, preserving orientation.  The 0-handle is shrunk by a
factor `s` and the handle is pushed along a concordance to the unknot; at depth more than `1/4`
the embedding keeps the second coordinate of the handle charts.

## Main results

* `Kirby.ExoticTrace.Straightening.exists_interiorEmbedding`: the embedding.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace

open Lasagna

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin 1 → ℂ × ℂ → W}

/-- A map of finite-dimensional spaces with bijective differential is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_bijective_fderiv_of_contDiffAt {E E' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {f : E → E'} {U : Set E} (hU : IsOpen U)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) {x : E} (hx : x ∈ U) (hb : Bijective (fderiv ℝ f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [hU.mem_nhds hx] with y hy using (hf y hy).contMDiffAt
  · rw [mfderiv_eq_fderiv]
    exact hb

omit [T2Space W] in
/-- A point of the radial part of a handle chart lies in the open 0-handle. -/
theorem chart_eq_ball (H : HandleChart o g η T) {q : ℂ × ℂ} (h1 : 1 ≤ ‖q.1‖)
    (hq : q ∈ handleDomain) :
    ∃ p, ‖p‖ = 2 - ‖q.1‖ ∧ H 0 q = g p ∧
      p = (2 - ‖q.1‖) • (T 0 (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4)) := by
  refine ⟨_, ?_, H.eq_radial' 0 q.1 q.2 h1 (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2),
    rfl⟩
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (sub_nonneg.2 (mem_ball_zero_iff.1 hq.1).le)]

omit [T2Space W] in
/-- An interior point lies in the open 0-handle or over the closed unit disc of the chart. -/
theorem exists_ball_or_chart (H : HandleChart o g η T) {x : W}
    (hx : (𝓡∂ 4).IsInteriorPoint x) :
    (∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1, g p = x) ∨
      ∃ q ∈ handleDomain, ‖q.1‖ ≤ 1 ∧ H 0 q = x := by
  rcases H.exists_of_isInteriorPoint' x hx with h | ⟨i, q, hq, rfl⟩
  · exact Or.inl h
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rcases le_or_gt ‖q.1‖ 1 with h | h
  · exact Or.inr ⟨q, hq, h, rfl⟩
  · obtain ⟨p, hp, he, -⟩ := chart_eq_ball H h.le hq
    exact Or.inl ⟨p, mem_ball_zero_iff.2 (by rw [hp]; linarith), he.symm⟩

omit [T2Space W] in
/-- **The trace of a slice knot embeds in the trace of the unknot.**  The map shrinks the
0-handle, is `toBall` on the handle at depth less than `1` and keeps the second coordinate at
depth more than `1/4`. -/
theorem Straightening.exists_interiorEmbedding {n : ℤ} (P : Straightening T n)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (h : IsHandleMaps o T g η)
    (H : HandleChart o g η T) (W' : Type) [TopologicalSpace W'] [T2Space W']
    [ChartedSpace (EuclideanHalfSpace 4) W'] [IsManifold (𝓡∂ 4) ∞ W']
    (o' : Manifold.Orientation (𝓡∂ 4) W') (g' : EuclideanSpace ℝ (Fin 4) → W')
    (η' : Fin 1 → ℂ × ℂ → W')
    (h' : IsHandleMaps o' ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne') g' η')
    (H' : HandleChart o' g' η' ((Knot.SphereTube.tube n).scale P.width P.width_pos.ne')) :
    ∃ f : W → W', InjOn f {x | (𝓡∂ 4).IsInteriorPoint x} ∧
      (∀ x, (𝓡∂ 4).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧
        (𝓡∂ 4).IsInteriorPoint (f x) ∧ o.PreservesAt o' f x) ∧
      (∀ p, ‖p‖ < 1 → f (g p) = g' (P.scale • p)) ∧
      (∀ q ∈ handleDomain, depth P.scale ‖q.1‖ < 1 → f (H 0 q) = g' (P.toBall q)) ∧
      ∀ q ∈ handleDomain, 1 / 4 < depth P.scale ‖q.1‖ →
        f (H 0 q) = H' 0 ((core P.scale P.width q).1, q.2) := by
  classical
  obtain ⟨A, B, G, hA, hB, hGe, hAo, hBo, hcov, hF, hFi, hG, hGi, hfit, hsep, hout⟩ :=
    P.exists_pushedHandle hT
  set s := P.scale
  have hs : 0 < s := P.scale_pos
  have hs1 : s < 1 := P.scale_lt_one
  set F := P.toBall
  set D := ball (0 : EuclideanSpace ℝ (Fin 4)) 1
  let f : W → W' := fun x =>
    if x ∈ g '' D then g' (s • invFunOn g D x)
    else if x ∈ H 0 '' (A ∩ handleDomain) then g' (F (invFunOn (H 0) handleDomain x))
    else H' 0 (G (invFunOn (H 0) handleDomain x))
  have hgi : InjOn g D := h.injOn_ball.mono ball_subset_closedBall
  have hHi : InjOn (H 0) handleDomain := fun q hq q' hq' e => (H.injective' 0 0 q hq q' hq' e).2
  have hgi' : InjOn g' D := h'.injOn_ball.mono ball_subset_closedBall
  have hsD : ∀ p ∈ D, s • p ∈ D := fun p hp => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_lt_one_of_nonneg_of_lt_one_left hs.le hs1 (mem_ball_zero_iff.1 hp).le
  have hball : ∀ p ∈ D, f (g p) = g' (s • p) := fun p hp => by
    simp only [f, if_pos (mem_image_of_mem g hp), hgi.leftInvOn_invFunOn hp]
  -- in the ball the point of a chart is given by the radial product
  have hmeet : ∀ q ∈ handleDomain, ∀ p ∈ D, g p = H 0 q →
      1 < ‖q.1‖ ∧ p = (2 - ‖q.1‖) • (T 0 (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4)) := by
    intro q hq p hp e
    rcases le_or_gt ‖q.1‖ 1 with h1 | h1
    · exact absurd ⟨p, hp, e⟩ (H.notMem_ball' 0 q.1 q.2 h1 (mem_ball_zero_iff.1 hq.2))
    · obtain ⟨p', hp', he, hpe⟩ := chart_eq_ball H h1.le hq
      exact ⟨h1, hpe ▸ hgi hp (mem_ball_zero_iff.2 (by rw [hp']; linarith)) (e.trans he)⟩
  have hfA : ∀ q ∈ A ∩ handleDomain, f (H 0 q) = g' (F q) := by
    intro q hq
    by_cases hb : H 0 q ∈ g '' D
    · obtain ⟨p, hp, e⟩ := hb
      obtain ⟨h1, rfl⟩ := hmeet q hq.2 p hp e
      rw [← e, hball _ hp, (hout q.1 q.2 h1.le (mem_ball_zero_iff.1 hq.2.1)
        (mem_ball_zero_iff.1 hq.2.2)).2.2]
    · simp only [f, if_neg hb, if_pos (mem_image_of_mem (H 0) hq),
        hHi.leftInvOn_invFunOn hq.2]
  have hfB : ∀ q ∈ B ∩ handleDomain, f (H 0 q) = H' 0 (G q) := by
    intro q hq
    obtain ⟨-, -, hGD, hq1, -⟩ := hG q hq
    have hb : H 0 q ∉ g '' D := fun ⟨p, hp, e⟩ => (hmeet q hq.2 p hp e).1.not_ge hq1.le
    by_cases ha : H 0 q ∈ H 0 '' (A ∩ handleDomain)
    · obtain ⟨q', hq', e⟩ := ha
      obtain rfl : q' = q := hHi hq'.2 hq.2 e
      obtain ⟨h1, h2⟩ := hfit q' ⟨⟨hq'.1, hq.1⟩, hq.2⟩
      rw [hfA q' hq', h2]
      exact (H'.eq_radial' 0 (G q').1 (G q').2 h1.le (mem_ball_zero_iff.1 hGD.1)
        (mem_ball_zero_iff.1 hGD.2)).symm
    · simp only [f, if_neg hb, if_neg ha, hHi.leftInvOn_invFunOn hq.2]
  have hDo : IsOpen (handleDomain : Set (ℂ × ℂ)) := isOpen_ball.prod isOpen_ball
  -- local diffeomorphism
  have hloc : ∀ x, (𝓡∂ 4).IsInteriorPoint x →
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x := by
    intro x hx
    rcases exists_ball_or_chart H hx with ⟨p, hp, rfl⟩ | ⟨q, hq, -, rfl⟩
    · have hS : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (fun v => s • v) p :=
        isLocalDiffeomorphAt_of_bijective_fderiv_of_contDiffAt isOpen_univ
          (fun v _ => (contDiff_id.const_smul s).contDiffAt) (mem_univ p) (by
            rw [((hasFDerivAt_id p).fun_const_smul s).fderiv]
            exact ⟨smul_right_injective _ hs.ne', fun y => ⟨s⁻¹ • y, by simp [hs.ne']⟩⟩)
      refine Manifold.isLocalDiffeomorphAt_of_comp_right
        (h.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp))
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp (hf := hS)
            (hg := h'.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 (hsD p hp)))) ?_)
      filter_upwards [isOpen_ball.mem_nhds hp] with v hv using (hball v hv).symm
    · refine Manifold.isLocalDiffeomorphAt_of_comp_right (H.isLocalDiffeomorphAt' 0 q hq) ?_
      rcases hcov hq with hqA | hqB
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_of_bijective_fderiv_of_contDiffAt
              (hAo.inter hDo) (fun y hy => (hF y hy).1) ⟨hqA, hq⟩ (hF q ⟨hqA, hq⟩).2.1)
            (hg := h'.isLocalDiffeomorphAt_ball (hF q ⟨hqA, hq⟩).2.2.1)) ?_
        filter_upwards [(hAo.inter hDo).mem_nhds ⟨hqA, hq⟩] with y hy using (hfA y hy).symm
      · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_of_bijective_fderiv_of_contDiffAt
              (hBo.inter hDo) (fun y hy => (hG y hy).1) ⟨hqB, hq⟩ (hG q ⟨hqB, hq⟩).2.1)
            (hg := H'.isLocalDiffeomorphAt' 0 _ (hG q ⟨hqB, hq⟩).2.2.1)) ?_
        filter_upwards [(hBo.inter hDo).mem_nhds ⟨hqB, hq⟩] with y hy using (hfB y hy).symm
  have hint : ∀ x, (𝓡∂ 4).IsInteriorPoint x → (𝓡∂ 4).IsInteriorPoint (f x) := by
    intro x hx
    exact (((hloc x hx).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      ((hloc x hx).mfderivToContinuousLinearEquiv (by simp)).surjective hx)
  -- orientation
  have hor : ∀ x, (𝓡∂ 4).IsInteriorPoint x → o.PreservesAt o' f x := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ D := mem_ball_self one_pos
    have hg0 := h.isLocalDiffeomorphAt_ball (p := 0) (by simp)
    have hpre : o.PreservesAt o' f (g 0) := by
      have hS : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) => s • v)
          (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) 0 :=
        (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 4))).fun_const_smul s
      have hdet : 0 < (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 4) => s • v) 0).det := by
        rw [hS.fderiv]
        simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          LinearMap.det_smul, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
        positivity
      obtain ⟨φ, -, -, -, -, hg⟩ := h
      obtain ⟨φ', -, -, -, -, hg'⟩ := h'
      refine Manifold.Orientation.PreservesAt.of_comp_right (hg 0 h0) ?_
        ((hloc _ (hg0.isInteriorPoint_iff (by simp) |>.1
          BoundarylessManifold.isInteriorPoint)).mdifferentiableAt (by simp))
        (hg0.mdifferentiableAt (by simp))
      refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        (Manifold.Orientation.PreservesAt.comp (g := g') (f := fun v => s • v)
          (hg' _ (hsD 0 h0)) (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet) ?_
          hS.differentiableAt.mdifferentiableAt) ?_
      · obtain ⟨A', hA', -⟩ := hg' _ (hsD 0 h0)
        exact mdifferentiableAt_of_mfderiv_injective fun v w e =>
          A'.injective ((hA' v).trans (e.trans (hA' w).symm))
      · filter_upwards [isOpen_ball.mem_nhds h0] with v hv using (hball v hv).symm
    intro x hx
    -- the interior is connected
    have hconn : IsPreconnected (g '' D ∪ H 0 '' handleDomain) := by
      refine IsPreconnected.union' ⟨g ((1 / 2 : ℝ) • (T 0 (Complex.arg (3 / 2 : ℂ), 0) :
        EuclideanSpace ℝ (Fin 4))), mem_image_of_mem g ?_, ((3 / 2 : ℂ), 0), ?_, ?_⟩
        ((convex_ball _ _).isPreconnected.image _
          (h.continuousOn_ball.mono ball_subset_closedBall))
        (((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) 1)).isPreconnected.image _
          fun q hq => (H.isLocalDiffeomorphAt' 0 q hq).contMDiffAt.continuousAt.continuousWithinAt)
      · rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere]
        norm_num
      · exact ⟨mem_ball_zero_iff.2 (by norm_num), mem_ball_self one_pos⟩
      · rw [H.eq_radial' 0 _ _ (by norm_num) (by norm_num) (by simp)]
        norm_num
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := (∞ : WithTop ℕ∞)) (by simp) hconn (fun y hy => hloc y ?_)
      (Or.inl (mem_image_of_mem g h0)) hpre ?_
    · rcases hy with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ((h.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)).isInteriorPoint_iff
          (by simp)).1 BoundarylessManifold.isInteriorPoint
      · exact H.isInteriorPoint' 0 q hq
    · rcases exists_ball_or_chart H hx with ⟨p, hp, rfl⟩ | ⟨q, hq, -, rfl⟩
      · exact Or.inl (mem_image_of_mem g hp)
      · exact Or.inr (mem_image_of_mem _ hq)
  -- injectivity
  have hne : ∀ p ∈ D, ∀ q ∈ handleDomain, ‖q.1‖ ≤ 1 → f (g p) ≠ f (H 0 q) := by
    intro p hp q hq hq1 e
    have hsp : ‖s • p‖ < s := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_lt_of_lt_one_right hs (mem_ball_zero_iff.1 hp)
    rw [hball p hp] at e
    rcases hcov hq with hA | hB
    · obtain ⟨-, -, h2, h3⟩ := hF q ⟨hA, hq⟩
      rw [hfA q ⟨hA, hq⟩] at e
      rw [hgi' (hsD p hp) (mem_ball_zero_iff.2 h2) e] at hsp
      linarith [h3 hq1]
    · obtain ⟨-, -, hGD, -, h5⟩ := hG q ⟨hB, hq⟩
      rw [hfB q ⟨hB, hq⟩] at e
      rcases le_or_gt ‖(G q).1‖ 1 with h1 | h1
      · exact H'.notMem_ball' 0 (G q).1 (G q).2 h1 (mem_ball_zero_iff.1 hGD.2)
          ⟨_, hsD p hp, e⟩
      · obtain ⟨u, hu, he, -⟩ := chart_eq_ball H' h1.le hGD
        rw [hgi' (hsD p hp) (mem_ball_zero_iff.2 (by rw [hu]; linarith)) (e.trans he), hu] at hsp
        linarith [h5 h1]
  have hAB : ∀ q ∈ A ∩ handleDomain, ∀ q' ∈ B ∩ handleDomain, f (H 0 q) = f (H 0 q') → q ∈ B := by
    intro q hq q' hq' e
    obtain ⟨-, -, hGD, -, -⟩ := hG q' hq'
    rw [hfA q hq, hfB q' hq'] at e
    have hFD : F q ∈ D := mem_ball_zero_iff.2 (hF q hq).2.2.1
    rcases le_or_gt ‖(G q').1‖ 1 with h1 | h1
    · exact absurd ⟨_, hFD, e⟩
        (H'.notMem_ball' 0 (G q').1 (G q').2 h1 (mem_ball_zero_iff.1 hGD.2))
    · obtain ⟨u, hu, he, hue⟩ := chart_eq_ball H' h1.le hGD
      exact hsep q hq q' hq'
        (hue ▸ hgi' hFD (mem_ball_zero_iff.2 (by rw [hu]; linarith)) (e.trans he))
  refine ⟨f, ?_, fun x hx => ⟨hloc x hx, hint x hx, hor x hx⟩,
    fun p hp => hball p (mem_ball_zero_iff.2 hp),
    fun q hq hd => hfA q ⟨hA ▸ hd, hq⟩, fun q hq hd => hGe q ▸ hfB q ⟨hB ▸ hd, hq⟩⟩
  · intro x hx y hy e
    rcases exists_ball_or_chart H hx with ⟨p, hp, rfl⟩ | ⟨q, hq, hq1, rfl⟩ <;>
      rcases exists_ball_or_chart H hy with ⟨p', hp', rfl⟩ | ⟨q', hq', hq1', rfl⟩
    · rw [hball p hp, hball p' hp'] at e
      rw [smul_right_injective _ hs.ne' (hgi' (hsD p hp) (hsD p' hp') e)]
    · exact absurd e (hne p hp q' hq' hq1')
    · exact absurd e.symm (hne p' hp' q hq hq1)
    · congr 1
      have hB : ∀ {a a'}, a ∈ B ∩ handleDomain → a' ∈ B ∩ handleDomain →
          f (H 0 a) = f (H 0 a') → a = a' := fun {a a'} ha ha' e => by
        rw [hfB a ha, hfB a' ha'] at e
        exact hGi ha ha'
          (H'.injective' 0 0 _ (hG a ha).2.2.1 _ (hG a' ha').2.2.1 e).2
      by_cases hqB : q ∈ B <;> by_cases hqB' : q' ∈ B
      · exact hB ⟨hqB, hq⟩ ⟨hqB', hq'⟩ e
      · have hA' : q' ∈ A := (hcov hq').resolve_right hqB'
        exact absurd (hAB q' ⟨hA', hq'⟩ q ⟨hqB, hq⟩ e.symm) hqB'
      · have hA : q ∈ A := (hcov hq).resolve_right hqB
        exact absurd (hAB q ⟨hA, hq⟩ q' ⟨hqB', hq'⟩ e) hqB
      · have hA : q ∈ A := (hcov hq).resolve_right hqB
        have hA' : q' ∈ A := (hcov hq').resolve_right hqB'
        rw [hfA q ⟨hA, hq⟩, hfA q' ⟨hA', hq'⟩] at e
        exact hFi ⟨hA, hq⟩ ⟨hA', hq'⟩ (hgi' (mem_ball_zero_iff.2 (hF q ⟨hA, hq⟩).2.2.1)
          (mem_ball_zero_iff.2 (hF q' ⟨hA', hq'⟩).2.2.1) e)

end Kirby.ExoticTrace

end
