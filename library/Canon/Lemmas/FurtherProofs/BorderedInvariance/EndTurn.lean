/-
Homeomorphisms of the surface of a bordered diagram that turn the ends of its arcs.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Matches
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.FurtherProofs.BorderedInvariance.TurnedDisc
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# Turning the ends of a diagram

The ends of the arcs at the puncture are turned to any other directions in the same order by a
homeomorphism of the surface that is smooth off the puncture, keeps the direction of the basepoint
and is the identity off a disc in the chart.

## Main definitions

* `FurtherProofs.BorderedInvariance.EndTurn`: the homeomorphisms.

## Main results

* `FurtherProofs.BorderedInvariance.nonempty_endTurn`: they exist.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric BorderedFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.BorderedInvariance

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A homeomorphism of the surface that turns the ends of the arcs to the directions `b`. -/
structure EndTurn (H : AnalyticBorderedDiagram Z) (b : Fin (4 * k) → ℝ) where
  /-- The homeomorphism. -/
  map : H.Surface ≃ₜ H.Surface
  /-- What it does to the directions. -/
  turn : ℝ → ℝ
  /-- It is smooth off the puncture. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ map {H.puncture}ᶜ
  /-- So is its inverse. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ map.symm {H.puncture}ᶜ
  /-- It preserves the orientation. -/
  positive : IsOrientationPreservingOn map {H.puncture}ᶜ
  /-- It is the identity off a disc of the chart. -/
  fixed : ∀ x ∉ H.endChart.symm '' closedBall 0 (3 / 4), map x = x
  /-- The directions are turned continuously. -/
  continuous_turn : Continuous turn
  /-- They keep their order. -/
  strictMono_turn : StrictMono turn
  /-- The direction of the basepoint is kept. -/
  turn_zero : turn 0 = 0
  /-- So is the full circle. -/
  turn_full : turn (-(2 * π)) = -(2 * π)
  /-- The ends go to the given directions. -/
  turn_angle : ∀ q, turn (H.angle q) = b q
  /-- Near the puncture only the directions change. -/
  map_polar : ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ α ∈ Icc (-(2 * π)) 0,
    map (H.endChart.symm (r * Complex.exp (α * Complex.I))) =
      H.endChart.symm (r * Complex.exp (turn α * Complex.I))

open scoped Classical in
/-- **The ends of a diagram are turned** to any directions in the same order. -/
theorem nonempty_endTurn (H : AnalyticBorderedDiagram Z) {b : Fin (4 * k) → ℝ}
    (hb : StrictAnti b) (hbI : ∀ q, b q ∈ Ioo (-(2 * π)) 0) : Nonempty (EndTurn H b) := by
  obtain ⟨χ, F, ⟨hχ, hχm, hχ0, hχ1, hχa⟩, ⟨hF, hFb, hFn, hFid⟩, hFs, hFpol⟩ :=
    exists_turnedDisc H.angle_spec.1 hb H.angle_spec.2 hbI
  obtain ⟨hp, hp0, htgt, hd, hd'⟩ := H.endChart_spec
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  set e := H.endChart
  set K := e.symm '' closedBall 0 (3 / 4) with hK
  have hKt : closedBall (0 : ℂ) (3 / 4) ⊆ e.target := htgt ▸ closedBall_subset_ball (by norm_num)
  have hKs : K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hKt hz)
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
  have hFt : ∀ z ∈ e.target, F z ∈ e.target := fun z hz => by
    rw [htgt, mem_ball_zero_iff] at hz ⊢
    rwa [hFn]
  set f : H.Surface → H.Surface := fun x => if x ∈ e.source then e.symm (F (e x)) else x with hf
  have hfs : ∀ x ∈ e.source, f x = e.symm (F (e x)) := fun x hx => if_pos hx
  have hfs' : ∀ x ∈ e.source, f x ∈ e.source := fun x hx => by
    rw [hfs x hx]
    exact e.map_target (hFt _ (e.map_source hx))
  have hfn : ∀ x ∉ e.source, f x = x := fun x hx => if_neg hx
  have hfix : ∀ x ∉ K, f x = x := fun x hx => by
    by_cases hs : x ∈ e.source
    · rw [hfs x hs, hFid, e.left_inv hs]
      by_contra h
      exact hx ⟨e x, mem_closedBall_zero_iff.2 (not_le.1 h).le, e.left_inv hs⟩
    · exact hfn x hs
  have hcase : ∀ x, (x ∈ e.source ∧ f =ᶠ[𝓝 x] e.symm ∘ F ∘ e) ∨ f =ᶠ[𝓝 x] id := fun x => by
    by_cases hs : x ∈ e.source
    · exact Or.inl ⟨hs, eventually_of_mem (e.open_source.mem_nhds hs) hfs⟩
    · exact Or.inr (eventually_of_mem (hKc.isOpen_compl.mem_nhds fun h => hs (hKs h)) hfix)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    rcases hcase x with ⟨hs, h⟩ | h
    · refine ContinuousAt.congr ?_ h.symm
      exact ContinuousAt.comp (g := e.symm) (e.continuousAt_symm (hFt _ (e.map_source hs)))
        (hF.continuousAt.comp' (e.continuousAt hs))
    · exact continuousAt_id.congr h.symm
  have hfi : Injective f := fun x y h => by
    by_cases hx : x ∈ e.source <;> by_cases hy : y ∈ e.source
    · rw [hfs x hx, hfs y hy] at h
      exact e.injOn hx hy (hFb.1 (e.symm.injOn (hFt _ (e.map_source hx))
        (hFt _ (e.map_source hy)) h))
    · exact absurd (hfn y hy ▸ h ▸ hfs' x hx) hy
    · exact absurd (hfn x hx ▸ h.symm ▸ hfs' y hy) hx
    · rwa [hfn x hx, hfn y hy] at h
  have hfz : ∀ z ∈ e.target, f (e.symm z) = e.symm (F z) := fun z hz => by
    rw [hfs _ (e.map_target hz), e.right_inv hz]
  have hfsurj : Surjective f := fun x => by
    by_cases hx : x ∈ e.source
    · obtain ⟨z, hz⟩ := hFb.2 (e x)
      have hzt : z ∈ e.target := by
        have h := e.map_source hx
        rw [htgt, mem_ball_zero_iff] at h ⊢
        rwa [← hFn, hz]
      exact ⟨e.symm z, by rw [hfz z hzt, hz, e.left_inv hx]⟩
    · exact ⟨x, hfn x hx⟩
  -- off the puncture the map is smooth and keeps the orientation
  have he : e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) := ⟨hd, hd'⟩
  have hes := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e.open_source hd
  have het := StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e.open_target hd'
  have hsmooth : ∀ x ≠ H.puncture, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := fun x hx => by
    rcases hcase x with ⟨hs, h⟩ | h
    · have hz : e x ≠ 0 := fun h0 => hx (e.injOn hs hp (h0.trans hp0.symm))
      have ht := hFt _ (e.map_source hs)
      have h1 := hes.contMDiffAt (e.open_source.mem_nhds hs)
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F (e x) := (hFs _ hz).1.contMDiffAt
      have h3 := het.contMDiffAt (e.open_target.mem_nhds ht)
      have h12 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F ∘ e) x := h2.comp x h1
      refine ⟨(ContMDiffAt.comp x (g := e.symm) h3 h12).congr_of_eventuallyEq h, ?_⟩
      rw [h.mfderiv_eq]
      refine BP.det_mfderiv_comp_pos (f := F ∘ e) (g := e.symm) (h12.mdifferentiableAt (by simp))
        (h3.mdifferentiableAt (by simp)) (BP.det_mfderiv_comp_pos (f := e) (g := F)
          (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)) ?_ ?_) ?_
      · exact BP.det_mfderiv_pos_of_complex (he.mdifferentiableAt hs) (he.mfderiv_injective hs)
      · exact (hFs _ hz).2.trans_eq (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).symm
      · exact BP.det_mfderiv_pos_of_complex (he.mdifferentiableAt_symm ht)
          (he.symm.mfderiv_injective ht)
    · refine ⟨contMDiffAt_id.congr_of_eventuallyEq h, ?_⟩
      rw [h.mfderiv_eq, mfderiv_id]
      exact (zero_lt_one (α := ℝ)).trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm
  let φ : H.Surface ≃ₜ H.Surface :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hfi, hfsurj⟩) hfc
  have hφp : f H.puncture = H.puncture := by
    rw [hfs _ hp, hp0, norm_eq_zero.1 ((hFn 0).trans norm_zero), ← hp0, e.left_inv hp]
  refine ⟨⟨φ, χ, fun x hx => (hsmooth x hx).1.contMDiffWithinAt, fun y hy => ?_,
    fun x hx => (hsmooth x hx).2, hfix, hχ, hχm, hχ0, hχ1, hχa, fun r hr α hα => ?_⟩⟩
  · have : Nonempty H.Surface := ⟨y⟩
    obtain ⟨d, hds, hdf, hdd, -⟩ := exists_openPartialHomeomorph_of_det_pos
      (isOpen_compl_singleton (x := H.puncture))
      (fun x hx => (hsmooth x hx).1.contMDiffWithinAt) hfi.injOn fun x hx => (hsmooth x hx).2
    have hyd : ∀ y ≠ H.puncture, y ∈ d.target := fun y hy => by
      obtain ⟨x, rfl⟩ := hfsurj y
      rw [← hdf]
      exact d.map_source (hds ▸ fun h => hy ((congrArg f h).trans hφp))
    refine (hdd.mono fun y hy => hyd y hy).congr (fun y hy => ?_) y hy
    refine φ.injective ((φ.apply_symm_apply y).trans ?_)
    exact (d.right_inv (hyd y hy)).symm.trans (congrFun hdf _)
  · have hn : (r : ℂ) * Complex.exp (α * Complex.I) ∈ e.target := by
      rw [htgt, mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.1]
      linarith [hr.2]
    exact (hfz _ hn).trans (congrArg e.symm (hFpol r hr α hα))

end FurtherProofs.BorderedInvariance

end
