/-
A turn in a disc at the puncture is one move of systems.
-/
import Canon.Lemmas.BorderedFloer.Gluing.ArcBody
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Charts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.SystemMoves
import Canon.Lemmas.FloerAnalysis.MOV.MoveSymm
import Canon.Lemmas.Manifold.RadialPush

/-!
# Turns as moves

A turn supported in a disc at the puncture is isotopic, by an isotopy fixing a neighbourhood of
the puncture, to turns supported in every smaller disc.  So the system that it carries a system to
is one move away from that system.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isTurnIsotopic_of_turn`: the turned system.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BorderedFloer FloerAnalysis FloerTheory.BorderedMoves HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The chart at the puncture is a disc. -/
theorem isBallChart_endChart : IsBallChart H.endChart.symm 1 := by
  have hsm : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := SmoothEmbedding.isManifold_real H.Surface
  obtain ⟨-, -, ht, -, -⟩ := H.endChart_spec
  obtain ⟨h1, h2⟩ := BorderedFloer.Gluing.contMDiffOn_endChart H
  refine ⟨ht ▸ h2, ht ▸ H.endChart.symm.injOn, fun z hz => ?_⟩
  rw [← ht] at hz
  have he : (H.endChart ∘ H.endChart.symm) =ᶠ[𝓝 z] id :=
    mem_of_superset (H.endChart.open_target.mem_nhds hz) fun y hy => H.endChart.right_inv hy
  have hd := mfderiv_comp z
    ((h1.contMDiffAt (H.endChart.open_source.mem_nhds (H.endChart.map_target hz))).mdifferentiableAt
      (by simp))
    ((h2.contMDiffAt (H.endChart.open_target.mem_nhds hz)).mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_id] at hd
  intro v w hvw
  have hv := congrArg (fun T : ℂ →L[ℝ] ℂ => T v) hd
  have hw := congrArg (fun T : ℂ →L[ℝ] ℂ => T w) hd
  exact hv.trans ((congrArg _ hvw).trans hw.symm)

/-- A supported family of the unit disc carries a given smaller disc into any one about the
centre and fixes a disc about it. -/
theorem exists_contraction {R r : ℝ} (hR : R < 1) (hr : 0 < r) :
    ∃ b > 0, ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily (ball 0 1) Θ ∧
      (∀ t, ∀ z ∈ ball (0 : ℂ) b, Θ t z = z) ∧ MapsTo (Θ 1) (closedBall 0 R) (ball 0 r) := by
  obtain ⟨R₁, hR₁, hR₁1⟩ : ∃ R₁ : ℝ, max R 0 < R₁ ∧ R₁ < 1 :=
    exists_between (max_lt hR one_pos)
  have hR₁0 : 0 < R₁ := (le_max_right _ _).trans_lt hR₁
  set c := min (r / R₁) (1 / 2)
  have hc : 0 < c := lt_min (div_pos hr hR₁0) one_half_pos
  have hg : ∀ z : ℂ, gauge (closedBall (0 : ℂ) R₁) z = ‖z‖ / R₁ := gauge_closedBall hR₁0.le
  obtain ⟨T, hT, hTN⟩ := Manifold.exists_supportedFamily_radialPush
    (isCompact_closedBall (0 : ℂ) R₁) (convex_closedBall _ _)
    (mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds 0 hR₁0))
    (N := {z : ℂ | max R 0 < ‖z‖}) (isOpen_lt continuous_const continuous_norm)
    (fun z hz => by
      rw [frontier_closedBall (0 : ℂ) hR₁0.ne', mem_sphere_zero_iff_norm] at hz
      show max R 0 < ‖z‖
      rw [hz]; exact hR₁)
    (P := {z ∈ closedBall (0 : ℂ) R₁ | c ≤ gauge (closedBall 0 R₁) z})
    (sep_subset _ _) (b := c / 2) (c := c) (half_pos hc).le
    (by linarith [min_le_right (r / R₁) (1 / 2)]) (half_lt_self hc) fun z hz => hz.2
  have hsub : interior (closedBall (0 : ℂ) R₁) ∩ {z | c / 2 < gauge (closedBall 0 R₁) z} ⊆
      ball 0 1 := fun z hz => closedBall_subset_ball hR₁1 (interior_subset hz.1)
  obtain ⟨T', hT', hinv⟩ := hT.exists_inverse
  refine ⟨c / 2 * R₁, mul_pos (half_pos hc) hR₁0, T', hT'.mono hsub, fun t z hz =>
    hT'.eq_of_notMem t fun h => ?_, fun z hz => ?_⟩
  · have := h.2
    rw [mem_ofPred_eq, hg, lt_div_iff₀ hR₁0] at this
    linarith [mem_ball_zero_iff.1 hz]
  · rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    by_contra hge
    have hin : T' 1 z ∈ closedBall (0 : ℂ) R₁ := by
      by_contra h
      have := hT.eq_of_notMem 1 fun h' => h (interior_subset h'.1)
      rw [(hinv 1 z).2] at this
      exact h (this ▸ mem_closedBall_zero_iff.2 (hz.trans ((le_max_left R 0).trans hR₁.le)))
    have hP : T' 1 z ∈ {z ∈ closedBall (0 : ℂ) R₁ | c ≤ gauge (closedBall 0 R₁) z} := by
      refine ⟨hin, ?_⟩
      rw [hg, le_div_iff₀ hR₁0]
      have : c * R₁ ≤ r := (le_div_iff₀ hR₁0).1 (min_le_left _ _)
      linarith [not_lt.1 hge]
    have := (hTN (mem_image_of_mem _ hP)).1
    rw [(hinv 1 z).2] at this
    exact (hz.trans (le_max_left R 0)).not_gt this

/-- **A turn is a move.**  The curves that a turn in a disc of radius below one carries the curves
of a system to form a system one move away from it. -/
theorem exists_isTurnIsotopic_of_turn (A : AlphaSystem H) {R : ℝ} (hR : R < 1)
    {τ : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface} (hτ : IsTurnIn (endDisc H R) τ) :
    ∃ B : AlphaSystem H, (∀ i, B.2.alpha i = τ ∘ A.2.alpha i) ∧
      (∀ i, B.2.arc i = τ ∘ A.2.arc i) ∧ IsTurnIsotopic A B := by
  have hsm : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := SmoothEmbedding.isManifold_real H.Surface
  obtain ⟨hτo, hτp, hτR⟩ := hτ
  obtain ⟨B, hBa, hBc⟩ := exists_alphaSystem_of_diffeomorph A hτp τ fun x hx => hx
  refine ⟨B, hBa, hBc, fun V hV => ?_⟩
  obtain ⟨r, hr, hrV⟩ := exists_endDisc_subset hV
  obtain ⟨b, hb, Θ, hΘ, hΘb, hΘR⟩ := exists_contraction hR hr.1
  obtain ⟨Ξ, hΞ, hΞ0, hΞin, hΞout⟩ := exists_family_of_chart one_pos
    (isBallChart_endChart (H := H)) hΘ
  have hΞs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × H.Surface => (Ξ p.1).symm p.2 :=
    fun p => Manifold.contMDiffAt_symm_family hΞ BoundarylessManifold.isInteriorPoint
  -- the turns on the way
  let T : ℝ → H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface := fun t =>
    ((Ξ t).symm.trans τ).trans (Ξ t)
  have hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × H.Surface => T p.1 p.2 :=
    hΞ.comp (f := fun p : ℝ × H.Surface => (p.1, τ ((Ξ p.1).symm p.2)))
      (contMDiff_fst.prodMk (τ.contMDiff.comp hΞs))
  have hT0 : ∀ x, T 0 x = τ x := fun x => by
    show Ξ 0 (τ ((Ξ 0).symm x)) = _
    rw [hΞ0]
    conv_rhs => rw [← (Ξ 0).apply_symm_apply x, hΞ0]
  set N : Set H.Surface := {x | τ x = x} ∩ endDisc H (min b 1)
  have hN : N ∈ 𝓝 H.puncture :=
    inter_mem hτp (endDisc_mem_nhds ⟨lt_min hb one_pos, min_le_right _ _⟩)
  have hTN : ∀ t, ∀ x ∈ N, T t x = x := fun t x hx => by
    obtain ⟨hx1, z, hz, rfl⟩ := hx
    have hΞx : Ξ t (H.endChart.symm z) = H.endChart.symm z := by
      rw [hΞin t z (ball_subset_ball (min_le_right _ _) hz),
        hΘb t z (ball_subset_ball (min_le_left _ _) hz)]
    have hΞx' : (Ξ t).symm (H.endChart.symm z) = H.endChart.symm z := by
      conv_lhs => rw [← hΞx, (Ξ t).symm_apply_apply]
    show Ξ t (τ ((Ξ t).symm _)) = _
    rw [hΞx', show τ (H.endChart.symm z) = _ from hx1, hΞx]
  let G : ℝ → H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface := fun t =>
    (T 1).symm.trans (T (1 - t))
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × H.Surface => G p.1 p.2 :=
    hT.comp (f := fun p : ℝ × H.Surface => (1 - p.1, (T 1).symm p.2))
      (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        ((T 1).symm.contMDiff.comp contMDiff_snd))
  let Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) N :=
    ⟨G, hG, fun p => Manifold.contMDiffAt_symm_family hG BoundarylessManifold.isInteriorPoint,
      fun x => by
        show T (1 - 0) ((T 1).symm x) = x
        rw [sub_zero, (T 1).apply_symm_apply],
      fun t x hx => by
        show T (1 - t) ((T 1).symm x) = x
        conv_lhs => rw [← hTN 1 x hx, (T 1).symm_apply_apply]
        exact hTN _ x hx⟩
  refine ⟨T 1, ⟨?_, mem_of_superset hN (hTN 1), fun x hx => ?_⟩, N, hN, Ψ, fun i => ?_,
    Equiv.refl _, fun i => ?_⟩
  · -- turns are carried by a family from the identity
    have hΞo : ∀ t, IsOrientationPreservingOn (Ξ t) univ := fun t =>
      FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy Ξ hΞ hΞ0 t
    have hcomp : ∀ {f g : H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface},
        IsOrientationPreservingOn f univ → IsOrientationPreservingOn g univ →
        IsOrientationPreservingOn (f.trans g) univ := fun {f g} hf hg x _ => by
      have hc : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.trans g) x =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :=
        mfderiv_comp x (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) x)
      rw [hc]
      exact lt_of_lt_of_eq (mul_pos (hg (f x) trivial) (hf x trivial))
        (LinearMap.det_comp (M := ℂ) (A := ℝ) _ _).symm
    exact hcomp (hcomp (MOV.isOrientationPreservingOn_symm (hΞo 1)) hτo) (hΞo 1)
  · have hτx : τ ((Ξ 1).symm x) = (Ξ 1).symm x := by
      refine hτR _ fun hy => hx (hrV ?_)
      obtain ⟨z, hz, hze⟩ := hy
      refine ⟨Θ 1 z, hΘR (ball_subset_closedBall hz), ?_⟩
      rw [← hΞin 1 z (ball_subset_ball hR.le hz), hze, (Ξ 1).apply_symm_apply]
    exact (congrArg (Ξ 1) hτx).trans ((Ξ 1).apply_symm_apply x)
  · rw [hBc, range_comp, image_image]
    refine image_congr fun x _ => ?_
    show T (1 - 1) ((T 1).symm (T 1 x)) = τ x
    rw [(T 1).symm_apply_apply, sub_self, hT0]
  · rw [hBa, Equiv.refl_apply, range_comp, image_image]
    refine image_congr fun x _ => ?_
    show T (1 - 1) ((T 1).symm (T 1 x)) = τ x
    rw [(T 1).symm_apply_apply, sub_self, hT0]

end FloerTheory.BorderedUniqueness

end
