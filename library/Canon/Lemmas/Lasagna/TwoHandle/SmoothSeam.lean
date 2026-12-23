/-
Handles that fit smoothly to the ball.
-/
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists

/-!
# Smooth seams

The maps of the ball and of the handles of a 2-handlebody are smooth up to the open attaching
regions, each on its side.  The maps of the handles can be changed near these regions so that they
continue that of the ball smoothly.

## Main results

* `Kirby.exists_traceHomeomorph_handle`: homeomorphisms of the handles that fix the attaching
  regions give one of the trace.
* `Lasagna.IsHandleMaps.exists_smoothSeam`: the changed maps.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

/-- Homeomorphisms `B i` of the handles that fix the attaching regions give a homeomorphism of the
trace which fixes the ball. -/
theorem exists_traceHomeomorph_handle {m : ℕ}
    (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (B : Fin m → closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 ≃ₜ
      closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1)
    (hB : ∀ i q, ‖(q.1 : ℂ)‖ = 1 → B i q = q) :
    ∃ φ : Trace t ≃ₜ Trace t, (∀ p, φ (Trace.ball t p) = Trace.ball t p) ∧
      ∀ i q, φ (Trace.handle t i q) = Trace.handle t i (B i q) := by
  let F : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 ≃ₜ
      Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
    { toFun := fun x => (x.1, B x.1 x.2)
      invFun := fun x => (x.1, (B x.1).symm x.2)
      left_inv := fun x => Prod.ext rfl ((B x.1).symm_apply_apply x.2)
      right_inv := fun x => Prod.ext rfl ((B x.1).apply_symm_apply x.2)
      continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
        continuous_const.prodMk (B i).continuous
      continuous_invFun := continuous_prod_of_discrete_left.2 fun i =>
        continuous_const.prodMk (B i).symm.continuous }
  let E := (Homeomorph.refl (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)).sumCongr F
  have hfix : ∀ i (a : Circle) (b : closedBall (0 : ℂ) 1),
      B i (⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b) =
        (⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b) := fun i a b => hB i _ a.norm_coe
  have h1 : ∀ x y, traceRel t x y → traceRel t (E x) (E y) := by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    exact ⟨i, a, b, rfl, congrArg (fun z => Sum.inr (i, z)) (hfix i a b)⟩
  have h2 : ∀ x y, traceRel t x y → traceRel t (E.symm x) (E.symm y) := by
    rintro _ _ ⟨i, a, b, rfl, rfl⟩
    exact ⟨i, a, b, rfl, congrArg (fun z => Sum.inr (i, z))
      ((B i).symm_apply_eq.2 (hfix i a b).symm)⟩
  exact ⟨{ toFun := Quot.map E h1
           invFun := Quot.map E.symm h2
           left_inv := fun x => Quot.inductionOn x fun y =>
             congrArg (Quot.mk _) (E.symm_apply_apply y)
           right_inv := fun x => Quot.inductionOn x fun y =>
             congrArg (Quot.mk _) (E.apply_symm_apply y)
           continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp E.continuous)
           continuous_invFun :=
             continuous_quot_lift _ (continuous_quot_mk.comp E.symm.continuous) },
    fun p => rfl, fun i q => rfl⟩

end Kirby

namespace Lasagna.IsHandleMaps

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- **Smooth seams.**  The maps of the handles of a 2-handlebody can be chosen, for the same tube
and the same map of the ball, so that each is a local diffeomorphism on the product of the open
discs of radii `2` and `1`, where beyond the unit disc it is the radial product in the ball. -/
theorem exists_smoothSeam (h : IsHandleMaps o T g η) :
    ∃ η' : Fin m → ℂ × ℂ → W, IsHandleMaps o T g η' ∧
      (∀ i, ∀ q ∈ handleDomain, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (η' i) q) ∧
      ∀ i q, 1 ≤ ‖q.1‖ → ‖q.1‖ < 2 → ‖q.2‖ < 1 → η' i q = g (radialTube T i q) := by
  classical
  obtain ⟨H, B, -, hHB, hBfix, -⟩ := h.exists_handleChart_comp one_pos
  obtain ⟨φ, hg, hη, hgd, hηd, ho⟩ := h
  obtain ⟨σ, hσb, hσh⟩ := Kirby.exists_traceHomeomorph_handle (Kirby.attachingMap T) B
    fun i q hq => hBfix i q (Or.inl hq)
  set η' : Fin m → ℂ × ℂ → W := fun i q => if ‖q.2‖ < 1 then H i q else η i q with hη'
  have hlt : ∀ i (q : ℂ × ℂ), ‖q.2‖ < 1 → η' i q = H i q := fun i q hq => if_pos hq
  have hnear : ∀ i (q : ℂ × ℂ), ‖q.2‖ < 1 → η' i =ᶠ[𝓝 q] H i := fun i q hq => by
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hq] with y hy
      using hlt i y hy
  have hcomp : ∀ i (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
      η' i (q.1, q.2) = η i ((B i q).1, (B i q).2) := fun i q => by
    by_cases hq : ‖(q.2 : ℂ)‖ < 1
    · rw [hlt i _ hq, hHB i q hq]
    · rw [hBfix i q (Or.inr ((mem_closedBall_zero_iff.1 q.1.2).trans (not_lt.1 hq)))]
      exact if_neg hq
  have hdom : ∀ i, ∀ q ∈ handleDomain,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (η' i) q := fun i q hq =>
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (H.isLocalDiffeomorphAt' i q hq)
      (hnear i q (mem_ball_zero_iff.1 hq.2)).symm
  refine ⟨η', ⟨σ.trans φ, fun p => ?_, fun i q => ?_, hgd, fun i q hq => ?_, ho⟩, hdom,
    fun i q h1 h2 h3 => (hlt i q h3).trans (H.eq_radial' i q.1 q.2 h1 h2 h3)⟩
  · rw [Homeomorph.trans_apply, hσb, hg]
  · rw [Homeomorph.trans_apply, hσh, ← hη, hcomp]
  · have h1 := mem_closedBall_zero_iff.1 hq.1.1
    have h2 := mem_closedBall_zero_iff.1 hq.1.2
    rcases h2.lt_or_eq with hlt2 | heq2
    · have hd := hdom i q ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 hlt2⟩
      refine ⟨hd.contMDiffAt.contMDiffWithinAt, _,
        (hd.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt, ?_⟩
      rw [← hd.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
    · have hlt1 : ‖q.1‖ < ‖q.2‖ := heq2.symm ▸ h1.lt_of_ne fun e =>
        hq.2 ⟨mem_sphere_zero_iff_norm.2 e, mem_sphere_zero_iff_norm.2 heq2⟩
      have heq : ∀ y ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, ‖y.1‖ < ‖y.2‖ →
          η' i y = η i y := fun y hy hy' => by
        have := hcomp i (⟨y.1, hy.1⟩, ⟨y.2, hy.2⟩)
        rwa [hBfix i _ (Or.inr hy'.le)] at this
      have hev : η' i =ᶠ[𝓝[closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1] q] η i := by
        filter_upwards [nhdsWithin_le_nhds (continuous_fst.norm.continuousAt.eventually_lt
          continuous_snd.norm.continuousAt hlt1), self_mem_nhdsWithin] with y hy hyD
          using heq y hyD hy
      obtain ⟨hs, A, hA, hAb⟩ := hηd i q hq
      exact ⟨hs.congr_of_eventuallyEq hev (heq q hq.1 hlt1), A,
        hA.congr_of_eventuallyEq hev (heq q hq.1 hlt1), hAb⟩

end Lasagna.IsHandleMaps

end
