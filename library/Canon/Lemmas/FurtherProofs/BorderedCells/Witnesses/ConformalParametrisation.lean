/-
The holomorphic parametrisation of an embedded closed disc by the closed unit disc.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Witnesses.ConformalDisc

/-!
# Parametrisation of an embedded closed disc

The inverse of a holomorphic bijection between an open set of a Riemann surface and an open set of
the plane is holomorphic once it is continuous, by removable singularities.  So the conformal map of
an embedded closed disc has an inverse, holomorphic on the open disc.
-/

open Complex Metric Topology Filter Set
open scoped Manifold

open FloerAnalysis

namespace FurtherProofs.BorderedCells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A continuous inverse of a holomorphic function is holomorphic. -/
theorem mdifferentiableOn_inverse {F : S → ℂ} {G : ℂ → S} {U : Set S} {D : Set ℂ} (hU : IsOpen U)
    (hD : IsOpen D) (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F U) (hG : ContinuousOn G D)
    (hGm : MapsTo G D U) (hFG : ∀ w ∈ D, F (G w) = w) (hGF : ∀ x ∈ U, G (F x) = x) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G D := by
  intro w₀ hw₀
  set x₀ := G w₀
  set φ := chartAt ℂ x₀
  set z₀ := φ x₀
  set k := fun z => F (φ.symm z)
  set j := fun w => φ (G w)
  have hsrc : x₀ ∈ φ.source := mem_chart_source ℂ x₀
  have hk : AnalyticAt ℂ k z₀ := analyticAt_chartAt hF hU (hGm hw₀)
  have hGa : ContinuousAt G w₀ := hG.continuousAt (hD.mem_nhds hw₀)
  have hjc : ContinuousAt j w₀ := (φ.continuousAt hsrc).comp hGa
  have hkj : ∀ᶠ w in 𝓝 w₀, k (j w) = w ∧ w ∈ D ∧ G w ∈ φ.source := by
    filter_upwards [hD.mem_nhds hw₀,
      hGa.preimage_mem_nhds (φ.open_source.mem_nhds hsrc)] with w h1 h2
    exact ⟨by simp [k, j, φ.left_inv (show G w ∈ φ.source from h2), hFG w h1], h1, h2⟩
  -- the derivative in the chart has no other zero near the point
  have hd : ∀ᶠ z in 𝓝[≠] z₀, deriv k z ≠ 0 := by
    refine hk.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 => ?_
    have hN : ∀ᶠ z in 𝓝 z₀, deriv k z = 0 ∧ AnalyticAt ℂ k z ∧ z ∈ φ.target ∧ φ.symm z ∈ U :=
      h0.and (hk.eventually_analyticAt.and ((Filter.eventually_of_mem
        (φ.open_target.mem_nhds (mem_chart_target ℂ x₀)) fun _ h => h).and
          ((φ.tendsto_symm hsrc).eventually (hU.mem_nhds (hGm hw₀)))))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hN
    have hz : z₀ + (ε / 2 : ℝ) ∈ ball z₀ ε := by simp [abs_of_pos hε, hε]
    have hc : k (z₀ + (ε / 2 : ℝ)) = k z₀ :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ ε).isPreconnected
        (fun z hz => (hb z hz).2.1.differentiableAt.differentiableWithinAt)
      (fun z hz => (hb z hz).1)
        hz (mem_ball_self hε)
    obtain ⟨-, -, ht, hu⟩ := hb _ hz
    obtain ⟨-, -, ht', hu'⟩ := hb _ (mem_ball_self hε)
    have h1 := congrArg G hc
    simp only [k, hGF _ hu, hGF _ hu'] at h1
    have h2 := congrArg φ h1
    rw [φ.right_inv ht, φ.right_inv ht', add_eq_left, Complex.ofReal_eq_zero] at h2
    linarith
  have hjd : ∀ᶠ w in 𝓝[≠] w₀, DifferentiableAt ℂ j w := by
    have hjne : Tendsto j (𝓝[≠] w₀) (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hjc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hkj] with w hw h hjw
      simp only [mem_singleton_iff] at hjw
      refine hw ?_
      rw [mem_singleton_iff, ← h.1, hjw]
      exact hkj.self_of_nhds.1
    filter_upwards [hjne.eventually hd, nhdsWithin_le_nhds (eventually_eventually_nhds.2 hkj),
      nhdsWithin_le_nhds (hjc.tendsto.eventually hk.eventually_analyticAt)] with w hne h hka
    obtain ⟨-, h2, h3⟩ := h.self_of_nhds
    exact (HasStrictDerivAt.of_local_left_inverse
      ((φ.continuousAt h3).comp (hG.continuousAt (hD.mem_nhds h2))) hka.hasStrictDerivAt hne
      (h.mono fun _ h' => h'.1)).hasDerivAt.differentiableAt
  have hja : DifferentiableAt ℂ j w₀ :=
    (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hjd hjc).differentiableAt
  refine (((mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x₀) (mem_chart_target ℂ x₀)).comp w₀
    (mdifferentiableAt_iff_differentiableAt.2 hja)).congr_of_eventuallyEq
        ?_).mdifferentiableWithinAt
  filter_upwards [hkj] with w h
  exact (φ.left_inv h.2.2).symm

variable {e : ℂ → S} [PreconnectedSpace S] {W : Set S}

/-- **Conformal parametrisation of the closure of a domain**: a homeomorphism `G` of the closed
unit disc onto the closure, with inverse `F`, matching interiors and boundaries, both holomorphic
on the interiors. -/
theorem exists_conformal_parametrisation_closure {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ)
    (hψW : range ψ = W) (hWc : IsCompact (closure W)) (hne : closure W ≠ univ)
    (hloc : HasBoundaryDiscs W) :
    ∃ (G : ℂ → S) (F : S → ℂ), ContinuousOn G (closedBall 0 1) ∧
      ContinuousOn F (closure W) ∧ (∀ w ∈ closedBall (0 : ℂ) 1, F (G w) = w) ∧
      (∀ x ∈ closure W, G (F x) = x) ∧
      BijOn G (closedBall 0 1) (closure W) ∧ BijOn G (ball 0 1) W ∧
      BijOn G (sphere 0 1) (frontier W) ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) G (ball 0 1) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F W := by
  have : Nonempty S := ⟨ψ 0⟩
  have hW : IsOpen W := hψW ▸ hψ.isOpenMap.isOpen_range
  obtain ⟨F, hFc, hFK, hFU, hFS, hFd⟩ := exists_conformal_closure hψ hψW hWc hne hloc
  set K := closure W
  set G := Function.invFunOn F K
  have hFG : ∀ w ∈ closedBall (0 : ℂ) 1, F (G w) = w := fun w hw =>
    Function.invFunOn_eq (hFK.surjOn hw)
  have hGF : ∀ x ∈ K, G (F x) = x := fun x hx => hFK.injOn.leftInvOn_invFunOn hx
  have hGc : ContinuousOn G (closedBall 0 1) :=
    (continuousOn_invFunOn hWc hFc hFK.injOn).mono hFK.surjOn
  have hb : ∀ {A : Set S} {B : Set ℂ}, A ⊆ K → BijOn F A B → BijOn G B A := fun {A B} hA h => by
    have hm : MapsTo G B A := fun w hw => by
      obtain ⟨x, hx, rfl⟩ := h.surjOn hw
      rw [hGF x (hA hx)]; exact hx
    refine InvOn.bijOn ⟨fun w hw => ?_, fun x hx => hGF x (hA hx)⟩ hm h.mapsTo
    obtain ⟨x, hx, rfl⟩ := h.surjOn hw
    rw [hGF x (hA hx)]
  exact ⟨G, F, hGc, hFc, hFG, hGF, hb subset_rfl hFK, hb subset_closure hFU,
    hb frontier_subset_closure hFS,
    mdifferentiableOn_inverse hW isOpen_ball hFd (hGc.mono ball_subset_closedBall)
      (hb subset_closure hFU).mapsTo (fun w hw => hFG w (ball_subset_closedBall hw))
      fun x hx => hGF x (subset_closure hx),
    hFd⟩

end FurtherProofs.BorderedCells
