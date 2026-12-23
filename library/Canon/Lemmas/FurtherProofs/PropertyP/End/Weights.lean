/-
Weights whose sums of transports have no zeros on a manifold of small dimension.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Weights
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Sums of transports without zeros

A zero of a sum of transports is four conditions on a point.  So on a closed manifold of dimension
less than four, a sum with coefficients in general position has no zeros.  The coefficients serve
finitely many irreducible connections at once, and all connections near their orbits.

## Main results

* `FurtherProofs.PropertyP.exists_dimH_kernels_le`: the kernels of a family of linear maps with
  few parameters have small dimension together.
* `FurtherProofs.PropertyP.exists_transportSum_ne_zero`: the weights.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Kernels near a point.**  A family of linear maps, onto at the point `x`, has kernels at the
points near `x` whose union has at most the expected dimension. -/
theorem exists_dimH_kernels_le [BoundarylessManifold I M] {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {L : M → V →L[ℝ] W} {x : M}
    (hL : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) 1 L x) (hs : Function.Surjective (L x)) :
    ∃ O ∈ 𝓝 x, dimH {c | ∃ y ∈ O, L y c = 0} ≤
      (finrank ℝ E + finrank ℝ (L x).toLinearMap.ker : ℕ) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨R, hR⟩ := (L x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  set K := (L x).toLinearMap.ker with hK
  have hRz : ∀ w, L x (R w) = w := fun w => congrArg (fun f : W →L[ℝ] W => f w) hR
  let F : E → V →L[ℝ] W := L ∘ (extChartAt I x).symm
  have hF : ContDiffAt ℝ 1 F (extChartAt I x x) := (contMDiffAt_iff.1 hL).2.contDiffAt
    (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)
  have hunit : ∀ᶠ z in 𝓝 (extChartAt I x x), IsUnit (F z ∘L R) := by
    refine (hF.continuousAt.clm_comp continuousAt_const).eventually (Units.isOpen.mem_nhds ?_)
    change IsUnit (L ((extChartAt I x).symm (extChartAt I x x)) ∘L R)
    rw [extChartAt_to_inv, hR]
    exact isUnit_one
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hunit.and (hF.eventually (by simp)))
  let f : E × K → V := fun p => p.2 - R (Ring.inverse (F p.1 ∘L R) (F p.1 p.2))
  have hf : ContDiffOn ℝ 1 f (Metric.ball (extChartAt I x x) ε ×ˢ univ) := fun p hp => by
    have h2 : ContDiffAt ℝ 1 (fun p : E × K => F p.1) p :=
      (hball _ hp.1).2.comp p contDiffAt_fst
    have h3 : ContDiffAt ℝ 1 (fun p : E × K => F p.1 ∘L R) p := h2.clm_comp contDiffAt_const
    obtain ⟨u, hu⟩ := (hball _ hp.1).1
    have h4 : ContDiffAt ℝ 1 (fun p : E × K => Ring.inverse (F p.1 ∘L R)) p := by
      refine ContDiffAt.comp p (g := Ring.inverse) ?_ h3
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    have h5 : ContDiffAt ℝ 1 (fun p : E × K => (p.2 : V)) p :=
      K.subtypeL.contDiff.contDiffAt.comp p contDiffAt_snd
    exact (h5.sub (contDiffAt_const.clm_apply (h4.clm_apply (h2.clm_apply h5)))).contDiffWithinAt
  refine ⟨_, inter_mem (extChartAt_source_mem_nhds (I := I) x)
    ((continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), ?_⟩
  refine (dimH_mono (t := f '' (Metric.ball (extChartAt I x x) ε ×ˢ univ)) ?_).trans
    ((hf.dimH_image_le ((convex_ball _ ε).prod convex_univ) Subset.rfl).trans
      ((dimH_mono (subset_univ _)).trans ?_))
  · rintro c ⟨y, ⟨hy, hyε⟩, hc⟩
    have hFy : F (extChartAt I x y) = L y := congrArg L ((extChartAt I x).left_inv hy)
    have hmem : c - R (L x c) ∈ K := by
      simp only [hK, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hRz, sub_self]
    refine ⟨(extChartAt I x y, ⟨_, hmem⟩), ⟨hyε, mem_univ _⟩, ?_⟩
    have h1 : L y (c - R (L x c)) = -(L y ∘L R) (L x c) := by
      rw [map_sub, hc, zero_sub]
      rfl
    have h2 : Ring.inverse (L y ∘L R) ((L y ∘L R) (L x c)) = L x c := by
      rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hFy ▸ (hball _ hyε).1)]
      rfl
    simp only [f, hFy, h1, map_neg, h2]
    abel
  · rw [Real.dimH_univ_eq_finrank, finrank_prod]

variable {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Sums of transports without zeros.**  On a closed manifold of dimension less than four there
are path systems and weights such that the sum of the transports has no zeros for all connections
near the orbits of finitely many irreducible connections. -/
theorem exists_transportSum_ne_zero [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [CompactSpace M] [PreconnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hE : finrank ℝ E < 4) {κ : Type*} [Finite κ] {x : κ → ι → M → ℍ[ℝ]}
    (hx : ∀ k, IsConnection I q (x k)) (hirr : ∀ k, IsIrreducibleOn I e q (x k) univ) (x₀ : M) :
    ∃ (n : ℕ) (γ : Fin n → PathSystem e G x₀) (w : Fin n → M → ℝ), IsTransportWeight γ w ∧
      ∃ δ > 0, ∀ A, IsConnection I q A → ∀ u ∈ gaugeGroup I q, ∀ k,
        (∀ i y, ‖gaugeTransform e u A i y - x k i y‖ ≤ δ) → ∀ y, transportSum q γ w A y ≠ 0 := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨k₀⟩⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, ⟨fun k => k.elim0, fun k => k.elim0⟩, 1, one_pos,
      fun A _ u _ k => isEmptyElim k⟩
  let _ : TopologicalSpace κ := ⊥
  have : DiscreteTopology κ := ⟨rfl⟩
  have hloops : HasLoops e q (x '' univ) univ := hasLoops_of_isCompact (x₀ := x₀) he ht isOpen_univ
    (fun _ _ _ => mem_univ _) isPreconnected_univ Subset.rfl (fun y _ => ⟨1, mem_univ _⟩)
    (mem_univ _) hx (fun i => continuous_prod_of_discrete_left.2 fun k => (hx k i).1.continuous)
    finite_univ.isCompact fun k _ => hirr k
  obtain ⟨n, γ, w, hw, -, hsurj⟩ := hloops.exists_surjective_transportSum (x₀ := x₀) he ht
    isOpen_univ (fun _ _ _ => mem_univ _) isPreconnected_univ Subset.rfl
    (fun y _ => ⟨1, mem_univ _⟩) (mem_univ _) (by rintro _ ⟨k, -, rfl⟩; exact hx k)
    isCompact_univ Subset.rfl
  let L : κ → M → (Fin n → ℝ) →L[ℝ] ℍ[ℝ] := fun k y => ∑ j,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).smulRight
      (w j y • (γ j).holonomy q (x k) y)
  have hL : ∀ k y c, L k y c = transportSum q γ (fun j => c j • w j) (x k) y := fun k y c => by
    simp [L, transportSum, mul_smul]
  have hsmooth : ∀ k y, ContMDiffAt I 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] ℍ[ℝ]) 1 (L k) y := fun k y =>
    contMDiffAt_finsetSum fun j _ => by
      have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) 1 (fun y => w j y • (γ j).holonomy q (x k) y) y := by
        have h2 := (IsTransportWeight.contMDiffAt_transportSum (κ := Unit) (q := q)
          (γ := fun _ => γ j) (w := fun _ => w j) (A := fun _ : ℝ => x k) (z := 0) (x := y)
          ⟨fun _ => hw.contMDiff j, fun _ => hw.tsupport_subset j⟩ 1
          (.of_forall fun _ i => (hx k i).1.continuous) (.of_forall fun _ i => (hx k i).2.1)
          fun _ _ s _ i => ((hx k i).1.of_le (mod_cast le_top)).contMDiffAt.comp _
            contMDiffAt_snd).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
        exact h2.congr_of_eventuallyEq (.of_forall fun y => by simp [transportSum])
      exact (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) ℍ[ℝ]
        (ContinuousLinearMap.proj j)).contDiff.contMDiff.contMDiffAt.comp y h1
  have honto : ∀ k y, Function.Surjective (L k y) := fun k y z => by
    obtain ⟨c, hc⟩ := hsurj (x k) ⟨k, mem_univ _, rfl⟩ y (mem_univ _) z
    exact ⟨c, (hL k y c).trans hc⟩
  have hrank : ∀ k y, 4 + finrank ℝ (L k y).toLinearMap.ker = n := fun k y => by
    have h := LinearMap.finrank_range_add_finrank_ker (L k y).toLinearMap
    rwa [LinearMap.range_eq_top.2 (honto k y), finrank_top, Quaternion.finrank_eq_four,
      finrank_fin_fun] at h
  have hker : ∀ k y, ∃ O ∈ 𝓝 y, dimH {c | ∃ y' ∈ O, L k y' c = 0} ≤ (n - 1 : ℕ) := fun k y => by
    obtain ⟨O, hO, h⟩ := exists_dimH_kernels_le (hsmooth k y) (honto k y)
    exact ⟨O, hO, h.trans (Nat.cast_le.2 (by have := hrank k y; omega))⟩
  choose O hO hdim using hker
  choose T _ hT using fun k => isCompact_univ.elim_nhds_subcover (O k) fun y _ => hO k y
  have hbad : dimH (⋃ k, ⋃ y ∈ T k, {c | ∃ y' ∈ O k y, L k y' c = 0}) <
      finrank ℝ (Fin n → ℝ) := by
    refine lt_of_le_of_lt (b := ((n - 1 : ℕ) : ENNReal)) ?_ ?_
    · rw [dimH_iUnion]
      exact iSup_le fun k => (dimH_bUnion (T k).countable_toSet _).trans_le
        (iSup₂_le fun y _ => hdim k y)
    · rw [finrank_fin_fun]
      exact Nat.cast_lt.2 (by have := hrank k₀ x₀; omega)
  obtain ⟨c, hc⟩ := (dense_compl_of_dimH_lt_finrank hbad).nonempty
  have hne : ∀ k y, L k y c ≠ 0 := fun k y h => by
    obtain ⟨y', hy', h'⟩ := mem_iUnion₂.1 (hT k (mem_univ y))
    exact hc (mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨y', hy', y, h', h⟩⟩)
  obtain ⟨m, hm, hmle⟩ := (isCompact_univ (X := κ × M)).exists_forall_le'
    (f := fun p => ‖L p.1 p.2 c‖) (a := 0) (continuous_prod_of_discrete_left.2 fun k =>
      ((continuous_iff_continuousAt.2 fun y => (hsmooth k y).continuousAt).clm_apply
        continuous_const).norm).continuousOn fun p _ => norm_pos_iff.2 (hne p.1 p.2)
  obtain ⟨C, hC0, hC⟩ := (hw.smul c).exists_norm_transportSum_sub_le ht.norm_eq_one
    (isCompact_univ (X := M))
  refine ⟨n, γ, _, hw.smul c, m / (C + 1), by positivity, fun A hA u hu k h y h0 => ?_⟩
  have hu' := hA.gaugeTransform ht he hu
  have h1 := hC _ (x k) (fun i => (hu' i).1.continuous) (fun i => (hu' i).2.1)
    (fun i => (hx k i).1.continuous) (fun i => (hx k i).2.1) (m / (C + 1)) (by positivity)
    (fun j z _ s _ i => h i _) y (mem_univ _)
  rw [(hw.smul c).transportSum_gaugeTransform ht he hA hu, h0, mul_zero, zero_mul, zero_sub,
    norm_neg, ← hL] at h1
  have h2 : C * (m / (C + 1)) < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  exact absurd ((hmle (k, y) (mem_univ _)).trans h1) (not_le.2 h2)

end FurtherProofs.PropertyP
