/-
The longitude on the surface of a tube with tunnels that crosses the band along one radius.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.SurfaceBand

/-!
# The longitude across the band

The parallel of the boundary torus at `θ₀` is parametrised so that near `1` it runs through the
band about the meridian at the constant speed of its height. On the Riemann surface of a tube with
tunnels it is then a longitude crossing the band along the radius `s = θ₀`, which runs once round
the knot backwards.

## Main results

* `FloerAnalysis.Surgery.exists_longitude`: the longitude.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

/-- A reparametrisation of the line, commuting with the period, of speed `δ` near `0`. -/
theorem exists_periodic_speed {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 < deriv ψ x) ∧ (∀ x, ψ (x + 2 * π) = ψ x + 2 * π) ∧
      ∀ x, |x| ≤ 1 → ψ x = δ * x := by
  set β : ℝ → ℝ := fun x => Real.smoothTransition ((Real.cos x + 1) / (Real.cos 1 + 1)) with hβd
  have hc1 : 0 < Real.cos 1 + 1 := by linarith [Real.cos_one_pos]
  have hβ : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((Real.contDiff_cos.add contDiff_const).div_const _)
  have hβ1 : ∀ x, |x| ≤ 1 → β x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le <| by
      rw [one_le_div hc1, add_le_add_iff_right, ← Real.cos_abs x]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_gt_three]) hx
  set D : ℝ := ∫ x in (0 : ℝ)..(2 * π), 1 - β x with hD
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => 1 - β x) MeasureTheory.volume a b :=
    fun a b => (continuous_const.sub hβ.continuous).intervalIntegrable a b
  have hDpos : 0 < D := by
    refine intervalIntegral.integral_pos Real.two_pi_pos
      (continuous_const.sub hβ.continuous).continuousOn
      (fun x _ => sub_nonneg.2 (Real.smoothTransition.le_one _))
      ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
    simp [hβd, Real.smoothTransition.zero]
  set k : ℝ := 2 * π * (1 - δ) / D with hk
  set w : ℝ → ℝ := fun x => δ + k * (1 - β x) with hwd
  have hw : ContDiff ℝ ∞ w := contDiff_const.add (contDiff_const.mul (contDiff_const.sub hβ))
  have hder : ∀ x, HasDerivAt (fun y => ∫ z in (0 : ℝ)..y, w z) (w x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hw.continuous.intervalIntegrable _ _)
      (hw.continuous.stronglyMeasurableAtFilter _ _) hw.continuous.continuousAt
  refine ⟨fun y => ∫ z in (0 : ℝ)..y, w z, contDiff_infty_iff_deriv.2
    ⟨fun x => (hder x).differentiableAt, ?_⟩, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rwa [show deriv (fun y => ∫ z in (0 : ℝ)..y, w z) = w from funext fun x => (hder x).deriv]
  · rw [(hder x).deriv]
    exact add_pos_of_pos_of_nonneg hδ (mul_nonneg
      (div_nonneg (mul_nonneg Real.two_pi_pos.le (by linarith)) hDpos.le)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
  · have hwp : Periodic w (2 * π) := fun z => by simp [hwd, hβd, Real.cos_add_two_pi]
    beta_reduce
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hw.continuous.intervalIntegrable 0 x) (hw.continuous.intervalIntegrable x (x + 2 * π)),
      hwp.intervalIntegral_add_eq x 0, zero_add]
    congr 1
    simp only [hwd]
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hint _ _).const_mul k),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, ← hD, hk,
      div_mul_cancel₀ _ hDpos.ne', smul_eq_mul]
    ring
  · show ∫ z in (0 : ℝ)..x, w z = δ * x
    rw [intervalIntegral.integral_congr (g := fun _ => δ) fun z hz => ?_]
    · simp [mul_comm]
    · have hz' : |z| ≤ |x| := by
        have h := Set.abs_sub_left_of_mem_uIcc hz
        simpa using h
      simp [hwd, hβ1 z (hz'.trans hx)]

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {t : ℕ}
  {φ : Fin t → E3 → Y} {T : Knot.Tube K}

/-- A parallel of the boundary torus, run backwards at a periodic positive speed, is smoothly
embedded. -/
theorem isSmoothEmbedding_parallelLoop {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hpos : ∀ x, 0 < deriv ψ x) (hper : ∀ x, ψ (x + 2 * π) = ψ x + 2 * π) (a₀ θ₀ : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞
      (Manifold.circleDescent fun x => T 0 (a₀ - ψ x, (Circle.exp θ₀ : ℂ))) := by
  refine Manifold.isSmoothEmbedding_circleDescent (by simp)
    ((T.contMDiff 0).comp ((contDiff_const.sub hψ).contMDiff.prodMk contMDiff_const))
    (fun x => ?_) (fun x h0 => ?_) fun x y hxy => ?_
  · show T 0 _ = T 0 _
    rw [hper, ← T.periodic 0 (a₀ - (ψ x + 2 * π)),
      show a₀ - (ψ x + 2 * π) + 2 * π = a₀ - ψ x by ring]
  · have hA : HasDerivAt (fun z => a₀ - ψ z) (-deriv ψ x) x :=
      ((hψ.differentiable (by simp)) x).hasDerivAt.const_sub a₀
    have hZ : HasDerivAt (fun _ : ℝ => (Circle.exp θ₀ : ℂ)) 0 x := hasDerivAt_const _ _
    have hcomp := ((T.contMDiff 0).mdifferentiable (by simp)
      (a₀ - ψ x, (Circle.exp θ₀ : ℂ))).hasMFDerivAt.comp x
      (hA.hasFDerivAt.hasMFDerivAt.prodMk hZ.hasFDerivAt.hasMFDerivAt)
    have hv := DFunLike.congr_fun (hcomp.mfderiv.symm.trans h0) (1 : ℝ)
    have hv' := T.mfderiv_injective 0 _ (hv.trans (map_zero _).symm)
    have h1 : (1 : ℝ) • (-deriv ψ x) = 0 := congrArg Prod.fst hv'
    rw [one_smul] at h1
    linarith [hpos x]
  · obtain ⟨k, hk⟩ := T.exists_int_of_apply_eq hxy
    have hmono : StrictMono ψ := strictMono_of_deriv_pos hpos
    refine ⟨-k, ?_⟩
    have hshift : ∀ (n : ℤ) z, ψ (z + n * (2 * π)) = ψ z + n * (2 * π) := fun n z => by
      have hp : Periodic (fun z => ψ z - z) (2 * π) := fun z => by simp only [hper]; ring
      have e : ψ (z + n * (2 * π)) - (z + n * (2 * π)) = ψ z - z := hp.int_mul n z
      linarith
    have := hmono.injective (a₁ := x) (a₂ := y + (-k : ℤ) * (2 * π))
      (by rw [hshift]; push_cast; linarith)
    push_cast at this ⊢
    linarith

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A parallel, run at a periodic positive speed, is the whole parallel. -/
theorem range_parallelLoop {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hper : ∀ x, ψ (x + 2 * π) = ψ x + 2 * π) (a₀ θ₀ : ℝ) :
    range (Manifold.circleDescent fun x => T 0 (a₀ - ψ x, (Circle.exp θ₀ : ℂ))) =
      range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)) := by
  refine subset_antisymm (range_subset_iff.2 fun u => ⟨_, rfl⟩) ?_
  rintro _ ⟨a, rfl⟩
  have hp : Periodic (fun b : ℝ => T 0 (b, (Circle.exp θ₀ : ℂ))) (2 * π) :=
    fun b => T.periodic 0 b _
  obtain ⟨b, hb, hab⟩ := hp.exists_mem_Ico Real.two_pi_pos a (a₀ - ψ π)
  obtain ⟨z, hz, hzb⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] : -π ≤ π)
    hψ.continuousOn (show a₀ - b ∈ Icc (ψ (-π)) (ψ π) by
      have h := hper (-π)
      rw [show -π + 2 * π = π by ring] at h
      constructor <;> linarith [hb.1, hb.2])
  refine ⟨Circle.exp z, ?_⟩
  have hγ : Periodic (fun x => T 0 (a₀ - ψ x, (Circle.exp θ₀ : ℂ))) (2 * π) := fun x => by
    simp only [hper]
    rw [← T.periodic 0 (a₀ - (ψ x + 2 * π)),
      show a₀ - (ψ x + 2 * π) + 2 * π = a₀ - ψ x by ring]
  rw [Manifold.circleDescent_exp hγ]
  simp only [hzb, sub_sub_cancel]
  exact hab.symm

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **The longitude across the band.** -/
theorem exists_longitude [T2Space X] (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {G : ℝ × ℝ → S} {a₀ δ θ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hG : ∀ x, level C (Φ (G x)) = bandPlane T a₀ δ x)
    (hlong : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ c : Circle → S, IsBandRadius G c θ₀ ∧
      (range (fun u => level C (Φ (c u))) = range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ))) ∧
      ∃ A : ℝ → ℝ, Continuous A ∧ (∀ x, A (x + 2 * π) = A x - 2 * π) ∧
        ∀ x, level C (Φ (c (Circle.exp x))) = T 0 (A x, (Circle.exp θ₀ : ℂ)) := by
  obtain ⟨ψ, hψ, hpos, hper, hlin⟩ := exists_periodic_speed hδ hδ1
  set γ : ℝ → Y := fun x => T 0 (a₀ - ψ x, (Circle.exp θ₀ : ℂ)) with hγd
  have hγp : Periodic γ (2 * π) := fun x => by
    simp only [hγd, hper]
    rw [← T.periodic 0 (a₀ - (ψ x + 2 * π)),
      show a₀ - (ψ x + 2 * π) + 2 * π = a₀ - ψ x by ring]
  obtain ⟨b, hb, hbl⟩ := exists_lift_of_range_subset_level (X := X) h.isLocalDiffeomorph h.injective
    (isSmoothEmbedding_parallelLoop (T := T) hψ hpos hper a₀ θ₀) (by
      rw [range_parallelLoop hψ.continuous hper, h.range_level, frontier_tunnelBody hφ]
      rintro _ ⟨a, rfl⟩
      exact Or.inl ⟨T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩, fun hx => hlong a
        (iUnion_mono (fun i => image_mono fun y (hy : y ∈ tunnelFeet) =>
          (⟨hy.1, hy.2.le⟩ : y ∈ closedFeet)) hx)⟩)
  have hlev : ∀ u, level C (Φ (Φ.symm (b u))) = Manifold.circleDescent γ u := fun u => by
    rw [Φ.apply_symm_apply, hbl]
  have hlevi : Injective (level C) := fun _ _ e => congrArg Prod.fst (h.injective e)
  have : T2Space S := Φ.toHomeomorph.symm.t2Space
  refine ⟨fun u => Φ.symm (b u), ⟨?_, fun τ hτ => ?_, fun u p hp hu => ?_⟩, ?_,
    fun x => a₀ - ψ x, continuous_const.sub hψ.continuous, fun x => ?_, fun x => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hb
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨Φ.symm.contMDiff.comp h1, Φ.symm.injective.comp h2, fun x => ?_⟩
    rw [show (fun u => Φ.symm (b u)) = Φ.symm ∘ b from rfl,
      mfderiv_comp x (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        (h1.mdifferentiable (by simp) _)]
    refine Injective.comp (g := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) Φ.symm (b x)) ?_ (h3 x)
    rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (b x)).injective
  · refine Φ.injective (hlevi ?_)
    refine (hlev _).trans (Eq.trans ?_ (hG _).symm)
    rw [Manifold.circleDescent_exp hγp, hγd, bandPlane]
    simp only [hlin τ hτ.le, clampParam_of_abs_le hτ.le]
  · have e := congrArg (fun y => level C (Φ y)) hu
    simp only [hlev, hG] at e
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [Manifold.circleDescent_exp hγp, hγd, bandPlane, clampParam_of_abs_le hp.le] at e
    obtain ⟨k, hk⟩ := T.exists_int_of_apply_eq e
    have hk' : ψ x = ψ (p.2 - k * (2 * π)) := by
      have hq : Periodic (fun z => ψ z - z) (2 * π) := fun z => by simp only [hper]; ring
      have := hq.sub_int_mul_eq (x := p.2) k
      simp only [hlin p.2 hp.le] at this
      linarith
    refine ⟨p.2, hp, ?_⟩
    rw [(strictMono_of_deriv_pos hpos).injective hk']
    exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩
  · rw [funext hlev, range_parallelLoop hψ.continuous hper]
  · show a₀ - ψ (x + 2 * π) = a₀ - ψ x - 2 * π
    rw [hper]
    ring
  · rw [hlev, Manifold.circleDescent_exp hγp]

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
