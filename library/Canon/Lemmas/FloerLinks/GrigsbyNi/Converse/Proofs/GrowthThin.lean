/-
Lemmas only: tubes of closed strands so thin that each of their lines meets a slice once a period.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.StrandTubes
import Canon.Lemmas.Knot.TubeScale

/-!
# Thin tubes of closed strands

Let the strands leave the slice of height zero upwards and stay strictly above it for one period.
Then there are tubes about them that are so thin that along every line of a tube of radius at most
three the height rises where it is near a whole number and is strictly between two of them
elsewhere.

## Main definitions

* `FloerLinks.GrigsbyNi.IsRisingFamily`
* `FloerLinks.GrigsbyNi.IsThinTube`

## Main results

* `FloerLinks.GrigsbyNi.exists_isThinTube`
-/

noncomputable section

open Set Metric Function Filter Topology Knot Braid.ClosedBraid
open scoped ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {n : ℕ} {E : StrandFamily n}

/-- Every strand at time `0` leaves the slice of height zero upwards and stays strictly above it
for one period. -/
structure IsRisingFamily (E : StrandFamily n) : Prop where
  /-- The height is positive inside a period. -/
  height_pos : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (E.curve 0 i s).2
  /-- It rises at the start of a period. -/
  deriv_pos : ∀ i, 0 < deriv (fun s => (E.curve 0 i s).2) 0

/-- Tubes of the strands whose lines of radius at most three rise where their height is within
`η` of a whole parameter and lie strictly between the slices elsewhere. -/
structure IsThinTube (E : StrandFamily n) (η : ℝ) (tube : Fin n → ℝ × ℂ → ℂ × ℝ) : Prop where
  /-- The window is positive. -/
  pos : 0 < η
  /-- The window is shorter than half a period. -/
  lt_half : η < 1 / 2
  /-- The height rises in the window. -/
  deriv_pos : ∀ i, ∀ w : ℂ, ‖w‖ ≤ 3 → ∀ s ∈ Icc (-η) η,
    0 < deriv (fun x => (tube i (x, w)).2) s
  /-- Between windows it lies between the slices. -/
  mapsTo : ∀ i, ∀ w : ℂ, ‖w‖ ≤ 3 → MapsTo (fun x => (tube i (x, w)).2) (Icc η (1 - η)) (Ioo 0 1)

/-- **Thin tubes exist.** -/
theorem exists_isThinTube (hE : IsRisingFamily E) :
    ∃ (ρ η : ℝ) (τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ) (tube : Fin n → ℝ × ℂ → ℂ × ℝ),
      ρ < 1 ∧ 0 < ρ ∧ IsLiftedTube E ρ τ ∧ IsStrandTube E τ 0 tube ∧ IsThinTube E η tube := by
  obtain ⟨ρ, hρ0, hρ1, τ, hτ⟩ := exists_isLiftedTube E
  obtain ⟨tube, htube⟩ := exists_isStrandTube hτ 0
  have hs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℂ => (tube i q).2 := fun i =>
    contDiff_snd.comp (htube.contDiff hτ i)
  have hd : ∀ i, ∀ q : ℝ × ℂ, deriv (fun x => (tube i (x, q.2)).2) q.1 =
      fderiv ℝ (fun q : ℝ × ℂ => (tube i q).2) q (1, 0) := fun i q => by
    rw [show q = (q.1, q.2) from rfl]
    exact ((((hs i).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv
  have hopen : ∀ i, IsOpen {q : ℝ × ℂ | 0 < deriv (fun x => (tube i (x, q.2)).2) q.1} := fun i => by
    simp only [hd]
    exact isOpen_lt continuous_const
      (((hs i).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hcore : ∀ i, (fun x => (tube i (x, (0 : ℂ))).2) = fun x => (E.curve 0 i x).2 := fun i =>
    funext fun x => by rw [htube.core hτ]
  have hwin : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℂ)), ∀ i,
      0 < deriv (fun x => (tube i (x, q.2)).2) q.1 :=
    eventually_all.2 fun i => (hopen i).mem_nhds
      (show 0 < deriv (fun x => (tube i (x, (0 : ℂ))).2) 0 by rw [hcore]; exact hE.deriv_pos i)
  rw [nhds_prod_eq, eventually_prod_iff] at hwin
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hwin
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 hpa
  set η := min (η₀ / 2) (1 / 4)
  have hη : 0 < η := lt_min (half_pos hη₀) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hmid : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ i, ∀ s ∈ Icc η (1 - η), (tube i (s, w)).2 ∈ Ioo (0 : ℝ) 1 := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun s hs' => ?_
    refine (((hs i).continuous.comp (continuous_snd.prodMk continuous_fst)).tendsto _).eventually
      (isOpen_Ioo.mem_nhds ?_)
    show (tube i (s, (0 : ℂ))).2 ∈ Ioo (0 : ℝ) 1
    rw [htube.core hτ]
    have h01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hη.trans_le hs'.1, by linarith [hs'.2]⟩
    exact ⟨hE.height_pos i s h01, (E.height_mem 0 i s ⟨h01.1.le, h01.2⟩).2⟩
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 (hpb.and hmid)
  set δ' := δ / 4
  have hδ' : 0 < δ' := by positivity
  have hsc : ∀ w : ℂ, ‖w‖ ≤ 3 → dist ((δ' : ℂ) * w) 0 < δ := fun w hw => by
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ'.le]
    calc δ / 4 * ‖w‖ ≤ δ / 4 * 3 := mul_le_mul_of_nonneg_left hw hδ'.le
      _ < δ := by linarith
  set e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := Knot.Tube.discScale δ' hδ'.ne'
  have he : ∀ q, e q = (q.1, (δ' : ℂ) * q.2) := Knot.Tube.discScale_apply δ' hδ'.ne'
  have hτ' : IsLiftedTube E ρ fun j q => τ j (e q) := by
    refine ⟨fun j => (hτ.contDiff j).comp e.contDiff, fun j θ w => ?_, fun j θ => ?_,
      fun j p => hτ.norm_lt j _, fun j l p q k h => ?_, fun j p => ?_⟩
    · simp only [he]
      exact hτ.add_two_pi j θ _
    · simp only [he, mul_zero]
      exact hτ.core j θ
    · obtain ⟨h1, h2, h3⟩ := hτ.injective j l _ _ k h
      simp only [he] at h2 h3
      exact ⟨h1, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hδ'.ne') h2, h3⟩
    · set f := fun q => angleCoords (τ j q)
      have hf : DifferentiableAt ℝ f (e p) :=
        (angleCoords.contDiff.comp (hτ.contDiff j)).differentiable (by simp) _
      rw [show (fun q => angleCoords (τ j (e q))) = f ∘ e from rfl,
        (hf.hasFDerivAt.comp p e.hasFDerivAt).fderiv, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      refine mul_pos (hτ.det_pos j _) ?_
      rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
      simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
        Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, he, hδ']
  refine ⟨ρ, η, _, fun i q => tube i (q.1, (δ' : ℂ) * q.2), hρ1, hρ0, hτ', ⟨fun i => ?_, ?_⟩,
    hη, by linarith, fun i w hw s hs' => ?_, fun i w hw s hs' => (hsmall (hsc w hw)).2 i s hs'⟩
  · obtain ⟨j, k, hk, ht⟩ := htube.exists_eq i
    refine ⟨j, k, hk, fun s w => ?_⟩
    simp only [he]
    rw [ht]
    simp
  · intro j θ w
    obtain ⟨i, s, v, hv, h⟩ := htube.exists_strand j θ ((δ' : ℂ) * w)
    refine ⟨i, s, v / (δ' : ℂ), ?_, ?_⟩
    · rw [norm_div, hv, norm_mul, Complex.norm_real, mul_div_cancel_left₀ _ (by simp [hδ'.ne'])]
    · show τ j (e (θ, w)) = tube i (s, (δ' : ℂ) * (v / (δ' : ℂ)))
      rw [he, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hδ'.ne'), h]
  · exact hab (hball (y := s) (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_le.2 hs').trans_lt (by linarith [min_le_left (η₀ / 2) (1 / 4)])))
      (hsmall (hsc w hw)).1 i

end FloerLinks.GrigsbyNi

end
