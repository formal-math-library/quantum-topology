/-
The gluing of an irreducible flat bundle is unique up to scalars.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentPairing
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloSection.Periods

/-!
# Uniqueness of gluings

Two gluings of one irreducible flat bundle by words with the same loop differ by an endomorphism of
the bundle, which is a scalar.

## Main results

* `LaszloHitchin.exists_extension`: sections over a marked disc and its complement.
* `LaszloHitchin.eventually_eq_smul`: the matrices of two gluings.
-/

open Complex Metric Set Filter Topology FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloHitchin

/-- A section over the complement of the orbit of the marked point and a holomorphic function on a
disc round the marked point that agree on the disc are one section over the curve. -/
theorem exists_extension {Γ V : Type*} [Group Γ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ι : Γ →* SL(2, ℝ)} {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {r : ℝ} {a b : ℂ → V} (h : IsProperCocompact ι)
    (hr : IsMarkedDisc ι r) (ha : DifferentiableOn ℂ a (offMarked ι))
    (haγ : ∀ γ, ∀ z ∈ offMarked ι, a (moebius (ι γ) z) = R γ (a z))
    (hb : DifferentiableOn ℂ b (ball I r)) (hab : ∀ z ∈ ball I r, z ≠ I → a z = b z) :
    ∃ e, DifferentiableOn ℂ e upperHalfPlaneSet ∧
      (∀ γ, ∀ z ∈ upperHalfPlaneSet, e (moebius (ι γ) z) = R γ (e z)) ∧ EqOn e b (ball I r) := by
  classical
  let e : ℂ → V := fun z => if hz : ∃ γ, moebius (ι γ) z ∈ ball I r then
    R hz.choose⁻¹ (b (moebius (ι hz.choose) z)) else a z
  have he : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z ∈ ball I r →
      e z = R γ⁻¹ (b (moebius (ι γ) z)) := fun γ z hz hγ => by
    have h1 : ∃ γ, moebius (ι γ) z ∈ ball I r := ⟨γ, hγ⟩
    simp only [e, dif_pos h1, hr.eq_of_mem hz h1.choose_spec hγ]
  have hea : EqOn e a (offMarked ι) := fun z hz => by
    by_cases h1 : ∃ γ, moebius (ι γ) z ∈ ball I r
    · obtain ⟨γ, hγ⟩ := h1
      rw [he γ z hz.1 hγ, ← hab _ hγ (hz.2 γ), haγ γ z hz, map_inv]
      exact (R γ).symm_apply_apply _
    · simp only [e, dif_neg h1]
  refine ⟨e, fun z hz => DifferentiableAt.differentiableWithinAt ?_, fun γ z hz => ?_,
    fun z hz => ?_⟩
  · by_cases h1 : z ∈ offMarked ι
    · exact (ha.differentiableAt ((isOpen_offMarked h).mem_nhds h1)).congr_of_eventuallyEq
        (eventually_of_mem ((isOpen_offMarked h).mem_nhds h1) hea)
    · obtain ⟨γ, hγ⟩ : ∃ γ, moebius (ι γ) z = I := by_contra fun hn =>
        h1 ⟨hz, fun γ hγ => hn ⟨γ, hγ⟩⟩
      have hm := differentiableAt_moebius (ι γ) hz
      have h2 : moebius (ι γ) z ∈ ball I r := by rw [hγ]; exact mem_ball_self hr.pos
      refine DifferentiableAt.congr_of_eventuallyEq
        (f := fun w => R γ⁻¹ (b (moebius (ι γ) w))) ?_ ?_
      · exact (R γ⁻¹).toContinuousLinearEquiv.differentiableAt.comp z
          ((hb.differentiableAt (isOpen_ball.mem_nhds h2)).comp z hm)
      · filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz,
          hm.continuousAt.eventually_mem (isOpen_ball.mem_nhds h2)] with w hw hw'
        exact he γ w hw hw'
  · by_cases h1 : ∃ δ, moebius (ι δ) z ∈ ball I r
    · obtain ⟨δ, hδ⟩ := h1
      have h2 : moebius (ι (δ * γ⁻¹)) (moebius (ι γ) z) = moebius (ι δ) z := by
        rw [← moebius_mul _ _ hz, ← map_mul, inv_mul_cancel_right]
      rw [he (δ * γ⁻¹) _ (moebius_mem _ hz) (by rwa [h2]), h2, he δ z hz hδ, mul_inv_rev, inv_inv,
        map_mul]
      rfl
    · push Not at h1
      have h2 : z ∈ offMarked ι := ⟨hz, fun δ hδ => h1 δ (by rw [hδ]; exact mem_ball_self hr.pos)⟩
      rw [hea h2, hea (moebius_mem_offMarked γ h2), haγ γ z h2]
  · have hzU := hr.subset (ball_subset_closedBall hz)
    have h1 := he 1 z hzU (by rwa [map_one, moebius_one hzU])
    rw [h1, map_one, moebius_one hzU, inv_one, map_one]
    rfl

variable {g N : ℕ} {d : ZMod N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ : IrreducibleRep g N d} {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
  {w w' : List (RootFactor N)} {r r' : ℝ} {A B A' B' : ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- **The matrices of two gluings of an irreducible bundle** by words with the same loop are
proportional. -/
theorem eventually_eq_smul (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hR : ∀ x, R x = ρ.holonomy (FreeGroup.of x)) (hr : 0 < r) (hr' : 0 < r')
    (hAB : IsGluingData (mirrorMarking h) R w r A B)
    (hAB' : IsGluingData (mirrorMarking h) R w' r' A' B')
    (hw : ∀ s, s ≠ 0 → loopMatrix w' s = loopMatrix w s) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∃ μ : ℂ, B' s = μ • B s := by
  have hpc := isProperCocompact_mirrorHom hg hh
  have hO := offMarked_mirrorHom hg hh
  obtain ⟨q, hq, hqr⟩ := ((eventually_isMarkedDisc_mirrorHom hg hh).and (nhdsWithin_le_nhds
    (gt_mem_nhds (lt_min hr hr')))).exists
  have hd : ∀ {w r A B}, IsGluingData (mirrorMarking h) R w r A B →
      DifferentiableOn ℂ A (offMarked (mirrorHom h)) ∧
        ∀ z ∈ offMarked (mirrorHom h), IsUnit (A z).det := fun hAB => by
    rw [hO]
    exact ⟨differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j =>
      hAB.isHolomorphicOffOrbit i j, fun z hz => by
        rw [hAB.det_eq_one ⟨z, hz.1⟩ hz.2]
        exact isUnit_one⟩
  have hdi : ∀ {S : Set ℂ} {A B : ℂ → Matrix (Fin N) (Fin N) ℂ}, DifferentiableOn ℂ A S →
      DifferentiableOn ℂ B S → (∀ z ∈ S, IsUnit (B z).det) →
        DifferentiableOn ℂ (fun z => A z * (B z)⁻¹) S := fun hA hB hB' z hz => by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (hA z hz).mul ((hB z hz).inverse ((Matrix.isUnit_iff_isUnit_det _).2 (hB' z hz)))
  have h1 := hdi (hd hAB').1 (hd hAB).1 (hd hAB).2
  have hP : HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) (fun x => (0 : ρ.tangentCocycles).1
      (FreeGroup.of x)) fun z => A' z * (A z)⁻¹ := by
    refine ⟨fun i j => ?_, fun x z hz => ?_⟩
    · rw [hO] at h1
      exact differentiableOn_pi.1 (differentiableOn_pi.1 h1 i) j
    · have h2 : (R x)⁻¹ = star (ρ.holonomy (FreeGroup.of x)) :=
        Matrix.inv_eq_right_inv (by rw [hR, ρ.holonomy_mul_star])
      rw [hAB.map_generator x z hz, hAB'.map_generator x z hz, Matrix.mul_inv_rev, h2, hR]
      simp only [mul_assoc]
      exact (zero_add _).symm
  have hqb : ∀ z ∈ ball I q, z - I ∈ ball 0 r ∧ z - I ∈ ball 0 r' := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    exact ⟨mem_ball_zero_iff.2 (hz.trans (hqr.trans_le (min_le_left _ _))),
      mem_ball_zero_iff.2 (hz.trans (hqr.trans_le (min_le_right _ _)))⟩
  have hBu : ∀ s ∈ ball (0 : ℂ) r, IsUnit (B s).det := fun s hs => by
    rw [hAB.det_disc s hs]
    exact isUnit_one
  have hdB : ∀ {w r A B}, IsGluingData (mirrorMarking h) R w r A B →
      DifferentiableOn ℂ B (ball 0 r) := fun hAB =>
    differentiableOn_pi.2 fun i => differentiableOn_pi.2 (hAB.differentiableOn_disc i)
  have hb : DifferentiableOn ℂ (fun z => B' (z - I) * (B (z - I))⁻¹) (ball I q) :=
    hdi ((hdB hAB').comp (by fun_prop) fun z hz => (hqb z hz).2)
      ((hdB hAB).comp (by fun_prop) fun z hz => (hqb z hz).1) fun z hz => hBu _ (hqb z hz).1
  obtain ⟨e, he, heγ, heb⟩ := exists_extension (R := adjointRep ρ)
    (a := fun z => toVec (A' z * (A z)⁻¹)) (b := fun z => toVec (B' (z - I) * (B (z - I))⁻¹)) hpc hq
    ((toVecCLM N).differentiable.comp_differentiableOn h1) (fun γ z hz => by
      have h2 := hP.apply_moebius hg hh γ hz
      rwa [surfaceCocycle, show (0 : ρ.tangentCocycles).1 = 0 from rfl, Pi.zero_apply, map_zero,
        zero_add] at h2) ((toVecCLM N).differentiable.comp_differentiableOn hb) fun z hz hzI => by
      have h2 := hAB.eq_mul _ (hqb z hz).1 (sub_ne_zero.2 hzI)
      have h3 := hAB'.eq_mul _ (hqb z hz).2 (sub_ne_zero.2 hzI)
      have h4 : IsUnit (loopMatrix w (z - I)).det := by
        rw [LaszloLoops.det_loopMatrix]
        exact isUnit_one
      rw [h2, h3, hw _ (sub_ne_zero.2 hzI), Matrix.mul_inv_rev, mul_assoc,
        Matrix.mul_nonsing_inv_cancel_left _ _ h4, add_sub_cancel]
  filter_upwards [ball_mem_nhds (0 : ℂ) hq.pos] with s hs
  have hz : I + s ∈ ball I q := by simpa using hs
  have hzU := hq.subset (ball_subset_closedBall hz)
  have h2 := heb hz
  simp only [add_sub_cancel_left] at h2
  obtain ⟨μ, hμ⟩ := exists_eq_smul_one (isIrreducible_tuple ρ) (Y := B' s * (B s)⁻¹) fun x => by
    have h3 := apply_eq_of_dz_dzbar_eq_zero hpc heγ
      (((he.analyticOnNhd isOpen_upperHalfPlaneSet).contDiffOn
        isOpen_upperHalfPlaneSet.uniqueDiffOn).restrict_scalars ℝ) (fun w hw => by
          have h5 : dzbar e =ᶠ[𝓝 w] fun _ => 0 := eventually_of_mem
            (isOpen_upperHalfPlaneSet.mem_nhds hw) (dzbar_eq_zero_of_differentiableOn he).2
          rw [(dz_congr h5).1]
          simp [dz]) (PresentedGroup.mk _ (FreeGroup.of x)) hzU
    rw [h2] at h3
    have h4 := congrArg (· * ρ.holonomy (FreeGroup.of x))
      (toVec.injective ((adjointRep_mk ρ _ _).symm.trans h3))
    simp only [mul_assoc, mul_eq_one_comm.1 (ρ.holonomy_mul_star _), mul_one] at h4
    rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of] at h4
    rwa [← mul_assoc (B' s)] at h4
  exact ⟨μ, by rw [← Matrix.nonsing_inv_mul_cancel_right _ (B' s)
    (hBu s (add_sub_cancel_left I s ▸ (hqb _ hz).1)), hμ, Matrix.smul_mul, one_mul]⟩

end LaszloHitchin

end
