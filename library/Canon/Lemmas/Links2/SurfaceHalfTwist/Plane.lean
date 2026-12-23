import Canon.Published2.DehnTwist.Band
import Canon.Published2.PlaneTwist.Basic
import Canon.Lemmas.Surface.AnnulusExtension

/-!
# A round band of the plane and the twists that turn it

The annulus with the radii `1` and `2` about `0` in the complex plane, as an annular band whose
upper boundary circle is the inner one, and the twists of the plane about `0` on this band.
-/

open scoped Manifold ContDiff
open Set Published2.DehnTwist

attribute [local instance] Complex.finrank_real_complex_fact

noncomputable section

namespace Published2.SurfaceHalfTwist

/-- The dimension of the complex plane, in the form that the manifold structure of spheres uses. -/
private theorem finrank_complex_fact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

attribute [local instance] finrank_complex_fact

/-- The parametrization of the round band with the radii `1` and `2` about `0`. -/
private def roundBand (p : Circle × Icc (0 : ℝ) 1) : ℂ :=
  0 + (2 - (2 - 1) * (p.2 : ℝ)) • (p.1 : ℂ)

/-- The points of the circle at height `t` of the round band have norm `2 - t`. -/
private theorem norm_band (z : Circle) (t : Icc (0 : ℝ) 1) :
    ‖roundBand (z, t)‖ = 2 - t := by
  have h : (0 : ℝ) ≤ 2 - (2 - 1) * t := by linarith [t.2.2]
  change ‖(0 : ℂ) + (2 - (2 - 1) * (t : ℝ)) • (z : ℂ)‖ = 2 - t
  rw [zero_add, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg h]
  ring

/-- The parametrization of the round band is smooth. -/
private theorem contMDiff_roundBand (n : WithTop ℕ∞) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) n roundBand := by
  have hz : ContMDiff (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) n ((↑) : Circle → ℂ) := contMDiff_coe_sphere
  have ht : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) n (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtype_coe_Icc
  have hf : ContDiff ℝ n fun x : ℂ × ℝ => (0 : ℂ) + (2 - (2 - 1) * x.2) • x.1 := by fun_prop
  exact hf.contMDiff.comp ((hz.comp contMDiff_fst).prodMk_space (ht.comp contMDiff_snd))

/-- The inclusion of the unit interval has injective derivatives. -/
private theorem injective_mfderiv_coe (t : Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t) := by
  have key : ∀ (f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)
      (L : TangentSpace (𝓡∂ 1) t →L[ℝ] TangentSpace (𝓡∂ 1) (f t)), f = id →
      HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) f t L → Function.Injective L := by
    rintro _ L rfl hL
    have e : L = ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 1) t) :=
      hL.mfderiv.symm.trans (by apply mfderiv_id)
    intro v w h
    exact (DFunLike.congr_fun e v).symm.trans (h.trans (DFunLike.congr_fun e w))
  have hc : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtype_coe_Icc
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) 1 (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
    contMDiffOn_projIcc
  have hc' := hasMFDerivWithinAt_univ.2 (hc.mdifferentiable (by simp) t).hasMFDerivAt
  have hp' := (hp.mdifferentiableOn (by simp) (t : ℝ) t.2).hasMFDerivWithinAt
  have hs : (univ : Set (Icc (0 : ℝ) 1)) ⊆ Subtype.val ⁻¹' Icc (0 : ℝ) 1 := fun x _ => x.2
  have h := hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.comp t hp' hc' hs)
  have hk := key _ _ (funext fun x => projIcc_val _ x) h
  intro v w hvw
  have h' := congrArg (fun u => mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one)
    (Icc 0 1) (t : ℝ) u) hvw
  exact hk h'

/-- A tangent vector that the round band kills is killed by every function of the band. -/
private theorem apply_eq_zero {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {p : Circle × Icc (0 : ℝ) 1} {g : ℂ → E'} {G : Circle × Icc (0 : ℝ) 1 → E'}
    {L : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p →L[ℝ] TangentSpace 𝓘(ℝ, E') (G p)}
    (hG : HasMFDerivAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E') G p L) (h : G = g ∘ roundBand)
    (hg : DifferentiableAt ℝ g (roundBand p)) {v : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p}
    (hv : mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) roundBand p v = 0) : L v = 0 := by
  subst h
  have hF : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) roundBand p :=
    (contMDiff_roundBand 1).mdifferentiable (by simp) p
  have e := hG.mfderiv.symm.trans (mfderiv_comp p hg.mdifferentiableAt hF)
  have h0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E') g (roundBand p)
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) roundBand p v) = 0 := by
    rw [hv]
    exact map_zero _
  exact (DFunLike.congr_fun e v).trans h0

/-- An injective linear map between these planes is bijective. -/
private theorem bijective_of_injective
    (L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℂ)
    (h : Function.Injective L) : Function.Bijective L :=
  ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 h⟩

/-- The derivatives of the round band are bijective. -/
private theorem bijective_mfderiv_roundBand (p : Circle × Icc (0 : ℝ) 1) :
    Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) roundBand p) := by
  have hnp : ‖roundBand p‖ = 2 - (p.2 : ℝ) := norm_band p.1 p.2
  have h0 : roundBand p ≠ 0 := norm_pos_iff.1 (by rw [hnp]; linarith [p.2.2.2])
  have hn : DifferentiableAt ℝ (fun x : ℂ => ‖x‖) (roundBand p) := differentiableAt_id.norm ℝ h0
  have hA : DifferentiableAt ℝ (fun x : ℂ => (‖x‖⁻¹ : ℝ) • x) (roundBand p) :=
    (hn.inv (norm_ne_zero_iff.2 h0)).smul differentiableAt_id
  have hB : DifferentiableAt ℝ (fun x : ℂ => 2 - ‖x‖) (roundBand p) := hn.const_sub 2
  have hfA : ((↑) : Circle → ℂ) ∘ (Prod.fst : Circle × Icc (0 : ℝ) 1 → Circle) =
      (fun x : ℂ => (‖x‖⁻¹ : ℝ) • x) ∘ roundBand := funext fun q => by
    have hq : 0 < 2 - (q.2 : ℝ) := by linarith [q.2.2.2]
    change (q.1 : ℂ) = (‖roundBand (q.1, q.2)‖⁻¹ : ℝ) •
      ((0 : ℂ) + (2 - (2 - 1) * (q.2 : ℝ)) • (q.1 : ℂ))
    rw [norm_band, zero_add, smul_smul,
      show (2 : ℝ) - (2 - 1) * (q.2 : ℝ) = 2 - (q.2 : ℝ) by ring, inv_mul_cancel₀ hq.ne', one_smul]
  have hfB : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘
      (Prod.snd : Circle × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) =
      (fun x : ℂ => 2 - ‖x‖) ∘ roundBand := funext fun q => by
    change (q.2 : ℝ) = 2 - ‖roundBand (q.1, q.2)‖
    rw [norm_band]
    ring
  have hz : ContMDiff (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) 1 ((↑) : Circle → ℂ) := contMDiff_coe_sphere
  have ht : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtype_coe_Icc
  have hfst : HasMFDerivAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1) Prod.fst p
      (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 1) p.1) (TangentSpace (𝓡∂ 1) p.2)) := by
    apply hasMFDerivAt_fst
  have hsnd : HasMFDerivAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 1) Prod.snd p
      (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 1) p.1) (TangentSpace (𝓡∂ 1) p.2)) := by
    apply hasMFDerivAt_snd
  have hc : Function.Injective (mfderiv (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) p.1) :=
    mfderiv_coe_sphere_injective (E := ℂ) (n := 1) p.1
  have hi : Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) roundBand p) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := apply_eq_zero (HasMFDerivAt.comp p
      (hz.mdifferentiable (by simp) p.1).hasMFDerivAt hfst) hfA hA hv
    have h2 := apply_eq_zero (HasMFDerivAt.comp p
      (ht.mdifferentiable (by simp) p.2).hasMFDerivAt hsnd) hfB hB hv
    have h1' : mfderiv (M := Circle) (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : Circle → ℂ) p.1 v.1 = 0 := h1
    have h2' : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 v.2 = 0 := h2
    have e1 := (injective_iff_map_eq_zero _).1 hc v.1 h1'
    have e2 := (injective_iff_map_eq_zero _).1 (injective_mfderiv_coe p.2) v.2 h2'
    exact Prod.ext e1 e2
  exact bijective_of_injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) roundBand p) hi

/-- The annulus with the radii `1` and `2` about `0` in the plane, the inner circle being the upper
one. -/
def planeBand : AnnularBand 𝓘(ℝ, ℂ) ℂ where
  toFun := roundBand
  isEmbedding := by
    refine ((contMDiff_roundBand 0).continuous.isClosedEmbedding ?_).isEmbedding
    rintro ⟨z, t⟩ ⟨w, u⟩ h
    have ht : t = u := Subtype.ext <| by
      have h' := congrArg norm h
      rw [norm_band, norm_band] at h'
      linarith
    subst ht
    have h0 : (2 : ℝ) - (2 - 1) * t ≠ 0 := by
      have h1 : (0 : ℝ) < 2 - (2 - 1) * t := by linarith [t.2.2]
      exact h1.ne'
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ h0 (add_left_cancel h))) rfl
  contMDiff := contMDiff_roundBand _
  bijective_mfderiv := by
    intros
    exact bijective_mfderiv_roundBand _

/-- The points of the circle at height `t` of the band have norm `2 - t`. -/
theorem norm_planeBand (z : Circle) (t : Icc (0 : ℝ) 1) : ‖planeBand (z, t)‖ = 2 - t :=
  norm_band z t

/-- The band meets the unit disc in its upper boundary circle. -/
theorem planeBand_mem_closedBall_iff (z : Circle) (t : Icc (0 : ℝ) 1) :
    planeBand (z, t) ∈ Metric.closedBall (0 : ℂ) 1 ↔ t = 1 := by
  rw [mem_closedBall_zero_iff, norm_planeBand]
  constructor
  · intro h
    exact Subtype.ext (le_antisymm t.2.2 (by rw [Icc.coe_one]; linarith))
  · rintro rfl
    rw [Icc.coe_one]
    norm_num

/-- The boundary of the unit disc is the upper boundary circle of the band. -/
theorem frontier_closedBall_subset :
    frontier (Metric.closedBall (0 : ℂ) 1) ⊆ ⋃ _ : Fin 1, range fun z => planeBand (z, 1) := by
  rw [frontier_closedBall _ one_ne_zero]
  intro x hx
  refine mem_iUnion.2 ⟨0, ⟨x, hx⟩, ?_⟩
  change 0 + (2 - (2 - 1) * ((1 : Icc (0 : ℝ) 1) : ℝ)) • x = x
  rw [Icc.coe_one]
  norm_num

/-- The points off the unit disc and the band have norm greater than `2`. -/
theorem two_lt_norm {x : ℂ} (hx : x ∉ Metric.closedBall (0 : ℂ) 1) (hb : x ∉ range planeBand) :
    2 < ‖x‖ := by
  rw [mem_closedBall_zero_iff, not_le] at hx
  have h0 : 0 < ‖x‖ := one_pos.trans hx
  by_contra h2
  refine hb ⟨(⟨(‖x‖⁻¹ : ℝ) • x, mem_sphere_zero_iff_norm.2 ?_⟩,
    ⟨2 - ‖x‖, by linarith, by linarith⟩), ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  · change 0 + (2 - (2 - 1) * (2 - ‖x‖)) • ((‖x‖⁻¹ : ℝ) • x) = x
    rw [smul_smul, zero_add]
    convert one_smul ℝ x
    field_simp
    ring

/-- The twist of the complex plane about `0` turns `x` by the angle `φ ‖x‖`. -/
theorem planeTwist_apply (φ : C(ℝ, ℝ)) (x : ℂ) :
    PlaneTwist.twist Complex.orientation 0 φ x = Circle.exp (φ ‖x‖) * x := by
  change 0 + Complex.orientation.rotation (φ ‖x - 0‖ : ℝ) (x - 0) = _
  rw [Complex.rotation, Real.Angle.toCircle_coe, zero_add, sub_zero]

/-- The twist of the plane turns the circle at height `t` of the band by the angle `φ (2 - t)`. -/
theorem planeTwist_planeBand (φ : C(ℝ, ℝ)) (z : Circle) (t : Icc (0 : ℝ) 1) :
    PlaneTwist.twist Complex.orientation 0 φ (planeBand (z, t)) =
      planeBand (z * Circle.exp (φ (2 - t)), t) := by
  rw [planeTwist_apply, norm_planeBand]
  change _ * (0 + (2 - (2 - 1) * (t : ℝ)) • (z : ℂ)) =
    0 + (2 - (2 - 1) * (t : ℝ)) • ((z * Circle.exp (φ (2 - t)) : Circle) : ℂ)
  simp only [zero_add, Circle.coe_mul, Complex.real_smul]
  ring

/-- Applied twice, the twist of the plane turns `x` by twice the angle. -/
theorem planeTwist_planeTwist_apply (φ : C(ℝ, ℝ)) (x : ℂ) :
    PlaneTwist.twist Complex.orientation 0 φ (PlaneTwist.twist Complex.orientation 0 φ x) =
      Circle.exp (2 * φ ‖x‖) * x := by
  rw [planeTwist_apply, planeTwist_apply, norm_mul, Circle.norm_coe, one_mul, ← mul_assoc,
    ← Circle.coe_mul, ← Circle.exp_add, ← two_mul]

/-- At some height an angle function makes half a turn. -/
theorem exists_turn_eq_neg_one (f : Profile) : ∃ t : Icc (0 : ℝ) 1, (f.turn t : ℂ) = -1 := by
  obtain ⟨a, ha, hfa⟩ := f.eq_zero
  obtain ⟨b, hb, hfb⟩ := f.eq_one
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc (zero_le_one' ℝ) f.contDiff.continuous.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (f 0) (f 1) by
      rw [hfa 0 ha.le, hfb 1 hb.le]
      norm_num)
  refine ⟨⟨t, ht⟩, ?_⟩
  have h2 : (2 : ℝ) * Real.pi * f t = Real.pi := by
    rw [h]
    ring
  rw [Profile.turn, h2, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- There is an angle function. -/
theorem nonempty_profile : Nonempty Profile :=
  ⟨{ toFun := Surface.AnnulusTwist.profile
     contDiff := Surface.AnnulusTwist.contDiff_profile
     monotone := fun _ _ h => Real.smoothTransition.monotone (by linarith)
     eq_zero := ⟨1 / 3, by norm_num, fun _ h => Surface.AnnulusTwist.profile_of_le h⟩
     eq_one := ⟨2 / 3, by norm_num, fun _ h => Surface.AnnulusTwist.profile_of_ge h⟩ }⟩

end Published2.SurfaceHalfTwist
