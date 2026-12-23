/-
Families of flat connections with values in a circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleNumber

/-!
# Families of flat connections

A function to the circle which is invariant under the group of the covering up to conjugation, and
constant far out, gives a flat connection: the derivative of its angle, as a form with values in the
line of an imaginary quaternion.  All multiples of this form are flat.  If the angle grows by one
full turn along a curve between two connected sets on which the function is constant, the multiples
with factors between zero and one turn are not equivalent.

## Main result

* `FurtherProofs.PropertyP.exists_flatFamily`: the family.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {γ γ' : Fin 2 → ℤˣ} {v : X → ℂ} {κ : ℍ[ℝ]}

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The curvature of a multiple of a form whose components commute. -/
private theorem curvature_smul_of_lie (he : IsLocalFrameOn I E ∞ e univ) {B : ι → M → ℍ[ℝ]}
    (hB : ∀ i, MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) (B i)) (s : ℝ) {i j : ι} {x : M}
    (h : ⁅B i x, B j x⁆ = 0) :
    curvature he (fun i x => s • B i x) i j x = s • curvature he B i j x := by
  have h1 (i j) : frameDeriv e i (fun x => s • B j x) x = s • frameDeriv e i (B j) x := by
    have h := frameDeriv_clm_apply e i (s • ContinuousLinearMap.id ℝ ℍ[ℝ]) (hB j x)
    simpa only [smul_apply, ContinuousLinearMap.id_apply] using h
  have h2 : ⁅s • B i x, s • B j x⁆ = 0 := by
    rw [Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← Ring.lie_def, h,
      smul_zero]
  rw [curvature, curvature, h, h2, add_zero, add_zero, extDeriv, extDeriv, h1, h1, smul_sub,
    smul_sub, Finset.smul_sum]
  simp only [smul_comm s]

end Curvature

section Phase

variable (hκ : κ * κ = -1)

/-- The complex numbers in the quaternions, with `κ` for the imaginary unit. -/
private def phaseMap : ℂ →ₐ[ℝ] ℍ[ℝ] := Complex.lift ⟨κ, hκ⟩

private theorem phaseMap_apply (z : ℂ) : phaseMap hκ z = z.re • 1 + z.im • κ := by
  rw [phaseMap, Complex.lift_apply, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]

private theorem norm_phaseMap {z : ℂ} (hz : ‖z‖ = 1) : ‖phaseMap hκ z‖ = 1 := by
  have h1 : star κ = -κ := Quaternion.star_eq_neg.2 (Quaternion.re_eq_zero_of_mul_self hκ)
  have h2 : star (phaseMap hκ z) = phaseMap hκ (conj z) := by
    simp [phaseMap_apply, h1]
  have h3 : star (phaseMap hκ z) * phaseMap hκ z = 1 := by
    rw [h2, ← map_mul, Complex.conj_mul', hz]
    simp
  have h4 := CStarRing.norm_star_mul_self (x := phaseMap hκ z)
  rw [h3, norm_one, ← sq] at h4
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4.symm

/-- The derivative of the phase of the function `v`, as a form with values in the line of `κ`. -/
private def phaseForm (v : X → ℂ) (i : Fin 4) (x : X) : ℍ[ℝ] :=
  phaseMap hκ ((v x)⁻¹ * frameDeriv X.frame i v x)

variable (hv : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ v)

include hv in
private theorem gaugeTransform_phase :
    gaugeTransform X.frame (fun x => phaseMap hκ (v x)) 0 = phaseForm hκ v := by
  funext i x
  have h1 := frameDeriv_clm_apply X.frame i (phaseMap hκ).toLinearMap.toContinuousLinearMap
    (hv.mdifferentiableAt (by simp) (x := x))
  have h2 : frameDeriv X.frame i (fun x => phaseMap hκ (v x)) x =
    phaseMap hκ (frameDeriv X.frame i v x) := h1
  rw [gaugeTransform, h2, phaseForm, map_mul, map_inv₀, Pi.zero_apply, Pi.zero_apply, mul_zero,
    zero_mul, zero_add]

private theorem phaseForm_eq_zero {x : X} (hx : ∀ᶠ y in 𝓝 x, v y = 1) (i : Fin 4) :
    phaseForm hκ v i x = 0 := by
  have h0 : v =ᶠ[𝓝 x] fun _ => 1 := hx
  have h1 : frameDeriv X.frame i v x = 0 := by
    rw [frameDeriv, h0.mfderiv_eq, mfderiv_const]
    rfl
  rw [phaseForm, h1, mul_zero, map_zero]

include hv in
/-- Multiples of the form are flat connections. -/
private theorem isFlatConnection_smul_phaseForm
    (hV : (fun x => phaseMap hκ (v x)) ∈ gaugeGroup (𝓡 4) pairTwist) {r : ℝ}
    (hvr : ∀ x, r < X.time x → v x = 1) (s : ℝ) :
    IsFlatConnection X fun i x => s • phaseForm hκ v i x := by
  have hB : IsConnection (𝓡 4) pairTwist (phaseForm hκ v) :=
    gaugeTransform_phase hκ hv ▸ (isConnection_zero _).gaugeTransform X.isTwist X.isLocalFrameOn hV
  have hA : IsConnection (𝓡 4) pairTwist fun i x => s • phaseForm hκ v i x :=
    hB.fun_smul contMDiff_const fun _ _ => rfl
  have hO : IsOpen {x | r < X.time x} :=
    isOpen_lt continuous_const X.isEndSystem.contMDiff.continuous
  have h0 (i) (x) (hx : r < X.time x) : phaseForm hκ v i x = 0 :=
    phaseForm_eq_zero hκ (by filter_upwards [hO.mem_nhds hx] with y hy using hvr y hy) i
  have hb : ∃ K, ∀ i x, ‖s • phaseForm hκ v i x‖ ≤ K := by
    have h1 (i : Fin 4) : ∃ K, ∀ x, ‖s • phaseForm hκ v i x‖ ≤ K := by
      obtain ⟨K, hK⟩ := (X.isEndSystem.isCompact_le r).exists_bound_of_continuousOn
        (hA i).1.continuous.continuousOn
      refine ⟨max K 0, fun x => ?_⟩
      rcases le_or_gt (X.time x) r with hx | hx
      · exact (hK x hx).trans (le_max_left _ _)
      · rw [h0 i x hx, smul_zero, norm_zero]
        exact le_max_right _ _
    choose K hK using h1
    exact ⟨∑ i, |K i|, fun i x => (hK i x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  refine ⟨hA, hb, fun i j x => ?_, IsTrivialFarOut.hasTrivialEnds ⟨hA, hb, 1, r, fun x hx =>
    ⟨contMDiffAt_const, norm_one, fun g => by simp, fun i => ?_⟩⟩⟩
  · have h1 := curvature_gaugeTransform X.isLocalFrameOn hV.1 (ne_zero_of_mem_gaugeGroup hV)
      (A := 0) (fun i => contMDiff_const) i j x
    rw [curvature_zero, mul_zero, zero_mul, gaugeTransform_phase hκ hv] at h1
    rw [curvature_smul_of_lie X.isLocalFrameOn (fun i => (hB i).1.mdifferentiable (by simp)) s (by
      rw [phaseForm, phaseForm, Ring.lie_def, ← map_mul, ← map_mul, mul_comm, sub_self]), h1,
      smul_zero]
  · rw [gaugeTransform_one]
    simp [h0 i x hx]

/-- The derivative of a phase in the quaternions. -/
private theorem hasDerivAt_phaseMap_exp {b : ℝ → ℝ} (hb : Differentiable ℝ b) (r τ : ℝ) :
    HasDerivAt (fun τ => phaseMap hκ (Complex.exp (r * b τ * Complex.I)))
      (phaseMap hκ (Complex.exp (r * b τ * Complex.I)) * (r * deriv b τ) • κ) τ := by
  have h1 : HasDerivAt (fun τ => Complex.exp (r * b τ * Complex.I))
      (Complex.exp (r * b τ * Complex.I) * (r * deriv b τ * Complex.I)) τ :=
    (((hb τ).hasDerivAt.ofReal_comp.const_mul _).mul_const _).cexp
  have h2 := (phaseMap hκ).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ h1
  refine h2.congr_deriv ?_
  show phaseMap hκ (_ * _) = _
  rw [map_mul]
  congr 1
  simp [phaseMap_apply]

variable {c : ℝ → X} (hc : ContMDiff 𝓘(ℝ) (𝓡 4) ∞ c) {b : ℝ → ℝ} (hb : Differentiable ℝ b)
  {r : ℝ} (hvc : ∀ τ, v (c τ) = Complex.exp (r * b τ * Complex.I))

include hv hc hb hvc in
/-- The form along a curve. -/
private theorem formPullback_phaseForm (τ : ℝ) :
    formPullback (he := X.isLocalFrameOn) c (phaseForm hκ v) τ 1 = (r * deriv b τ) • κ := by
  have hV : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => phaseMap hκ (v x) :=
    (phaseMap hκ).toLinearMap.toContinuousLinearMap.contMDiff.comp hv
  have h1 : (fun x => phaseMap hκ (v x)) ∘ c =
      fun τ => phaseMap hκ (Complex.exp (r * b τ * Complex.I)) := funext fun τ => by
    rw [Function.comp_apply, hvc]
  have h2 : phaseMap hκ (Complex.exp (r * b τ * Complex.I)) ≠ 0 :=
    (map_ne_zero _).2 (Complex.exp_ne_zero _)
  have h3 : formPullback (he := X.isLocalFrameOn) c 0 τ 1 = 0 := by
    simp [formPullback_apply]
  rw [← gaugeTransform_phase hκ hv, formPullback_gaugeTransform (hc.mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp)), gaugeForm_apply, h1, h3, mul_zero, zero_mul, zero_add,
    fderiv_apply_one_eq_deriv, (hasDerivAt_phaseMap_exp hκ hb r τ).deriv, inv_mul_cancel_left₀ h2]

variable {u : X → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 4) pairTwist) {s t : ℝ}
  (hut : gaugeTransform X.frame u (fun i x => s • phaseForm hκ v i x) =
    fun i x => t • phaseForm hκ v i x)

include hu hut

/-- A gauge transformation between two of the connections is constant where the function is. -/
private theorem eventually_eq_of_gaugeTransform {x : X} (hx : ∀ᶠ y in 𝓝 x, v y = 1) :
    ∀ᶠ y in 𝓝 x, u y = u x := by
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hx
  obtain ⟨N, K, C, hN, hxN, -, hKU, -, -, h⟩ :=
    exists_norm_sub_le_of_frameDeriv X.isLocalFrameOn hUo hxU
  filter_upwards [hN.mem_nhds hxN] with y hy
  have h1 := h u 0 le_rfl (fun z _ => hu.1.mdifferentiableAt (by simp)) (fun z hz i => ?_) y hy x
    hxN
  · rwa [mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
  · have h2 := phaseForm_eq_zero (v := v) hκ (x := z)
      (by filter_upwards [hUo.mem_nhds (hKU hz)] with w hw using hU w hw) i
    have h3 := congrFun (congrFun hut i) z
    rw [gaugeTransform, h2, smul_zero, smul_zero, mul_zero, zero_mul, zero_add] at h3
    rw [(mul_eq_zero.1 h3).resolve_left (inv_ne_zero (ne_zero_of_mem_gaugeGroup hu z)), norm_zero]

/-- On invariant connected sets where the function is constant it is a real number. -/
private theorem exists_apply_eq_real {S : Set X} (hS : IsPreconnected S)
    (hSg : ∀ g : Fin 2 → ℤˣ, ∀ x ∈ S, g • x ∈ S) (hSv : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, v y = 1) {x : X}
    (hx : x ∈ S) : ∃ a : ℝ, u x = a := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have h1 : IsLocallyConstant fun x : S => u x := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    continuous_subtype_val.continuousAt.eventually
      (eventually_eq_of_gaugeTransform hκ hu hut (hSv x x.2))
  have h2 (g : Fin 2 → ℤˣ) : u (g • x) = u x :=
    h1.apply_eq_of_preconnectedSpace ⟨g • x, hSg g x hx⟩ ⟨x, hx⟩
  have h3 : u x - (u x).re = 0 := hasNoInvariants_pairTwist _ (by simp) fun g => by
    have h4 := hu.2.2 g x
    rw [h2] at h4
    rw [mul_sub, sub_mul, h4, Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul]
  exact ⟨_, sub_eq_zero.1 h3⟩

include hv hc hb hvc in
/-- A gauge transformation between two of the connections, along a curve. -/
private theorem phaseMap_mul_apply_mul (τ τ' : ℝ) :
    phaseMap hκ (Complex.exp ((s * r : ℝ) * b τ * Complex.I)) * u (c τ) *
        phaseMap hκ (Complex.exp ((-(t * r) : ℝ) * b τ * Complex.I)) =
      phaseMap hκ (Complex.exp ((s * r : ℝ) * b τ' * Complex.I)) * u (c τ') *
        phaseMap hκ (Complex.exp ((-(t * r) : ℝ) * b τ' * Complex.I)) := by
  have hsmul (a τ : ℝ) : formPullback (he := X.isLocalFrameOn) c
      (fun i x => a • phaseForm hκ v i x) τ 1 = (a * r * deriv b τ) • κ := by
    rw [mul_assoc, ← smul_smul, ← formPullback_phaseForm hκ hv hc hb hvc, formPullback_apply,
      formPullback_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hU (τ : ℝ) : HasDerivAt (fun τ => u (c τ)) (u (c τ) * (t * r * deriv b τ) • κ -
      (s * r * deriv b τ) • κ * u (c τ)) τ := by
    have h1 : DifferentiableAt ℝ (u ∘ c) τ :=
      ((hu.1.comp hc).mdifferentiableAt (by simp)).differentiableAt
    have h2 := formPullback_gaugeTransform (he := X.isLocalFrameOn) (x := τ)
      (A := fun i x => s • phaseForm hκ v i x) (hc.mdifferentiableAt (by simp))
      (hu.1.mdifferentiableAt (by simp) (x := c τ))
    rw [hut] at h2
    have h3 := DFunLike.congr_fun h2 (1 : ℝ)
    rw [hsmul, gaugeForm_apply, hsmul, fderiv_apply_one_eq_deriv, Function.comp_apply] at h3
    refine h1.hasDerivAt.congr_deriv ?_
    rw [h3, mul_add, mul_assoc (u (c τ))⁻¹, mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu _),
      mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu _), add_sub_cancel_left]
  have h1 (τ : ℝ) := ((hasDerivAt_phaseMap_exp hκ hb (s * r) τ).mul (hU τ)).mul
    (hasDerivAt_phaseMap_exp hκ hb (-(t * r)) τ)
  refine is_const_of_deriv_eq_zero (fun τ => (h1 τ).differentiableAt)
    (fun τ => (h1 τ).deriv.trans ?_) τ τ'
  have h2 (z : ℂ) : phaseMap hκ z * (-(t * r) * deriv b τ) • κ =
      -((t * r * deriv b τ) • κ * phaseMap hκ z) := by
    have h3 : phaseMap hκ z * κ = κ * phaseMap hκ z := by
      simp only [phaseMap_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [mul_smul_comm, smul_mul_assoc, h3, neg_mul, neg_smul]
  rw [h2, Pi.mul_apply]
  generalize phaseMap hκ _ = F, (t * r * deriv b τ) • κ = p, (s * r * deriv b τ) • κ = p'
  noncomm_ring

end Phase

/-- **A family of flat connections** of which no two are equivalent. -/
theorem exists_flatFamily (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
    (hv : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ v) (hv1 : ∀ x, ‖v x‖ = 1)
    (hvg : ∀ g x, v (g • x) = v x ∧ pairTwist g * pairTwist γ = pairTwist γ * pairTwist g ∨
      v (g • x) = conj (v x) ∧ pairTwist g * pairTwist γ = -(pairTwist γ * pairTwist g))
    {r : ℝ} (hvr : ∀ x, r < X.time x → v x = 1) {S : Bool → Set X}
    (hS : ∀ a, IsPreconnected (S a)) (hSg : ∀ a (g : Fin 2 → ℤˣ), ∀ x ∈ S a, g • x ∈ S a)
    (hSv : ∀ a, ∀ x ∈ S a, ∀ᶠ y in 𝓝 x, v y = 1) {c : ℝ → X} (hc : ContMDiff 𝓘(ℝ) (𝓡 4) ∞ c)
    (hc0 : c 0 ∈ S false) (hc1 : c 1 ∈ S true) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : b 0 = 0)
    (hb1 : b 1 = 1) (hvc : ∀ s, v (c s) = Complex.exp (2 * Real.pi * b s * Complex.I)) :
    ∃ A : ℝ → Fin 4 → X → ℍ[ℝ], (∀ s, IsFlatConnection X (A s)) ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
      ∀ t ∈ Ioo (0 : ℝ) 1, IsGaugeEquivalent X.frame pairTwist (A s) (A t) → s = t := by
  have hκ := X.isTwist.mul_self_eq_neg_one hγ
  have hV : (fun x => phaseMap hκ (v x)) ∈ gaugeGroup (𝓡 4) pairTwist := by
    refine ⟨(phaseMap hκ).toLinearMap.toContinuousLinearMap.contMDiff.comp hv,
      fun x => norm_phaseMap hκ (hv1 x), fun g x => ?_⟩
    simp only [phaseMap_apply]
    rcases hvg g x with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h2,
        one_mul, mul_one]
    · rw [h1, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h2,
        one_mul, mul_one]
      simp
  refine ⟨fun s i x => (s / (2 * Real.pi)) • phaseForm hκ v i x, fun s =>
    isFlatConnection_smul_phaseForm hκ hv hV hvr _, fun s hs t ht ⟨u, hu, hut⟩ => ?_⟩
  obtain ⟨a₀, h0⟩ := exists_apply_eq_real hκ hu hut (hS false) (hSg false) (hSv false) hc0
  obtain ⟨a₁, h1⟩ := exists_apply_eq_real hκ hu hut (hS true) (hSg true) (hSv true) hc1
  have h2 := phaseMap_mul_apply_mul hκ hv hc (hb.differentiable (by simp)) (r := 2 * Real.pi)
    (fun τ => by rw [hvc, Complex.ofReal_mul, Complex.ofReal_ofNat]) hu hut 0 1
  rw [div_mul_cancel₀ _ Real.two_pi_pos.ne', div_mul_cancel₀ _ Real.two_pi_pos.ne', hb0, hb1, h0,
    h1] at h2
  have h3 (a : ℝ) : (a : ℍ[ℝ]) = phaseMap hκ a := by simp
  rw [h3, h3, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at h2
  have h4 := congrArg Complex.im ((phaseMap hκ).toRingHom.injective h2)
  have h5 : a₁ ≠ 0 := fun h => ne_zero_of_mem_gaugeGroup hu (c 1) (by
    rw [h1, h, Quaternion.coe_zero])
  have h6 : a₁ * Real.sin (s - t) = 0 := by
    simp [Complex.exp_re, Complex.exp_im] at h4
    rw [Real.sin_sub]
    linarith
  exact sub_eq_zero.1 ((Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [hs.1, ht.2, Real.pi_gt_three]) (by linarith [hs.2, ht.1, Real.pi_gt_three])).1
    ((mul_eq_zero.1 h6).resolve_left h5))

end FurtherProofs.PropertyP
