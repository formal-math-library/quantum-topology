import Canon.Lemmas.KZ.ConnectionContinuation
import Canon.Lemmas.KZ.PuncturedPlane
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Continuation around the origin of the plane

On an open subset of the complex plane without the origin, the equation `dF = (dz / z) a · F`,
for an element `a` of degree one of a graded algebra, has the local solutions `exp (L a) K` for
the local branches `L` of the logarithm. Along a path `γ` with a continuous lift `Γ` through the
exponential, `exp Γ = γ`, the function `exp (Γ a) K` on the unit interval follows these local
solutions. Such lifts exist, and the difference of the ends of the lift of a loop depends on the
homotopy class of the loop only, because the exponential is a covering of the plane without the
origin.
-/

namespace GradedCompletion

open scoped Manifold ContDiff Topology

section Exponential

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- An element of degree one, with a scalar, has no term of degree zero. -/
theorem component_zero_smul_ofHomogeneous_one (a : 𝒜 1) (s : ℂ) :
    component 𝒜 0 (s • ofHomogeneous 𝒜 1 a) = 0 := by
  rw [map_smul, component_ofHomogeneous, if_neg zero_ne_one, smul_zero]

/-- For an element `a` of degree one, `exp ((s + t) a) = exp (s a) * exp (t a)`. -/
theorem exp_add_smul_ofHomogeneous_one (a : 𝒜 1) (s t : ℂ) :
    exp ((s + t) • ofHomogeneous 𝒜 1 a) =
      exp (s • ofHomogeneous 𝒜 1 a) * exp (t • ofHomogeneous 𝒜 1 a) := by
  rw [add_smul]
  exact exp_add (component_zero_smul_ofHomogeneous_one a s)
    (component_zero_smul_ofHomogeneous_one a t)
    ((Commute.refl (ofHomogeneous 𝒜 1 a)).smul_left s |>.smul_right t)

/-- For an element `a` of degree one, `exp (s a)` is invertible. -/
theorem isUnit_exp_smul_ofHomogeneous_one (a : 𝒜 1) (s : ℂ) :
    IsUnit (exp (s • ofHomogeneous 𝒜 1 a)) := by
  refine isUnit_of_component_zero_eq_one _ ?_
  rw [component_exp_smul_ofHomogeneous_one]
  simp

/-- For an element `a` of degree one, the term of degree one of `exp (s a)` is `s a`. -/
theorem component_one_exp_smul_ofHomogeneous_one (a : 𝒜 1) (s : ℂ) :
    component 𝒜 1 (exp (s • ofHomogeneous 𝒜 1 a)) = s • (a : A) := by
  rw [component_exp_smul_ofHomogeneous_one]
  simp

/-- For a nonzero element `a` of degree one, `exp (s a) = exp (t a)` only if `s = t`. -/
theorem eq_of_exp_smul_ofHomogeneous_one_eq {a : 𝒜 1} (ha : (a : A) ≠ 0) {s t : ℂ}
    (h : exp (s • ofHomogeneous 𝒜 1 a) = exp (t • ofHomogeneous 𝒜 1 a)) : s = t := by
  have h1 := congrArg (component 𝒜 1) h
  rw [component_one_exp_smul_ofHomogeneous_one, component_one_exp_smul_ofHomogeneous_one] at h1
  by_contra hst
  have h2 : (s - t) • (a : A) = 0 := by rw [sub_smul, h1, sub_self]
  have h3 : (a : A) = 0 := by
    rw [← one_smul ℂ (a : A), ← inv_mul_cancel₀ (sub_ne_zero.2 hst), mul_smul, h2, smul_zero]
  exact ha h3

/-- For a nonzero element `a` of degree one, `exp (2 π i a)` is not `1`. -/
theorem exp_two_pi_I_smul_ofHomogeneous_one_ne_one {a : 𝒜 1} (ha : (a : A) ≠ 0) :
    exp ((2 * Real.pi * Complex.I) • ofHomogeneous 𝒜 1 a) ≠ 1 := by
  intro h
  have h0 : exp ((2 * Real.pi * Complex.I) • ofHomogeneous 𝒜 1 a) =
      exp ((0 : ℂ) • ofHomogeneous 𝒜 1 a) := by rw [h, zero_smul, exp_zero]
  have h1 := eq_of_exp_smul_ofHomogeneous_one_eq ha h0
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
    Complex.I_ne_zero h1

end Exponential

section Plane

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  (U : TopologicalSpace.Opens ℂ)

/-- On an open subset of the plane without the origin, the form `dz / z` is closed. -/
theorem isClosedOneForm_mul_inv (hU : ∀ z : U, (z : ℂ) ≠ 0) :
    IsClosedOneForm 𝓘(ℝ, ℂ) fun z : U =>
      (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹ : ℂ →L[ℝ] ℂ) := by
  intro z
  refine ⟨{w : U | (w : ℂ) / z ∈ Complex.slitPlane}, KZ.isOpen_setOf_div_mem_slitPlane U z, ?_,
    fun w : U => Complex.log (w / z), KZ.contMDiffOn_log_div U z,
    fun w hw => (KZ.hasMFDerivAt_log_div U z hw).mfderiv⟩
  show (z : ℂ) / z ∈ Complex.slitPlane
  rw [div_self (hU z)]
  exact Complex.one_mem_slitPlane

/-- A lift through the exponential of a path in an open subset of the plane without the origin
is locally a branch of the logarithm followed along the path: for a path `γ` with the continuous
lift `Γ`, `exp (Γ t) = γ t`, every time `t` has a neighbourhood on which `Γ s = f (γ s)` for a
function `f` with the differential `dz / z` on an open set that contains `γ t`, namely
`f z = log (z / γ t) + Γ t` where `z / γ t` is not a negative real number. -/
theorem exists_hasMFDerivAt_log_of_exp_eq (hU : ∀ z : U, (z : ℂ) ≠ 0) {x y : U} (γ : Path x y)
    {Γ : unitInterval → ℂ} (hΓ : Continuous Γ) (hexp : ∀ t, Complex.exp (Γ t) = γ t)
    (t : unitInterval) :
    ∃ (V : Set U) (f : U → ℂ), IsOpen V ∧
      (∀ w ∈ V, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f w (ContinuousLinearMap.mul ℝ ℂ (w : ℂ)⁻¹)) ∧
      γ t ∈ V ∧ ∀ᶠ s in 𝓝 t, Γ s = f (γ s) := by
  have hz₀ : ((γ t : U) : ℂ) ≠ 0 := hU _
  refine ⟨{w : U | (w : ℂ) / (γ t : U) ∈ Complex.slitPlane},
    fun w : U => Complex.log ((w : ℂ) / (γ t : U)) + Γ t,
    KZ.isOpen_setOf_div_mem_slitPlane U _, fun w hw => ?_, ?_, ?_⟩
  · exact KZ.hasMFDerivAt_comp_subtype_val U
      (f := fun w : ℂ => Complex.log (w / (γ t : U)) + Γ t)
      ((KZ.hasFDerivAt_log_div hw).add_const (Γ t)).hasMFDerivAt
  · show ((γ t : U) : ℂ) / (γ t : U) ∈ Complex.slitPlane
    rw [div_self hz₀]
    exact Complex.one_mem_slitPlane
  · have h1 : ∀ᶠ s in 𝓝 t, dist (Γ s) (Γ t) < Real.pi :=
      hΓ.continuousAt.eventually (Metric.ball_mem_nhds _ Real.pi_pos)
    filter_upwards [h1] with s hs
    have him : |(Γ s - Γ t).im| < Real.pi :=
      lt_of_le_of_lt (Complex.abs_im_le_norm _) (by rwa [dist_eq_norm] at hs)
    have hlog : Complex.log (((γ s : U) : ℂ) / (γ t : U)) = Γ s - Γ t := by
      rw [← hexp s, ← hexp t, ← Complex.exp_sub]
      exact Complex.log_exp (abs_lt.1 him).1 (abs_lt.1 him).2.le
    show Γ s = Complex.log (((γ s : U) : ℂ) / (γ t : U)) + Γ t
    rw [hlog, sub_add_cancel]

/-- Continuation along a path in the plane without the origin. Let `γ` be a path in an open
subset of the plane without the origin and `Γ` a continuous lift of it through the exponential,
`exp (Γ t) = γ t`. For an element `a` of degree one and a constant `K`, the function
`exp (Γ a) K` on the unit interval follows local solutions of `dF = (dz / z) a · F` along `γ`:
near the time `t` it is the solution `exp (f a) K`, for a local branch `f` of the logarithm,
followed along `γ`. -/
theorem exists_hasMFDerivAt_of_exp_eq (hU : ∀ z : U, (z : ℂ) ≠ 0) (a : 𝒜 1)
    {η : Fin 1 → (z : U) → TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ}
    (hη : ∀ z, η 0 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) {x y : U} (γ : Path x y)
    {Γ : unitInterval → ℂ} (hΓ : Continuous Γ) (hexp : ∀ t, Complex.exp (Γ t) = γ t)
    (K : GradedCompletion 𝒜) (t : unitInterval) :
    ∃ (V : Set U) (F : U → GradedCompletion 𝒜),
      (IsOpen V ∧ ∀ x ∈ V, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
          (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 ((fun _ : Fin 1 => a) j) * F x)) • η j x)) ∧
      γ t ∈ V ∧ ∀ᶠ s in 𝓝 t, exp (Γ s • ofHomogeneous 𝒜 1 a) * K = F (γ s) := by
  obtain ⟨V, f, hV, hf, htV, hev⟩ := exists_hasMFDerivAt_log_of_exp_eq U hU γ hΓ hexp t
  refine ⟨V, fun w : U => exp (f w • ofHomogeneous 𝒜 1 a) * K, ⟨hV, fun w hw φ d => ?_⟩, htV,
    hev.mono fun s hs => by rw [hs]⟩
  have hf' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f w (η 0 w) := by
    rw [hη w]
    exact hf w hw
  exact hasMFDerivAt_component_exp_smul_mul a hf' K φ d

/-- The equation with the form on the right, along a path in the plane without the origin: for
a path `γ` with the continuous lift `Γ` through the exponential, an element `a` of degree one
and a constant `K`, the function `K exp (Γ a)` on the unit interval follows local solutions of
`dF = F · (dz / z) a` along `γ`. -/
theorem exists_hasMFDerivAt_right_of_exp_eq (hU : ∀ z : U, (z : ℂ) ≠ 0) (a : 𝒜 1)
    {η : Fin 1 → (z : U) → TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ}
    (hη : ∀ z, η 0 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) {x y : U} (γ : Path x y)
    {Γ : unitInterval → ℂ} (hΓ : Continuous Γ) (hexp : ∀ t, Complex.exp (Γ t) = γ t)
    (K : GradedCompletion 𝒜) (t : unitInterval) :
    ∃ (V : Set U) (F : U → GradedCompletion 𝒜),
      (IsOpen V ∧ ∀ x ∈ V, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
          (∑ j, φ (component 𝒜 d (F x * ofHomogeneous 𝒜 1 ((fun _ : Fin 1 => a) j))) • η j x)) ∧
      γ t ∈ V ∧ ∀ᶠ s in 𝓝 t, K * exp (Γ s • ofHomogeneous 𝒜 1 a) = F (γ s) := by
  obtain ⟨V, f, hV, hf, htV, hev⟩ := exists_hasMFDerivAt_log_of_exp_eq U hU γ hΓ hexp t
  refine ⟨V, fun w : U => K * exp (f w • ofHomogeneous 𝒜 1 a), ⟨hV, fun w hw φ d => ?_⟩, htV,
    hev.mono fun s hs => by rw [hs]⟩
  have hf' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f w (η 0 w) := by
    rw [hη w]
    exact hf w hw
  exact hasMFDerivAt_component_mul_exp_smul a hf' K φ d

/-- Along a path `γ` in an open subset of the plane without the origin, with the continuous
lift `Γ` through the exponential, a function `J` on the unit interval that follows local
solutions of `dF = (dz / z) a · F` ends with the value `exp ((Γ 1 - Γ 0) a) * J 0`. -/
theorem apply_one_eq_of_exp_eq (hU : ∀ z : U, (z : ℂ) ≠ 0) (a : 𝒜 1)
    {η : Fin 1 → (z : U) → TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ}
    (hη : ∀ z, η 0 z = ContinuousLinearMap.mul ℝ ℂ (z : ℂ)⁻¹) {x y : U} (γ : Path x y)
    {Γ : unitInterval → ℂ} (hΓ : Continuous Γ) (hexp : ∀ t, Complex.exp (Γ t) = γ t)
    {J : unitInterval → GradedCompletion 𝒜}
    (hJ : ∀ t : unitInterval, ∃ (V : Set U) (F : U → GradedCompletion 𝒜),
      (IsOpen V ∧ ∀ x ∈ V, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
          (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 ((fun _ : Fin 1 => a) j) * F x)) • η j x)) ∧
      γ t ∈ V ∧ ∀ᶠ s in 𝓝 t, J s = F (γ s)) :
    J 1 = exp ((Γ 1 - Γ 0) • ofHomogeneous 𝒜 1 a) * J 0 := by
  have hK := exists_hasMFDerivAt_of_exp_eq U hU a hη γ hΓ hexp
    (exp (-Γ 0 • ofHomogeneous 𝒜 1 a) * J 0)
  have h0 : J 0 = exp (Γ 0 • ofHomogeneous 𝒜 1 a) * (exp (-Γ 0 • ofHomogeneous 𝒜 1 a) * J 0) := by
    rw [← mul_assoc, ← exp_add_smul_ofHomogeneous_one, add_neg_cancel, zero_smul, exp_zero,
      one_mul]
  have hJK := eq_of_forall_exists_hasMFDerivAt γ hJ hK h0
  have h1 : J 1 = exp (Γ 1 • ofHomogeneous 𝒜 1 a) * (exp (-Γ 0 • ofHomogeneous 𝒜 1 a) * J 0) :=
    congrFun hJK 1
  rw [h1, ← mul_assoc, ← exp_add_smul_ofHomogeneous_one, sub_eq_add_neg]

end Plane

section Lift

variable (U : TopologicalSpace.Opens ℂ)

/-- Paths in an open subset of the plane without the origin lift through the exponential: for a
path `γ` and a logarithm `ℓ` of its first point there is a continuous `Γ` on the unit interval
with `exp (Γ t) = γ t` and `Γ 0 = ℓ`. -/
theorem exists_continuous_exp_eq (hU : ∀ z : U, (z : ℂ) ≠ 0) {x y : U} (γ : Path x y) {ℓ : ℂ}
    (hℓ : Complex.exp ℓ = x) :
    ∃ Γ : unitInterval → ℂ, Continuous Γ ∧ (∀ t, Complex.exp (Γ t) = γ t) ∧ Γ 0 = ℓ := by
  have hf : Continuous fun z : U => (⟨z, hU z⟩ : {z : ℂ // z ≠ 0}) :=
    continuous_subtype_val.subtype_mk _
  set γ' : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨γ t, hU _⟩, hf.comp γ.continuous⟩
    with hγ'
  have h0 : γ' 0 = (⟨Complex.exp ℓ, ℓ.exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    show ((γ 0 : U) : ℂ) = Complex.exp ℓ
    rw [γ.source, hℓ]
  refine ⟨Complex.isCoveringMap_exp.liftPath γ' ℓ h0, ContinuousMap.continuous _, fun t => ?_,
    Complex.isCoveringMap_exp.liftPath_zero γ' ℓ h0⟩
  have h1 := congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ' ℓ h0) t
  exact congrArg Subtype.val h1

/-- Lifts through the exponential of two homotopic paths in an open subset of the plane without
the origin, with the same first value, have the same last value. -/
theorem apply_one_eq_of_homotopic_of_exp_eq (hU : ∀ z : U, (z : ℂ) ≠ 0) {x y : U}
    {γ δ : Path x y} (h : γ.Homotopic δ) {Γ Δ : unitInterval → ℂ} (hΓ : Continuous Γ)
    (hΓe : ∀ t, Complex.exp (Γ t) = γ t) (hΔ : Continuous Δ)
    (hΔe : ∀ t, Complex.exp (Δ t) = δ t) (h0 : Γ 0 = Δ 0) : Γ 1 = Δ 1 := by
  have hf : Continuous fun z : U => (⟨z, hU z⟩ : {z : ℂ // z ≠ 0}) :=
    continuous_subtype_val.subtype_mk _
  have h' := h.map ⟨_, hf⟩
  have hγ0 : (γ.map hf).toContinuousMap 0 =
      (⟨Complex.exp (Γ 0), (Γ 0).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (hΓe 0).symm
  have hδ0 : (δ.map hf).toContinuousMap 0 =
      (⟨Complex.exp (Γ 0), (Γ 0).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (by rw [h0]; exact (hΔe 0).symm)
  have e1 : Γ = Complex.isCoveringMap_exp.liftPath (γ.map hf).toContinuousMap (Γ 0) hγ0 :=
    (Complex.isCoveringMap_exp.eq_liftPath_iff hγ0).2
      ⟨hΓ, funext fun t => Subtype.ext (hΓe t), rfl⟩
  have e2 : Δ = Complex.isCoveringMap_exp.liftPath (δ.map hf).toContinuousMap (Γ 0) hδ0 :=
    (Complex.isCoveringMap_exp.eq_liftPath_iff hδ0).2
      ⟨hΔ, funext fun t => Subtype.ext (hΔe t), h0.symm⟩
  have key := Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel h' (Γ 0) hγ0 hδ0
  rw [e1, e2]
  exact key

/-- On an open subset of the plane without the origin, the difference of the ends of a lift
through the exponential of a loop based at `x₀` is a function of the class of the loop in the
fundamental group. -/
theorem exists_forall_path_exists_exp_eq (hU : ∀ z : U, (z : ℂ) ≠ 0) (x₀ : U) :
    ∃ w : FundamentalGroup U x₀ → ℂ, ∀ γ : Path x₀ x₀, ∃ Γ : unitInterval → ℂ,
      Continuous Γ ∧ (∀ t, Complex.exp (Γ t) = γ t) ∧
        Γ 1 - Γ 0 = w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  have hℓ : Complex.exp (Complex.log x₀) = x₀ := Complex.exp_log (hU x₀)
  have hg : ∀ g : FundamentalGroup U x₀, ∃ w : ℂ, ∀ γ : Path x₀ x₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g →
      ∃ Γ : unitInterval → ℂ, Continuous Γ ∧ (∀ t, Complex.exp (Γ t) = γ t) ∧
        Γ 1 - Γ 0 = w := by
    intro g
    obtain ⟨γ₀, hγ₀⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
    obtain ⟨Γ₀, hΓ₀, hΓ₀e, hΓ₀0⟩ := exists_continuous_exp_eq U hU γ₀ hℓ
    refine ⟨Γ₀ 1 - Γ₀ 0, fun γ hγ => ?_⟩
    obtain ⟨Γ, hΓ, hΓe, hΓ0⟩ := exists_continuous_exp_eq U hU γ hℓ
    refine ⟨Γ, hΓ, hΓe, ?_⟩
    have hh : γ.Homotopic γ₀ := Path.Homotopic.Quotient.exact (hγ.trans hγ₀.symm)
    rw [apply_one_eq_of_homotopic_of_exp_eq U hU hh hΓ hΓe hΓ₀ hΓ₀e (hΓ0.trans hΓ₀0.symm),
      hΓ0, hΓ₀0]
  choose w hw using hg
  exact ⟨w, fun γ => hw _ γ rfl⟩

/-- On the plane without the origin, there is the loop `t ↦ x₀ exp (2 π i t)`, based at `x₀`,
once around the origin. -/
theorem exists_path_mul_exp
    (x₀ : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) :
    ∃ γ : Path x₀ x₀, ∀ t : unitInterval,
      (γ t : ℂ) = x₀ * Complex.exp (2 * Real.pi * Complex.I * t) := by
  have hx₀ : (x₀ : ℂ) ≠ 0 := x₀.2
  refine ⟨{ toFun := fun t => ⟨x₀ * Complex.exp (2 * Real.pi * Complex.I * t),
              mul_ne_zero hx₀ (Complex.exp_ne_zero _)⟩
            continuous_toFun := Continuous.subtype_mk (by fun_prop) _
            source' := Subtype.ext (by simp)
            target' := Subtype.ext (by simp) }, fun t => rfl⟩

end Lift

end GradedCompletion
