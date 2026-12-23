/-
The representations near an irreducible one are an analytic family.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# The irreducible representations as an analytic variety

The relator of a surface group is an analytic function of the values on the generators, and its
differential is onto at an irreducible representation.  So the representations near it are an
analytic family.

## Main results

* `FurtherTheory.Faithful.exists_levelParametrisation`: analytic parametrisations of level sets.
* `FurtherTheory.Faithful.exists_analyticFamily`: the representations near an irreducible one.
-/

open Filter Topology Matrix FlatConnection Set
open scoped ContDiff Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

/-- The level sets of an analytic function with surjective derivative have analytic
parametrisations. -/
theorem exists_levelParametrisation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ ω f x₀)
    (hs : Function.Surjective (fderiv ℝ f x₀)) :
    ∃ (K : Submodule ℝ E) (ψ : K → E), ContDiffAt ℝ ω ψ 0 ∧ ψ 0 = x₀ ∧
      (∀ᶠ w in 𝓝 0, f (ψ w) = f x₀) ∧ ∀ U ∈ 𝓝 (0 : K), ∀ᶠ x in 𝓝 x₀, f x = f x₀ → x ∈ ψ '' U := by
  have := FiniteDimensional.complete ℝ E
  have := FiniteDimensional.complete ℝ F
  have hker : (fderiv ℝ f x₀).ker.ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional _
  let φ := HasStrictFDerivAt.implicitFunctionDataOfComplemented f (fderiv ℝ f x₀)
    (hf.hasStrictFDerivAt (by simp)) (LinearMap.range_eq_top.2 hs) hker
  have h0 : φ.rightFun x₀ = 0 := by simp [φ]
  have hp : φ.prodFun φ.pt = (f x₀, 0) := Prod.ext rfl h0
  have hr : ContDiffAt ℝ ω φ.rightFun x₀ :=
    (Classical.choose hker).contDiff.contDiffAt.comp x₀ (contDiffAt_id.sub contDiffAt_const)
  have hc : ContDiff ℝ ω fun w : (fderiv ℝ f x₀).ker => (f x₀, w) := by fun_prop
  refine ⟨_, φ.implicitFunction (f x₀), ?_, ?_, ?_, fun U hU => ?_⟩
  · have h1 := φ.contDiffAt_implicitFunction (n := ω) hf hr (by simp)
    rw [hp] at h1
    exact h1.comp 0 hc.contDiffAt
  · have h1 := φ.implicitFunction_apply_image.self_of_nhds
    rwa [show φ.rightFun φ.pt = 0 from h0] at h1
  · have h1 := φ.leftFun_implicitFunction
    rw [hp] at h1
    exact (hc.continuous.tendsto 0).eventually h1
  · filter_upwards [φ.implicitFunction_apply_image,
      hr.continuousAt.eventually (h0.symm ▸ hU : U ∈ 𝓝 (φ.rightFun x₀))] with x h1 h2 h3
    exact ⟨_, h2, h3 ▸ h1⟩

variable {g n : ℕ}

/-- The moved tuple depends analytically on the elements of the Lie algebra. -/
theorem contDiff_moved_omega (a : Tuple g n) (x : Fin g × Fin 2) :
    ContDiff ℝ ω fun X => (moved a X x).1 := by
  have h1 : ContDiff ℝ ω fun X : suAlgebra n => (suExp X).1 := contDiff_iff_contDiffAt.2 fun X =>
    (NormedSpace.exp_analytic (𝕂 := ℝ) (X : Matrix (Fin n) (Fin n) ℂ)).contDiffAt.comp X
      (suAlgebra n).subtypeL.contDiff.contDiffAt
  exact (h1.comp (contDiff_apply ℝ (suAlgebra n) x)).mul contDiff_const

/-- Near one an element of `SU(n)` is determined by a projection to the Lie algebra. -/
theorem eventually_eq_one_of_proj {P : Matrix (Fin n) (Fin n) ℂ →L[ℝ] suAlgebra n}
    (hP : ∀ X : suAlgebra n, P X.1 = X) :
    ∀ᶠ A in 𝓝 (1 : specialUnitaryGroup (Fin n) ℂ), P A.1 = P 1 → A = 1 := by
  obtain ⟨log, hl1, hl2, hl3, hl4⟩ := exists_suLog n
  have h1 : HasStrictFDerivAt (fun X : suAlgebra n => P (suExp X).1)
      (ContinuousLinearEquiv.refl ℝ (suAlgebra n) : suAlgebra n →L[ℝ] suAlgebra n) 0 := by
    refine (P.contDiff.comp contDiff_suExp).contDiffAt.hasStrictFDerivAt' ?_ (n := ∞) (by simp)
    exact (P.hasFDerivAt.comp (0 : suAlgebra n) hasFDerivAt_suExp).congr_fderiv
      (ContinuousLinearMap.ext hP)
  have h2 : Tendsto (fun A : specialUnitaryGroup (Fin n) ℂ => log A.1) (𝓝 1) (𝓝 0) := by
    have h3 : ContinuousAt log (1 : specialUnitaryGroup (Fin n) ℂ).1 :=
      hl4.self_of_nhds.continuousAt
    have := (h3.comp continuous_subtype_val.continuousAt).tendsto
    simpa [hl1, Function.comp_def] using this
  filter_upwards [hl3, h2.eventually h1.eventually_left_inverse] with A h3 h4 h5
  have h6 := h1.eventually_left_inverse.self_of_nhds
  rw [suExp_zero] at h6
  rw [h3, h5] at h4
  rw [← h3, ← h4]
  exact (congrArg suExp h6).trans suExp_zero

/-- **The representations near an irreducible one are an analytic family.** -/
theorem exists_analyticFamily {a : Tuple g n}
    (ha : ∀ X : suAlgebra n, (∀ x, suAd n (a x) X = X) → X = 0) :
    ∃ (K : Submodule ℝ (Fin g × Fin 2 → suAlgebra n)) (ψ : K → Tuple g n),
      (∀ x, ContDiffAt ℝ ω (fun w => (ψ w x).1) 0) ∧ ψ 0 = a ∧
      (∀ᶠ w in 𝓝 0, FreeGroup.lift (ψ w) (FreeGroup.mk (surfaceWord g)) =
        FreeGroup.lift a (FreeGroup.mk (surfaceWord g))) ∧
      ∀ U ∈ 𝓝 (0 : K), ∀ᶠ b in 𝓝 a, FreeGroup.lift b (FreeGroup.mk (surfaceWord g)) =
        FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) → b ∈ ψ '' U := by
  set r : FreeGroup (Fin g × Fin 2) := FreeGroup.mk (surfaceWord g)
  obtain ⟨log, hl1, hl2, hl3, hl4⟩ := exists_suLog n
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) (suAlgebra n)
  let B : (Fin g × Fin 2 → suAlgebra n) → specialUnitaryGroup (Fin n) ℂ := fun X =>
    FreeGroup.lift (moved a X) r * (FreeGroup.lift a r)⁻¹
  have hB0 : B 0 = 1 := by simp [B]
  have hBs : ContDiff ℝ ω fun X => (B X).1 := contDiff_iff_contDiffAt.2 fun X =>
    (contDiffAt_lift (fun x => (contDiff_moved_omega a x).contDiffAt) r).mul contDiffAt_const
  have hBc : Continuous B := continuous_induced_rng.2 hBs.continuous
  let f : (Fin g × Fin 2 → suAlgebra n) → suAlgebra n := fun X => P (B X).1
  have hf : ContDiffAt ℝ ω f 0 := (P.contDiff.comp hBs).contDiffAt
  have hf0 : f 0 = P 1 := by simp [f, hB0]
  have hfd : (fderiv ℝ f 0).toLinearMap = relatorMap a := by
    refine LinearMap.ext fun V => ?_
    obtain ⟨u, hu, huc⟩ := exists_variation (U := moved a) (p := 0)
      (fun x => (contDiff_moved a x).differentiable (by simp) 0) V
    rw [moved_zero] at huc
    have hux : (fun x => u (FreeGroup.of x)) = V := funext fun x => Subtype.ext (by
      have h := (hu (FreeGroup.of x)).2
      simp only [FreeGroup.lift_apply_of, moved_zero, hasFDerivAt_moved] at h
      have h' := congrArg (fun M => M * star (a x).1) h
      simpa [mul_assoc, su_mul_star] using h'.symm)
    rw [← hux, relatorMap_apply huc, hux]
    have h1 := P.hasFDerivAt.comp (0 : Fin g × Fin 2 → suAlgebra n)
      ((hu r).1.hasFDerivAt.mul_const' (star (FreeGroup.lift a r).1))
    refine (DFunLike.congr_fun (HasFDerivAt.fderiv (f := f) h1) V).trans ?_
    refine Eq.trans (congrArg P ?_) (hP (u r))
    refine (congrArg (· * star (FreeGroup.lift a r).1) (hu r).2).trans ?_
    rw [moved_zero, mul_assoc, su_mul_star, mul_one]
  have hs : Function.Surjective (fderiv ℝ f 0) := by
    have := surjective_relatorMap ha
    rwa [← hfd] at this
  obtain ⟨K, ψ, h1, h2, h3, h4⟩ := exists_levelParametrisation hf hs
  refine ⟨K, fun w => moved a (ψ w), fun x => ?_, ?_, ?_, fun U hU => ?_⟩
  · exact (contDiff_moved_omega a x).contDiffAt.comp 0 h1
  · simp only [h2, moved_zero]
  · have h5 : Tendsto (fun w => B (ψ w)) (𝓝 0) (𝓝 1) := by
      have := (hBc.continuousAt.comp h1.continuousAt).tendsto
      simpa [h2, hB0, Function.comp_def] using this
    filter_upwards [h3, h5.eventually (eventually_eq_one_of_proj hP)] with w h6 h7
    exact mul_inv_eq_one.1 (h7 (h6.trans hf0))
  · have := isTopologicalGroup_su (n := n)
    have h0 : ∀ x, Tendsto (fun b : Tuple g n => b x * (a x)⁻¹) (𝓝 a) (𝓝 1) := fun x =>
      ((continuous_apply x).mul continuous_const).tendsto' _ _ (mul_inv_cancel _)
    have h5 : Tendsto (fun (b : Tuple g n) x => log (b x * (a x)⁻¹).1) (𝓝 a) (𝓝 0) :=
      tendsto_pi_nhds.2 fun x => (hl1 ▸ hl4.self_of_nhds.continuousAt.tendsto :
        Tendsto log (𝓝 1) (𝓝 0)).comp ((continuous_subtype_val.tendsto' _ _ rfl).comp (h0 x))
    have h6 : ∀ᶠ b in 𝓝 a, moved a (fun x => log (b x * (a x)⁻¹).1) = b := by
      filter_upwards [eventually_all.2 fun x => (h0 x).eventually hl3] with b hb
      exact funext fun x => by rw [moved, hb, inv_mul_cancel_right]
    filter_upwards [h5.eventually (h4 U hU), h6] with b h7 h8 h9
    obtain ⟨w, hw, hwb⟩ := h7 (by
      simp only [f, B, h8, h9, moved_zero])
    exact ⟨w, hw, by simp only [hwb, h8]⟩

end FurtherTheory.Faithful
