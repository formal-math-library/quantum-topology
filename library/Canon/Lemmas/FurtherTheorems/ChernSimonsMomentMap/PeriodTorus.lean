/-
The torus of the periods of flat connections on the circle bundle of the torus.
-/
import Canon.Geometry.Manifold.Symplectic.Hamiltonian
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.Moduli
import Canon.Lemmas.Manifold.CoordinateTwoForm
import Canon.Lemmas.Manifold.SubmersionDescent
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.PeriodForm

/-!
# The torus of periods

The periods of a connection of the circle bundle on the torus, up to integers, are a point of the
two-torus. Two flat connections have the same point exactly when they are gauge equivalent, locally
a flat connection can be chosen smoothly for each point, and the form `-2 ∫ ⟨a ∧ b⟩` of the level
one is on flat connections the pullback of `-2 dp₀ ∧ dp₁`.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.exists_periodArea`: the symplectic forms `c dp₀ ∧ dp₁`.
* `FurtherTheorems.ChernSimonsMomentMap.proj_periods_eq_iff`: the gauge classes.
* `FurtherTheorems.ChernSimonsMomentMap.exists_periodSection`: local choices of flat connections.
* `FurtherTheorems.ChernSimonsMomentMap.pullback_periodArea`: the two-form on flat connections.
* `FurtherTheorems.ChernSimonsMomentMap.exists_isPullback_ne`: gauge transformations move every
  connection.
-/

open Bundle Set ChernSimons ChernSimons.CircleTorus
open FurtherTheory.ChernSimons.TorusModuli
open Manifold (FlatTorus)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

attribute [local instance] torusAction

/-- The constant two-forms on the torus other than zero are symplectic. -/
theorem exists_periodArea {c : ℝ} (hc : c ≠ 0) : ∃ σ : SymplecticForm (𝓡 2) (FlatTorus 2),
    ∀ q (x y : Plane), σ.toFun q ![x, y] = c * (x 0 * y 1 - x 1 * y 0) := by
  let φ : Plane [⋀^Fin 2]→L[ℝ] ℝ := c • (Manifold.CoordinateForm.coordForm ℝ 0 1)
    |>.compContinuousLinearMap (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
  have hφ : ∀ x y : Plane, φ ![x, y] = c * (x 0 * y 1 - x 1 * y 0) := fun x y => by
    have h := Manifold.CoordinateForm.coordForm_apply ℝ (0 : Fin 2) 1 (fun i => x i) fun i => y i
    have e : φ ![x, y] =
        c * Manifold.CoordinateForm.coordForm ℝ 0 1 ![fun i => x i, fun i => y i] :=
      congrArg (fun f => c * Manifold.CoordinateForm.coordForm ℝ 0 1 f)
        (funext fun i => by fin_cases i <;> rfl)
    rw [e, h]
    ring
  let η (q : FlatTorus 2) : TangentSpace (𝓡 2) q [⋀^Fin 2]→L[ℝ] ℝ := φ
  have hη : FlatTorus.pullback (Manifold.extDeriv (𝓡 2) η) = FlatTorus.pullback 0 :=
    (FlatTorus.pullback_extDeriv η).trans <| funext fun z => by
      show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun _ => φ) z) = 0
      rw [fderiv_fun_const, Pi.zero_apply,
        ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  obtain ⟨σ, hσ⟩ := Manifold.exists_symplecticForm (η := η)
    ((FlatTorus.isSmoothForm_iff _).2 contDiff_const) (FlatTorus.pullback_injective hη)
    fun q (v : Plane) hv => by
      have h0 := (hφ v (axis 1)).symm.trans (hv (axis 1))
      have h1 := (hφ v (axis 0)).symm.trans (hv (axis 0))
      refine PiLp.ext fun i => ?_
      fin_cases i
      · exact show v 0 = 0 by simpa [axis, hc] using h0
      · exact show v 1 = 0 by simpa [axis, hc] using h1
  exact ⟨σ, fun q x y => by rw [hσ]; exact hφ x y⟩

/-- Flat connections have the same periods up to integers exactly when they are gauge
equivalent. -/
theorem proj_periods_eq_iff {A A' : torusBundle.Connection}
    (hA : A.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth)
    (hA' : A'.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth) :
    FlatTorus.proj (periods A) = FlatTorus.proj (periods A') ↔
      ∃ φ, torusBundle.IsPullback φ A' A :=
  ⟨fun e => exists_isPullback hA' hA e.symm, fun ⟨_, hφ⟩ => (proj_periods_of_isPullback hφ).symm⟩

/-- Near every point of the torus there is a smooth choice of flat connections with these
periods. -/
theorem exists_periodSection {T : Set torusBundle.Connection} (hT : ∀ p, model p ∈ T)
    (m : FlatTorus 2) : ∃ (U : Set (FlatTorus 2)) (s : FlatTorus 2 → T), IsOpen U ∧ m ∈ U ∧
      (∀ x ∈ U, FlatTorus.proj (periods (s x).1) = x) ∧
      ContMDiffOn ((𝓡 2).prod torusBundle.IQ.tangent) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun z : FlatTorus 2 × TangentBundle torusBundle.IQ torusBundle.bundle.E =>
          @id (EuclideanSpace ℝ (Fin 1)) ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ) := by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective m
  obtain ⟨Φ, hz, hΦ⟩ := FlatTorus.isLocalDiffeomorph_proj (d := 2) ∞ z
  refine ⟨Φ.target, fun x => ⟨model (Φ.symm x), hT _⟩, Φ.open_target, ?_,
    fun x hx => (congrArg _ (periods_model _)).trans
      ((hΦ (Φ.map_target hx)).trans (Φ.right_inv hx)), ?_⟩
  · rw [hΦ hz]
    exact Φ.map_source hz
  · exact isSmoothFamily_model.comp_contMDiffOn (f := fun z : FlatTorus 2 ×
      TangentBundle torusBundle.IQ torusBundle.bundle.E => (Φ.symm z.1, z.2))
      ((Φ.contMDiffOn_invFun.comp contMDiffOn_fst fun z hz => hz.1).prodMk contMDiffOn_snd)

/-- No connection is fixed by all gauge transformations. -/
theorem exists_isPullback_ne (A : torusBundle.Connection) :
    ∃ φ A', torusBundle.IsPullback φ A' A ∧ A' ≠ A := by
  have hper : ∀ z z' : Plane, FlatTorus.proj z = FlatTorus.proj z' →
      Circle.exp (2 * Real.pi * z 0) = Circle.exp (2 * Real.pi * z' 0) := fun z z' h => by
    obtain ⟨m, hm⟩ := FlatTorus.proj_eq_proj_iff.1 h 0
    exact Circle.exp_eq_exp.2 ⟨-m, by push_cast; rw [← hm]; ring⟩
  let φ := phaseGauge (fun z => 2 * Real.pi * z 0) (by fun_prop) hper
  obtain ⟨A', hA'⟩ := SurfaceBundle.exists_isPullback φ A
  refine ⟨φ, A', hA', ?_⟩
  rintro rfl
  obtain ⟨c, -, hc⟩ := (hasSmallestStabiliser _ φ).1 hA'
  have h : ∀ z : Plane, Circle.exp (2 * Real.pi * z 0) = c (FlatTorus.proj z) := fun z => by
    have e : multiplier (fun z => 2 * Real.pi * z 0) (FlatTorus.proj z) * 1 =
      1 * c (FlatTorus.proj z) := congrArg Prod.snd (hc (FlatTorus.proj z, (1 : Circle)))
    rwa [mul_one, one_mul, multiplier_proj hper] at e
  have e := (h ((1 / 2 : ℝ) • axis 0)).trans (((c.isLocallyConstant.comp_continuous
    (FlatTorus.continuous_proj (d := 2))).apply_eq_of_preconnectedSpace _ 0).trans (h 0).symm)
  have e' := congrArg (fun z : Circle => (z : ℂ)) e
  simp only [axis, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one,
    PiLp.zero_apply, mul_zero, Circle.exp_zero, Circle.coe_exp, Circle.coe_one] at e'
  rw [show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) = Real.pi by push_cast; ring,
    Complex.exp_pi_mul_I] at e'
  norm_num at e'

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {γ : V → torusBundle.Connection}

/-- The derivative of the periods of a smooth family are the periods of the variation. -/
theorem fderiv_periods_apply (hγ : torusBundle.IsSmoothFamily γ) {v x : V}
    {a : torusBundle.Variation} (ha : torusBundle.HasVariation γ v x a) :
    fderiv ℝ (fun v => periods (γ v)) v x = varPeriods a := by
  have hp : DifferentiableAt ℝ (fun v => periods (γ v)) v :=
    (contDiff_periods hγ).differentiable (by simp) v
  have hl : HasDerivAt (fun t : ℝ => v + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add v
  have hd : HasDerivAt (fun t : ℝ => periods (γ (v + t • x)))
      (fderiv ℝ (fun v => periods (γ v)) v x) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun t : ℝ => v + t • x) 0 hp.hasFDerivAt hl (by simp)
  refine hd.deriv.symm.trans (fderiv_periods (γ := fun t : ℝ => γ (v + t • x))
    (SurfaceBundle.IsSmoothFamily.comp hγ
      (contDiff_const.add (contDiff_id.smul contDiff_const))) fun q u => ?_)
  simpa using ha q u

/-- On variations of smooth families of flat connections the form `-2 ∫ ⟨a ∧ b⟩` of the level one is
given by the periods. -/
theorem atiyahBottForm_eq_varPeriods
    {w : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm torusBundle CircleLevel.levelForm w) (hγ : torusBundle.IsSmoothFamily γ)
    (hflat : ∀ v, (γ v).1 ∈
      torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth)
    {v x y : V} {a b : torusBundle.Variation} (ha : torusBundle.HasVariation γ v x a)
    (hb : torusBundle.HasVariation γ v y b) :
    w a b = -2 * (varPeriods a 0 * varPeriods b 1 - varPeriods a 1 * varPeriods b 0) := by
  have hc : ∀ {x : V} {a : torusBundle.Variation}, torusBundle.HasVariation γ v x a → a.1 ∈
      torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth (γ v).1 :=
    FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ hflat
  have hA := hc ha
  have hB := hc hb
  have h : w a b + 2 * (varPeriods a 0 * varPeriods b 1 - varPeriods a 1 * varPeriods b 0) = 0 :=
    add_periodForm_of_closed hw (A := γ v) hA hB
  linarith

/-- The points of a smooth family of flat connections in the torus of periods are smooth, and along
it the form `-2 ∫ ⟨a ∧ b⟩` of the level one is the pullback of `-2 dp₀ ∧ dp₁`. -/
theorem pullback_periodArea {w : torusBundle.Variation →ₗ[ℝ] torusBundle.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm torusBundle CircleLevel.levelForm w)
    {σ : SymplecticForm (𝓡 2) (FlatTorus 2)}
    (hσ : ∀ q (x y : Plane), σ.toFun q ![x, y] = -2 * (x 0 * y 1 - x 1 * y 0))
    (hγ : torusBundle.IsSmoothFamily γ) (hflat : ∀ v, (γ v).1 ∈
      torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth) :
    ContMDiff 𝓘(ℝ, V) (𝓡 2) ∞ (fun v => FlatTorus.proj (periods (γ v))) ∧
    ∀ (v x y : V) (a b : torusBundle.Variation), torusBundle.HasVariation γ v x a →
      torusBundle.HasVariation γ v y b → σ.toFun (FlatTorus.proj (periods (γ v)))
        ![mfderiv 𝓘(ℝ, V) (𝓡 2) (fun v => FlatTorus.proj (periods (γ v))) v x,
          mfderiv 𝓘(ℝ, V) (𝓡 2) (fun v => FlatTorus.proj (periods (γ v))) v y] = w a b := by
  refine ⟨(FlatTorus.contMDiff_proj ∞).comp (contDiff_periods hγ).contMDiff,
    fun v x y a b ha hb => ?_⟩
  have hd : ∀ {x : V} {a : torusBundle.Variation}, torusBundle.HasVariation γ v x a →
      @id Plane (mfderiv 𝓘(ℝ, V) (𝓡 2) (fun v => FlatTorus.proj (periods (γ v))) v x) =
        varPeriods a := fun {x a} ha => by
    have h := mfderiv_comp_apply (I' := 𝓡 2) (g := (FlatTorus.proj : Plane → FlatTorus 2))
      (f := fun v => periods (γ v)) v ((FlatTorus.contMDiff_proj ∞).mdifferentiableAt (by simp))
      ((contDiff_periods hγ).contMDiff.mdifferentiableAt (by simp)) x
    rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at h
    exact Eq.trans h (fderiv_periods_apply hγ ha)
  exact (hσ _ _ _).trans ((congrArg₂ (fun X Y : Plane => -2 * (X 0 * Y 1 - X 1 * Y 0)) (hd ha)
    (hd hb)).trans (atiyahBottForm_eq_varPeriods hw hγ hflat ha hb).symm)

end FurtherTheorems.ChernSimonsMomentMap
