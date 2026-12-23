/-
Periods of connections of the circle bundle on the torus.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.Coefficient
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Periods of circle connections on the torus

The periods of a connection are the integrals of its one-form along the two coordinate circles,
over `2π`.  Gauge transformations change them by integers, flat connections with periods that
differ by integers are gauge equivalent, and every pair of numbers is the pair of periods of a
flat translate of the product connection.  The periods of a closed variation vanish exactly when
it is exact.

## Main definitions

* `FurtherTheory.ChernSimons.TorusModuli.periods`, `varPeriods`: the periods.
* `FurtherTheory.ChernSimons.TorusModuli.model`: the translate with given periods.

## Main results

* `FurtherTheory.ChernSimons.TorusModuli.exists_isPullback_iff`: the orbits of flat connections.
* `FurtherTheory.ChernSimons.TorusModuli.varPeriods_eq_zero_iff`: the exact variations.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.ChernSimons.TorusModuli

open _root_.ChernSimons _root_.ChernSimons.CircleTorus

attribute [local instance] torusAction

/-- The coordinate vectors of the plane. -/
def axis (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- The integrals of a one-form over the two axes, over `2π`. -/
def period (c : Plane → Plane →L[ℝ] ℝ) : Plane :=
  WithLp.toLp 2 fun i => (2 * π)⁻¹ * ∫ s in (0 : ℝ)..1, c (s • axis i) (axis i)

/-- The coordinates of the periods. -/
theorem period_apply (c : Plane → Plane →L[ℝ] ℝ) (i : Fin 2) :
    period c i = (2 * π)⁻¹ * ∫ s in (0 : ℝ)..1, c (s • axis i) (axis i) := rfl

/-- The periods of a connection. -/
def periods (A : torusBundle.Connection) : Plane := period (coeff A)

/-- The values of a continuous one-form along an axis are integrable. -/
theorem intervalIntegrable_axis {c : Plane → Plane →L[ℝ] ℝ} (hc : Continuous c) (i : Fin 2) :
    IntervalIntegrable (fun s : ℝ => c (s • axis i) (axis i)) MeasureTheory.volume 0 1 :=
  ((hc.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).intervalIntegrable
    0 1

/-- The periods are additive. -/
theorem period_add {c c' : Plane → Plane →L[ℝ] ℝ} (hc : Continuous c) (hc' : Continuous c') :
    period (fun z => c z + c' z) = period c + period c' :=
  PiLp.ext fun i => by
    simp only [period_apply, PiLp.add_apply, add_apply,
      intervalIntegral.integral_add (intervalIntegrable_axis hc i) (intervalIntegrable_axis hc' i),
      mul_add]

/-- The periods of a variation, linearly. -/
def varPeriods : torusBundle.Variation →ₗ[ℝ] Plane where
  toFun a := period (varCoeff a)
  map_add' a b := by
    rw [show varCoeff (a + b) = fun z => varCoeff a z + varCoeff b z from
      funext (varCoeff_add a b)]
    exact period_add (contDiff_varCoeff a).continuous (contDiff_varCoeff b).continuous
  map_smul' r a := PiLp.ext fun i => by
    simp only [period_apply, RingHom.id_apply, PiLp.smul_apply, varCoeff_smul,
      smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
    ring

/-- A primitive gives the periods as differences of its values. -/
theorem period_eq_of_hasFDerivAt {c : Plane → Plane →L[ℝ] ℝ} (hc : Continuous c) {θ : Plane → ℝ}
    (h : ∀ z, HasFDerivAt θ (c z) z) (i : Fin 2) :
    period c i = (2 * π)⁻¹ * (θ (axis i) - θ 0) := by
  rw [period_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => θ (s • axis i)) (fun s _ => ?_) (intervalIntegrable_axis hc i), one_smul,
    zero_smul]
  exact (h _).comp_hasDerivAt s (by simpa using (hasDerivAt_id s).smul_const (axis i))

/-- A closed one-form of the plane has a smooth primitive. -/
theorem exists_primitive {c : Plane → Plane →L[ℝ] ℝ} (hc : ContDiff ℝ ∞ c)
    (h : ∀ z u v, fderiv ℝ c z u v = fderiv ℝ c z v u) :
    ∃ θ : Plane → ℝ, ContDiff ℝ ∞ θ ∧ ∀ z, HasFDerivAt θ (c z) z := by
  obtain ⟨θ, hθ⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hc.differentiable (by simp)).differentiableOn fun a _ => h a
  have hd : ∀ z, HasFDerivAt θ (c z) z := fun z => hθ z trivial
  refine ⟨θ, contDiff_infty_iff_fderiv.2 ⟨fun z => (hd z).differentiableAt, ?_⟩, hd⟩
  rwa [show fderiv ℝ θ = c from funext fun z => (hd z).fderiv]

/-- A function with periodic differential changes by a constant under a lattice translation, by
the combination of its changes along the axes. -/
theorem primitive_translate {c : Plane → Plane →L[ℝ] ℝ}
    (hper : ∀ z z', FlatTorus.proj z = FlatTorus.proj z' → c z = c z') {θ : Plane → ℝ}
    (h : ∀ z, HasFDerivAt θ (c z) z) {z z' : Plane} (hzz : FlatTorus.proj z = FlatTorus.proj z') :
    ∃ m : Fin 2 → ℤ, θ z' = θ z + ∑ i, (m i : ℝ) * (θ (axis i) - θ 0) := by
  have hconst : ∀ l : Plane, FlatTorus.proj l = (0 : FlatTorus 2) → ∀ x,
      θ (x + l) = θ x + (θ l - θ 0) := fun l hl x => by
    have hd : ∀ y, HasFDerivAt (fun y => θ (y + l) - θ y) (0 : Plane →L[ℝ] ℝ) y := fun y => by
      have := ((h (y + l)).comp y ((hasFDerivAt_id y).add_const l)).sub (h y)
      rwa [ContinuousLinearMap.comp_id, hper (y + l) y
        (by rw [FlatTorus.proj_add, hl, add_zero]), sub_self] at this
    have := is_const_of_fderiv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).fderiv)
      x 0
    simp only [zero_add] at this
    linarith
  have hax : ∀ i, FlatTorus.proj (axis i) = (0 : FlatTorus 2) := fun i => by
    have := FlatTorus.proj_add_single_one (0 : Plane) i
    rwa [zero_add, FlatTorus.proj_zero] at this
  have hmul : ∀ (i : Fin 2) (k : ℤ) x, θ (x + (k : ℝ) • axis i) = θ x + k * (θ (axis i) - θ 0) := by
    intro i k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      push_cast at ih ⊢
      rw [add_smul, one_smul, ← add_assoc, hconst _ (hax i), ih]
      ring
    | pred n ih =>
      intro x
      push_cast at ih ⊢
      have := hconst _ (hax i) (x + (-(n : ℝ) - 1) • axis i)
      rw [add_assoc, show (-(n : ℝ) - 1) • axis i + axis i = (-(n : ℝ)) • axis i by
        rw [sub_smul, one_smul, sub_add_cancel], ih] at this
      linarith
  choose m hm using FlatTorus.proj_eq_proj_iff.1 hzz
  refine ⟨m, ?_⟩
  have e : z' = z + (m 0 : ℝ) • axis 0 + (m 1 : ℝ) • axis 1 := PiLp.ext fun j => by
    fin_cases j <;> simp [axis, ← hm]
  rw [e, hmul, hmul, Fin.sum_univ_two]
  ring

/-- The logarithm of a gauge transformation has periodic exponential. -/
theorem exp_periodic {φ : torusBundle.Gauge} {θ : Plane → ℝ}
    (hθ : ∀ z, φ.toDiffeomorph (torusCover (z, 0)) = torusCover (z, θ z)) {z z' : Plane}
    (h : FlatTorus.proj z = FlatTorus.proj z') : Circle.exp (θ z) = Circle.exp (θ z') := by
  have e : torusCover (z, (0 : ℝ)) = torusCover (z', (0 : ℝ)) := Prod.ext h rfl
  have := (hθ z).symm.trans ((congrArg φ.toDiffeomorph e).trans (hθ z'))
  exact congrArg Prod.snd this

/-- Gauge transformations change the periods by integers. -/
theorem proj_periods_of_isPullback {φ : torusBundle.Gauge} {A' A : torusBundle.Connection}
    (h : torusBundle.IsPullback φ A' A) :
    FlatTorus.proj (periods A') = FlatTorus.proj (periods A) := by
  obtain ⟨θ, hθd, hφ, hc⟩ := exists_phase h
  have hdiff : Continuous (fderiv ℝ θ) := hθd.continuous_fderiv (by simp)
  rw [periods, periods, show coeff A' = fun z => coeff A z + fderiv ℝ θ z from funext hc,
    period_add (contDiff_coeff A).continuous hdiff]
  refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_periodic hφ (z := 0) (z' := axis i) (by
    have := FlatTorus.proj_add_single_one (0 : Plane) i
    rw [zero_add] at this
    exact this.symm))
  refine ⟨m, ?_⟩
  rw [PiLp.add_apply, period_eq_of_hasFDerivAt hdiff
    (fun z => (hθd.differentiable (by simp) z).hasFDerivAt) i]
  have : θ (axis i) - θ 0 = -(m * (2 * π)) := by linarith
  rw [this]
  field_simp
  ring

/-- Flat connections with periods that differ by integers are gauge equivalent. -/
theorem exists_isPullback {A' A : torusBundle.Connection}
    (hA' : A'.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth)
    (hA : A.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth)
    (h : FlatTorus.proj (periods A') = FlatTorus.proj (periods A)) :
    ∃ φ, torusBundle.IsPullback φ A' A := by
  set c : Plane → Plane →L[ℝ] ℝ := fun z => coeff A' z - coeff A z with hcdef
  have hc : ContDiff ℝ ∞ c := (contDiff_coeff A').sub (contDiff_coeff A)
  have hd : ∀ B, DifferentiableAt ℝ (coeff B) = fun _ => True := fun B => funext fun z =>
    eq_true ((contDiff_coeff B).differentiable (by simp) z)
  have hsym : ∀ z u v, fderiv ℝ c z u v = fderiv ℝ c z v u := fun z u v => by
    rw [hcdef, fderiv_fun_sub (by simp [hd]) (by simp [hd])]
    simp only [sub_apply, (flat_iff A').1 hA' z u v, (flat_iff A).1 hA z u v]
  obtain ⟨θ, hθd, hθ⟩ := exists_primitive hc hsym
  have hper : ∀ z z', FlatTorus.proj z = FlatTorus.proj z' → c z = c z' := fun z z' e => by
    simp only [hcdef, coeff_congr A e, coeff_congr A' e]
  have hexp : ∀ z z', FlatTorus.proj z = FlatTorus.proj z' →
      Circle.exp (θ z) = Circle.exp (θ z') := fun z z' e => by
    obtain ⟨m, hm⟩ := primitive_translate hper hθ e
    choose k hk using FlatTorus.proj_eq_proj_iff.1 h
    have hi : ∀ i, θ (axis i) - θ 0 = -(k i * (2 * π)) := fun i => by
      have e1 := period_eq_of_hasFDerivAt hc.continuous hθ i
      have e2 : period c i = periods A' i - periods A i := by
        have := congrArg (fun p : Plane => p i) (period_add hc.continuous
          (contDiff_coeff A).continuous)
        simp only [hcdef, sub_add_cancel, PiLp.add_apply] at this
        exact eq_sub_of_add_eq this.symm
      rw [e2] at e1
      rw [← hk i]
      field_simp at e1
      linarith
    refine Circle.exp_eq_exp.2 ⟨∑ i, m i * k i, ?_⟩
    rw [hm]
    simp only [hi, Fin.sum_univ_two]
    push_cast
    ring
  refine ⟨_, isPullback_phaseGauge hθd hexp fun z => ?_⟩
  rw [(hθ z).fderiv, hcdef]
  exact (add_sub_cancel _ _).symm

/-- The translate of the product connection with given periods. -/
def model (p : Plane) : torusBundle.Connection :=
  SurfaceBundle.affineSquare flatConnection ((2 * π * CircleLevel.expSpeed) • coordVariation 0)
    ((2 * π * CircleLevel.expSpeed) • coordVariation 1) (p 0, p 1)

/-- The translates form a smooth family. -/
theorem isSmoothFamily_model : torusBundle.IsSmoothFamily model :=
  (SurfaceBundle.affineSquare_spec flatConnection _ _).1.comp
    ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.prodMk
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff)

/-- The one-form of a translate has constant coefficients. -/
theorem coeff_model (p z e : Plane) : coeff (model p) z e = 2 * π * (p 0 * e 0 + p 1 * e 1) := by
  have hdiff : diff (model p) = (p 0 * (2 * π * CircleLevel.expSpeed)) • coordVariation 0 +
      (p 1 * (2 * π * CircleLevel.expSpeed)) • coordVariation 1 := Subtype.ext (by
    show ((p 0 • ((2 * π * CircleLevel.expSpeed) • coordVariation 0) +
      p 1 • ((2 * π * CircleLevel.expSpeed) • coordVariation 1) : torusBundle.Variation).1 +ᵥ
        flatConnection.1) - flatConnection.1 = _
    rw [vadd_eq_add, add_sub_cancel_right, smul_smul, smul_smul])
  have := CircleLevel.expSpeed_ne_zero
  show varCoeff (diff (model p)) z e = _
  rw [hdiff, varCoeff_add, varCoeff_smul, varCoeff_smul]
  simp only [add_apply, smul_apply, smul_eq_mul, varCoeff_coordVariation]
  field_simp

/-- It is flat. -/
theorem model_mem_flatConnections (p : Plane) :
    (model p).1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth :=
  (flat_iff _).2 fun z u v => by
    rw [show coeff (model p) = fun _ => coeff (model p) 0 from funext fun y =>
      ContinuousLinearMap.ext fun e => (coeff_model p y e).trans (coeff_model p 0 e).symm]
    simp

/-- Its periods are the given numbers. -/
theorem periods_model (p : Plane) : periods (model p) = p := PiLp.ext fun i => by
  simp only [periods, period_apply, coeff_model, intervalIntegral.integral_const, sub_zero,
    one_smul]
  fin_cases i <;> · simp [axis]; field_simp

/-- Every connection is fixed by exactly the locally constant gauge transformations. -/
theorem hasSmallestStabiliser (A : torusBundle.Connection) :
    torusBundle.HasSmallestStabiliser A := by
  intro φ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact isLocallyConstantCentral_of_translate (a := diff A)
      (by show A.1 = flatConnection.1 + (A.1 - flatConnection.1); abel) h
  · obtain ⟨c, -, hφ⟩ := h
    obtain ⟨A', hA'⟩ := SurfaceBundle.exists_isPullback φ A
    obtain ⟨θ, hθd, hθ, hco⟩ := exists_phase hA'
    have hconst : ∀ z, Circle.exp (θ z) = Circle.exp (θ 0) := fun z => by
      have hc : IsLocallyConstant fun z : Plane => c (FlatTorus.proj z) :=
        c.isLocallyConstant.comp_continuous FlatTorus.continuous_proj
      have e : ∀ z, Circle.exp (θ z) = c (FlatTorus.proj z) := fun z => by
        have e1 : φ.toDiffeomorph (torusCover (z, 0)) =
            op (c (FlatTorus.proj z)) • torusCover (z, 0) := hφ _
        rw [hθ] at e1
        refine (congrArg Prod.snd e1).trans ?_
        show Circle.exp 0 * c (FlatTorus.proj z) = _
        rw [Circle.exp_zero, one_mul]
      rw [e, e]
      exact hc.apply_eq_of_preconnectedSpace z 0
    have hz : ∀ z, θ z = θ 0 := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq hθd.continuous
      continuous_const (funext hconst) 0 rfl)
    have : A' = A := coeff_injective (funext fun z => by
      rw [hco, show θ = fun _ => θ 0 from funext hz, fderiv_const_apply, add_zero])
    exact this ▸ hA'

/-- A variation is closed when it is tangent to the flat connections. -/
theorem closed_of_mem_flatTangentSpace {A : torusBundle.Connection} {a : torusBundle.Variation}
    (ha : a.1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth A.1)
    (z u v : Plane) : fderiv ℝ (varCoeff a) z u v = fderiv ℝ (varCoeff a) z v u := by
  have h := ha.2 (torusCover (z, 0))
    (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover (z, 0) (u, 0))
    (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover (z, 0) (v, 0))
  rw [PrincipalBundle.covariantExtDerivOneForm, CircleLevel.lie_eq_zero, CircleLevel.lie_eq_zero,
    sub_zero, add_zero, LieGroup.extDerivWithin_formInChart_mfderiv (contMDiff_variation a)
      contMDiff_torusCover.contMDiffAt] at h
  have hd : ∀ x y : Plane, fderiv ℝ (fun p : Plane × ℝ => @id (EuclideanSpace ℝ (Fin 1))
      (a.1 (torusCover p) (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p (x, 0)))) (z, 0)
        (y, 0) =
        @id (EuclideanSpace ℝ (Fin 1)) (fderiv ℝ (varCoeff a) z y x • CircleLevel.expVector) := by
    intro x y
    have hval : (fun p : Plane × ℝ => @id (EuclideanSpace ℝ (Fin 1))
        (a.1 (torusCover p) (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p (x, 0)))) =
        fun p => varCoeff a p.1 x • @id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector := by
      refine funext fun p => (CircleLevel.eq_levelCoord_smul _).trans
        (congrArg (fun r : ℝ => r • CircleLevel.expVector) ?_)
      exact (levelCoord_variation a _ _ p.1 rfl).trans
        (congrArg (varCoeff a p.1) (mfderiv_torusCover_fst p (x, 0)))
    have hdv : HasFDerivAt (fun p : Plane × ℝ =>
        varCoeff a p.1 x • @id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector) _ (z, 0) :=
      ((((contDiff_varCoeff a).differentiable (by simp) z).hasFDerivAt.clm_apply
        (hasFDerivAt_const x z)).comp (f := Prod.fst) ((z, 0) : Plane × ℝ)
          (hasFDerivAt_fst (p := ((z, 0) : Plane × ℝ)))).smul_const _
    rw [hval]
    refine (congrArg (fun L => L ((y, 0) : Plane × ℝ)) hdv.fderiv).trans ?_
    simp
    rfl
  have h' : fderiv ℝ (varCoeff a) z u v • CircleLevel.expVector -
      fderiv ℝ (varCoeff a) z v u • CircleLevel.expVector = 0 :=
    (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 1) => x - y) (hd v u).symm (hd u v).symm).trans h
  rw [← sub_smul] at h'
  have := congrArg CircleLevel.levelCoord h'
  rw [map_smul, CircleLevel.levelCoord_expVector, map_zero, smul_eq_mul, mul_one] at this
  exact sub_eq_zero.1 this

/-- An exact variation has a potential: a periodic function with its one-form as differential. -/
theorem exists_potential {A : torusBundle.Connection} {a : torusBundle.Variation}
    (h : torusBundle.IsExactVariation A a) :
    ∃ f : Plane → ℝ, (∀ z, HasFDerivAt f (varCoeff a z) z) ∧
      ∀ z z', FlatTorus.proj z = FlatTorus.proj z' → f z = f z' := by
  obtain ⟨ξ, hξ, hinv, heq⟩ := h
  have hg : ContMDiff 𝓘(ℝ, Plane × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      ((fun q => @id (EuclideanSpace ℝ (Fin 1)) (ξ q)) ∘ torusCover) :=
    hξ.comp contMDiff_torusCover
  let f : Plane → ℝ := fun z => CircleLevel.levelCoord (ξ (torusCover (z, 0)))
  have hf : ∀ z, HasFDerivAt f (varCoeff a z) z := fun z => by
    have hin : HasFDerivAt (fun z : Plane => ((z, 0) : Plane × ℝ))
        ((ContinuousLinearMap.id ℝ Plane).prod 0) z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const 0 z)
    have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => CircleLevel.levelCoord y)
        (show EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ from CircleLevel.levelCoord)
        (@id (EuclideanSpace ℝ (Fin 1)) (ξ (torusCover (z, 0)))) :=
      (show EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ from CircleLevel.levelCoord).hasFDerivAt
    have hgd := (hg.contDiff.differentiable (by simp) (z, 0)).hasFDerivAt
    have h1 := HasFDerivAt.comp z (g := fun y : EuclideanSpace ℝ (Fin 1) =>
        CircleLevel.levelCoord y)
      (f := ((fun q => @id (EuclideanSpace ℝ (Fin 1)) (ξ q)) ∘ torusCover) ∘
        fun z : Plane => ((z, 0) : Plane × ℝ)) hl (hgd.comp z hin)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun e => ?_)
    have hch := mfderiv_comp_apply (I := 𝓘(ℝ, Plane × ℝ)) (I' := torusBundle.IQ)
      ((z, 0) : Plane × ℝ) (g := fun q => @id (EuclideanSpace ℝ (Fin 1)) (ξ q))
      (f := torusCover) (hξ.mdifferentiableAt (by simp))
      (contMDiff_torusCover.mdifferentiableAt (by simp)) ((e, 0) : Plane × ℝ)
    rw [mfderiv_eq_fderiv] at hch
    have key := heq (torusCover (z, 0))
      (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover (z, 0) (e, 0))
    rw [CircleLevel.lie_eq_zero, add_zero] at key
    refine (congrArg CircleLevel.levelCoord (hch.trans key.symm)).trans ?_
    exact (levelCoord_variation a _ _ z rfl).trans
      (congrArg (varCoeff a z) (mfderiv_torusCover_fst (z, 0) (e, 0)))
  refine ⟨f, hf, fun z z' e => ?_⟩
  show CircleLevel.levelCoord (ξ (torusCover (z, 0))) = CircleLevel.levelCoord (ξ _)
  rw [show torusCover (z, (0 : ℝ)) = torusCover (z', 0) from Prod.ext e rfl]

/-- The periods of a closed variation vanish exactly when it is exact. -/
theorem varPeriods_eq_zero_iff {A : torusBundle.Connection} {a : torusBundle.Variation}
    (ha : a.1 ∈ torusBundle.bundle.flatTangentSpace (𝓡 1) torusBundle.IQ torusBundle.isSmooth A.1) :
    varPeriods a = 0 ↔ torusBundle.IsExactVariation A a := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨θ, hθd, hθ⟩ := exists_primitive (contDiff_varCoeff a)
      (closed_of_mem_flatTangentSpace ha)
    have hi : ∀ i, θ (axis i) - θ 0 = 0 := fun i => by
      have := (period_eq_of_hasFDerivAt (contDiff_varCoeff a).continuous hθ i).symm.trans
        (congrArg (fun p : Plane => p i) h)
      simpa [Real.pi_ne_zero] using this
    have hper : ∀ z z', FlatTorus.proj z = FlatTorus.proj z' → θ z = θ z' := fun z z' e => by
      obtain ⟨m, hm⟩ := primitive_translate (fun _ _ => varCoeff_congr a) hθ e
      rw [hm]
      simp [hi]
    let f : FlatTorus 2 → ℝ := fun x => θ (FlatTorus.lift x)
    have hf : ∀ z, f (FlatTorus.proj z) = θ z := fun z => hper _ _ (FlatTorus.proj_lift _)
    have hfs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f := contMDiff_of_comp_proj (hθd.contMDiff.congr hf)
    have hsm : ContMDiff torusBundle.IQ 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun q : torusBundle.bundle.E =>
          f q.1 • @id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector) :=
      (hfs.comp contMDiff_fst).smul contMDiff_const
    refine ⟨fun q => f q.1 • CircleLevel.expVector, hsm, fun g q => ?_, fun q w => ?_⟩
    · rw [adjoint_circle]
      rfl
    obtain ⟨p, rfl⟩ := torusCover_surjective q
    obtain ⟨u, rfl⟩ := mfderiv_torusCover_surjective p w
    rw [CircleLevel.lie_eq_zero, add_zero]
    have hcomp : (fun q : torusBundle.bundle.E =>
        f q.1 • @id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector) ∘ torusCover =
        fun p : Plane × ℝ => θ p.1 • @id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector :=
      funext fun p => congrArg (fun r : ℝ => r • @id (EuclideanSpace ℝ (Fin 1))
        CircleLevel.expVector) (hf p.1)
    have hch := mfderiv_comp_apply p (g := fun q : torusBundle.bundle.E =>
        f q.1 • @id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector) (f := torusCover)
      (hsm.mdifferentiableAt (by simp)) (contMDiff_torusCover.mdifferentiableAt (by simp)) u
    have hd' : HasFDerivAt (fun p : Plane × ℝ =>
        θ p.1 • @id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector) _ p :=
      ((hθ p.1).comp p hasFDerivAt_fst).smul_const _
    rw [hcomp, mfderiv_eq_fderiv] at hch
    replace hch := (congrArg (fun L => L u) hd'.fderiv).symm.trans hch
    refine Eq.trans ?_ hch
    refine (CircleLevel.eq_levelCoord_smul _).trans
      (congrArg (fun r : ℝ => r • CircleLevel.expVector) ?_)
    exact (levelCoord_variation a _ _ p.1 rfl).trans
      (congrArg (varCoeff a p.1) (mfderiv_torusCover_fst p u))
  · obtain ⟨f, hf, hf'⟩ := exists_potential h
    have hper : ∀ i, f (axis i) = f 0 := fun i => hf' _ _ (by
      have := FlatTorus.proj_add_single_one (0 : Plane) i
      rwa [zero_add] at this)
    refine PiLp.ext fun i => ?_
    show period (varCoeff a) i = 0
    rw [period_eq_of_hasFDerivAt (contDiff_varCoeff a).continuous hf i, hper, sub_self, mul_zero]

end FurtherTheory.ChernSimons.TorusModuli
