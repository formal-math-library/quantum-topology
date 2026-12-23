/-
Connections of the circle bundle on the torus as periodic one-forms on the plane.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.ChernSimons.CircleTorusCurved
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.ChernSimons.TorusAtiyahBottPhase
import Canon.Lemmas.ChernSimons.VariationFamilies

/-!
# Circle connections on the torus as periodic one-forms

In the coordinate of the circle in which the derivative of the exponential is one, a connection of
the circle bundle on the torus is the periodic one-form on the plane that it gives along the
section at one.  It is flat exactly when this form is closed, a gauge transformation adds the
differential of a logarithm of its multiplier, and every logarithm of a periodic map to the circle
comes from a gauge transformation.

## Main definitions

* `FurtherTheory.ChernSimons.TorusModuli.varCoeff`,
  `FurtherTheory.ChernSimons.TorusModuli.coeff`: the one-forms of a variation and of a connection.
* `FurtherTheory.ChernSimons.TorusModuli.phaseGauge`: the gauge transformation of a logarithm.

## Main results

* `FurtherTheory.ChernSimons.TorusModuli.flat_iff`: flat means closed.
* `FurtherTheory.ChernSimons.TorusModuli.exists_phase`: the one-forms of a pullback.
* `FurtherTheory.ChernSimons.TorusModuli.isPullback_phaseGauge`: a difference that is exact with
  a periodic exponential is a pullback.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.ChernSimons.TorusModuli

open _root_.ChernSimons _root_.ChernSimons.CircleTorus

attribute [local instance] torusAction

/-- The plane that covers the torus. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The periodic one-form of a variation. -/
def varCoeff (a : torusBundle.Variation) (z : Plane) : Plane →L[ℝ] ℝ :=
  CircleLevel.expSpeed⁻¹ • scalarForm a (FlatTorus.proj z)

/-- The difference of a connection and the product connection. -/
def diff (A : torusBundle.Connection) : torusBundle.Variation :=
  ⟨A.1 - flatConnection.1, by
    have h := AffineSubspace.vsub_mem_direction
      (s := torusBundle.bundle.connections (𝓡 1) torusBundle.IQ torusBundle.isSmooth)
      A.2 flatConnection.2
    rwa [vsub_eq_sub] at h⟩

/-- The periodic one-form of a connection. -/
def coeff (A : torusBundle.Connection) (z : Plane) : Plane →L[ℝ] ℝ :=
  varCoeff (diff A) z

/-- The one-form of a variation depends on the point of the torus only. -/
theorem varCoeff_congr (a : torusBundle.Variation) {z z' : Plane}
    (h : FlatTorus.proj z = FlatTorus.proj z') : varCoeff a z = varCoeff a z' := by
  rw [varCoeff, varCoeff, h]

/-- The one-form of a connection depends on the point of the torus only. -/
theorem coeff_congr (A : torusBundle.Connection) {z z' : Plane}
    (h : FlatTorus.proj z = FlatTorus.proj z') : coeff A z = coeff A z' :=
  varCoeff_congr _ h

/-- The one-form of a variation is smooth. -/
theorem contDiff_varCoeff (a : torusBundle.Variation) : ContDiff ℝ ∞ (varCoeff a) :=
  contDiff_clm_apply_iff.2 fun e => (contDiff_scalarForm a e).const_smul CircleLevel.expSpeed⁻¹

/-- The one-form of a connection is smooth. -/
theorem contDiff_coeff (A : torusBundle.Connection) : ContDiff ℝ ∞ (coeff A) :=
  contDiff_varCoeff _

/-- The one-form of a variation is linear in the variation. -/
theorem varCoeff_add (a b : torusBundle.Variation) (z : Plane) :
    varCoeff (a + b) z = varCoeff a z + varCoeff b z :=
  ContinuousLinearMap.ext fun e => by
    show _ * scalarForm (a + b) _ e = _ * scalarForm a _ e + _ * scalarForm b _ e
    rw [scalarForm_add, mul_add]

/-- The one-form of a variation is homogeneous in the variation. -/
theorem varCoeff_smul (r : ℝ) (a : torusBundle.Variation) (z : Plane) :
    varCoeff (r • a) z = r • varCoeff a z :=
  ContinuousLinearMap.ext fun e => by
    show _ * scalarForm (r • a) _ e = r * (_ * scalarForm a _ e)
    rw [scalarForm_smul]
    ring

/-- The one-form of the variation of `dx_i`. -/
theorem varCoeff_coordVariation (i : Fin 2) (z e : Plane) :
    varCoeff (coordVariation i) z e = CircleLevel.expSpeed⁻¹ * e i :=
  congrArg (CircleLevel.expSpeed⁻¹ * ·) (scalarForm_coordVariation i _ e)

/-- The level coordinate of a variation. -/
theorem levelCoord_variation (a : torusBundle.Variation) (q : torusBundle.bundle.E)
    (u : TangentSpace torusBundle.IQ q) (z : Plane) (hz : FlatTorus.proj z = q.1) :
    CircleLevel.levelCoord (a.1 q u) =
      varCoeff a z (u : Plane × EuclideanSpace ℝ (Fin 1)).1 := by
  show CircleLevel.expSpeed⁻¹ * (@id (EuclideanSpace ℝ (Fin 1)) (a.1 q u)) 0 = _
  rw [scalarForm_spec, ← hz]
  rfl

/-- The first component of the velocity of the cover. -/
theorem mfderiv_torusCover_fst (p w : Plane × ℝ) :
    ((mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w : Plane × EuclideanSpace ℝ (Fin 1))).1
      = w.1 := by
  have hr : MDifferentiableAt 𝓘(ℝ, Plane × ℝ) (𝓡 2)
      (fun p' : Plane × ℝ => FlatTorus.proj p'.1) p :=
    ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).comp p
      differentiableAt_fst.mdifferentiableAt
  have hs : MDifferentiableAt 𝓘(ℝ, Plane × ℝ) (𝓡 1)
      (fun p' : Plane × ℝ => Circle.exp p'.2) p :=
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).comp p
      differentiableAt_snd.mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, Plane × ℝ) (𝓡 2) (fun p' : Plane × ℝ => FlatTorus.proj p'.1) p =
      ContinuousLinearMap.fst ℝ Plane ℝ := by
    refine (mfderiv_comp p ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
      differentiableAt_fst.mdifferentiableAt).trans ?_
    rw [FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, fderiv_fst]
    rfl
  show (@id (Plane × EuclideanSpace ℝ (Fin 1)) ((mfderiv 𝓘(ℝ, Plane × ℝ) ((𝓡 2).prod (𝓡 1))
    (fun p' : Plane × ℝ => ((FlatTorus.proj p'.1, Circle.exp p'.2) : FlatTorus 2 × Circle)) p)
      w)).1 = w.1
  rw [mfderiv_prodMk hr hs, h1]
  rfl

/-- The value of the product connection on the velocity of the cover. -/
theorem levelCoord_flat (p w : Plane × ℝ) :
    CircleLevel.levelCoord (flatConnection.1 (torusCover p)
      (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w)) = w.2 := by
  have h := levelCoord_shiftedConnection 0 p w
  rwa [show shiftedConnection 0 = flatConnection from
    Subtype.ext (by simp [shiftedConnection]), zero_mul, add_zero] at h

/-- The value of a connection on the velocity of the cover. -/
theorem levelCoord_cover (A : torusBundle.Connection) (p w : Plane × ℝ) :
    CircleLevel.levelCoord (A.1 (torusCover p)
      (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w)) = w.2 + coeff A p.1 w.1 := by
  have h : A.1 (torusCover p) (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w) =
      flatConnection.1 (torusCover p) (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w) +
        (diff A).1 (torusCover p) (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w) :=
    (add_sub_cancel (flatConnection.1 (torusCover p)
      (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w))
      (A.1 (torusCover p) (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w))).symm
  rw [h, map_add, levelCoord_flat, levelCoord_variation (diff A) _ _ p.1 rfl,
    mfderiv_torusCover_fst]
  rfl

/-- A connection is determined by its one-form. -/
theorem coeff_injective {A B : torusBundle.Connection} (h : coeff A = coeff B) : A = B := by
  refine Subtype.ext (funext fun q => ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨p, rfl⟩ := torusCover_surjective q
  obtain ⟨w, rfl⟩ := mfderiv_torusCover_surjective p v
  exact (CircleLevel.eq_levelCoord_smul _).trans ((congrArg (fun r : ℝ => r • CircleLevel.expVector)
    ((levelCoord_cover A p w).trans ((congrArg (fun c : Plane → Plane →L[ℝ] ℝ =>
      (@id (Plane × ℝ) w).2 + c p.1 (@id (Plane × ℝ) w).1) h).trans
        (levelCoord_cover B p w).symm))).trans (CircleLevel.eq_levelCoord_smul _).symm)

/-- The value of a connection read in the Lie algebra along the cover. -/
theorem apply_cover (A : torusBundle.Connection) (u : Plane × ℝ) :
    (fun p => @id (EuclideanSpace ℝ (Fin 1)) (A.1 (torusCover p)
        (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p u))) =
      fun p => @id (EuclideanSpace ℝ (Fin 1))
        ((u.2 + coeff A p.1 u.1) • CircleLevel.expVector) :=
  funext fun p => (CircleLevel.eq_levelCoord_smul _).trans
    (congrArg (fun a : ℝ => a • CircleLevel.expVector) (levelCoord_cover A p u))

/-- The derivative of a value along the cover. -/
theorem hasFDerivAt_value (A : torusBundle.Connection) (p u : Plane × ℝ) :
    HasFDerivAt (fun p' : Plane × ℝ => u.2 + coeff A p'.1 u.1)
      ((((fderiv ℝ (coeff A) p.1).flip u.1)).comp (ContinuousLinearMap.fst ℝ Plane ℝ)) p := by
  have h := (((contDiff_coeff A).differentiable (by simp) p.1).hasFDerivAt.clm_apply
    (hasFDerivAt_const u.1 p.1)).comp p hasFDerivAt_fst
  refine (h.const_add u.2).congr_fderiv ?_
  simp

/-- A connection is flat exactly when its one-form is closed. -/
theorem flat_iff (A : torusBundle.Connection) :
    A.1 ∈ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth ↔
      ∀ z u v : Plane, fderiv ℝ (coeff A) z u v = fderiv ℝ (coeff A) z v u := by
  have key : ∀ p u w : Plane × ℝ,
      LieGroup.curvatureForm (𝓡 1) torusBundle.IQ A.1 (torusCover p)
          (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p u)
          (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w) =
        (fderiv ℝ (coeff A) p.1 u.1 w.1 - fderiv ℝ (coeff A) p.1 w.1 u.1) •
          CircleLevel.expVector := fun p u w => by
    refine (LieGroup.curvatureForm_mfderiv (r := torusCover) A.2.contMDiff
      contMDiff_torusCover.contMDiffAt u w).trans ?_
    rw [CircleLevel.lie_eq_zero, add_zero]
    have hd : ∀ a b : Plane × ℝ, fderiv ℝ (fun p' => @id (EuclideanSpace ℝ (Fin 1))
        (A.1 (torusCover p') (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p' a))) p b =
          @id (EuclideanSpace ℝ (Fin 1))
            ((fderiv ℝ (coeff A) p.1 b.1 a.1) • CircleLevel.expVector) := fun a b => by
      rw [apply_cover A a]
      have h := (hasFDerivAt_value A p a).smul_const
        (@id (EuclideanSpace ℝ (Fin 1)) CircleLevel.expVector)
      exact congrArg (fun L => L b) h.fderiv
    refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 1) => a - b) (hd w u) (hd u w)).trans ?_
    exact (sub_smul (fderiv ℝ (coeff A) p.1 u.1 w.1) (fderiv ℝ (coeff A) p.1 w.1 u.1)
      CircleLevel.expVector).symm
  refine ⟨fun h z u v => ?_, fun h => ⟨A.2, fun q v w => ?_⟩⟩
  · have e := congrArg CircleLevel.levelCoord
      ((key (z, 0) (u, 0) (v, 0)).symm.trans (h.2 _ _ _))
    rw [map_smul, CircleLevel.levelCoord_expVector, map_zero, smul_eq_mul, mul_one] at e
    exact sub_eq_zero.1 e
  · obtain ⟨p, rfl⟩ := torusCover_surjective q
    obtain ⟨v, rfl⟩ := mfderiv_torusCover_surjective p v
    obtain ⟨w, rfl⟩ := mfderiv_torusCover_surjective p w
    refine (key p v w).trans ?_
    rw [h, sub_self, zero_smul]

/-- A gauge transformation on the points of the cover, from its values on the section at one. -/
theorem gauge_torusCover {φ : torusBundle.Gauge} {θ : Plane → ℝ}
    (hθ : ∀ z, φ.toDiffeomorph (torusCover (z, 0)) = torusCover (z, θ z)) (p : Plane × ℝ) :
    φ.toDiffeomorph (torusCover p) = torusCover (p.1, θ p.1 + p.2) := by
  have h : torusCover p = op (Circle.exp p.2) • torusCover (p.1, 0) := Prod.ext rfl (by
    show Circle.exp p.2 = Circle.exp 0 * Circle.exp p.2
    rw [Circle.exp_zero, one_mul])
  rw [h, φ.map_smul, hθ]
  exact Prod.ext rfl (Circle.exp_add _ _).symm

/-- The value of a pulled back connection on the velocity of the cover. -/
theorem levelCoord_pullback {φ : torusBundle.Gauge} {θ : Plane → ℝ} (hθd : ContDiff ℝ ∞ θ)
    (hθ : ∀ z, φ.toDiffeomorph (torusCover (z, 0)) = torusCover (z, θ z))
    (B : torusBundle.Connection) (p u : Plane × ℝ) :
    CircleLevel.levelCoord (B.1 (φ.toDiffeomorph (torusCover p))
        (mfderiv torusBundle.IQ torusBundle.IQ φ.toDiffeomorph (torusCover p)
          (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p u))) =
      fderiv ℝ θ p.1 u.1 + u.2 + coeff B p.1 u.1 := by
  let T : Plane × ℝ → Plane × ℝ := fun p' => (p'.1, θ p'.1 + p'.2)
  have hTd : HasFDerivAt T ((ContinuousLinearMap.fst ℝ Plane ℝ).prod
      ((fderiv ℝ θ p.1).comp (ContinuousLinearMap.fst ℝ Plane ℝ) +
        ContinuousLinearMap.snd ℝ Plane ℝ)) p :=
    hasFDerivAt_fst.prodMk (((hθd.differentiable (by simp) p.1).hasFDerivAt.comp p
      hasFDerivAt_fst).add hasFDerivAt_snd)
  have hT : MDifferentiableAt 𝓘(ℝ, Plane × ℝ) 𝓘(ℝ, Plane × ℝ) T p :=
    hTd.differentiableAt.mdifferentiableAt
  have hcov : (φ.toDiffeomorph : torusBundle.bundle.E → _) ∘ torusCover = torusCover ∘ T :=
    funext fun p' => gauge_torusCover hθ p'
  have e2 : @Eq (Plane × EuclideanSpace ℝ (Fin 1))
      (mfderiv torusBundle.IQ torusBundle.IQ φ.toDiffeomorph (torusCover p)
        (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p u))
      (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover (T p)
        (mfderiv 𝓘(ℝ, Plane × ℝ) 𝓘(ℝ, Plane × ℝ) T p u)) :=
    ((mfderiv_comp_apply p (φ.toDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (contMDiff_torusCover.mdifferentiableAt (by simp)) u).symm.trans
      (congrArg (fun f : Plane × ℝ → torusBundle.bundle.E =>
        @id (Plane × EuclideanSpace ℝ (Fin 1))
          (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ f p u)) hcov)).trans
      (mfderiv_comp_apply p (contMDiff_torusCover.mdifferentiableAt (by simp)) hT u)
  refine (congrArg CircleLevel.levelCoord
    ((congrArg (B.1 (φ.toDiffeomorph (torusCover p))) e2).trans
    (PrincipalBundle.form_apply_congr B.1 (congrFun hcov p) _))).trans ?_
  refine (levelCoord_cover B (T p) (mfderiv 𝓘(ℝ, Plane × ℝ) 𝓘(ℝ, Plane × ℝ) T p u)).trans ?_
  rw [mfderiv_eq_fderiv, hTd.fderiv]
  rfl

/-- A gauge transformation has a smooth logarithm on the section at one, and the one-form of a
pullback is the one-form plus its differential. -/
theorem exists_phase {φ : torusBundle.Gauge} {A' A : torusBundle.Connection}
    (h : torusBundle.IsPullback φ A' A) :
    ∃ θ : Plane → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ z, φ.toDiffeomorph (torusCover (z, 0)) = torusCover (z, θ z)) ∧
      ∀ z, coeff A' z = coeff A z + fderiv ℝ θ z := by
  let s : Plane → torusBundle.bundle.E := fun z => torusCover (z, 0)
  have hs : ContMDiff (𝓡 2) torusBundle.IQ ∞ s :=
    contMDiff_torusCover.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hh : ContMDiff (𝓡 2) (𝓡 1) ∞ fun z => (φ.toDiffeomorph (s z)).2 :=
    contMDiff_snd.comp (φ.toDiffeomorph.contMDiff.comp hs)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨_, hh.continuous⟩ (a₀ := 0) (e₀ := Complex.arg ((φ.toDiffeomorph (s 0)).2 : ℂ))
    (Circle.exp_arg _)
  have hθ' : ∀ z, Circle.exp (θ z) = (φ.toDiffeomorph (s z)).2 := fun z => congrFun hθ z
  have hd : ContDiff ℝ ∞ θ := contDiff_iff_contDiffAt.2 fun z =>
    CircleLevel.contDiffAt_of_exp θ.continuous.continuousAt
      (hh.congr fun z => hθ' z).contMDiffAt
  have hφ : ∀ z, φ.toDiffeomorph (torusCover (z, 0)) = torusCover (z, θ z) := fun z =>
    Prod.ext (φ.proj_apply _) (hθ' z).symm
  refine ⟨θ, hd, hφ, fun z => ContinuousLinearMap.ext fun e => ?_⟩
  have e1 := (levelCoord_cover A' (z, 0) (e, 0)).symm.trans
    ((congrArg (fun L => CircleLevel.levelCoord (L (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ
      torusCover (z, 0) (e, 0)))) (congrFun h (torusCover (z, 0)))).trans
      (levelCoord_pullback hd hφ A (z, 0) (e, 0)))
  simp only [zero_add, add_zero] at e1
  show coeff A' z e = coeff A z e + fderiv ℝ θ z e
  linarith

/-- A map out of the torus is smooth when it is on the plane. -/
theorem contMDiff_of_comp_proj {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
    [ChartedSpace H' N] {f : FlatTorus 2 → N}
    (hf : ContMDiff (𝓡 2) J ∞ fun z : Plane => f (FlatTorus.proj z)) :
    ContMDiff (𝓡 2) J ∞ f := fun x => by
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  have h := (FlatTorus.isLocalDiffeomorph_proj (d := 2) ∞) z
  exact ((hf _).comp _ h.localInverse_contMDiffAt).congr_of_eventuallyEq
    ((h.localInverse_eventuallyEq_right).mono fun y hy => (congrArg f hy).symm)

/-- The multiplier of a periodic logarithm, on the torus. -/
def multiplier (θ : Plane → ℝ) (x : FlatTorus 2) : Circle :=
  Circle.exp (θ (FlatTorus.lift x))

/-- The multiplier over a point of the plane. -/
theorem multiplier_proj {θ : Plane → ℝ}
    (hper : ∀ z z', FlatTorus.proj z = FlatTorus.proj z' → Circle.exp (θ z) = Circle.exp (θ z'))
    (z : Plane) : multiplier θ (FlatTorus.proj z) = Circle.exp (θ z) :=
  hper _ _ (FlatTorus.proj_lift _)

/-- The multiplier is smooth. -/
theorem contMDiff_multiplier {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hper : ∀ z z', FlatTorus.proj z = FlatTorus.proj z' → Circle.exp (θ z) = Circle.exp (θ z')) :
    ContMDiff (𝓡 2) (𝓡 1) ∞ (multiplier θ) :=
  contMDiff_of_comp_proj ((contMDiff_circleExp.comp hθ.contMDiff).congr (multiplier_proj hper))

/-- The gauge transformation of a logarithm with periodic exponential. -/
def phaseGauge (θ : Plane → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hper : ∀ z z', FlatTorus.proj z = FlatTorus.proj z' → Circle.exp (θ z) = Circle.exp (θ z')) :
    torusBundle.Gauge where
  toDiffeomorph :=
    { toFun := fun q => (q.1, multiplier θ q.1 * q.2)
      invFun := fun q => (q.1, (multiplier θ q.1)⁻¹ * q.2)
      left_inv := fun _ => Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv := fun _ => Prod.ext rfl (mul_inv_cancel_left _ _)
      contMDiff_toFun := contMDiff_fst.prodMk
        (((contMDiff_multiplier hθ hper).comp contMDiff_fst).mul contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk
        (((contMDiff_multiplier hθ hper).comp contMDiff_fst).inv.mul contMDiff_snd) }
  proj_apply _ := rfl
  map_smul g q := Prod.ext rfl (mul_assoc (multiplier θ q.1) q.2 g).symm

/-- If the difference of the one-forms of two connections is the differential of a logarithm
with periodic exponential, the one connection is a pullback of the other. -/
theorem isPullback_phaseGauge {θ : Plane → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hper : ∀ z z', FlatTorus.proj z = FlatTorus.proj z' → Circle.exp (θ z) = Circle.exp (θ z'))
    {A' A : torusBundle.Connection} (h : ∀ z, coeff A' z = coeff A z + fderiv ℝ θ z) :
    torusBundle.IsPullback (phaseGauge θ hθ hper) A' A := by
  have hφ : ∀ z, (phaseGauge θ hθ hper).toDiffeomorph (torusCover (z, 0)) = torusCover (z, θ z) :=
    fun z => Prod.ext rfl (by
      show multiplier θ (FlatTorus.proj z) * Circle.exp 0 = Circle.exp (θ z)
      rw [multiplier_proj hper, Circle.exp_zero, mul_one])
  refine funext fun q => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨p, rfl⟩ := torusCover_surjective q
  obtain ⟨w, rfl⟩ := mfderiv_torusCover_surjective p v
  have e : CircleLevel.levelCoord (A'.1 (torusCover p)
      (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w)) =
      CircleLevel.levelCoord (A.1 ((phaseGauge θ hθ hper).toDiffeomorph (torusCover p))
        (mfderiv torusBundle.IQ torusBundle.IQ (phaseGauge θ hθ hper).toDiffeomorph (torusCover p)
          (mfderiv 𝓘(ℝ, Plane × ℝ) torusBundle.IQ torusCover p w))) := by
    refine (levelCoord_cover A' p w).trans (Eq.trans ?_ (levelCoord_pullback hθ hφ A p w).symm)
    rw [h, add_apply]
    ring
  exact (CircleLevel.eq_levelCoord_smul _).trans
    ((congrArg (fun a : ℝ => a • CircleLevel.expVector) e).trans
      (CircleLevel.eq_levelCoord_smul _).symm)

end FurtherTheory.ChernSimons.TorusModuli
