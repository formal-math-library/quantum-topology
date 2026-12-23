/-
The term of interpolating data as multiplications and derivatives of gradients of perturbations.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyOperator

/-!
# The parts of the term of interpolating data

The term beside the moving Hessian is a multiplication by the velocity of the frame, the brackets
with the connection, and the derivatives of the gradients of the three perturbations between
multiplications by the matrices and roots of the ratios of the volumes.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.componentMap s T`: functions times `s`, forms by `T`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.homotopyTerm_eq`: the parts.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- The endomorphism of the values that multiplies the function by `s` and moves the components
of the form by the matrix `T`. -/
def componentMap (s : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    imaginaryValues →L[ℝ] imaginaryValues :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ⟨WithLp.toLp 2 (Fin.cons (s • p.1 0) fun a => ∑ b, T a b • p.1 b.succ),
        fun k => by
          refine Fin.cases ?_ (fun a => ?_) k
          · simp [p.2 0]
          · simp [Fin.sum_univ_three, p.2 1, p.2 2, p.2 3]⟩
      map_add' := fun p q => Subtype.ext <| PiLp.ext <| Fin.cases (by simp) fun a => by
        simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c p => Subtype.ext <| PiLp.ext <| Fin.cases (by simp [smul_comm s]) fun a =>
        by simp [Finset.smul_sum, smul_comm c] }

/-- The function part of the values. -/
@[simp]
theorem componentMap_zero (s : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) (p : imaginaryValues) :
    (componentMap s T p).1 0 = s • p.1 0 := rfl

/-- The components of the values. -/
@[simp]
theorem componentMap_succ (s : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) (p : imaginaryValues)
    (a : Fin 3) : (componentMap s T p).1 a.succ = ∑ b, T a b • p.1 b.succ := rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- Smooth coefficients give smooth endomorphisms, on the manifold or on the cylinder. -/
theorem contMDiff_componentMap {s : M → ℝ} {T : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s) (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) :
    ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun x => componentMap (s x) (T x) :=
  Manifold.contMDiff_clm_of_apply fun p => by
    have h : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 4 → ℍ[ℝ]) ∞
        fun x k => (componentMap (s x) (T x) p).1 k := contMDiff_pi_space.2 fun k => by
      refine Fin.cases ?_ (fun a => ?_) k
      · simp only [componentMap_zero]
        exact hs.smul contMDiff_const
      · simpa using contMDiff_finsetSum fun b _ => (hT a b).smul contMDiff_const
    refine (imaginaryValues.orthogonalProjectionOnto.contMDiff.comp
      (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
        (Fin 4 → ℍ[ℝ]) →L[ℝ] PairValue).contMDiff.comp h)).congr fun x => ?_
    exact (imaginaryValues.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- Smooth coefficients on the cylinder give a smooth family of endomorphisms. -/
theorem isSmoothFamily_componentMap {s : ℝ → M → ℝ} {T : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hs : IsSmoothFamily s) (hT : ∀ a b, IsSmoothFamily fun t x => T t x a b) :
    IsSmoothFamily fun t x => componentMap (s t x) (T t x) :=
  Manifold.contMDiff_clm_of_apply fun p => by
    have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 4 → ℍ[ℝ]) ∞
        fun (q : ℝ × M) k => (componentMap (s q.1 q.2) (T q.1 q.2) p).1 k :=
      contMDiff_pi_space.2 fun k => by
        refine Fin.cases ?_ (fun a => ?_) k
        · simp only [componentMap_zero]
          exact hs.smul contMDiff_const
        · simpa using contMDiff_finsetSum fun b _ => (hT a b).smul contMDiff_const
    refine (imaginaryValues.orthogonalProjectionOnto.contMDiff.comp
      (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
        (Fin 4 → ℍ[ℝ]) →L[ℝ] PairValue).contMDiff.comp h)).congr fun q => ?_
    exact (imaginaryValues.orthogonalProjectionOnto_mem_subspace_eq_self _).symm

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of a multiplication by a scalar. -/
theorem toPair_mulField_smul_id (c : M → ℝ) (hZ : ContMDiff (𝓡 3)
    𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun x => c x • ContinuousLinearMap.id ℝ imaginaryValues) (u : PairFields e) :
    toPair (mulField (fun x => c x • ContinuousLinearMap.id ℝ imaginaryValues) hZ u) =
      (fun x => c x • (toPair u).1 x, fun a x => c x • (toPair u).2 a x) :=
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of a scaled multiplication by components. -/
theorem toPair_mulField_componentMap (c s : M → ℝ) (T : M → Matrix (Fin 3) (Fin 3) ℝ)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun x => c x • componentMap (s x) (T x)) (u : PairFields e) :
    toPair (mulField (fun x => c x • componentMap (s x) (T x)) hZ u) =
      (fun x => c x • s x • (toPair u).1 x, fun a x => c x • matForm T (toPair u).2 a x) :=
  rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of a multiplication by a scalar less one by components. -/
theorem toPair_mulField_sub_componentMap (c s : M → ℝ) (T : M → Matrix (Fin 3) (Fin 3) ℝ)
    (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
      fun x => c x • ContinuousLinearMap.id ℝ imaginaryValues - componentMap (s x) (T x))
    (u : PairFields e) :
    toPair (mulField (fun x => c x • ContinuousLinearMap.id ℝ imaginaryValues -
      componentMap (s x) (T x)) hZ u) = (fun x => c x • (toPair u).1 x - s x • (toPair u).1 x,
        fun a x => c x • (toPair u).2 a x - matForm T (toPair u).2 a x) :=
  rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- A multiplication by components commutes with a multiplication by a function. -/
theorem matForm_smul_field (T : M → Matrix (Fin 3) (Fin 3) ℝ) (ρ : M → ℝ) (w : Form M) :
    matForm T (fun a x => ρ x • w a x) = fun a x => ρ x • matForm T w a x :=
  funext fun a => funext fun x => by simp [matForm, Finset.smul_sum, smul_comm (T x a _)]

/-- The pair of a field multiplied by the root. -/
theorem toPair_frameFields [CompactSpace M] (f : OrientedFrame o) (u : PairFields f) :
    toPair (frameFields e f u) = (fun x => rootDensity e f x • (toPair u).1 x,
      fun a x => rootDensity e f x • (toPair u).2 a x) := rfl

/-- The pair of a field divided by the root. -/
theorem toPair_frameFields_symm [CompactSpace M] (f : OrientedFrame o) (v : PairFields e) :
    toPair ((frameFields e f).symm v) = (fun x => (rootDensity e f x)⁻¹ • (toPair v).1 x,
      fun a x => (rootDensity e f x)⁻¹ • (toPair v).2 a x) := rfl

variable [CompactSpace M] {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')

omit [CompactSpace M] in
/-- The multiplication by the velocity of the frame. -/
theorem isSmoothFamily_velocityMultiplier : IsSmoothFamily fun t x =>
    ((H.frameVelocity t x).trace / 2) • ContinuousLinearMap.id ℝ imaginaryValues -
      componentMap (H.frameVelocity t x).trace (H.frameVelocity t x) := by
  have htr : IsSmoothFamily fun t x => (H.frameVelocity t x).trace := by
    simp only [Matrix.trace_fin_three]
    exact ((isSmoothFamily_frameVelocity H 0 0).add (isSmoothFamily_frameVelocity H 1 1)).add
      (isSmoothFamily_frameVelocity H 2 2)
  have h2 : IsSmoothFamily fun t x => (H.frameVelocity t x).trace / 2 :=
    (htr.mul (contMDiff_const (c := (2 : ℝ)⁻¹))).congr fun p => div_eq_mul_inv _ _
  exact (h2.smul contMDiff_const).sub
      (isSmoothFamily_componentMap htr (isSmoothFamily_frameVelocity H))

omit [CompactSpace M] in
/-- The multiplication after the derivatives of the gradients. -/
theorem isSmoothFamily_outerMultiplier : IsSmoothFamily fun t x =>
    rootDensity e (H.frame t) x • componentMap 0 (cofactorField e (H.frame t) x) :=
  (isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame).smul
    (isSmoothFamily_componentMap (s := fun _ _ => 0) contMDiff_const
      (IsSmoothFramePath.smooth_cofactor
        ⟨H.smooth_frame, fun a b => contMDiff_transition_from_frame H a b⟩))

omit [CompactSpace M] in
/-- The multiplication before the derivatives of the gradients. -/
theorem isSmoothFamily_innerMultiplier : IsSmoothFamily fun t x =>
    (rootDensity e (H.frame t) x)⁻¹ • componentMap 0 ((H.frame t).transition e x) :=
  ((isSmoothFamily_rootDensity (e := e) H.frame H.smooth_frame).inv₀ fun p =>
      (rootDensity_pos e (H.frame p.1) p.2).ne').smul
    (isSmoothFamily_componentMap (s := fun _ _ => 0) (T := fun t => (H.frame t).transition e)
      contMDiff_const fun a b => contMDiff_transition_from_frame H a b)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The multiplication before the derivative in the second frame. -/
theorem contMDiff_secondInner : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
    fun x => rootDensity e e' x • componentMap 0 (e.transition e' x) :=
  (contMDiff_rootDensity e e').smul
    (contMDiff_componentMap contMDiff_const fun a b => contMDiff_transition e e' a b)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The multiplication after the derivative in the second frame. -/
theorem contMDiff_secondOuter : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞
    fun x => (rootDensity e e' x)⁻¹ • componentMap 0 (cofactorField e' e x) :=
  ((contMDiff_rootDensity e e').inv₀ fun x => (rootDensity_pos e e' x).ne').smul
    (contMDiff_componentMap contMDiff_const fun a b => by
      simp only [cofactorField_apply]
      exact ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _)).sub
        ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _)))

/-- **The parts of the term**: the velocity of the frame, the brackets with the connection and the
moved derivatives of the gradients of the three perturbations. -/
theorem homotopyTerm_eq (t : ℝ) {A : Form M} (hA : IsConnection A)
    {A₁ : Form M} (hA₁ : IsConnection A₁) (h₁ : A₁ = matForm ((H.frame t).transition e) A)
    {A₂ : Form M} (hA₂ : IsConnection A₂) (h₂ : A₂ = matForm (e.transition e') A₁) :
    homotopyTerm H t hA =
      mulField _ (contMDiff_slice (isSmoothFamily_velocityMultiplier H) t) -
        bracketMap (formField e A hA) -
        mulField _ (contMDiff_slice (isSmoothFamily_outerMultiplier H) t) *
          (((1 - Real.smoothTransition t) • gradientDerivEnd P π hA₁ +
              Real.smoothTransition t • (mulField _ (contMDiff_secondOuter (e := e) (e' := e')) *
                (frameFields e e').toLinearEquiv.conj (gradientDerivEnd P' π' hA₂) *
                mulField _ (contMDiff_secondInner (e := e) (e' := e')))) +
            gradientDerivEnd P (coeffElement H t) hA₁) *
          mulField _ (contMDiff_slice (isSmoothFamily_innerMultiplier H) t) := by
  subst h₁ h₂
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (frameFields e (H.frame t)).surjective v
  have hu : IsConnection (toPair u).2 := (isSmoothPair_toPair u).2.2
  have hbr : toPair (bracketMap (formField e A hA) (frameFields e (H.frame t) u)) =
      (fun x => rootDensity e (H.frame t) x • (toPair (operatorEnd H t hA u -
          extendedHessianEnd isConnection_trivial u)).1 x -
            rootDensity e (H.frame t) x • (H.frameVelocity t x).trace • (toPair u).1 x,
        fun a x => rootDensity e (H.frame t) x • (toPair (operatorEnd H t hA u -
          extendedHessianEnd isConnection_trivial u)).2 a x -
            rootDensity e (H.frame t) x • (homotopyGradientDeriv H t A (toPair u).2 a x +
              matForm (H.frameVelocity t) (toPair u).2 a x)) := by
    have h := congrArg toPair (extendedHessianEnd_add (e := H.frame t)
      (isConnection_trivial (M := M)) hA u)
    simp only [toPair_extendedHessianEnd, map_add, zero_add] at h
    have hb : bracketMap (formField e A hA) (frameFields e (H.frame t) u) =
        frameFields e (H.frame t) (bracketMap (formField (H.frame t) A hA) u) :=
      FrameFields.ext' <| funext fun x => by
        rw [bracketMap_apply, frameFields_apply, frameFields_apply, bracketMap_apply, map_smul]
        rfl
    rw [hb, toPair_frameFields, map_sub, toPair_operatorEnd, toPair_extendedHessianEnd,
      operatorAt_eq H t hA hu, h]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp [smul_add, smul_sub] <;> abel
  simp only [homotopyTerm, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearEquiv.conj_apply_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    ← LinearIsometryEquiv.toLinearEquiv_symm, LinearIsometryEquiv.symm_apply_apply]
  refine toPair_injective ?_
  rw [map_sub toPair, map_sub toPair, map_sub toPair, hbr]
  simp only [gradientDerivEnd, toPair_liftPairMap, toPair_mulField_componentMap,
    toPair_frameFields, toPair_frameFields_symm, toPair_mulField_sub_componentMap,
    map_add toPair, map_smul toPair, map_sub toPair]
  simp only [matForm_smul_field, inv_smul_smul₀ (rootDensity_pos _ _ _).ne']
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp only [Prod.fst_sub, Pi.sub_apply, toPair_mulField_smul_id, toPair_frameFields, zero_smul,
      smul_zero]
    module
  · simp only [Prod.snd_sub, Pi.sub_apply, toPair_mulField_smul_id, toPair_frameFields,
      Prod.snd_add, Prod.smul_snd, homotopyGradientDeriv]
    simp only [matForm, Pi.add_apply, Pi.smul_apply]
    unfold matForm
    module

end FarTopology.InstantonClosed.Cylinder
