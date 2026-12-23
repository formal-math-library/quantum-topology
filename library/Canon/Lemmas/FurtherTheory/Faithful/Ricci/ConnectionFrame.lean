/-
The connection forms of a family of representations as a frame of twisted one-forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Formula
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.TwistedForm

/-!
# Connection forms along complex coordinates

Over complex coordinates of a family of representations of a surface group the derivatives of the
family are the periods of connection forms with values in the matrices of trace zero.  When these
are holomorphic on the surface and their derivatives are a basis of the twisted holomorphic
one-forms, they make up a frame in the sense of `FurtherTheory.Faithful.FormFrame`, for the adjoint
representation.

## Main definitions

* `FurtherTheory.Faithful.IsConnectionFrame`: the connection forms.
* `FurtherTheory.Faithful.IsConnectionFrame.form`: their derivatives on the surface.
* `FurtherTheory.Faithful.IsConnectionFrame.mixedCurvature`: their curvature.
* `FurtherTheory.Faithful.IsConnectionFrame.formFrame`: the frame.
-/

open Complex Set Filter Topology
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups InnerProduct Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n}

/-- The connection forms, along complex coordinates, of a smooth family of representations that are
holomorphic on the surface marked by `h`, and whose derivatives there are a basis of the twisted
holomorphic one-forms. -/
structure IsConnectionFrame (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (F : (Fin m → ℂ) → IrreducibleRep g n d) (U : Set (Fin m → ℂ))
    (B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  isOpen : IsOpen U
  isSmoothFamilyAt : ∀ s ∈ U, IsSmoothFamilyAt 𝓘(ℝ, Fin m → ℂ) F s
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (B a) (U ×ˢ upperHalfPlaneSet)
  trace_eq_zero : ∀ a, ∀ p ∈ U ×ˢ upperHalfPlaneSet, (B a p).trace = 0
  dzbar_eq_zero : ∀ a, ∀ s ∈ U, ∀ z ∈ upperHalfPlaneSet, dzbar (fun w => B a (s, w)) z = 0
  apply_moebius : ∀ a, ∀ s ∈ U, ∀ x, ∀ z ∈ upperHalfPlaneSet,
    B a (s, moebius (markedGenerator h x) z) =
      dHol (Pi.single a 1) (fun r => (F r).holonomy (FreeGroup.of x)) s *
          star ((F s).holonomy (FreeGroup.of x)) +
        (F s).holonomy (FreeGroup.of x) * B a (s, z) * star ((F s).holonomy (FreeGroup.of x))
  eq_zero : ∀ s ∈ U, ∀ c : Fin m → ℂ,
    (∀ z ∈ upperHalfPlaneSet, ∑ a, c a • dz (fun w => B a (s, w)) z = 0) → c = 0
  exists_eq : ∀ s ∈ U, ∀ f, IsAdjointDifferential h (F s) f →
    ∃ c : Fin m → ℂ, ∀ z ∈ upperHalfPlaneSet, f z = ∑ a, c a • dz (fun w => B a (s, w)) z

variable (n m) in
/-- The values of a family of forms with matrix values, as a linear map. -/
def formsCLM : (Fin m → Matrix (Fin n) (Fin n) ℂ) →L[ℂ] MatrixVec n →L[ℂ]
    EuclideanSpace ℂ (Fin m) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ (fun f v => WithLp.toLp 2 fun a => (f a * toVec.symm v).trace)
      (fun f f' v => by ext; simp [add_mul])
      (fun a f v => by ext; simp)
      (fun f v v' => by ext; simp [mul_add])
      (fun a f v => by ext; simp))

/-- The values of the linear map. -/
theorem formsCLM_toVec (f : Fin m → Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (a : Fin m) : formsCLM n m f (toVec Y) a = (f a * Y).trace := by
  simp [formsCLM]

/-- The composites with functionals are combinations of the forms. -/
theorem clm_formsCLM_toVec (c : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ)
    (f : Fin m → Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    c (formsCLM n m f (toVec Y)) = ((∑ a, c (EuclideanSpace.single a 1) • f a) * Y).trace := by
  rw [← (EuclideanSpace.basisFun (Fin m) ℂ).sum_repr (formsCLM n m f (toVec Y)), map_sum,
    Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, formsCLM_toVec,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The composite with a commutator. -/
theorem formsCLM_comp_bracketCLM (f : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    formsCLM n m f ∘L bracketCLM n X = formsCLM n m fun a => f a * X - X * f a := by
  ext v a
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  rw [ContinuousLinearMap.comp_apply, bracketCLM_toVec, formsCLM_toVec, formsCLM_toVec, mul_sub,
    sub_mul, Matrix.trace_sub, Matrix.trace_sub, mul_assoc X, Matrix.trace_mul_comm X, mul_assoc,
    mul_assoc]

/-- The composite with conjugation. -/
theorem formsCLM_comp_repMap {E : Type*} (F : E → IrreducibleRep g n d)
    (w : FreeGroup (Fin g × Fin 2)) (s : E) {c : ℂ} {f f' : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ a, c • f' a = (F s).holonomy w * f a * star ((F s).holonomy w)) :
    c • formsCLM n m f' ∘L repMap (fun r => adjointRep (F r)) (PresentedGroup.mk _ w) s =
      formsCLM n m f := by
  have h1 : star ((F s).holonomy w) * (F s).holonomy w = 1 :=
    mul_eq_one_comm.1 ((F s).holonomy_mul_star w)
  rw [repMap_adjointRep]
  ext v a
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  rw [← ContinuousLinearMap.smul_comp, ← map_smul, ContinuousLinearMap.comp_apply, sandwich_toVec,
    formsCLM_toVec, formsCLM_toVec, Pi.smul_apply, h]
  simp only [mul_assoc]
  rw [← mul_assoc (star _) _ (Y * _), h1, one_mul, Matrix.trace_mul_comm]
  simp only [mul_assoc, h1, mul_one]

variable (n) in
/-- The projection to the matrices of trace zero. -/
def traceFreeCLM : MatrixVec n →L[ℂ] MatrixVec n :=
  ContinuousLinearMap.id ℂ _ -
    (n : ℂ)⁻¹ • (innerSL ℂ (toVec (1 : Matrix (Fin n) (Fin n) ℂ))).smulRight (toVec 1)

/-- The values of the projection. -/
theorem traceFreeCLM_toVec (Y : Matrix (Fin n) (Fin n) ℂ) :
    traceFreeCLM n (toVec Y) = toVec (Y - (Y.trace / n) • 1) := by
  simp [traceFreeCLM, inner_toVec, smul_smul, div_eq_inv_mul]

/-- The projection is orthogonal. -/
theorem traceFreeCLM_adjoint : (traceFreeCLM n)† = traceFreeCLM n := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun x y => ?_) |>.symm
  simp [traceFreeCLM, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, mul_comm]

/-- The values of a commutator have trace zero. -/
theorem traceFreeCLM_comp_bracketCLM (X : Matrix (Fin n) (Fin n) ℂ) :
    traceFreeCLM n ∘L bracketCLM n X = bracketCLM n X := by
  ext1 v
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  rw [ContinuousLinearMap.comp_apply, bracketCLM_toVec, traceFreeCLM_toVec, Matrix.trace_sub,
    Matrix.trace_mul_comm, sub_self, zero_div, zero_smul, sub_zero]

/-- The derivative of a family with values in a product. -/
theorem cderiv_pi {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ξ : X × X} {x : X}
    {f : Fin m → X → Matrix (Fin n) (Fin n) ℂ} (hf : ∀ a, DifferentiableAt ℝ (f a) x) :
    cderiv ξ (fun y a => f a y) x = fun a => cderiv ξ (f a) x := by
  have h : fderiv ℝ (fun y a => f a y) x = _ := fderiv_pi hf
  funext a
  simp [cderiv, h]

namespace IsConnectionFrame

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {F : (Fin m → ℂ) → IrreducibleRep g n d}
  {U : Set (Fin m → ℂ)} {B : Fin m → (Fin m → ℂ) × ℂ → Matrix (Fin n) (Fin n) ℂ}
  (hB : IsConnectionFrame h F U B)

variable (B) in
/-- The forms of the frame. -/
def form (a : Fin m) (p : (Fin m → ℂ) × ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  cderiv (conjVector (barVector _)) (B a) p

variable (B) in
/-- The curvature of the connection forms. -/
def mixedCurvature (i a : Fin m) (p : (Fin m → ℂ) × ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  cderiv (paramVector (conjVector (holVector (Pi.single i 1)))) (B a) p +
    cderiv (paramVector (holVector (Pi.single a 1))) (fun q => star (B i q)) p -
      (B a p * star (B i p) - star (B i p) * B a p)

include hB

/-- The connection forms are smooth. -/
theorem contDiffAt (a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) : ContDiffAt ℝ ∞ (B a) p :=
  (hB.contDiffOn a).contDiffAt ((hB.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds hp)

/-- The forms of the frame are smooth. -/
theorem contDiffAt_form (a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (form B a) p :=
  contDiffAt_cderiv (hB.contDiffAt a hp)

/-- The adjoints of the connection forms are smooth. -/
theorem contDiffAt_star (a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun q => star (B a q)) p :=
  (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).contDiff.contDiffAt.comp p (hB.contDiffAt a hp)

/-- The curvature is smooth. -/
theorem contDiffAt_mixedCurvature (i a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (mixedCurvature B i a) p := by
  have h1 := hB.contDiffAt a hp
  have h2 := hB.contDiffAt_star i hp
  exact ((contDiffAt_cderiv h1).add (contDiffAt_cderiv h2)).sub ((h1.mul h2).sub (h2.mul h1))

/-- The connection forms are holomorphic on the surface. -/
theorem cderiv_barVector_eq (a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    cderiv (barVector _) (B a) p = 0 :=
  (cderiv_barVector ((hB.contDiffAt a hp).differentiableAt (by simp))).trans
    (hB.dzbar_eq_zero a p.1 hp.1 p.2 hp.2)

/-- The adjoints of the connection forms are antiholomorphic on the surface. -/
theorem cderiv_star_eq (a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    cderiv (conjVector (barVector _)) (fun q => star (B a q)) p = 0 := by
  rw [cderiv_star ((hB.contDiffAt a hp).differentiableAt (by simp)), conjVector_conjVector,
    hB.cderiv_barVector_eq a hp, star_zero]

/-- The forms of the frame are holomorphic. -/
theorem cderiv_form (a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    cderiv (barVector _) (form B a) p = 0 := by
  unfold form
  rw [cderiv_comm (hB.contDiffAt a hp), cderiv_congr (eventually_of_mem
    ((hB.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds hp)
      fun q hq => hB.cderiv_barVector_eq a hq), cderiv_const]

/-- The derivative of the curvature. -/
theorem cderiv_mixedCurvature (i a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    cderiv (conjVector (barVector _)) (mixedCurvature B i a) p =
      cderiv (paramVector (conjVector (holVector (Pi.single i 1)))) (form B a) p -
        (form B a p * star (B i p) - star (B i p) * form B a p) := by
  have h1 := hB.contDiffAt a hp
  have h2 := hB.contDiffAt_star i hp
  have t : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have d1 := h1.differentiableAt t
  have d2 := h2.differentiableAt t
  unfold mixedCurvature form
  rw [cderiv_sub (((contDiffAt_cderiv h1).add (contDiffAt_cderiv h2)).differentiableAt t)
      (((h1.mul h2).sub (h2.mul h1)).differentiableAt t),
    cderiv_add ((contDiffAt_cderiv h1).differentiableAt t)
      ((contDiffAt_cderiv h2).differentiableAt t),
    cderiv_sub ((h1.mul h2).differentiableAt t) ((h2.mul h1).differentiableAt t),
    cderiv_mul d1 d2, cderiv_mul d2 d1, cderiv_comm h1, cderiv_comm h2,
    cderiv_congr (eventually_of_mem ((hB.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds hp)
      fun q hq => hB.cderiv_star_eq i hq), cderiv_const, hB.cderiv_star_eq i hp]
  simp

/-- The forms of the frame are the derivatives of the connection forms on the surface. -/
theorem form_eq_dz (a : Fin m) {s : Fin m → ℂ} {z : ℂ} (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    form B a (s, z) = dz (fun w => B a (s, w)) z :=
  cderiv_conj_barVector ((hB.contDiffAt a ⟨hs, hz⟩).differentiableAt (by simp))

/-- The forms of the frame are twisted forms. -/
theorem isAdjointDifferential_form (a : Fin m) {s : Fin m → ℂ} (hs : s ∈ U) :
    IsAdjointDifferential h (F s) fun z => form B a (s, z) := by
  have hd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℝ (fun w => B a (s, w)) z := fun z hz =>
    DifferentiableAt.comp (g := B a) (f := fun w => (s, w)) z
      ((hB.contDiffAt a ⟨hs, hz⟩).differentiableAt (by simp)) (by fun_prop)
  refine isAdjointDifferential_of_moebius (fun z hz => ?_) (fun z hz => ?_) fun x z hz => ?_
  · have h1 := (hB.contDiffAt_form a (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)).differentiableAt
      (by simp)
    exact (differentiableAt_of_dzbar_eq_zero (DifferentiableAt.comp (g := form B a)
      (f := fun w => (s, w)) z h1 (by fun_prop))
      ((cderiv_barVector h1).symm.trans (hB.cderiv_form a ⟨hs, hz⟩))).differentiableWithinAt
  · have h1 := (hB.contDiffAt a (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)).differentiableAt
      (by simp)
    have e := cderiv_clm (ξ := conjVector (barVector _))
      (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ)) h1
    refine e.symm.trans ((cderiv_congr (eventually_of_mem
      ((hB.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨hs, hz⟩)
      fun q hq => hB.trace_eq_zero a q hq)).trans (cderiv_const _))
  · have hz' := moebius_mem (markedGenerator h x) hz
    rw [hB.form_eq_dz a hs hz, hB.form_eq_dz a hs hz',
      ← (dz_comp (hd _ hz') (differentiableAt_moebius _ hz)).1]
    set ρ := (F s).holonomy (FreeGroup.of x)
    have e : (fun w => B a (s, w)) ∘ moebius (markedGenerator h x) =ᶠ[𝓝 z] fun w =>
        dHol (Pi.single a 1) (fun r => (F r).holonomy (FreeGroup.of x)) s * star ρ +
          ContinuousLinearMap.mulLeftRight ℂ _ ρ (star ρ) (B a (s, w)) :=
      eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun w hw =>
        hB.apply_moebius a s hs x w hw
    rw [(dz_congr e).1]
    refine Eq.trans ?_ (dz_clm (ContinuousLinearMap.mulLeftRight ℂ _ ρ (star ρ)) (hd z hz)).1
    simp [dz, fderiv_const_add]

/-- The law of change of the connection forms as operators. -/
theorem conn_moebius {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (a : Fin m) {s : Fin m → ℂ}
    (hs : s ∈ U) (γ : RelatorGroup g) : ∀ z ∈ upperHalfPlaneSet,
    bracketCLM n (B a (s, moebius (ι γ) z)) ∘L repMap (fun r => adjointRep (F r)) γ s =
      cderiv (holVector (Pi.single a 1)) (repMap (fun r => adjointRep (F r)) γ) s +
        repMap (fun r => adjointRep (F r)) γ s ∘L bracketCLM n (B a (s, z)) := by
  have hF := hB.isSmoothFamilyAt s hs
  refine conn_law_of_generators (A := fun z => bracketCLM n (B a (s, z)))
    (fun γ => (hF.contDiffAt_repMap γ).differentiableAt (by simp)) (fun x z hz => ?_) γ
  rw [hι, hB.apply_moebius a s hs x z hz, map_add, ContinuousLinearMap.add_comp,
    ← (cderiv_holVector _ _ _).1]
  exact congrArg₂ (· + ·) (hF.cderiv_repMap _ (FreeGroup.of x)).symm
    (bracketCLM_comp_repMap F (FreeGroup.of x) s _)

/-- The derivatives of the connection forms have trace zero. -/
theorem trace_cderiv (a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) (ξ) :
    (cderiv ξ (B a) p).trace = 0 :=
  (cderiv_clm (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ))
    ((hB.contDiffAt a hp).differentiableAt (by simp))).symm.trans ((cderiv_congr (eventually_of_mem
      ((hB.isOpen.prod isOpen_upperHalfPlaneSet).mem_nhds hp)
      fun q hq => hB.trace_eq_zero a q hq)).trans (cderiv_const _))

/-- The curvature has trace zero. -/
theorem trace_mixedCurvature (i a : Fin m) {p} (hp : p ∈ U ×ˢ upperHalfPlaneSet) :
    (mixedCurvature B i a p).trace = 0 := by
  rw [mixedCurvature, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, sub_zero,
    Matrix.trace_add, hB.trace_cderiv a hp,
    cderiv_star ((hB.contDiffAt i hp).differentiableAt (by simp)), Matrix.star_eq_conjTranspose,
    Matrix.trace_conjTranspose, hB.trace_cderiv i hp, star_zero, add_zero]

/-- The connection forms at a point of the surface are differentiable in the parameter. -/
theorem differentiableAt_slice (a : Fin m) {s : Fin m → ℂ} (hs : s ∈ U) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : DifferentiableAt ℝ (fun t => B a (t, z)) s :=
  DifferentiableAt.comp (g := B a) (f := fun t => (t, z)) s
    ((hB.contDiffAt a (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)).differentiableAt (by simp))
    (by fun_prop)

/-- The curvature as an operator. -/
theorem curvature_bracketCLM (i a : Fin m) {s : Fin m → ℂ} (hs : s ∈ U) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    curvature (holVector (Pi.single a 1)) (conjVector (holVector (Pi.single i 1)))
      (fun t => bracketCLM n (B a (t, z))) (fun t => -(bracketCLM n (B i (t, z)))†) s =
        -bracketCLM n (mixedCurvature B i a (s, z)) := by
  have h1 := (hB.contDiffAt a (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)).differentiableAt
    (by simp)
  have h2 := (hB.contDiffAt_star i
    (⟨hs, hz⟩ : (s, z) ∈ U ×ˢ upperHalfPlaneSet)).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun t => star (B i (t, z))) s :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).differentiableAt.comp s
      (hB.differentiableAt_slice i hs hz)
  simp only [curvature, bracketCLM_adjoint]
  rw [cderiv_neg, cderiv_clm _ h3, cderiv_clm _ (hB.differentiableAt_slice a hs hz), mixedCurvature,
    cderiv_paramVector h1, cderiv_paramVector h2, map_sub, map_add, bracketCLM_sub_mul]
  simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp]
  abel

/-- The curvature is a twisted function. -/
theorem mixedCurvature_moebius {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (i a : Fin m) {s : Fin m → ℂ}
    (hs : s ∈ U) (w : FreeGroup (Fin g × Fin 2)) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    mixedCurvature B i a (s, moebius (ι (PresentedGroup.mk _ w)) z) =
      (F s).holonomy w * mixedCurvature B i a (s, z) * star ((F s).holonomy w) := by
  have hz' := moebius_mem (ι (PresentedGroup.mk _ w)) hz
  have hd : ∀ (i : Fin m), ∀ z ∈ upperHalfPlaneSet,
      DifferentiableAt ℝ (fun t => bracketCLM n (B i (t, z))) s := fun i z hz =>
    ((bracketCLM n).restrictScalars ℝ).differentiableAt.comp s (hB.differentiableAt_slice i hs hz)
  have hd' : ∀ (i : Fin m), ∀ z ∈ upperHalfPlaneSet,
      DifferentiableAt ℝ (fun t => -(bracketCLM n (B i (t, z)))†) s := fun i z hz => by
    have h1 := (adjointReal (MatrixVec n) (MatrixVec n)).differentiableAt.comp s (hd i z hz)
    exact h1.fun_neg
  have hU := hB.isOpen.mem_nhds hs
  have key := curvature_comp_frame
    ((hB.isSmoothFamilyAt s hs).contDiffAt_repMap (PresentedGroup.mk _ w)) (hd a z hz)
    (hd' i z hz) (hd a _ hz') (hd' i _ hz')
    (eventually_of_mem hU fun t ht => hB.conn_moebius hι a ht _ z hz)
    (eventually_of_mem hU fun t ht => neg_adjoint_comp_repMap
      (((hB.isSmoothFamilyAt t ht).contDiffAt_repMap _).differentiableAt (by simp))
      (hB.conn_moebius hι i ht _ z hz))
  rw [hB.curvature_bracketCLM i a hs hz', hB.curvature_bracketCLM i a hs hz,
    ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_inj,
    ← bracketCLM_comp_repMap] at key
  refine eq_of_bracketCLM_eq ?_ ?_
  · have h1 := congrArg (fun f => f ∘L (repMap (fun r => adjointRep (F r))
      (PresentedGroup.mk _ w) s)†) key
    simp only [ContinuousLinearMap.comp_assoc, repMap_comp_adjoint] at h1
    exact h1
  · rw [hB.trace_mixedCurvature i a ⟨hs, hz'⟩, Matrix.trace_mul_cycle,
      mul_eq_one_comm.1 ((F s).holonomy_mul_star w), one_mul,
      hB.trace_mixedCurvature i a ⟨hs, hz⟩]

/-- The forms of the frame span the twisted forms. -/
theorem exists_eq_comp_form {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) {s : Fin m → ℂ} (hs : s ∈ U)
    {φ : ℂ → MatrixVec n →L[ℂ] ℂ} (hd : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (hφ : ∀ γ, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (ι γ)) z • φ (moebius (ι γ) z) ∘L
      repMap (fun r => adjointRep (F r)) γ s = φ z)
    (hP : ∀ z ∈ upperHalfPlaneSet, φ z ∘L traceFreeCLM n = φ z) :
    ∃ c : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ, ∀ z ∈ upperHalfPlaneSet,
      φ z = c ∘L formsCLM n m fun a => form B a (s, z) := by
  -- the matrices of the functionals
  let L : (MatrixVec n →L[ℂ] ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun ψ => Matrix.of fun i j => ψ (toVec (Matrix.single j i 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : ∀ ψ Y, ψ (toVec Y) = (L ψ * Y).trace := fun ψ Y => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    simp only [map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e : Matrix.single j i (Y j i) = Y j i • Matrix.single j i (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h1 : ∀ z ∈ upperHalfPlaneSet, (L (φ z)).trace = 0 := fun z hz => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Matrix.trace]
    rw [← mul_one (L (φ z)), ← hL, ← hP z hz, ContinuousLinearMap.comp_apply, traceFreeCLM_toVec,
      Matrix.trace_one, Fintype.card_fin, div_self (Nat.cast_ne_zero.2 hn.ne'), one_smul, sub_self,
      map_zero, map_zero]
  have h2 : ∀ x, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (markedGenerator h x)) z •
      L (φ (moebius (markedGenerator h x) z)) = (F s).holonomy (FreeGroup.of x) * L (φ z) *
        star ((F s).holonomy (FreeGroup.of x)) := fun x z hz => by
    have hu := (F s).holonomy_mul_star (FreeGroup.of x)
    have e : star ((F s).holonomy (FreeGroup.of x)) * (deriv (moebius (markedGenerator h x)) z •
        L (φ (moebius (markedGenerator h x) z))) * (F s).holonomy (FreeGroup.of x) = L (φ z) := by
      refine Matrix.ext_iff_trace_mul_right.2 fun Y => ?_
      have e1 := DFunLike.congr_fun (hφ (PresentedGroup.mk _ (FreeGroup.of x)) z hz) (toVec Y)
      rw [repMap_adjointRep, _root_.smul_apply, ContinuousLinearMap.comp_apply, sandwich_toVec,
        show ι (PresentedGroup.mk _ (FreeGroup.of x)) = markedGenerator h x from hι x, hL,
        hL] at e1
      rw [← e1, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul]
      congr 1
      rw [mul_assoc, mul_assoc, Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [← e]
    simp only [← mul_assoc, hu, one_mul]
    rw [mul_assoc, hu, mul_one]
  obtain ⟨c, hc⟩ := hB.exists_eq s hs (fun z => L (φ z)) (isAdjointDifferential_of_moebius
    (fun z hz => L.differentiableAt.comp_differentiableWithinAt z (hd z hz)) h1 h2)
  refine ⟨∑ a, c a • EuclideanSpace.proj a, fun z hz => ?_⟩
  ext v
  obtain ⟨Y, rfl⟩ := toVec.surjective v
  rw [hL, hc z hz, ContinuousLinearMap.comp_apply, clm_formsCLM_toVec]
  simp [hB.form_eq_dz _ hs hz]

/-- The connection forms as a frame. -/
def formFrame {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) :
    FormFrame ι U (Fin m) (MatrixVec n) (EuclideanSpace ℂ (Fin m)) where
  rep := fun s => adjointRep (F s)
  proj := traceFreeCLM n
  vec := fun a => holVector (Pi.single a 1)
  conn := fun a p => bracketCLM n (B a p)
  frame := fun p => formsCLM n m fun a => form B a p
  potential := fun i p => formsCLM n m fun a => mixedCurvature B i a p
  isOpen := hB.isOpen
  contDiffOn_rep := fun γ s hs => ((hB.isSmoothFamilyAt s hs).contDiffAt_repMap γ).contDiffWithinAt
  contDiffOn_conn := fun i => ((bracketCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn
    (hB.contDiffOn i)
  contDiffOn_frame := fun p hp => (((formsCLM n m).restrictScalars ℝ).contDiff.contDiffAt.comp p
    (contDiffAt_pi.2 fun a => hB.contDiffAt_form a hp)).contDiffWithinAt
  contDiffOn_potential := fun i p hp =>
    (((formsCLM n m).restrictScalars ℝ).contDiff.contDiffAt.comp p
      (contDiffAt_pi.2 fun a => hB.contDiffAt_mixedCurvature i a hp)).contDiffWithinAt
  dbar_conn := fun i p hp => (cderiv_clm (bracketCLM n) ((hB.contDiffAt i hp).differentiableAt
    (by simp))).trans (by rw [hB.cderiv_barVector_eq i hp, map_zero])
  dbar_frame := fun p hp => by
    have hd := fun a => (hB.contDiffAt_form a hp).differentiableAt (by simp)
    rw [cderiv_clm (formsCLM n m) (differentiableAt_pi.2 hd), cderiv_pi hd]
    simp only [hB.cderiv_form _ hp]
    exact map_zero _
  dz_potential := fun i p hp => by
    have hd := fun a => (hB.contDiffAt_mixedCurvature i a hp).differentiableAt (by simp)
    have hd' := fun a => (hB.contDiffAt_form a hp).differentiableAt (by simp)
    rw [cderiv_clm (formsCLM n m) (differentiableAt_pi.2 hd), cderiv_pi hd, covForms,
      cderiv_clm (formsCLM n m) (differentiableAt_pi.2 hd'), cderiv_pi hd', bracketCLM_adjoint,
      ContinuousLinearMap.comp_neg, formsCLM_comp_bracketCLM, ← sub_eq_add_neg, ← map_sub]
    simp only [hB.cderiv_mixedCurvature i _ hp]
    rfl
  conn_moebius := fun i s hs γ z hz => hB.conn_moebius hι i hs γ z hz
  frame_moebius := fun s hs γ z hz => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    refine formsCLM_comp_repMap F w s (fun a => ?_)
    have e := toVec_smul_moebius hι (hB.isAdjointDifferential_form a hs) (PresentedGroup.mk _ w) z
      hz
    rw [adjointRep_mk, ← map_smul] at e
    exact toVec.injective e
  potential_moebius := fun i s hs γ z hz => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    refine (one_smul ℂ _).symm.trans (formsCLM_comp_repMap F w s (fun a => ?_))
    rw [one_smul]
    exact hB.mixedCurvature_moebius hι i a hs w hz
  adjoint_proj := traceFreeCLM_adjoint
  proj_comp_rep := fun s hs γ => by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    have h1 := (F s).holonomy_mul_star w
    rw [repMap_adjointRep]
    ext1 v
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, sandwich_toVec,
      traceFreeCLM_toVec, traceFreeCLM_toVec, sandwich_toVec, Matrix.trace_mul_cycle,
      mul_eq_one_comm.1 h1, one_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      h1]
  proj_comp_conn := fun i p hp => traceFreeCLM_comp_bracketCLM _
  conn_comp_proj := fun i p hp => by
    ext1 v
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    rw [ContinuousLinearMap.comp_apply, traceFreeCLM_toVec, bracketCLM_toVec, bracketCLM_toVec]
    congr 1
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    abel
  frame_comp_proj := fun p hp => by
    ext v a
    obtain ⟨Y, rfl⟩ := toVec.surjective v
    have h1 := (hB.isAdjointDifferential_form a hp.1).2.1 ⟨p.2, hp.2⟩
    rw [ContinuousLinearMap.comp_apply, traceFreeCLM_toVec, formsCLM_toVec, formsCLM_toVec, mul_sub,
      Matrix.trace_sub, Matrix.mul_smul, mul_one, Matrix.trace_smul]
    exact (congrArg₂ (· - ·) rfl (congrArg _ h1)).trans (by simp)
  trace_conn := fun _ _ _ => traceCLM_bracketCLM _
  eq_zero_of_comp_frame := fun s hs c hc => by
    have h0 := hB.eq_zero s hs (fun a => c (EuclideanSpace.single a 1)) fun z hz => by
      refine Matrix.ext_iff_trace_mul_right.2 fun Y => ?_
      rw [zero_mul, Matrix.trace_zero]
      refine Eq.trans ?_ (DFunLike.congr_fun (hc z hz) (toVec Y))
      rw [ContinuousLinearMap.comp_apply, clm_formsCLM_toVec]
      simp only [hB.form_eq_dz _ hs hz]
    exact ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin m) ℂ).toBasis.ext
      fun a => by simpa using congrFun h0 a)
  exists_eq_comp_frame := fun s hs φ hd hφ hP => hB.exists_eq_comp_form hι hs hd hφ hP

end IsConnectionFrame

end FurtherTheory.Faithful
