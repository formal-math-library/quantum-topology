/-
Functions of linear forms that are analytic functions of finitely many values.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# Cylinder functions on a dual space

Let `W` be a complex vector space without topology.  A function on the linear forms of `W` that
depends analytically on finitely many values is differentiable along lines.  Every endomorphism
`A` of `W` gives the linear vector field `T ↦ T ∘ A`, and differentiation along these fields is a
representation of the Lie algebra of endomorphisms.

## Main definitions

* `LaszloVacuum.IsCylinderFunction`: functions of finitely many values.
* `LaszloVacuum.along`: the derivative along the vector field of an endomorphism.

## Main results

* `LaszloVacuum.IsCylinderFunction.along`: the derivative is again a cylinder function.
* `LaszloVacuum.IsPresentation.along_sub_along`: commutators.
* `LaszloVacuum.fieldRep`: the representation on homogeneous functions.
-/

noncomputable section

open Module Topology

namespace LaszloVacuum

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {S : Set (Dual ℂ W)}

/-- On `S` the function `f` of linear forms is the analytic function `H` of the values at the
vectors `u`. -/
def IsPresentation (S : Set (Dual ℂ W)) {ι : Type} [Fintype ι] (f : Dual ℂ W → ℂ) (u : ι → W)
    (H : (ι → ℂ) → ℂ) : Prop :=
  ∀ T ∈ S, AnalyticAt ℂ H (fun r => T (u r)) ∧ f T = H fun r => T (u r)

/-- On `S` the function `f` of linear forms is an analytic function of finitely many values. -/
def IsCylinderFunction (S : Set (Dual ℂ W)) (f : Dual ℂ W → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : ι → W) (H : (ι → ℂ) → ℂ), IsPresentation S f u H

/-- Every line through a point of `S` stays in `S` near that point. -/
def IsLineOpen (S : Set (Dual ℂ W)) : Prop :=
  ∀ T ∈ S, ∀ T' : Dual ℂ W, ∀ᶠ ε in 𝓝 (0 : ℂ), T + ε • T' ∈ S

/-- The derivative of `f` along the vector field `T ↦ T ∘ A` on `S`, and zero off `S`. -/
def along (S : Set (Dual ℂ W)) (A : End ℂ W) (f : Dual ℂ W → ℂ) : Dual ℂ W → ℂ :=
  S.indicator fun T => deriv (fun ε : ℂ => f (T + ε • T ∘ₗ A)) 0

theorem along_of_notMem {A : End ℂ W} {f : Dual ℂ W → ℂ} {T : Dual ℂ W} (hT : T ∉ S) :
    along S A f T = 0 :=
  Set.indicator_of_notMem hT _

variable {ι : Type} [Fintype ι] {f : Dual ℂ W → ℂ} {u : ι → W} {H : (ι → ℂ) → ℂ}

/-- The derivative of a cylinder function along a line. -/
theorem IsPresentation.hasDerivAt (hf : IsPresentation S f u H) (hS : IsLineOpen S)
    {T : Dual ℂ W} (hT : T ∈ S) (T' : Dual ℂ W) :
    HasDerivAt (fun ε : ℂ => f (T + ε • T'))
      (fderiv ℂ H (fun r => T (u r)) fun r => T' (u r)) 0 := by
  have h1 : HasDerivAt (fun ε : ℂ => fun r => (T + ε • T') (u r)) (fun r => T' (u r)) 0 := by
    refine hasDerivAt_pi.2 fun r => ?_
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (T' (u r))).const_add (T (u r))
  have h2 : HasFDerivAt H (fderiv ℂ H fun r => T (u r)) ((fun ε : ℂ => fun r =>
      (T + ε • T') (u r)) 0) := by
    simpa using (hf T hT).1.differentiableAt.hasFDerivAt
  refine (h2.comp_hasDerivAt (0 : ℂ) h1).congr_of_eventuallyEq ?_
  filter_upwards [hS T hT T'] with ε hε using (hf _ hε).2

/-- The derivative of a cylinder function along the field of an endomorphism. -/
theorem IsPresentation.along_apply (hf : IsPresentation S f u H) (hS : IsLineOpen S)
    (A : End ℂ W) {T : Dual ℂ W} (hT : T ∈ S) :
    along S A f T = fderiv ℂ H (fun r => T (u r)) fun r => T (A (u r)) := by
  rw [along, Set.indicator_of_mem hT]
  exact (hf.hasDerivAt hS hT (T ∘ₗ A)).deriv

/-- The derivative of a cylinder function is one, of the old values and of those at the images. -/
theorem IsPresentation.along (hf : IsPresentation S f u H) (hS : IsLineOpen S) (A : End ℂ W) :
    IsPresentation S (along S A f) (Sum.elim u fun r => A (u r)) fun z =>
      fderiv ℂ H (fun r => z (Sum.inl r)) fun r => z (Sum.inr r) := by
  refine fun T hT => ⟨?_, hf.along_apply hS A hT⟩
  have hl : AnalyticAt ℂ (fun z : ι ⊕ ι → ℂ => fun r => z (Sum.inl r))
      (fun r => T (Sum.elim u (fun r => A (u r)) r)) :=
    (ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : ι ⊕ ι => ℂ) (Sum.inl r)).analyticAt _
  have hr : AnalyticAt ℂ (fun z : ι ⊕ ι → ℂ => fun r => z (Sum.inr r))
      (fun r => T (Sum.elim u (fun r => A (u r)) r)) :=
    (ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : ι ⊕ ι => ℂ) (Sum.inr r)).analyticAt _
  have h1 : AnalyticAt ℂ (fderiv ℂ H) (fun r => T (u r)) := (hf T hT).1.fderiv
  exact ((ContinuousLinearMap.id ℂ ((ι → ℂ) →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂
    (AnalyticAt.comp (g := fderiv ℂ H) h1 hl) hr

/-- The derivative of a derivative along a line. -/
theorem hasDerivAt_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : E → ℂ}
    {z : E} (hH : AnalyticAt ℂ H z) (a b c : E) :
    HasDerivAt (fun ε : ℂ => fderiv ℂ H (z + ε • a) (b + ε • c))
      (fderiv ℂ (fderiv ℂ H) z a b + fderiv ℂ H z c) 0 := by
  have hl : ∀ v w : E, HasDerivAt (fun ε : ℂ => v + ε • w) w 0 := fun v w => by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add v
  have h0 : AnalyticAt ℂ (fderiv ℂ H) z := hH.fderiv
  have h1 : HasFDerivAt (fderiv ℂ H) (fderiv ℂ (fderiv ℂ H) z) (z + (0 : ℂ) • a) := by
    rw [zero_smul, add_zero]
    exact h0.differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun ε : ℂ => fderiv ℂ H (z + ε • a)) (fderiv ℂ (fderiv ℂ H) z a) 0 :=
    h1.comp_hasDerivAt (0 : ℂ) (hl z a)
  have h3 := h2.clm_apply (hl b c)
  rwa [zero_smul, add_zero, zero_smul, add_zero] at h3

/-- The second derivative of a cylinder function along the fields of two endomorphisms. -/
theorem IsPresentation.along_along_apply (hf : IsPresentation S f u H) (hS : IsLineOpen S)
    (A B : End ℂ W) {T : Dual ℂ W} (hT : T ∈ S) :
    LaszloVacuum.along S A (LaszloVacuum.along S B f) T =
      fderiv ℂ (fderiv ℂ H) (fun r => T (u r)) (fun r => T (A (u r))) (fun r => T (B (u r))) +
        fderiv ℂ H (fun r => T (u r)) fun r => T (A (B (u r))) := by
  rw [LaszloVacuum.along, Set.indicator_of_mem hT]
  refine ((hasDerivAt_fderiv_apply (hf T hT).1 _ _ _).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hS T hT (T ∘ₗ A)] with ε hε
  exact hf.along_apply hS B hε

/-- **Commutators.**  The derivatives along the fields of two endomorphisms have as commutator
the derivative along the field of theirs. -/
theorem IsPresentation.along_sub_along (hf : IsPresentation S f u H) (hS : IsLineOpen S)
    (A B : End ℂ W) :
    LaszloVacuum.along S A (LaszloVacuum.along S B f) -
      LaszloVacuum.along S B (LaszloVacuum.along S A f) =
        LaszloVacuum.along S (A * B - B * A) f := by
  ext T
  by_cases hT : T ∈ S
  · have hsymm : IsSymmSndFDerivAt ℂ H fun r => T (u r) :=
      ContDiffAt.isSymmSndFDerivAt_of_omega (hf T hT).1.contDiffAt
    rw [Pi.sub_apply, hf.along_along_apply hS A B hT, hf.along_along_apply hS B A hT,
      hf.along_apply hS _ hT, hsymm, add_sub_add_left_eq_sub, ← map_sub]
    congr 1
    ext r
    simp
  · simp only [Pi.sub_apply, along_of_notMem hT, sub_zero]

/-- Sums of cylinder functions. -/
theorem IsCylinderFunction.add {f' : Dual ℂ W → ℂ} (hf : IsCylinderFunction S f)
    (hf' : IsCylinderFunction S f') : IsCylinderFunction S (f + f') := by
  obtain ⟨ι, _, u, H, h⟩ := hf
  obtain ⟨ι', _, u', H', h'⟩ := hf'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim u u', fun z => H (fun r => z (Sum.inl r)) +
    H' fun r => z (Sum.inr r), fun T hT => ⟨?_, ?_⟩⟩
  · have hl : AnalyticAt ℂ (fun z : ι ⊕ ι' → ℂ => fun r => z (Sum.inl r))
        (fun r => T (Sum.elim u u' r)) :=
      (ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : ι ⊕ ι' => ℂ) (Sum.inl r)).analyticAt _
    have hr : AnalyticAt ℂ (fun z : ι ⊕ ι' → ℂ => fun r => z (Sum.inr r))
        (fun r => T (Sum.elim u u' r)) :=
      (ContinuousLinearMap.pi fun r => ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : ι ⊕ ι' => ℂ) (Sum.inr r)).analyticAt _
    exact (AnalyticAt.comp (g := H) (h T hT).1 hl).add (AnalyticAt.comp (g := H') (h' T hT).1 hr)
  · exact congrArg₂ (· + ·) (h T hT).2 (h' T hT).2

/-- Multiples of cylinder functions. -/
theorem IsCylinderFunction.const_smul (hf : IsCylinderFunction S f) (a : ℂ) :
    IsCylinderFunction S (a • f) := by
  obtain ⟨ι, _, u, H, h⟩ := hf
  exact ⟨ι, inferInstance, u, fun z => a * H z, fun T hT =>
    ⟨analyticAt_const.mul (h T hT).1, congrArg (a * ·) (h T hT).2⟩⟩

/-- The zero function. -/
theorem isCylinderFunction_zero : IsCylinderFunction S (0 : Dual ℂ W → ℂ) :=
  ⟨Empty, inferInstance, Empty.elim, fun _ => 0, fun _ _ => ⟨analyticAt_const, rfl⟩⟩

/-- Cylinder functions are differentiable along the field of an endomorphism. -/
theorem IsCylinderFunction.hasDerivAt_along (hf : IsCylinderFunction S f) (hS : IsLineOpen S)
    (A : End ℂ W) {T : Dual ℂ W} (hT : T ∈ S) :
    HasDerivAt (fun ε : ℂ => f (T + ε • T ∘ₗ A)) (along S A f T) 0 := by
  obtain ⟨ι, _, u, H, h⟩ := hf
  rw [h.along_apply hS A hT]
  exact h.hasDerivAt hS hT (T ∘ₗ A)

/-- The derivative along a field is additive. -/
theorem IsCylinderFunction.along_add {f' : Dual ℂ W → ℂ} (hf : IsCylinderFunction S f)
    (hf' : IsCylinderFunction S f') (hS : IsLineOpen S) (A : End ℂ W) :
    along S A (f + f') = along S A f + along S A f' := by
  ext T
  by_cases hT : T ∈ S
  · exact ((hf.add hf').hasDerivAt_along hS A hT).unique
      ((hf.hasDerivAt_along hS A hT).add (hf'.hasDerivAt_along hS A hT))
  · simp only [Pi.add_apply, along_of_notMem hT, add_zero]

/-- The derivative along a field is homogeneous. -/
theorem IsCylinderFunction.along_const_smul (hf : IsCylinderFunction S f) (hS : IsLineOpen S)
    (a : ℂ) (A : End ℂ W) : along S A (a • f) = a • along S A f := by
  ext T
  by_cases hT : T ∈ S
  · exact ((hf.const_smul a).hasDerivAt_along hS A hT).unique
      ((hf.hasDerivAt_along hS A hT).const_mul a)
  · simp only [Pi.smul_apply, along_of_notMem hT, smul_zero]

/-- The derivative of a cylinder function is one. -/
theorem IsCylinderFunction.along (hf : IsCylinderFunction S f) (hS : IsLineOpen S)
    (A : End ℂ W) : IsCylinderFunction S (along S A f) := by
  obtain ⟨ι, _, u, H, h⟩ := hf
  exact ⟨ι ⊕ ι, inferInstance, _, _, h.along hS A⟩

/-- The cylinder functions on `S` that vanish off it and are homogeneous of degree `c`. -/
def homogeneousFunctions (hS : IsLineOpen S) (c : ℂ) : Submodule ℂ (Dual ℂ W → ℂ) where
  carrier := {f | IsCylinderFunction S f ∧ (∀ T ∉ S, f T = 0) ∧ along S 1 f = c • f}
  zero_mem' := ⟨isCylinderFunction_zero, fun _ _ => rfl, by
    have h := (isCylinderFunction_zero (W := W) (S := S)).along_const_smul hS 0 1
    rw [zero_smul, zero_smul] at h
    rw [h, smul_zero]⟩
  add_mem' := fun {f f'} hf hf' => ⟨hf.1.add hf'.1, fun T hT => by
    rw [Pi.add_apply, hf.2.1 T hT, hf'.2.1 T hT, add_zero], by
    rw [hf.1.along_add hf'.1 hS, hf.2.2, hf'.2.2, smul_add]⟩
  smul_mem' := fun a f hf => ⟨hf.1.const_smul a, fun T hT => by
    rw [Pi.smul_apply, hf.2.1 T hT, smul_zero], by
    rw [hf.1.along_const_smul hS, hf.2.2, smul_comm]⟩

/-- The derivatives along the fields of endomorphisms keep the degree. -/
theorem along_mem_homogeneousFunctions (hS : IsLineOpen S) {c : ℂ} (A : End ℂ W)
    (hf : f ∈ homogeneousFunctions hS c) : along S A f ∈ homogeneousFunctions hS c := by
  refine ⟨hf.1.along hS A, fun T hT => along_of_notMem hT, ?_⟩
  obtain ⟨ι, _, u, H, h⟩ := hf.1
  have h1 := h.along_sub_along hS 1 A
  rw [one_mul, mul_one, sub_self, hf.2.2, hf.1.along_const_smul hS] at h1
  have h2 : along S (0 : End ℂ W) f = 0 := by
    ext T
    by_cases hT : T ∈ S
    · rw [h.along_apply hS 0 hT, show (fun r => T ((0 : End ℂ W) (u r))) = 0 from
        funext fun r => map_zero T, map_zero, Pi.zero_apply]
    · exact along_of_notMem hT
  rwa [h2, sub_eq_zero] at h1

attribute [local instance] LieRing.ofAssociativeRing

/-- **The representation of the endomorphisms on homogeneous cylinder functions**, by the
derivatives along their vector fields. -/
def fieldRep (hS : IsLineOpen S) (c : ℂ) :
    End ℂ W →ₗ⁅ℂ⁆ End ℂ (homogeneousFunctions hS c) where
  toFun A :=
    { toFun := fun f => ⟨along S A f, along_mem_homogeneousFunctions hS A f.2⟩
      map_add' := fun f f' => Subtype.ext (f.2.1.along_add f'.2.1 hS A)
      map_smul' := fun a f => Subtype.ext (f.2.1.along_const_smul hS a A) }
  map_add' A B := by
    ext f T
    obtain ⟨ι, _, u, H, h⟩ := f.2.1
    by_cases hT : T ∈ S
    · change along S (A + B) f T = along S A f T + along S B f T
      rw [h.along_apply hS _ hT, h.along_apply hS _ hT, h.along_apply hS _ hT, ← map_add]
      congr 1
      ext r
      simp
    · change along S (A + B) f T = along S A f T + along S B f T
      simp only [along_of_notMem hT, add_zero]
  map_smul' a A := by
    ext f T
    obtain ⟨ι, _, u, H, h⟩ := f.2.1
    by_cases hT : T ∈ S
    · change along S (a • A) f T = a • along S A f T
      rw [h.along_apply hS _ hT, h.along_apply hS _ hT, ← map_smul]
      congr 1
      ext r
      simp
    · change along S (a • A) f T = a • along S A f T
      simp only [along_of_notMem hT, smul_zero]
  map_lie' := fun {A B} => by
    ext f T
    obtain ⟨ι, _, u, H, h⟩ := f.2.1
    exact (congrFun (h.along_sub_along hS A B) T).symm

end LaszloVacuum

end
