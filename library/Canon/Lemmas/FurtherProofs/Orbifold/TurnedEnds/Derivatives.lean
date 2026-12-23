/-
Covariant derivatives on isomorphic bundles over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Transfer

/-!
# Covariant derivatives on isomorphic bundles

An isomorphism of two bundles of quaternion algebras over an orbifold carries connections, sections
and one-forms along.  The curvatures, covariant derivatives, divergences and exterior derivatives
correspond, and over an orbifold of dimension four so does the deformation operator of the equation
of anti-self-duality.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isConnection_formMap`: one-forms with imaginary
  values.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.curvature_carry`: curvatures.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.covForm_carry`: sections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.divergence_add_carry`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.covExtDeriv_carry`: one-forms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.deformation_carry`: the deformation operator.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_one_apply re_apply_of_map_mul)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : M}

section Forms

variable {n : ℕ} {T : MetricFrame I M n} {F F' : QuaternionBundle T}
  {b a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsTurn F U b)
  (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
include h

/-- **The covariant derivatives of a section.** -/
theorem covForm_carry {f : M → ℍ[ℝ]} (hf : F.IsDiffAt f x) (i : Fin n) :
    F'.covForm (h.carry A) (fun y => (U y).symm (f y)) x i = (U x).symm (F.covForm A f x i) := by
  have h1 := h.isBundleMap.deriv_comp i (mem_univ x) hf
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  refine (congrArg (· + _) h1).trans ?_
  rw [covForm_apply, map_add, h.carry_apply, PiLp.add_apply, formMap_one_apply]
  simp only [Ring.lie_def, map_sub, h.symm_mul, OpenPartialHomeomorph.refl_apply, id, add_mul,
    mul_add]
  abel

omit A in
/-- **One-forms with imaginary values** are carried to such one-forms. -/
theorem isConnection_formMap (ha : F.IsConnection a) :
    F'.IsConnection fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x) :=
  ⟨MetricBundle.isSmooth_iff.2 fun x => h.isBundleMap.isSmoothAt_form trivial (ha.1.isSmoothAt x),
    fun x i => by rw [formMap_one_apply, re_apply_of_map_mul (h.symm_mul x), ha.2]⟩

/-- **The curvatures correspond.** -/
theorem curvature_carry {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsDiffAt A x)
    (i j : Fin n) : F'.curvature (h.carry A) i j x = (U x).symm (F.curvature A i j x) := by
  refine (h.isBundleMap.curvature_eq (fun _ _ => one_mem _) (mem_univ x) hA i j).trans ?_
  simp [Matrix.one_apply]

variable (ha : F.forms.IsDiffAt a x)
include ha

/-- The covariant derivatives of the components of a one-form. -/
private theorem deriv_add_carry (i j : Fin n) :
    F'.forms.deriv i (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x j +
      ⁅h.carry A x i, (U x).symm (a x j)⁆ =
        (U x).symm (F.forms.deriv i a x j + ⁅A x i, a x j⁆) := by
  have h1 := h.isBundleMap.forms_deriv_eq (fun _ _ => one_mem _) (mem_univ x) ha i j
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  refine (congrArg (· + _) h1).trans ?_
  rw [map_add, h.carry_apply, PiLp.add_apply, formMap_one_apply, formMap_one_apply]
  simp only [Ring.lie_def, map_sub, h.symm_mul, OpenPartialHomeomorph.refl_apply, id, add_mul,
    mul_add]
  abel

/-- **The covariant divergence of a one-form.** -/
theorem divergence_add_carry :
    F'.divergence (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x +
      ∑ i, ⁅h.carry A x i, (U x).symm (a x i)⁆ =
        (U x).symm (F.divergence a x + ∑ i, ⁅A x i, a x i⁆) := by
  have h1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h.deriv_add_carry A ha i i
  rwa [Finset.sum_add_distrib, ← map_sum, Finset.sum_add_distrib] at h1

/-- **The covariant exterior derivative of a one-form.** -/
theorem covExtDeriv_carry (i j : Fin n) :
    F'.covExtDeriv (h.carry A) (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) i j x =
      (U x).symm (F.covExtDeriv A a i j x) := by
  have h1 := congrArg₂ (· - ·) (h.deriv_add_carry A ha i j) (h.deriv_add_carry A ha j i)
  rw [← map_sub] at h1
  refine Eq.trans ?_ (h1.trans (congrArg (U x).symm ?_))
  · rw [covExtDeriv, MetricBundle.extDeriv, formMap_one_apply, formMap_one_apply]
    abel
  · rw [covExtDeriv, MetricBundle.extDeriv]
    abel

end Forms

/-- **The deformation operators correspond.** -/
theorem deformation_carry {T : MetricFrame I M 4} {F F' : QuaternionBundle T}
    {b a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (h : F'.IsTurn F U b)
    (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (ha : F.forms.IsDiffAt a x) :
    F'.deformation (h.carry A) (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.deformation A a x) := by
  refine PiLp.ext fun i => ?_
  rw [formMap_one_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa only [deformation_apply_zero, formMap_one_apply] using h.divergence_add_carry A ha
  · simp only [deformation_apply_succ, PropertyP.selfDual, h.covExtDeriv_carry A ha, map_add]

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
