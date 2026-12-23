/-
The extended Hessian of a perturbed Chern-Simons function over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extended
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.TermDerivative

/-!
# The perturbed Hessian over an orbifold

A perturbation of the Chern-Simons function adds the derivative of its gradient to the extended
Hessian.  This term is symmetric.

## Main definitions

* `FurtherProofs.Orbifold.SliceTerm.hessianTerm`: the term of the perturbation.
* `FurtherProofs.Orbifold.SliceTerm.hessian`: the perturbed Hessian.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.isSymmetric_hessian`: the perturbed Hessian is symmetric.
-/

open Module MeasureTheory
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The one-form of a smooth pair. -/
theorem isConnection_snd (u : SmoothSection F.imaginaryPairs) :
    F.IsConnection fun x => (u x).1.snd :=
  ⟨(QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).2, fun x i => (u x).2.2 i⟩

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] (S : SliceTerm F) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceTerm

/-- The term of a perturbation in the extended Hessian. -/
def hessianTerm (hA : F.IsConnection A) : End ℝ (SmoothSection F.imaginaryPairs) where
  toFun u := .mk F.imaginaryPairs (fun x => ⟨WithLp.toLp 2 (0, S.deriv A (fun y => (u y).1.snd) x),
      zero_mem _, (isConnection_deriv hA (isConnection_snd u)).2 x⟩)
    (QuaternionBundle.isSmooth_imaginaryPairs.2
      ⟨MetricBundle.isSmooth_zero, (isConnection_deriv hA (isConnection_snd u)).1⟩)
  map_add' u v := DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
    (add_zero _).symm (congrFun (S.deriv_add hA (isConnection_snd u) (isConnection_snd v)) x)))
  map_smul' c u := DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
    (smul_zero c).symm (congrFun (S.deriv_smul c hA (isConnection_snd u)) x)))

variable {S} (hA : F.IsConnection A)

/-- The first part of the term. -/
@[simp]
theorem hessianTerm_fst (u : SmoothSection F.imaginaryPairs) (x : N) :
    (S.hessianTerm hA u x).1.fst = 0 := rfl

/-- The second part of the term. -/
@[simp]
theorem hessianTerm_snd (u : SmoothSection F.imaginaryPairs) (x : N) :
    (S.hessianTerm hA u x).1.snd = S.deriv A (fun y => (u y).1.snd) x := rfl

/-- **The term is symmetric.** -/
theorem isSymmetric_hessianTerm : (S.hessianTerm hA).IsSymmetric := fun u v => by
  rw [SmoothSection.inner_def, SmoothSection.inner_def]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    ((S.integral_inner_deriv hA (isConnection_snd u) (isConnection_snd v)).trans
      (integral_congr_ae (ae_of_all _ fun x => ?_)))
  · exact (WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_left _)).trans
      (zero_add _))
  · exact ((WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_right _)).trans
      (zero_add _))).symm

variable (S) in
/-- **The extended Hessian of the perturbed function.** -/
def hessian : End ℝ (SmoothSection F.imaginaryPairs) :=
  F.hessian hA.1 + S.hessianTerm hA

/-- The perturbed Hessian is symmetric. -/
theorem isSymmetric_hessian [T2Space N] : (S.hessian hA).IsSymmetric :=
  (QuaternionBundle.isSymmetric_hessian hA.1).add (isSymmetric_hessianTerm hA)

end SliceTerm

end FurtherProofs.Orbifold
