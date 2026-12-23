/-
One-forms over a cylinder as paths of pairs over the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathWeights
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.NearSolution

/-!
# One-forms over a cylinder over an orbifold

A one-form with imaginary values over a cylinder is a path of pairs over the slice.  The deformation
operator at a connection of the slice is the derivative in time plus the extended Hessian.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.pair`: a one-form over a cylinder as
  a path of pairs.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.consForm_deriv_add_hessian`: the
  deformation operator over a cylinder.
-/

open scoped Manifold Quaternion
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (consForm imaginary imaginaryPair imaginaryPart pairsIn pathForm
  toForm_imaginaryPart valuesIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [I.Boundaryless] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A a : ℝ × N → FormSpace}

/-- A one-form with imaginary values over a cylinder is a path of pairs over the slice. -/
def QuaternionBundle.IsConnection.pair (ha : F.cylinder.IsConnection a) (p : ℝ × N) :
    pairsIn imaginary (valuesIn 3 imaginary) :=
  ⟨(consForm 3 ℍ[ℝ]).symm (a p), ha.2 p 0, fun i => ha.2 p i.succ⟩

omit [I.Boundaryless] in
theorem QuaternionBundle.IsConnection.norm_pair (ha : F.cylinder.IsConnection a) (p : ℝ × N) :
    ‖ha.pair p‖ = ‖a p‖ :=
  (consForm 3 ℍ[ℝ]).symm.norm_map (a p)

theorem QuaternionBundle.IsConnection.isSmooth_pair (ha : F.cylinder.IsConnection a) :
    F.imaginaryPairs.cylinder.IsSmooth ha.pair := by
  have h := F.isParallel_imaginaryPair.isSmooth ha.isSmooth_imaginaryPart
  refine (funext fun p => Subtype.ext ?_ :
    (fun p => imaginaryPair (imaginaryPart (a p))) = ha.pair) ▸ h
  exact congrArg (consForm 3 ℍ[ℝ]).symm (toForm_imaginaryPart (ha.2 p))

variable [MeasurableSpace E] [BorelSpace E] [T2Space N] [CompactSpace N]

omit [T2Space N] in
/-- **The deformation operator over a cylinder** at a connection of the slice. -/
theorem QuaternionBundle.IsConnection.consForm_deriv_add_hessian (ha : F.cylinder.IsConnection a)
    (hX : F.forms.IsSmooth X) (p : ℝ × N) :
    consForm 3 ℍ[ℝ] (F.imaginaryPairs.cylinder.deriv 0 ha.pair p +
      F.hessian hX (ha.isSmooth_pair.path p.1) p.2).1 =
        F.cylinder.deformation (pathForm fun _ => X) a p := by
  have h := ha.1.isDiffAt p
  set v := F.imaginaryPairs.cylinder.deriv 0 ha.pair p
  have h0 : HasDerivAt (fun s => (ha.pair (s, p.2)).1) v.1 p.1 :=
    (pairsIn imaginary (valuesIn 3 imaginary)).subtypeL.hasFDerivAt.comp_hasDerivAt p.1
      (MetricBundle.hasDerivAt_cylinder (ha.isSmooth_pair.isDiffAt p))
  have h1 : _root_.deriv (fun s => a (s, p.2) 0) p.1 = v.1.fst :=
    ((WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt p.1 h0).deriv
  have h2 (i : Fin 3) : _root_.deriv (fun s => a (s, p.2) i.succ) p.1 = v.1.snd i :=
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ]) i).comp (WithLp.sndL 2 ℝ ℍ[ℝ]
      (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]))).hasFDerivAt.comp_hasDerivAt p.1 h0).deriv
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · refine (congrArg (v.1.fst + ·) (hessian_fst hX (ha.isSmooth_pair.path p.1) p.2)).trans ?_
    rw [deformation_apply_zero, Fin.sum_univ_succ]
    refine Eq.trans ?_ (congrArg (· + _) (MetricBundle.divergence_cylinder h)).symm
    show v.1.fst + (F.divergence (fun y => WithLp.toLp 2 fun j => a (p.1, y) j.succ) p.2 +
      ∑ i, ⁅X p.2 i, a p i.succ⁆) = _root_.deriv (fun s => a (s, p.2) 0) p.1 +
        F.divergence (fun y => WithLp.toLp 2 fun j => a (p.1, y) j.succ) p.2 +
          (⁅(0 : ℍ[ℝ]), a p 0⁆ + ∑ i, ⁅X p.2 i, a p i.succ⁆)
    rw [h1, Ring.lie_def 0, zero_mul, mul_zero, sub_zero, zero_add, add_assoc]
  · refine (congrArg (v.1.snd i + ·) (hessian_snd hX (ha.isSmooth_pair.path p.1) p.2 i)).trans ?_
    rw [deformation_apply_succ, PropertyP.selfDual, covExtDeriv, covExtDeriv, covExtDeriv,
      covForm_apply]
    refine Eq.trans ?_ (congrArg₂ (fun a b => a + _ - _ + (b + _ - _))
      (MetricBundle.extDeriv_cylinder_zero h i)
      (MetricBundle.extDeriv_cylinder_succ h (i + 1) (i + 2))).symm
    show v.1.snd i + (F.extDeriv (fun y => WithLp.toLp 2 fun j => a (p.1, y) j.succ) (i + 1) (i + 2)
        p.2 + ⁅X p.2 (i + 1), a p (i + 2).succ⁆ - ⁅X p.2 (i + 2), a p (i + 1).succ⁆ -
          (F.deriv i (fun y => a (p.1, y) 0) p.2 + ⁅X p.2 i, a p 0⁆)) =
      _root_.deriv (fun s => a (s, p.2) i.succ) p.1 - F.deriv i (fun y => a (p.1, y) 0) p.2 +
        ⁅(0 : ℍ[ℝ]), a p i.succ⁆ - ⁅X p.2 i, a p 0⁆ +
          (F.extDeriv (fun y => WithLp.toLp 2 fun j => a (p.1, y) j.succ) (i + 1) (i + 2) p.2 +
            ⁅X p.2 (i + 1), a p (i + 2).succ⁆ - ⁅X p.2 (i + 2), a p (i + 1).succ⁆)
    rw [h2, Ring.lie_def 0, zero_mul, mul_zero]
    abel

end FurtherProofs.Orbifold
