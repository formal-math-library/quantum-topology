/-
Gauge transformations of a slice act on the pairs of sections over it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs

/-!
# Conjugation of pairs

## Main results

* `FurtherProofs.InstantonKnot.conjugate_eq_self_of_eq_one_or`: conjugation with `1` and `-1` is
  trivial.
* `FurtherProofs.InstantonKnot.conjugateFibre`: the conjugation of the pairs over a point.
* `FurtherProofs.InstantonKnot.QuaternionBundle.conjugatePairs`: gauge transformations act on the
  sections over the slice.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion NNReal
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Fibre

variable {M : Type*} {u v : M → ℍ[ℝ]} {x : M}

theorem conjugate_mul (a : ImaginaryForm 4) :
    conjugate (u * v) x a = conjugate u x (conjugate v x a) :=
  toForm.injective <| by
    rw [toForm_conjugate, toForm_conjugate, toForm_conjugate]
    refine PiLp.ext fun i => ?_
    simp only [PropertyP.twistForm_apply, Pi.mul_apply, mul_inv_rev, mul_assoc]

/-- Conjugation with `1` and `-1` is trivial. -/
theorem conjugate_eq_self_of_eq_one_or (h : u x = 1 ∨ u x = -1) (a : ImaginaryForm 4) :
    conjugate u x a = a :=
  toForm.injective <| by
    rw [toForm_conjugate]
    refine PiLp.ext fun i => ?_
    rw [PropertyP.twistForm_apply]
    rcases h with h | h
    · rw [h, inv_one, one_mul, mul_one]
    · rw [h, inv_neg, inv_one, neg_one_mul, mul_neg_one, neg_neg]

/-- The conjugation of the pairs over a point. -/
def conjugateFibre (u : M → ℍ[ℝ]) (x : M) : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ]
    pairsIn imaginary (valuesIn 3 imaginary) :=
  (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary)) ∘L
    conjugate u x ∘L
      (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)

theorem conjugateFibre_imaginaryPair (a : ImaginaryForm 4) :
    imaginaryPair (conjugate u x a) = conjugateFibre u x (imaginaryPair a) :=
  congrArg (fun b => imaginaryPair (conjugate u x b)) (imaginaryPair.symm_apply_apply a).symm

private theorem conjugateFibre_mul (p : pairsIn imaginary (valuesIn 3 imaginary)) :
    conjugateFibre (u * v) x p = conjugateFibre u x (conjugateFibre v x p) :=
  (congrArg imaginaryPair (conjugate_mul _)).trans (conjugateFibre_imaginaryPair _)

theorem conjugateFibre_eq_self_of_eq_one_or (h : u x = 1 ∨ u x = -1)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) : conjugateFibre u x p = p :=
  (congrArg imaginaryPair (conjugate_eq_self_of_eq_one_or h _)).trans
    (imaginaryPair.apply_symm_apply p)

end Fibre

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

namespace QuaternionBundle

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] in
theorem conjPair_inv_apply (g : F.gaugeGroup) (p : SmoothSection F.imaginaryPairs) (x : N) :
    conjPair (inv_mem_gaugeGroup g.2) p x = conjugateFibre g.1 x (p x) := by
  refine Subtype.ext ((consForm 3 ℍ[ℝ]).injective ?_)
  have h1 (a : ImaginaryForm 4) : consForm 3 ℍ[ℝ] (imaginaryPair a).1 = toForm a :=
    (consForm 3 ℍ[ℝ]).apply_symm_apply _
  have h2 : consForm 3 ℍ[ℝ] (conjugateFibre g.1 x (p x)).1 =
      PropertyP.twistForm g.1 x (consForm 3 ℍ[ℝ] (p x).1) := by
    refine (h1 _).trans ((toForm_conjugate _ _ _).trans (congrArg _ ((h1 _).symm.trans ?_)))
    exact congrArg (fun q : pairsIn imaginary (valuesIn 3 imaginary) => consForm 3 ℍ[ℝ] q.1)
      (imaginaryPair.apply_symm_apply (p x))
  rw [h2]
  refine PiLp.ext fun i => ?_
  rw [PropertyP.twistForm_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · exact congrArg (· * _ * _) (inv_inv (g.1 x))
  · exact congrArg (· * _ * _) (inv_inv (g.1 x))

/-- A gauge transformation acts on the sections over the slice. -/
private def conjugatePair (g : F.gaugeGroup) :
    SmoothSection F.imaginaryPairs →ₗ[ℝ] SmoothSection F.imaginaryPairs where
  toFun := conjPair (inv_mem_gaugeGroup g.2)
  map_add' p q := DFunLike.ext _ _ fun x => by
    refine (conjPair_inv_apply g _ x).trans ((map_add (conjugateFibre g.1 x) _ _).trans ?_)
    exact (congrArg₂ (· + ·) (conjPair_inv_apply g p x) (conjPair_inv_apply g q x)).symm
  map_smul' c p := DFunLike.ext _ _ fun x => by
    refine (conjPair_inv_apply g _ x).trans ((map_smul (conjugateFibre g.1 x) _ _).trans ?_)
    exact (congrArg (c • ·) (conjPair_inv_apply g p x)).symm

omit [MeasurableSpace N] [BorelSpace N] in
private theorem conjugatePair_mul (g h : F.gaugeGroup) :
    conjugatePair (g * h) = conjugatePair g ∘ₗ conjugatePair h :=
  LinearMap.ext fun p => DFunLike.ext _ _ fun x => (conjPair_inv_apply _ p x).trans <|
    (conjugateFibre_mul (p x)).trans <| (congrArg _ (conjPair_inv_apply h p x).symm).trans
      (conjPair_inv_apply g _ x).symm

omit [MeasurableSpace N] [BorelSpace N] in
private theorem conjugatePair_one : conjugatePair (1 : F.gaugeGroup) = .id :=
  LinearMap.ext fun p => DFunLike.ext _ _ fun x => (conjPair_inv_apply _ p x).trans
    (conjugateFibre_eq_self_of_eq_one_or (.inl rfl) (p x))

/-- **Gauge transformations act on the sections** over the slice. -/
def conjugatePairs (F : QuaternionBundle T) :
    F.gaugeGroup →* SmoothSection F.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection F.imaginaryPairs where
  toFun g := ⟨.ofLinearMap (conjugatePair g) (conjugatePair g⁻¹)
    (by rw [← conjugatePair_mul, mul_inv_cancel, conjugatePair_one])
    (by rw [← conjugatePair_mul, inv_mul_cancel, conjugatePair_one]),
      norm_conjPair (inv_mem_gaugeGroup g.2)⟩
  map_one' := LinearIsometryEquiv.ext fun p => (LinearMap.congr_fun conjugatePair_one p :)
  map_mul' g h := LinearIsometryEquiv.ext fun p => (LinearMap.congr_fun (conjugatePair_mul g h) p :)

end QuaternionBundle

end Slice

end FurtherProofs.InstantonKnot
