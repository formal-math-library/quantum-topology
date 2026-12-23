/-
The complex structure of a unit vector field on the smooth pairs over a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexEnd
import Canon.Lemmas.InstantonFloer.Admissible.SingularFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairQuaternion
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexFields

/-!
# The complex structure of a unit vector field

A unit vector field on a closed bifold of dimension three acts on the pairs of a section and a
one-form by left multiplication.  On the smooth pairs over the orbifold it is a complex structure,
which commutes with the extended Hessian up to terms of order zero.

## Main definition

* `FurtherProofs.Orbifold.Official.fieldEnd`: the complex structure on smooth pairs.

## Main results

* `FurtherProofs.Orbifold.Official.symm_fieldEnd`: it is that of the pairs of forms.
* `FurtherProofs.Orbifold.Official.isBoundedTerm_fieldEnd`: it has order zero.
* `FurtherProofs.Orbifold.Official.isBoundedTerm_neg_hessian`: **the extended Hessian is complex
  linear** up to terms of order zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Module InstantonWeb GaugeAnalysis
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_apply)
open GaugeAnalysis.TwistedOrientation (pairI_mem_pairForms)
open InstantonFloer.Admissible (UnitField)
open Supplements (unitFieldEquiv)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (IsBoundedTerm coe_pairProduct fieldForm hessianSymbol pairProduct)
open InstantonKnot.MetricBundle (trivial)
open InstantonKnot.QuaternionBundle (hessianSymbol_mem)

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} (F : QuaternionBundle T)
  {w : X → PiLp 2 fun _ : Fin 3 => ℝ}

/-- The product with a smooth one-form of length one is a field of complex structures which commutes
with the symbol of the extended Hessian. -/
theorem isComplexField_pairProduct (hw : (MetricBundle.trivial T ℝ).forms.IsSmooth w)
    (h1 : ∀ x, ‖w x‖ = 1) : IsComplexField F.imaginaryPairs
      (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i))
      fun x => (pairProduct (w x)).toContinuousLinearMap where
  isSmooth v hv := by
    have h0 : (trivial T.cover.cylinder ℝ).values.IsSmooth
        fun p => fieldForm (w (OrbifoldSpace.proj p.2)) := by
      have h1 : (trivial T.cover ℝ).forms.IsSmooth (w ∘ OrbifoldSpace.proj) := hw
      rw [← InstantonKnot.MetricBundle.cylinder_trivial, InstantonKnot.MetricBundle.cylinder_values]
      exact (trivial T.cover ℝ).isParallel_headForm.isSmooth h1.comp_snd
    have h1 := F.onCover.cylinder.isParallelPairing_imaginaryProduct.isSmooth h0
      (F.onCover.isParallel_imaginaryPair.symm.isSmooth hv.comp_snd)
    exact (F.onCover.isParallel_imaginaryPair.isSmooth h1).slice 0
  apply_apply x p := InstantonKnot.pairProduct_pairProduct (h1 x) p
  norm_apply x p := by
    refine (sq_eq_sq₀ (norm_nonneg (pairProduct (w x) p)) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, InstantonKnot.inner_pairProduct,
      InstantonKnot.pairProduct_pairProduct (h1 x), inner_neg_right, neg_neg]
  symbol_apply i x p := InstantonKnot.pairProduct_hessianSymbol (w x) i p

end Product

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A} (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g) {B : FrameOneForm A} (hB : P.IsConnection B)

private theorem isComplexField_field : IsComplexField (quaternionBundle g ho hA hB).imaginaryPairs
    (fun i => (hessianSymbol ℍ[ℝ] i).restrict (hessianSymbol_mem i))
    fun p => (pairProduct (WithLp.toLp 2
      (fieldValue hA (unitFieldEquiv ξ) p))).toContinuousLinearMap :=
  isComplexField_pairProduct _ (isSmooth_fieldValue ho hA (unitFieldEquiv ξ)) fun p => by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, one_pow]
    simpa using sum_fieldValue_sq hA (unitFieldEquiv ξ) p

/-- The complex structure of a unit vector field on smooth pairs. -/
def fieldEnd : End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :=
  (isComplexField_field ho hA ξ hB).sections.toLinearMap

/-- The complex structure squares to minus one. -/
theorem fieldEnd_fieldEnd (u : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
    fieldEnd ho hA ξ hB (fieldEnd ho hA ξ hB u) = -u :=
  DFunLike.ext _ _ fun x => (isComplexField_field ho hA ξ hB).apply_apply x (u x)

/-- The complex structure is skew. -/
theorem inner_fieldEnd (u v : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
    ⟪fieldEnd ho hA ξ hB u, v⟫ = -⟪u, fieldEnd ho hA ξ hB v⟫ := by
  have h := (isComplexField_field ho hA ξ hB).sections.inner_map_map (fieldEnd ho hA ξ hB u) v
  have h1 := fieldEnd_fieldEnd ho hA ξ hB u
  exact h.symm.trans ((congrArg (⟪·, fieldEnd ho hA ξ hB v⟫) h1).trans (inner_neg_left _ _))

/-- The complex structure of smooth pairs is that of pairs of forms. -/
theorem symm_fieldEnd (u : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
    ((pairEquiv g ho hA hB).symm (fieldEnd ho hA ξ hB u)).1 =
      ξ.pairI ((pairEquiv g ho hA hB).symm u).1 := by
  obtain ⟨u, rfl⟩ := (pairEquiv g ho hA hB).surjective u
  rw [LinearEquiv.symm_apply_apply]
  refine congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).2 (DFunLike.ext _ _ fun p =>
    Subtype.ext ?_) : _ = (⟨ξ.pairI u.1, pairI_mem_pairForms (unitFieldEquiv ξ) ho u.2⟩ :
      pairForms P))
  exact (coe_pairProduct _ _).trans (toPair_pairI hA (unitFieldEquiv ξ) u.1 p).symm

section Order

variable {b c : _}
  (hT : (quaternionBundle g ho hA hB).imaginaryPairs.readings.IsDirac
    (finBasis ℝ (EuclideanSpace ℝ (Fin 3))) (-(quaternionBundle g ho hA hB).hessian
      (quaternionBundle g ho hA hB).isConnection_zero.1) b c)

/-- The complex structure has order zero. -/
theorem isBoundedTerm_fieldEnd : IsBoundedTerm hT.solvableOperator (fieldEnd ho hA ξ hB) :=
  IsFieldTerm.isBoundedTerm hT ⟨_, (isComplexField_field ho hA ξ hB).isSmooth, fun _ _ => rfl⟩

/-- **The extended Hessian** commutes with the complex structure up to a term of order zero. -/
theorem isBoundedTerm_neg_hessian : IsBoundedTerm hT.solvableOperator
    (-(quaternionBundle g ho hA hB).hessian (quaternionBundle g ho hA hB).isConnection_zero.1 -
      complexPart (fieldEnd ho hA ξ hB) (-(quaternionBundle g ho hA hB).hessian
        (quaternionBundle g ho hA hB).isConnection_zero.1)) := by
  have hJ := isComplexField_field ho hA ξ hB
  have h1 := (HasSymbol.isFieldTerm_commutator (K := fieldEnd ho hA ξ hB)
    (QuaternionBundle.hasSymbol_hessian (quaternionBundle g ho hA hB).isConnection_zero.1)
    hJ.isSmooth (fun _ _ => rfl) hJ.symbol_apply).isBoundedTerm hT
  have h2 := ((isBoundedTerm_fieldEnd ho hA ξ hB hT).comp h1).smul (-(1 / 2))
  refine (congrArg (IsBoundedTerm hT.solvableOperator) (LinearMap.ext fun u => ?_)).mp h2
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    complexPart_apply, map_sub, map_neg, fieldEnd_fieldEnd]
  module

end Order

end Official

end FurtherProofs.Orbifold
