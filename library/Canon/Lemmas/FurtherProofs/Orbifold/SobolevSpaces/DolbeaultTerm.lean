/-
The operator `∂̄ + ∂̄*` of a unit vector field on the smooth pairs over a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DolbeaultSlice
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.FieldEnd

/-!
# The operator `∂̄ + ∂̄*` on the slices of a cylinder over a bifold

A unit vector field on a closed three-dimensional bifold makes its cylinder almost complex.  The
operator `∂̄ + ∂̄*` coupled to a connection is, up to the derivative in time, an operator on the
pairs of a section and a one-form.  It is complex linear, and it differs from the extended Hessian
of the connection by a term of order zero.

## Main result

* `FurtherProofs.Orbifold.Official.exists_dolbeaultTerm`: the term of order zero.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Module InstantonWeb GaugeAnalysis
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_apply)
open FarTopology.Excision (restrictToCharts)
open InstantonFloer.Admissible (UnitField restrictPair)
open InstantonWeb.Dolbeault (sliceOperator)
open Supplements (unitFieldEquiv)
open FurtherProofs.InstantonKnot (IsBoundedTerm isDirac_neg)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

/-- The operator `dolbeaultPart J p D` as the sum of `D` and of a term of order zero. -/
private theorem exists_term {S X : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {J p D : End ℝ S} {hT : SolvableOperator (-D)} (hJJ : ∀ u, J (J u) = -u)
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hp : p.IsSymmetric) (bJ : IsBoundedTerm hT J)
    (bp : IsBoundedTerm hT p) (bD : IsBoundedTerm hT (-D - complexPart J (-D))) {r φ : S → X}
    (hr : ∀ z, r z = φ (dolbeaultPart J p D z)) :
    ∃ R R' : End ℝ S, IsBoundedTerm hT R ∧ (∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫) ∧
      (∀ z, r z = φ ((R - -D) z)) ∧ ∀ z, (R - -D) (J z) = J ((R - -D) z) := by
  have hs : D.IsSymmetric := fun u v => neg_injective (by simpa using hT.isSymmetric u v)
  have h1 : IsBoundedTerm hT (D + J ∘ₗ D ∘ₗ J) := by
    refine (congrArg (IsBoundedTerm hT) (LinearMap.ext fun u => ?_)).mp (bD.smul (-2))
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, complexPart_apply, map_neg]
    module
  have h2 := (isBoundedTerm_dolbeaultPart (D := D) bJ bp (by simpa using bJ.smul 0) rfl h1).1
  have e : dolbeaultPart J p D - D - -D = dolbeaultPart J p D := by
    rw [sub_neg_eq_add, sub_add_cancel]
  refine ⟨dolbeaultPart J p D - D, complexHomotopy J D 1 + (D - complexHomotopy J D 1) ∘ₗ
    (p + J ∘ₗ p ∘ₗ J) - D, h2, fun u v => ?_, by rwa [e], by
      rw [e]
      exact dolbeaultPart_comm p D hJJ⟩
  exact (inner_sub_left _ _ _).trans ((congrArg₂ (· - ·) (inner_dolbeaultPart hJ hp hs u v)
    (hs u v)).trans (inner_sub_right _ _ _).symm)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} (ξ : UnitField g) {P : BifoldBundle A}
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A}
  (hB : P.IsConnection B)

/-- The Hessian of the reference connection. -/
private theorem hessian_sub_self :
    (quaternionBundle g ho hA hB).hessian (isSmooth_toForm g ho hA hB (isOneForm_sub hB hB)) =
      (quaternionBundle g ho hA hB).hessian (quaternionBundle g ho hA hB).isConnection_zero.1 := by
  have h0 : toForm g hA (B - B) = 0 := by
    rw [sub_self]
    simpa using toForm_add g hA 0 0
  have h1 {a : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : a = 0)
      (hs : (quaternionBundle g ho hA hB).forms.IsSmooth a) :
      (quaternionBundle g ho hA hB).hessian hs =
        (quaternionBundle g ho hA hB).hessian
          (quaternionBundle g ho hA hB).isConnection_zero.1 := by
    subst ha
    rfl
  exact h1 h0 _

private theorem restrictPair_sliceOperator
    (z : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
    restrictPair (sliceOperator g ξ.toFun B ((pairEquiv g ho hA hB).symm z).1) =
      ((pairEquiv g ho hA hB).symm (dolbeaultPart (fieldEnd ho hA ξ hB)
        (quaternionBundle g ho hA hB).functionPart ((quaternionBundle g ho hA hB).hessian
          (quaternionBundle g ho hA hB).isConnection_zero.1) z)).1 := by
  have h := restrictToCharts_sliceOperator_eq ho hA hB hB (unitFieldEquiv ξ)
    (fieldEnd_fieldEnd ho hA ξ hB) (symm_fieldEnd ho hA ξ hB) z
  have e1 (u : FramePair A) : restrictPair u = restrictToCharts u := rfl
  have e2 : (unitFieldEquiv ξ).toFun = ξ.toFun := rfl
  rwa [e2, hessian_sub_self, ← e1] at h

/-- **The operator `∂̄ + ∂̄*` on smooth pairs** is the sum of the extended Hessian and of a term `R`
of order zero with an adjoint `R'`, and it is complex linear. -/
theorem exists_dolbeaultTerm :
    ∃ (hT : SolvableOperator (-(quaternionBundle g ho hA hB).hessian
        (quaternionBundle g ho hA hB).isConnection_zero.1))
      (R R' : End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)),
      IsBoundedTerm hT R ∧ (∀ u v, ⟪R u, v⟫ = ⟪u, R' v⟫) ∧
        (∀ z, restrictPair (sliceOperator g ξ.toFun B ((pairEquiv g ho hA hB).symm z).1) =
          ((pairEquiv g ho hA hB).symm ((R - -(quaternionBundle g ho hA hB).hessian
            (quaternionBundle g ho hA hB).isConnection_zero.1) z)).1) ∧
        ∀ z, (R - -(quaternionBundle g ho hA hB).hessian
            (quaternionBundle g ho hA hB).isConnection_zero.1) (fieldEnd ho hA ξ hB z) =
          fieldEnd ho hA ξ hB ((R - -(quaternionBundle g ho hA hB).hessian
            (quaternionBundle g ho hA hB).isConnection_zero.1) z) := by
  obtain ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle g ho hA hB).isConnection_zero.1
  have hT := isDirac_neg h
  obtain ⟨R, R', hR⟩ := exists_term (fieldEnd_fieldEnd ho hA ξ hB) (inner_fieldEnd ho hA ξ hB)
    (quaternionBundle g ho hA hB).isSymmetric_functionPart (isBoundedTerm_fieldEnd ho hA ξ hB hT)
    ((quaternionBundle g ho hA hB).isFieldTerm_functionPart.isBoundedTerm hT)
    (isBoundedTerm_neg_hessian ho hA ξ hB hT)
    (r := fun z => restrictPair (sliceOperator g ξ.toFun B ((pairEquiv g ho hA hB).symm z).1))
    (φ := fun z => ((pairEquiv g ho hA hB).symm z).1) (restrictPair_sliceOperator ξ ho hA hB)
  exact ⟨hT.solvableOperator, R, R', hR⟩

end FurtherProofs.Orbifold.Official
