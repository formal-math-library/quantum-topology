/-
Unit vector fields on bifolds: their direction along the singular set, and the complex structure.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.RestrictedPairs

/-!
# Unit vector fields on bifolds

A vector field on a bifold is carried into itself by the local groups of the charts.  So at a
singular point it is fixed by the stabiliser: along an edge of the singular set it is tangent to the
edge, and at a vertex it vanishes.  A field of length one therefore exists only where the singular
set has no vertices.

The fields are those that orient the singular instanton homology of links.  The operators of the two
theories differ by the complex structure itself.

## Main definition

* `Supplements.unitFieldEquiv`: the two notions of fields.

## Main results

* `Supplements.isLift_signAct`: the local groups are changes of charts.
* `Supplements.signAct_toFun`: the field is equivariant under the local groups.
* `Supplements.toFun_eq_zero`: it is tangent to the singular set.
* `Supplements.exists_axis`: at each point some axis is changed by no element of the stabiliser.
* `Supplements.pathOperator_eq_add`: the operators of the two theories.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open InstantonWeb InstantonFloer.Admissible
open FurtherProofs.InstantonKnot.Official (isLinearMap_restrictPair restrictPair_pairI)

namespace Supplements

section Signs

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A sign change of Euclidean space as a linear map. -/
def signLinear (s : Fin n → ℤˣ) : Coord n →L[ℝ] Coord n :=
  LinearMap.toContinuousLinearMap
    { toFun := signAct s
      map_add' := fun x y => by ext k; simp [signAct, mul_add]
      map_smul' := fun c x => by ext k; simp [signAct, mul_left_comm] }

theorem signLinear_apply (s : Fin n → ℤˣ) (x : Coord n) : signLinear s x = signAct s x := rfl

/-- The elements of the local group of a chart are changes of charts. -/
theorem isLift_signAct {i : A.Index} {s : Fin n → ℤˣ} (hs : s ∈ signGroup (A.axes i)) :
    A.IsLift i i (A.domain i) (signAct s) :=
  ⟨A.isOpen_domain i, Subset.rfl, A.stable_domain i s hs, (signLinear s).contDiff.contDiffOn,
    fun r hr => ((A.chart_eq_iff i r hr _ (A.stable_domain i s hs hr)).2 ⟨s, hs, rfl⟩).symm⟩

end Signs

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} (ξ : UnitField g) {i : A.Index} {x : Coord 3} {s : Fin 3 → ℤˣ}

/-- **The field is equivariant** under the local group of a chart. -/
theorem signAct_toFun (hs : s ∈ signGroup (A.axes i)) (hx : x ∈ A.domain i) :
    signAct s (ξ.toFun i x) = ξ.toFun i (signAct s x) := by
  have h := ξ.fderiv_lift i i _ _ (isLift_signAct hs) x hx
  rwa [show signAct s = signLinear s from rfl, (signLinear s).fderiv] at h

/-- **The field is tangent to the singular set**: at a point that a sign change of the local group
fixes, its components along the changed axes vanish. -/
theorem toFun_eq_zero (hs : s ∈ signGroup (A.axes i)) (hx : x ∈ A.domain i)
    (hsx : signAct s x = x) {k : Fin 3} (hk : s k = -1) : ξ.toFun i x k = 0 := by
  have h := congrArg (fun v : Coord 3 => v k) ((signAct_toFun ξ hs hx).trans (congrArg _ hsx))
  simp only [signAct, hk] at h
  simp at h
  linarith

include ξ in
/-- At each point some axis is changed by no element of the stabiliser: a bifold with a unit vector
field has no vertices. -/
theorem exists_axis (hx : x ∈ A.domain i) :
    ∃ k, ∀ s ∈ signGroup (A.axes i), signAct s x = x → s k = 1 := by
  by_contra! h
  have h0 : ξ.toFun i x = 0 := by
    ext k
    obtain ⟨s, hs, hsx, hk⟩ := h k
    exact toFun_eq_zero ξ hs hx hsx ((Int.units_eq_one_or (s k)).resolve_left hk)
  have h1 := ξ.unit i x hx
  simp [h0] at h1

/-- Unit fields are the fields that orient the singular instanton homology of links. -/
def unitFieldEquiv : UnitField g ≃ FarTopology.Excision.OrbifoldField g where
  toFun ξ := ⟨ξ.toFun, ξ.contDiffOn_toFun, ξ.unit, ξ.fderiv_lift⟩
  invFun ξ := ⟨ξ.toFun, ξ.contDiffOn_toFun, ξ.unit, ξ.fderiv_lift⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- They have one complex structure. -/
theorem pairI_unitFieldEquiv (u : FramePair A) : (unitFieldEquiv ξ).pairI u = ξ.pairI u := rfl

section Operators

variable {w : Set M} (π : Perturbation A univ w) {P : BifoldBundle A} (L : SpinLift P (univ \ (S ∪ w)))

/-- The deformed Hessians of the two theories differ by the complex structure. -/
theorem deformedHessian_eq_add (s : ℝ) (B : FrameOneForm A) (u : FramePair A) :
    deformedHessian ξ π L s B u =
      FarTopology.Excision.homotopyHessian (unitFieldEquiv ξ) π L s B u + s • ξ.pairI u := by
  rw [deformedHessian, FarTopology.Excision.homotopyHessian, pairI_unitFieldEquiv,
    pairI_unitFieldEquiv]

/-- **The operators of the two theories** differ by the complex structure, as far as the operator is
complex linear. -/
theorem pathOperator_eq_add (B : ℝ → FrameOneForm A) (s : ℝ → ℝ) (u : FramePairPath A) (t : ℝ) :
    pathOperator ξ π L B s u t =
      FarTopology.Excision.pathOperator (unitFieldEquiv ξ) π L B s u t +
        s t • ξ.pairI (restrictPair (u t)) := by
  rw [pathOperator, deformedHessian_eq_add, ← add_assoc, isLinearMap_restrictPair.map_add,
    isLinearMap_restrictPair.map_smul, restrictPair_pairI]
  rfl

end Operators

end Supplements
