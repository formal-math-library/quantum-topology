/-
Images of families of equations under equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.CarriedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Transfer

/-!
# Images of families of equations over orbifolds

Let two four-orbifolds with bundles of quaternion algebras be equivalent, by a homeomorphism which
is an isometry off a compact set.  A family of metrics and perturbations on the one orbifold, whose
perturbations lie off this compact set, is carried to the other orbifold.  The equations of the
image correspond to the given ones.

## Main definitions

* `FurtherProofs.Orbifold.Family.IsWithin P C`: the terms of the family lie in the set `C`.
* `FurtherProofs.Orbifold.Family.carry`: **the image of a family**.

## Main results

* `FurtherProofs.Orbifold.Family.isImage_carry`: **the problems correspond**.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N] [I'.Boundaryless] [T2Space N]
  {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N}
  {C : Set M} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The terms of the family vanish off the set `C`, and in this set they only depend on the
connection there. -/
structure Family.IsWithin {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ)
    (C : Set M) : Prop where
  fixedTerm : P.fixedTerm.IsWithin C
  localTerm (m : P.Index) : (P.localTerm m).IsWithin C

omit [I.Boundaryless] in
/-- Off `C` there are no terms. -/
theorem Family.IsWithin.term_eq_zero {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} (hP : P.IsWithin C) {x : M} (hx : x ∉ C) (l : Λ) (A : M → FormSpace) :
    P.term l A x = 0 := by
  have h {Q : Perturbation F} (hQ : Q.IsWithin C) : Q.toFun A x = 0 :=
    Q.eq_zero fun h => hx (hQ.support_subset h)
  simp [term, h hP.fixedTerm, h (hP.localTerm _)]

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [T2Space M]

namespace Family

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsWithin C)
  (h : F'.IsEquivalence F j U K) (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C)
include hP hC hK

/-- **The image of a family** under an equivalence. -/
def carry : Family F' Λ where
  metric l := h.comap (P.metric l)
  isSmoothFamily_metric := P.isSmoothFamily_metric.comap h
  core := j ⁻¹' P.core ∪ K
  isCompact_core := (h.homeomorph.isCompact_preimage.2 P.isCompact_core).union h.isCompact
  metric_eq_one l x hx := by
    have h1 := P.metric_eq_one l fun h => hx (.inl h)
    rw [h.comap_toFun _ (fun h => hx (.inr h)) (h1 ▸ Matrix.PosDef.one), h1]
  fixedTerm := h.carryTerm hC hK hP.fixedTerm
  Index := P.Index
  localTerm m := h.carryTerm hC hK (hP.localTerm m)
  hasCompactDomain m := h.hasCompactDomain_carryTerm hC hK _ (P.hasCompactDomain m)
  support_subset m := by
    rw [h.support_carryTerm]
    exact (preimage_mono (P.support_subset m)).trans subset_union_left
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient

/-- The metrics of the image are positive and symmetric. -/
theorem posDef_carry (l : Λ) (x : N) : (((P.carry hP h hC hK).metric l).toFun x).PosDef :=
  h.posDef_comap (P.metric l) x

/-- Off `K` the metric of the image is the given one. -/
theorem metric_carry {l : Λ} {x : N} (hx : x ∉ K) (hG : ((P.metric l).toFun (j x)).PosDef) :
    ((P.carry hP h hC hK).metric l).toFun x = (P.metric l).toFun (j x) := h.comap_toFun _ hx hG

/-- The terms correspond. -/
theorem term_carry {A : M → FormSpace} (hA : F.IsConnection A) (l : Λ) (x : N) :
    (P.carry hP h hC hK).term l (h.carry A) x = P.term l A (j x) :=
  congrArg₂ (· + ·) (h.carryTerm_carry hC hK hP.fixedTerm hA x) (Finset.sum_congr rfl fun m _ =>
    congrArg _ (h.carryTerm_carry hC hK (hP.localTerm m) hA x))

/-- **The equivalence is an isometry** of the metrics of the image and the given ones. -/
theorem isIsometry_carry (l : Λ) : (T'.stretch ((P.carry hP h hC hK).metric l)).IsIsometry
    (T.stretch (P.metric l)) j := h.isIsometry_comap (P.metric l)

/-- **The problems correspond.** -/
theorem isImage_carry (hG : ∀ l x, ((P.metric l).toFun x).PosDef) {c : Λ → (M → FormSpace) → Φ}
    {c' : Λ → (N → FormSpace) → Φ} (hc : ∀ l A, c' l (h.carry A) = c l A) :
    h.IsImage (P.problem c) ((P.carry hP h hC hK).problem c') where
  isIsometry := isIsometry_carry hP h hC hK
  term_eq l A x hA := by
    refine (term_carry hP h hC hK hA l x).trans ?_
    by_cases hx : x ∈ K
    · have h1 : P.term l A (j x) = 0 := hP.term_eq_zero (hK x hx) l A
      refine h1.trans (Eq.trans ?_ (congrArg _ h1).symm)
      exact (map_zero _).symm
    · exact (congrArg (fun L : _ →L[ℝ] _ => L (P.term l A (j x)))
        (h.formMap_turn_eq_id hx (metric_carry hP h hC hK hx (hG l _)))).symm
  condition_eq := hc

end Family

end FurtherProofs.Orbifold
