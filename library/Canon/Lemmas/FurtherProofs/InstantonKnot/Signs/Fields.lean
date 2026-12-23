/-
Signs of the solutions of a family of equations of gauge theory.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Number
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SignedCount
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SolutionSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.WithCondition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Framing

/-!
# Signs of solutions

The linearised equations at the fields of a set form a continuous family of operators.  An
orientation of this family gives a sign to each regular solution of each problem with these
equations, whatever the parameters and the conditions are.

## Main definitions

* `FurtherProofs.InstantonKnot.bordered L`: the parameters of a problem as further unknowns and
  the conditions as further equations.
* `FurtherProofs.InstantonKnot.MetricFrame.FieldSpace`: pairs of a parameter and a field.
* `FurtherProofs.InstantonKnot.Problem.fieldOperator z`: the linearised equation in the direction
  of the fields.
* `FurtherProofs.InstantonKnot.Problem.Signs P K`: orientations of the linearised equations.
* `FurtherProofs.InstantonKnot.Problem.Signs.sgn`: the signs of linearised problems.

## Main results

* `FurtherProofs.InstantonKnot.Problem.Signs.isSignRule`: the signs of one more condition.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Border

variable {E F Λ Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- The parameters as further unknowns and the conditions as further equations. -/
def bordered (L : Λ × E →L[ℝ] F × Φ) :
    E × (Fin (finrank ℝ Λ) → ℝ) →L[ℝ] F × (Fin (finrank ℝ Φ) → ℝ) :=
  (ContinuousLinearMap.id ℝ F).prodMap
      ((finBasis ℝ Φ).equivFunL : Φ →L[ℝ] Fin (finrank ℝ Φ) → ℝ) ∘L L ∘L
    (((finBasis ℝ Λ).equivFunL.symm : (Fin (finrank ℝ Λ) → ℝ) →L[ℝ] Λ).prodMap (.id ℝ E)) ∘L
      (ContinuousLinearEquiv.prodComm ℝ E (Fin (finrank ℝ Λ) → ℝ) : _ →L[ℝ] _)

theorem corner_bordered (L : Λ × E →L[ℝ] F × Φ) :
    corner (bordered L) = .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E := by
  ext x
  simp [bordered]

variable {L L' : Λ × E →L[ℝ] F × Φ}

theorem isInvertible_bordered (h : L.IsInvertible) : (bordered L).IsInvertible := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨((ContinuousLinearEquiv.prodComm ℝ E _).trans
    ((finBasis ℝ Λ).equivFunL.symm.prodCongr (.refl ℝ E))).trans
      (e.trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr (finBasis ℝ Φ).equivFunL)), rfl⟩

theorem bordered_sub_mem (h : L' - L ∈ approximable (Λ × E) (F × Φ)) :
    bordered L' - bordered L ∈ approximable _ (F × (Fin (finrank ℝ Φ) → ℝ)) := by
  have h1 := comp_mem_approximable ((ContinuousLinearMap.id ℝ F).prodMap
      ((finBasis ℝ Φ).equivFunL : Φ →L[ℝ] Fin (finrank ℝ Φ) → ℝ)) (mem_approximable_comp h
    ((((finBasis ℝ Λ).equivFunL.symm : (Fin (finrank ℝ Λ) → ℝ) →L[ℝ] Λ).prodMap (.id ℝ E)) ∘L
      (ContinuousLinearEquiv.prodComm ℝ E (Fin (finrank ℝ Λ) → ℝ)).toContinuousLinearMap))
  rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub] at h1

theorem relSign_bordered (hL : L.IsInvertible) (hL' : L'.IsInvertible)
    (h : L' - L ∈ approximable (Λ × E) (F × Φ)) :
    relSign (bordered L) (bordered L') = relSign L L' :=
  (relSign_comp_left ⟨(ContinuousLinearEquiv.refl ℝ F).prodCongr (finBasis ℝ Φ).equivFunL, rfl⟩ _
    _).trans (relSign_comp_right hL hL' h ⟨(ContinuousLinearEquiv.prodComm ℝ E _).trans
      ((finBasis ℝ Λ).equivFunL.symm.prodCongr (.refl ℝ E)), rfl⟩)

/-- The sign of an operator with parameters and conditions. -/
def Orientation.signOf {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F} (o : Orientation D)
    (z : Z) (L : Λ × E →L[ℝ] F × Φ) : ℤ := o.sign z (bordered L)

/-- **The signs of one more condition.** -/
theorem Orientation.isSignRule [CompleteSpace E] [CompleteSpace F] {Z : Type*}
    [TopologicalSpace Z] {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z}
    (hL : .fst ℝ F Φ ∘L L ∘L .inr ℝ Λ E = D z) :
    IsSignRule L fun l => o.signOf (Φ := Φ × ℝ) z (withCondition L l) := by
  have hc (l : Λ × E →L[ℝ] ℝ) : corner (bordered (Φ := Φ × ℝ) (withCondition L l)) = D z :=
    (corner_bordered _).trans hL
  have hi {l : Λ × E →L[ℝ] ℝ} (hl : (L.prod l).IsInvertible) : (withCondition L l).IsInvertible :=
    ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩ hl
  refine ⟨fun hl => o.sign_eq_one_or (hc _) (isInvertible_bordered (hi hl)), fun {l m} hl hm => ?_⟩
  have h1 : L.prod m - L.prod l ∈ approximable (Λ × E) ((F × Φ) × ℝ) := by
    convert comp_mem_approximable (.inr ℝ (F × Φ) ℝ)
      (mem_approximable_of_finiteDimensional (m - l) (.inr inferInstance)) using 1
    ext <;> simp
  have h2 := comp_mem_approximable (ContinuousLinearEquiv.prodAssoc ℝ F Φ ℝ).toContinuousLinearMap
    h1
  rw [ContinuousLinearMap.comp_sub] at h2
  rw [signOf, signOf, o.sign_eq_mul_relSign (hc l) (hc m) (isInvertible_bordered (hi hl))
    (isInvertible_bordered (hi hm))]
  congr 1
  exact (sign_eq_relSign (isInvertible_bordered (hi hl)) (isInvertible_bordered (hi hm))
    (bordered_sub_mem h2)).trans ((relSign_bordered (hi hl) (hi hm) h2).trans
      (relSign_comp_left ⟨_, rfl⟩ _ _))

end Border

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The pairs of a parameter and a field in `K`, with the distances in `L²` and in `L⁴`. -/
def MetricFrame.FieldSpace (_ : MetricFrame I M 4) (K : Set (Λ × (M → V))) : Type _ := K

instance (K : Set (Λ × (M → V))) : PseudoEMetricSpace (T.FieldSpace K) where
  edist z w := max (edist z.1.1 w.1.1) (T.sectionDist z.1.2 w.1.2)
  edist_self z := by simp [T.sectionDist_self]
  edist_comm z w := by simp only [edist_comm z.1.1, T.sectionDist_comm z.1.2]
  edist_triangle z w v := max_le
    ((edist_triangle _ w.1.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((T.sectionDist_triangle _ w.1.2 _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

namespace Problem

variable (P : Problem 𝒯 Λ Φ) (K : Set (Λ × (M → V)))

open Classical in
/-- The linearised equation at the field `z.2` in the direction of the fields. -/
def fieldOperator (z : Λ × (M → V)) : 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume :=
  if 𝒯.IsField z.2 then .fst ℝ _ Φ ∘L P.linearization z ∘L .inr ℝ Λ _ else 0

variable {P} in
theorem IsLinearization.fieldOperator_eq {z : Λ × (M → V)}
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (h : P.IsLinearization z L)
    (hz : 𝒯.IsField z.2) : P.fieldOperator z = .fst ℝ _ Φ ∘L L ∘L .inr ℝ Λ _ := by
  rw [fieldOperator, if_pos hz, h.linearization_eq]

/-- Orientations of the linearised equations at the fields in `K`. -/
abbrev Signs : Type _ := Orientation fun z : T.FieldSpace K => P.fieldOperator z.1

namespace Signs

variable {P K} [FiniteDimensional ℝ Λ] {Ψ : Type*} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  [FiniteDimensional ℝ Ψ]

open Classical in
/-- The sign of the linearised problem `L` at `z`. -/
def sgn (o : P.Signs K) (z : Λ × (M → V))
    (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ) : ℤ :=
  if h : z ∈ K then o.signOf (⟨z, h⟩ : T.FieldSpace K) L else 0

variable [FiniteDimensional ℝ Φ]

/-- **The signs of one more condition.** -/
theorem isSignRule (o : P.Signs K) {z : Λ × (M → V)} (hz : z ∈ K) (hf : 𝒯.IsField z.2)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization z L) :
    IsSignRule L fun l => o.sgn (Ψ := Φ × ℝ) z (withCondition L l) := by
  have h := Orientation.isSignRule o (z := (⟨z, hz⟩ : T.FieldSpace K)) (L := L)
    (hL.fieldOperator_eq hf).symm
  simpa only [sgn, dif_pos hz] using h

end Signs

end Problem

end FurtherProofs.InstantonKnot
