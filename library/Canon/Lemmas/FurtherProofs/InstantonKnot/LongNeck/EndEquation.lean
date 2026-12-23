/-
The equation on an end of a four-manifold which is cut later and later.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndStretching

/-!
# The equation on an end as a stretched neck

A far part of an end of a four-manifold is a long neck between the manifold and the cylinder over
the end.  If the end is cut later and later, then the equation on the manifold is the same one and
that on the cylinder, on longer and longer necks.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.withoutConditions`: the equations alone.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isStretching_perturbation`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.isStretching_swap_perturbation`: outgoing and
  incoming ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

section Conditions

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q Q₁ : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **The equations alone**, without the conditions.  Only their metrics and terms count. -/
theorem LongNeck.IsStretching.withoutConditions (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hm : ∀ i, (Q₁ i).metric = (Q i).metric) (ht : ∀ i, (Q₁ i).term = (Q i).term) :
    IsStretching l X W' W'' W Q' Q'' Q₁ (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()) where
  tendsto := h.tendsto
  joinsEnds := h.joinsEnds
  hasOuterEnds := h.hasOuterEnds
  isGluedProblem i :=
    { left :=
        { isIdentification := (h.isGluedProblem i).left.isIdentification
          metric_eq := fun l {x} hx =>
            (congrArg (fun G => (G l).toFun ((X i).left x)) (hm i)).trans
              ((h.isGluedProblem i).left.metric_eq l hx)
          term_eq := fun l {A _ _} hA hA' hx hAA' => (congrFun₃ (ht i) l A _).trans
            ((h.isGluedProblem i).left.term_eq l hA hA' hx hAA')
          condition_eq := fun _ _ _ _ _ _ => rfl }
      right :=
        { isIdentification := (h.isGluedProblem i).right.isIdentification
          metric_eq := fun l {x} hx =>
            (congrArg (fun G => (G l).toFun ((X i).right x)) (hm i)).trans
              ((h.isGluedProblem i).right.metric_eq l hx)
          term_eq := fun l {A _ _} hA hA' hx hAA' => (congrFun₃ (ht i) l A _).trans
            ((h.isGluedProblem i).right.term_eq l hA hA' hx hAA')
          condition_eq := fun _ _ _ _ _ _ => rfl } }
  isCylindrical_left := h.isCylindrical_left
  isCylindrical_right := h.isCylindrical_right
  isCondition_left := F'.theory.isCondition_of_subsingleton _
  isCondition_right := F''.theory.isCondition_of_subsingleton _
  isCondition i := (F i).theory.isCondition_of_subsingleton _

end Conditions

namespace QuaternionBundle.Ends

variable [J.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {k : κ} {P P₁ : Perturbation F}
  (hP : (P.family Unit).IsCylindricalAfter W 0) (hP₁ : P₁.toFun = P.toFun)
include hP hP₁

/-- **The equation on an outgoing end** is that on the manifold and on the cylinder. -/
theorem isStretching_perturbation (hk : ε k = 1)
    {W₁ : Ioi (0 : ℝ) → F.Ends (Sum.elim (fun j : {j // j ≠ k} => N j) fun _ : Fin 1 => N k)
      (Sum.elim (fun j => ε j) fun _ => 1)}
    (hW₁ : ∀ r, (W.endNeck k r.2).HasOuterEnds (W.split k hk) ((N k).laterCylinder 4) (W₁ r)) :
    LongNeck.IsStretching atTop (fun r : Ioi (0 : ℝ) => W.endNeck k r.2) (W.split k hk)
      ((N k).laterCylinder 4) W₁ (P.family Unit) ((N k).perturbation.family Unit)
      (fun _ => P₁.family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()) :=
  (isStretching_endNeck hP (C := fun _ _ => ()) (F.theory.isCondition_of_subsingleton _)
    (N k).term zero_lt_one 0 le_rfl (fun _ _ _ _ _ _ => rfl) hk hW₁).withoutConditions
      (fun _ => rfl) fun _ => funext fun l => (P₁.family_term l).trans
        (hP₁.trans (P.family_term l.1).symm)

/-- **The equation on an incoming end** is that on the cylinder and on the manifold. -/
theorem isStretching_swap_perturbation (hk : ε k = -1)
    {W₁ : Ioi (0 : ℝ) → F.Ends (Sum.elim (fun _ : Fin 1 => N k) fun j : {j // j ≠ k} => N j)
      (Sum.elim (fun _ => -1) fun j => ε j)}
    (hW₁ : ∀ r, (W.endNeck k r.2).swap.HasOuterEnds ((N k).laterCylinder (-4)).swap (W.split k hk)
      (W₁ r)) :
    LongNeck.IsStretching atTop (fun r : Ioi (0 : ℝ) => (W.endNeck k r.2).swap)
      ((N k).laterCylinder (-4)).swap (W.split k hk) W₁ ((N k).perturbation.family Unit)
      (P.family Unit) (fun _ => P₁.family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ())
      fun _ _ _ => ((), ()) :=
  (isStretching_swap_endNeck hP (C := fun _ _ => ()) (F.theory.isCondition_of_subsingleton _)
    (N k).term zero_lt_one 0 le_rfl (fun _ _ _ _ _ _ => rfl) hk hW₁).withoutConditions
      (fun _ => rfl) fun _ => funext fun l => (P₁.family_term l).trans
        (hP₁.trans (P.family_term l.2).symm)

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
