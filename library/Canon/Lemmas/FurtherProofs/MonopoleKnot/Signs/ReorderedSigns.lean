/-
Signs of the linearised monopole equations over a manifold whose ends are put in another order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CylinderEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartLimits

/-!
# Signs over ends in another order

If the ends of a four-manifold are put in another order, the linearised monopole equations with
given limits at the ends stay the same, and so do their parts on forms and on spinors.  Coherent
signs stay coherent.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.operators_reorder`: operators with given limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.formClass_reorder`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Ends.spinorClass_reorder`: operators on forms and on
  spinors.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent.reorder`: coherent signs.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

/-- Classes of operators with given limits do not see the order of the ends. -/
private theorem endClass_comp {ι κ κ' E F : Type*} [Fintype κ] [Fintype κ'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {E₀ F₀ : κ → Type*}
    [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
    [∀ k, NormedSpace ℝ (F₀ k)] {l : Filter ι} (P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k))
    (D : E →L[ℝ] F) (K : ∀ k, E₀ k →L[ℝ] F₀ k) {f : κ' → κ} (hf : f.Bijective) :
    endClass l (fun k => P (f k)) D (fun k => K (f k)) = endClass l P D K := by
  have h1 (a : ι) : core (fun k => P (f k)) a = core P a :=
    congrArg (ContinuousLinearMap.id ℝ E - ·) (hf.sum_comp fun k => (P k a).tail)
  exact ext fun L => and_congr (by simp only [h1])
    (hf.2.forall (p := fun k => IsSplitting l (P k) (fun _ => L) (L.prodMap (K k)))).symm

end InstantonKnot

namespace MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ κ' : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {N' : κ' → SliceDatum} {ε' : κ' → ℝ} {W : S.Ends N ε}
  {W' : S.Ends N' ε'} {f : κ' → κ} (hf : f.Bijective)

variable (W) in
/-- The ends in the order given by `f`. -/
private def comp : S.Ends (fun k => N (f k)) fun k => ε (f k) where
  sign_mul_self k := W.sign_mul_self (f k)
  map k := W.map (f k)
  mem_source_map k := W.mem_source_map (f k)
  isIdentification k := W.isIdentification (f k)
  time := W.time
  isEndSystem := W.isEndSystem.comp hf
  isIdentification_plus k := W.isIdentification_plus (f k)
  isIdentification_minus k := W.isIdentification_minus (f k)

private theorem heq_comp (hW : ∀ k, W'.toEnd k = W.toEnd (f k)) (ht : W'.time = W.time) :
    N' = (fun k => N (f k)) ∧ ε' = (fun k => ε (f k)) ∧ HEq W' (W.comp hf) := by
  obtain rfl : N' = fun k => N (f k) := funext fun k => congrArg (fun e : S.End => e.datum) (hW k)
  obtain rfl : ε' = fun k => ε (f k) := funext fun k => congrArg (fun e : S.End => e.sign) (hW k)
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  obtain ⟨⟨_, m, _, _, t, _⟩, _, _⟩ := W'
  obtain rfl : m = fun k => W.map (f k) := funext fun k =>
    eq_of_heq (congr_arg_heq (fun e : S.End => e.map) (hW k))
  obtain rfl : t = W.time := ht
  rfl

private theorem neckLeft_comp (k : κ') (r : ℝ) (x : M) :
    PropertyP.neckLeft (lateTimeOn (W.comp hf).time
      (fun k => ((W.comp hf).toEnd k).toMetricEnd) {k} x / r - 1) = PropertyP.neckLeft
        (lateTimeOn W.time (fun k => (W.toEnd k).toMetricEnd) {f k} x / r - 1) := by
  unfold lateTimeOn
  rw [biUnion_singleton, biUnion_singleton]
  rfl

include hf in
/-- Limits at the ends in another order are limits at the ends. -/
private theorem exists_eq (x : ∀ k, (N (f k)).Label) :
    ∃ y : ∀ k, (N k).Label, x = fun k => y (f k) :=
  ⟨(Equiv.ofBijective f hf).piCongrLeft (fun k => (N k).Label) x, funext fun k =>
    ((Equiv.ofBijective f hf).piCongrLeft_apply_apply (fun k => (N k).Label) x k).symm⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- The pieces at an end do not depend on the order of the ends. -/
private theorem pieces_comp (k : κ') : (W.comp hf).pieces k = W.pieces (f k) :=
  funext fun r => LongNeck.pieces_eq (neckLeft_comp hf k r) (fun _ => rfl) fun _ => rfl

private theorem formPieces_comp (k : κ') :
    (W.comp hf).isEndSystem.formPieces k = W.isEndSystem.formPieces (f k) :=
  funext fun r => LongNeck.pieces_eq (neckLeft_comp hf k r) (fun _ => rfl) fun _ => rfl

private theorem spinorPieces_comp (k : κ') : (W.comp hf).spinorPieces k = W.spinorPieces (f k) :=
  funext fun r => LongNeck.pieces_eq (neckLeft_comp hf k r) (fun _ => rfl) fun _ => rfl

variable [Fintype κ] [Fintype κ']

private theorem operators_comp (y : ∀ k, (N k).Label) :
    (W.comp hf).operators (fun k => y (f k)) = W.operators y := funext fun G =>
  (congrArg (fun P => endClass atTop P (S.metricOperator G) fun k => (y (f k)).operator)
    (funext fun k => pieces_comp hf k)).trans
      (endClass_comp W.pieces (S.metricOperator G) (fun k => (y k).operator) hf)

variable (hW : ∀ k, W'.toEnd k = W.toEnd (f k)) (ht : W'.time = W.time)
include hf hW ht

/-- **The operators with given limits** do not see the order of the ends. -/
theorem operators_reorder {x : ∀ k, (N' k).Label} {y : ∀ k, (N k).Label}
    (h : ∀ k, HEq (x k) (y (f k))) : W'.operators x = W.operators y := by
  obtain ⟨rfl, rfl, h0⟩ := heq_comp hf hW ht
  obtain rfl := eq_of_heq h0
  obtain rfl : x = fun k => y (f k) := funext fun k => eq_of_heq (h k)
  exact operators_comp hf y

/-- **The operators on forms with given limits** do not see the order of the ends. -/
theorem formClass_reorder {x : ∀ k, (N' k).metric.FormTerm} {y : ∀ k, (N k).metric.FormTerm}
    (h : ∀ k, HEq (x k) (y (f k))) : W'.isEndSystem.formClass x = W.isEndSystem.formClass y := by
  obtain ⟨rfl, rfl, h0⟩ := heq_comp hf hW ht
  obtain rfl := eq_of_heq h0
  obtain rfl : x = fun k => y (f k) := funext fun k => eq_of_heq (h k)
  exact funext fun G => (congrArg (fun P => endClass atTop P (formOperator G) fun k =>
    (y (f k)).operator) (funext fun k => formPieces_comp hf k)).trans
      (endClass_comp W.isEndSystem.formPieces (formOperator G) (fun k => (y k).operator) hf)

/-- **The operators on spinors with given limits** do not see the order of the ends. -/
theorem spinorClass_reorder {x : ∀ k, (N' k).SpinorTerm} {y : ∀ k, (N k).SpinorTerm}
    (h : ∀ k, HEq (x k) (y (f k))) : W'.spinorClass x = W.spinorClass y := by
  obtain ⟨rfl, rfl, h0⟩ := heq_comp hf hW ht
  obtain rfl := eq_of_heq h0
  obtain rfl : x = fun k => y (f k) := funext fun k => eq_of_heq (h k)
  exact funext fun G => (congrArg (fun P => endClass atTop P (S.spinorOperator G) fun k =>
    (y (f k)).operator) (funext fun k => spinorPieces_comp hf k)).trans
      (endClass_comp W.spinorPieces (S.spinorOperator G) (fun k => (y k).operator) hf)

variable [DecidableEq κ] [DecidableEq κ']

/-- **Coherent signs** do not see the order of the ends. -/
theorem AreCoherent.reorder {χ σ₀ σ χ' σ₀' σ'} (h : W.AreCoherent χ σ₀ σ)
    (hχ : ∀ x y k s t, (∀ k, HEq (x k) (y (f k))) → HEq s t → χ' x k s = χ y (f k) t)
    (hσ₀ : ∀ k s t s' t', HEq s s' → HEq t t' → HEq (σ₀' k s t) (σ₀ (f k) s' t'))
    (hσ : ∀ x y, (∀ k, HEq (x k) (y (f k))) → σ' x = σ y) : W'.AreCoherent χ' σ₀' σ' := by
  obtain ⟨rfl, rfl, h0⟩ := heq_comp hf hW ht
  obtain rfl := eq_of_heq h0
  refine ⟨fun x => ?_, fun x k t G => ?_⟩ <;> obtain ⟨y, rfl⟩ := exists_eq hf x
  · rw [operators_comp, hσ _ y fun _ => HEq.rfl]
    exact h.orientsMoving y
  · have h1 : update (fun k => y (f k)) k t = fun j => update y (f k) t (f j) :=
      (update_comp_eq_of_injective' y hf.1 k t).symm
    convert h.multiplies y (f k) t G using 1
    exacts [pieces_comp hf k, hχ _ y k t t (fun _ => HEq.rfl) HEq.rfl,
      congrFun ((congrArg (W.comp hf).operators h1).trans (operators_comp hf _)) G,
      congrFun (hσ _ _ fun j => heq_of_eq (congrFun h1 j)) G, congrFun (operators_comp hf y) G,
      congrFun (hσ _ y fun _ => HEq.rfl) G, eq_of_heq (hσ₀ k _ t _ t HEq.rfl HEq.rfl)]

end MonopoleKnot.SpincBundle.Ends

end FurtherProofs
