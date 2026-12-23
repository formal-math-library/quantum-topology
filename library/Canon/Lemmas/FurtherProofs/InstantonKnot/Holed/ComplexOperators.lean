/-
The linearised equation over the product of a surface and a plane is complex linear.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.ParallelVector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FormAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.ParallelMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.QuarterTurns

/-!
# Complex linear deformation operators

Let two orthogonal vectors of the frame of a four-manifold be parallel.  The quarter turns of their
plane and of the orthogonal planes are a parallel complex structure of the one-forms.  It commutes
with the symbol of the operator `(d*, d⁺)`, so all deformation operators are complex linear.

## Main definitions

* `FurtherProofs.InstantonKnot.quarterTurn`: the complex structure of the fibres.
* `FurtherProofs.InstantonKnot.QuaternionBundle.jetTurn`: the one of the forms of class `L²_1`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.deformationOperator_comp_jetTurn`: the deformation
  operators are complex linear.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The symbol is complex linear. -/
private theorem valueSymbol_quarterTurns (k : Fin 4) (a : PiLp 2 fun _ : Fin 4 => V) :
    valueSymbol V k (quarterTurns .id .id a) = quarterTurns .id .id (valueSymbol V k a) := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [valueSymbol_apply, quarterTurns, Fin.sum_univ_four, symbolMatrix]

/-- The quarter turns in terms of the symbol. -/
private theorem quarterTurns_eq [FiniteDimensional ℝ V] (a : PiLp 2 fun _ : Fin 4 => V) :
    quarterTurns .id .id a = ContinuousLinearMap.adjoint (valueSymbol V 2) (valueSymbol V 3 a) +
      WithLp.toLp 2 ![0, 0, -(2 : ℝ) • a 3, (2 : ℝ) • a 2] := by
  have h1 : ContinuousLinearMap.adjoint (valueSymbol V 2) (valueSymbol V 3 a) =
      -valueSymbol V 2 (valueSymbol V 3 a) :=
    congrArg (fun L : (PiLp 2 fun _ : Fin 4 => V) →L[ℝ] _ => L (valueSymbol V 3 a))
      (adjoint_valueSymbol_succ 1)
  rw [h1]
  ext i
  fin_cases i <;>
    simp [valueSymbol_apply, quarterTurns, Fin.sum_univ_four, symbolMatrix] <;> module

end Algebra

/-- The quarter turns of the one-forms with imaginary values. -/
def quarterTurn : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L LinearMap.toContinuousLinearMap (quarterTurns .id .id) ∘L
    toForm.toContinuousLinearMap

private theorem toForm_quarterTurn (a : ImaginaryForm 4) :
    toForm (quarterTurn a) = quarterTurns .id .id (toForm a) :=
  toForm_imaginaryPart fun i => by fin_cases i <;> simp [quarterTurns]

theorem quarterTurn_comp_self : quarterTurn ∘L quarterTurn = -.id ℝ (ImaginaryForm 4) :=
  ContinuousLinearMap.ext fun a => toForm.injective <| by
    rw [ContinuousLinearMap.comp_apply, toForm_quarterTurn, toForm_quarterTurn]
    refine Eq.trans ?_ (map_neg toForm a).symm
    ext i : 1
    fin_cases i <;> simp [quarterTurns]

private theorem quarterTurn_conjugate {M : Type*} (u : M → ℍ[ℝ]) (x : M) (a : ImaginaryForm 4) :
    quarterTurn (conjugate u x a) = conjugate u x (quarterTurn a) := by
  refine toForm.injective ?_
  rw [toForm_quarterTurn, toForm_conjugate, toForm_conjugate, toForm_quarterTurn]
  ext i : 1
  fin_cases i <;> simp [quarterTurns, PropertyP.twistForm_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The quarter turns are parallel. -/
private theorem isParallel_quarterTurns {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hT : T.IsParallelVector 2) (hT' : T.IsParallelVector 3)
    (G : MetricBundle T V) : IsParallel G.forms G.forms (quarterTurns .id .id) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := (G.isParallelSymbol_valueSymbol.isParallel hT).adjoint.comp
    (G.isParallelSymbol_valueSymbol.isParallel hT')
  refine ⟨fun {k x} hk a => ?_, fun {k x} hk i a => ?_⟩
  · have h2 := h1.turn hk a
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h2
    rw [quarterTurns_eq, quarterTurns_eq, map_add, h2]
    congr 1
    ext i
    rw [G.forms_turn_apply]
    fin_cases i <;> simp [Fin.sum_univ_four, hT.turn hk, hT'.turn hk, hT.turn_apply hk,
      hT'.turn_apply hk, Matrix.one_apply, G.forms_turn_apply]
  · have h2 := h1.form hk i a
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h2
    rw [quarterTurns_eq, quarterTurns_eq, map_add, h2]
    congr 1
    ext j
    rw [G.forms_form_apply]
    fin_cases j <;> simp [Fin.sum_univ_four, hT.connection hk, hT'.connection hk,
      T.connection_swap k i _ 2, T.connection_swap k i _ 3, G.forms_form_apply]

namespace QuaternionBundle

variable (F : QuaternionBundle T) {A a : M → FormSpace}

/-- The deformation operator at quarter turns. -/
private theorem deformation_quarterTurns (hT : T.IsParallelVector 2) (hT' : T.IsParallelVector 3)
    {x : M} (ha : F.forms.IsDiffAt a x) : F.deformation A (fun y => quarterTurns .id .id (a y)) x =
      quarterTurns .id .id (F.deformation A a x) := by
  have h1 (p : ℍ[ℝ]) (b : FormSpace) :
      (WithLp.toLp 2 fun j => ⁅p, quarterTurns .id .id b j⁆ : FormSpace) =
        quarterTurns .id .id (WithLp.toLp 2 fun j => ⁅p, b j⁆) := by
    ext i : 1
    fin_cases i <;> simp [quarterTurns, Ring.lie_def, add_comm, sub_eq_add_neg]
  rw [deformation_eq, deformation_eq, formBracket_eq_sum, formBracket_eq_sum, map_add, map_sum,
    map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · rw [← valueSymbol_quarterTurns]
    exact congrArg _ ((isParallel_quarterTurns hT hT' F.toMetricBundle).deriv ha k)
  · rw [← valueSymbol_quarterTurns, h1]

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- The quarter turns of the forms of class `L²_1`. -/
private theorem exists_jetTurn (hT : T.IsParallelVector 2) (hT' : T.IsParallelVector 3) :
    ∃ J : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets,
      (∀ (K : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet K.1 w →
        F.imaginaryForms.IsJet (J K).1 fun x => quarterTurn (w x)) ∧
      ∀ K, F.imaginaryForms.jetValue (J K) =
        quarterTurn.compLpL 2 T.volume (F.imaginaryForms.jetValue K) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : IsParallel F.imaginaryForms F.imaginaryForms quarterTurn :=
    isParallel_imaginaryPart.comp
      ((isParallel_quarterTurns hT hT' F.toMetricBundle).comp isParallel_toForm)
  obtain ⟨J, -, hJ, hJ'⟩ := h1.isJetField.exists_jetMap
  exact ⟨J, hJ, fun K => Lp.ext ((hJ' K).trans (quarterTurn.coeFn_compLpL _).symm)⟩

variable (hT : T.IsParallelVector 2) (hT' : T.IsParallelVector 3)

/-- The quarter turns of the forms of class `L²_1`. -/
def jetTurn : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets := (F.exists_jetTurn hT hT').choose

theorem jetValue_jetTurn (K : F.imaginaryForms.jets) :
    F.imaginaryForms.jetValue (F.jetTurn hT hT' K) =
      quarterTurn.compLpL 2 T.volume (F.imaginaryForms.jetValue K) :=
  (F.exists_jetTurn hT hT').choose_spec.2 K

/-- **All deformation operators are complex linear** if two vectors of the frame are parallel. -/
theorem deformationOperator_comp_jetTurn (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) :
    F.deformationOperator hA hb ∘L F.jetTurn hT hT' =
      quarterTurn.compLpL 2 T.volume ∘L F.deformationOperator hA hb := by
  refine ContinuousLinearMap.ext fun K => MetricBundle.jets_induction (P := fun K =>
    (F.deformationOperator hA hb ∘L F.jetTurn hT hT') K = (quarterTurn.compLpL 2 T.volume ∘L
      F.deformationOperator hA hb) K) (isClosed_eq (by fun_prop) (by fun_prop))
        (fun K w _ hK => Lp.ext ?_) K
  filter_upwards [F.toForm_deformationOperator hA hb
      ((F.exists_jetTurn hT hT').choose_spec.1 K w hK), F.toForm_deformationOperator hA hb hK,
    quarterTurn.coeFn_compLpL (F.deformationOperator hA hb K)] with x h2 h3 h4
  refine toForm.injective (h2.trans ?_)
  refine Eq.trans ?_ (congrArg toForm h4).symm
  rw [toForm_quarterTurn, h3, funext fun y => toForm_quarterTurn (w y)]
  exact F.deformation_quarterTurns hT hT' ((isConnection_toForm hK.isSmooth).1.isDiffAt x)

omit [BoundarylessManifold I M] [T2Space M] in
variable {F} in
/-- Gauge transformations are complex linear. -/
theorem quarterTurn_conjugateLp (g : F.gaugeGroup) (p : Lp (ImaginaryForm 4) 2 T.volume) :
    quarterTurn.compLpL 2 T.volume (conjugateLp g p) =
      conjugateLp g (quarterTurn.compLpL 2 T.volume p) := Lp.ext <| by
  filter_upwards [quarterTurn.coeFn_compLpL (conjugateLp g p), coeFn_conjugateLp g p,
    coeFn_conjugateLp g (quarterTurn.compLpL 2 T.volume p), quarterTurn.coeFn_compLpL p]
    with x h2 h3 h4 h5
  rw [h2, h3, h4, h5, quarterTurn_conjugate]

end QuaternionBundle

end FurtherProofs.InstantonKnot
