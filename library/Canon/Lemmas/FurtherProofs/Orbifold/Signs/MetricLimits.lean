/-
The linearised equations with given limits at the ends of an orbifold move with the metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComparableClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SliceSigns

/-!
# The linearised equations with given limits for all metrics

The classes of operators with given limits at the ends of a four-orbifold move with the metric, and
operators over the cylinders over the ends change the limits.  The linearised equation of a family
at a connection which tends to critical connections belongs to such a class.

## Main definition

* `FurtherProofs.Orbifold.Family.IsCylindrical.metricAt`: the metric for a parameter.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.hasEnds_isMoving`: the limits for all
  metrics.
* `FurtherProofs.Orbifold.Family.IsCylindrical.operator_mem_labelClass`: the linearised
  equations.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (HasEnds ImaginaryForm IsMoving continuous_changeForm
  continuous_metricSymbol endClass hull imaginaryPair imaginaryPair_imaginarySymbol
  imaginarySymbol_zero isDiracSymbol_imaginarySymbol metricSymbol_one subset_hull toForm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle

/-- Fredholm operators for all metrics. -/
theorem isFredholm_metricOperator_add
    {b : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hb : F.imaginaryForms.IsLowerTerm b) (h : (F.metricOperator 1 + b).IsFredholm)
    (G : T.Metric) : (F.metricOperator G + b).IsFredholm := by
  obtain ⟨K, hK, hG⟩ := G.exists_isCompact
  exact (MetricBundle.isFredholm_index_eq_of_isStraight continuous_changeForm
    (fun G hG => F.isChange_stretch hK hG)
    (fun G => QuaternionBundle.isParallelSymbol_imaginarySymbol) isDiracSymbol_imaginarySymbol hK
    G.isStraight hG (F.memLp_metricSymbol hK hG) (F.memLp_metricSymbol (G := 1) hK fun _ _ => rfl)
    hb h).1

namespace Ends

variable {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {v : ∀ k, (N k).UnitForm}
  {W : F.Ends N ε} {x : ∀ k, SliceDatum.Label (v k)} {G : T.Metric}

theorem add_mem_labelClass {U C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hU : U ∈ W.labelClass x G) (hC : C ∈ PropertyP.approximable _ _) : U + C ∈ W.labelClass x G :=
  add_mem_endClass hU hC

theorem hull_labelClass : hull (W.labelClass x G) = W.labelClass x G := by
  refine Subset.antisymm (fun T hT => ?_) (subset_hull _)
  obtain ⟨T₀, h₀, h⟩ := hT
  have h1 := add_mem_labelClass h₀ h
  rwa [add_sub_cancel] at h1

variable (W)

/-- **The linearised equations with given limits at the ends** for all metrics. -/
theorem hasEnds_isMoving [DecidableEq κ] (hN : ∀ k, (N k).term.IsRegular) :
    (∀ G, HasEnds atTop W.pieces
        (fun k r => (N k).cuts (ε k) (W.sign_mul_self k) (r : Ioi (0 : ℝ)))
        (fun x : ∀ k, SliceDatum.Label (v k) => W.labelClass x G)
        fun k s t => (N k).lines (ε k) s.term t.term) ∧
      ∀ x : ∀ k, SliceDatum.Label (v k), IsMoving F.metricOperator (W.labelClass x) := by
  have h := F.isParallelSymbol_imaginarySymbol.hasEnds_isMoving (h := W.isEndSystem)
    (F₁ := fun k => (N k).bundle.imaginaryPairs)
    (G := fun k => (N k).bundle.cylinder.imaginaryForms) (ρ := imaginaryPair)
    (σ := imaginaryPair) (b := fun k (s : SliceDatum.Label (v k)) => s.term)
    isDiracSymbol_imaginarySymbol
    (fun k => by exact (W.toEnd k).isSliceBundle_imaginaryValues)
    (fun p => congrArg imaginaryPair (imaginarySymbol_zero p))
    (fun k => (N k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _)
    (fun k => (N k).bundle.isParallel_imaginaryPair) continuous_metricSymbol metricSymbol_one
    (fun b hb => isFredholm_metricOperator_add hb)
    fun k s => by
      have h1 := SliceDatum.Label.isInvertible_line (hN k) s
      rw [W.line_eq k] at h1
      exact h1
  unfold labelClass
  simp only [W.line_eq, W.lines_eq]
  exact h

end Ends

end QuaternionBundle

namespace Family.IsCylindrical

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsCylindrical W)

/-- The metric for the parameter `l`. -/
def metricAt (l : Λ) : T.Metric where
  toStretch := P.metric l
  isStraight := hP.isStraight l
  exists_isCompact := ⟨P.core, P.isCompact_core, fun _ => P.metric_eq_one l⟩

variable [FiniteDimensional ℝ Λ]

omit [J.Boundaryless] [I.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ Λ] in
theorem continuous_metricAt : Continuous hP.metricAt :=
  MetricFrame.IsSmoothFamily.continuous_metric P.isSmoothFamily_metric P.isCompact_core
    fun l _ => P.metric_eq_one l

/-- The linearised equation is the principal part for the metric, up to a term of order zero. -/
private theorem exists_operator_eq_add [Finite κ] {l : Λ} {A : M → PropertyP.FormSpace}
    (hA : F.theory.IsField A) :
    ∃ U : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume,
      P.operator l A = F.metricOperator (hP.metricAt l) + U ∘L F.imaginaryForms.jetValue := by
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨L, hL, h⟩ := P.exists_operator_eq l hA hC
  obtain ⟨β, hβ, -, hd⟩ := F.exists_deformation_stretch P.isCompact_core
    (fun x hx => P.metric_eq_one l hx) hA.1 hA.2
  obtain ⟨hm, -⟩ := Q.exists_sliceDeriv_eq hA.1 hC hA.2
  have hS := (hP.metricAt l).memLp (X := (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) →L[ℝ]
    ImaginaryForm 4) continuous_metricSymbol T.volume
  refine ⟨fieldMulL T.volume _ hm + Q.valueDeriv hA.1 hC + fieldMulL T.volume β hβ,
    (QuaternionBundle.eq_of_forall_isJet (D := P.operator l A)
      (B := Q.valueDeriv hA.1 hC ∘L F.imaginaryForms.jetValue)
      hS hm hβ fun J w hJ => ?_).trans ?_⟩
  · filter_upwards [toForm_linearization hQ hA.1 hL hJ, Q.toForm_valueDeriv hA.1 hC hJ] with x h1 h2
    rw [h J]
    refine toForm.injective (h1.trans ?_)
    rw [hd w x hJ.isSmooth, ← h2, ← map_add]
    exact congrArg toForm ((add_right_comm _ _ _).trans (congrArg (· + _) (add_assoc _ _ _)))
  · rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.add_comp, add_assoc]
    rfl

/-- **The linearised equations** at connections which tend to given connections of the slices,
critical or not. -/
theorem operator_mem_endClass [Fintype κ] {l : Λ} {A A₀ : M → PropertyP.FormSpace}
    {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ k, (N k).bundle.IsConnection (B k)) (hA : F.theory.IsField A)
    (hA₀ : F.IsConnection A₀) (hn : T.IsNear A A₀) {R : ℝ}
    (hR : ∀ k t y, R < ε k * t → A₀ ((W.endAt k).map (t, y)) = liftForm (B k y)) :
    P.operator l A ∈ endClass atTop W.pieces (F.metricOperator (hP.metricAt l)) fun k =>
      (N k).line (.const ℝ ((N k).term.limitTerm (hB k))) := by
  have h := QuaternionBundle.Ends.operator_mem_endClass (l := l) hP hA hB hA₀ hn hR
  obtain ⟨U, hU⟩ := hP.exists_operator_eq_add (l := l) (A := 0) ⟨F.isConnection_zero, 0, by simp⟩
  refine ⟨h.1.mono fun a ha => ?_, h.2⟩
  have h1 : P.operator l A - F.metricOperator (hP.metricAt l) =
      P.operator l A - P.operator l 0 + U ∘L F.imaginaryForms.jetValue := by
    rw [hU]
    abel
  rw [h1, ContinuousLinearMap.add_comp]
  exact add_mem ha (W.isEndSystem.comp_core_mem (Φ := fun k => (W.toEnd k).toEnd)
    (F' := fun k => (N k).bundle.cylinder.imaginaryForms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _) U a)

/-- **The linearised equations** at connections which tend to critical connections have these
limits. -/
theorem operator_mem_labelClass [Fintype κ] {v : ∀ k, (N k).UnitForm} {l : Λ}
    {A : M → PropertyP.FormSpace} {B : ∀ k, {B // (N k).term.IsCritical B}}
    (hA : F.theory.IsField A) (hB : A ∈ W.near B) :
    P.operator l A ∈ W.labelClass (v := v) (fun k => .inl (B k)) (hP.metricAt l) :=
  let ⟨_, _, hA₀, hn, h⟩ := hB
  hP.operator_mem_endClass (fun k => (B k).2.1) hA hA₀ hn h

end Family.IsCylindrical

end FurtherProofs.Orbifold
