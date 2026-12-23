/-
Orientations of the linearised equations for parameters which depend on others.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Piece

/-!
# Orientations for other parameters

The parameters of a family of metrics and perturbations depend continuously on other parameters.
The linearised equation in the direction of the connections depends only on the metric and on the
perturbation, so its orientations are carried along.

## Main definition

* `FurtherProofs.InstantonKnot.Family.Signs.comp o hf`: the orientations for parameters which
  depend on others.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']

namespace Problem

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Φ Φ' : Type*}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']

/-- The linearised equation in the direction of the fields depends on the metric and on the
perturbation only. -/
theorem fieldOperator_congr {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯 Λ' Φ'} {l : Λ} {l' : Λ'}
    (hm : P.metric l = P'.metric l') (ht : P.term l = P'.term l') {A : M → V}
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hL : P.IsLinearization (l, A) L)
    {L' : Λ' × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ'} (hL' : P'.IsLinearization (l', A) L') :
    P.fieldOperator (l, A) = P'.fieldOperator (l', A) := by
  by_cases hA : 𝒯.IsField A
  swap
  · exact (if_neg hA).trans (if_neg hA).symm
  rw [hL.fieldOperator_eq hA, hL'.fieldOperator_eq hA]
  refine ContinuousLinearMap.ext fun J => MetricBundle.jets_induction (P := fun J =>
    (L (0, J)).1 = (L' (0, J)).1) (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ =>
      Lp.ext ?_) J
  filter_upwards [(hL 0 J w hJ).1, (hL' 0 J w hJ).1] with x h1 h2
  refine 𝒯.inclusion.injective (h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_)))
  simp [sliceEquation, equation, hm, ht]

end Problem

namespace Family

variable {F : QuaternionBundle T} {P : Family F Λ} {S : Set (M → FormSpace)} {f : Λ' → Λ}

instance [BoundarylessManifold I M] [T2Space M] (P : Family F Λ) :
    (P.problem fun _ _ => ()).IsInvariant univ :=
  (P.isGaugeInvariant_problem (F.theory.isCondition_of_subsingleton fun _ _ => ())).isInvariant
    fun _ _ _ _ => mem_univ _

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ]
  [FiniteDimensional ℝ Λ']

/-- The linearised equation in the direction of the connections for other parameters. -/
theorem fieldOperator_comp (P : Family F Λ) (hf : ContDiff ℝ ∞ f) (z : Λ' × (M → FormSpace)) :
    (P.problem fun _ _ => ()).fieldOperator (f z.1, z.2) =
      ((P.comp hf).problem fun _ _ => ()).fieldOperator z := by
  by_cases hz : F.theory.IsField z.2
  swap
  · exact (if_neg hz).trans (if_neg hz).symm
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  obtain ⟨L, hL⟩ := P.exists_isLinearization (F.theory.isCondition_of_subsingleton fun _ _ => ())
    (z := (f z.1, z.2)) hz (F.imaginaryForms.isEmbedded hC)
  obtain ⟨L', hL'⟩ := (P.comp hf).exists_isLinearization
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) hz (F.imaginaryForms.isEmbedded hC)
  exact Problem.fieldOperator_congr (P := P.problem fun _ _ => ())
    (P' := (P.comp hf).problem fun _ _ => ()) rfl rfl hL hL'

/-- The orientations for parameters which depend on others. -/
def Signs.comp (o : P.Signs S) (hf : ContDiff ℝ ∞ f) : (P.comp hf).Signs S :=
  let g (z : T.FieldSpace {z : Λ' × (M → FormSpace) | z.2 ∈ S}) :
    T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S} := ⟨(f z.1.1, z.1.2), z.2⟩
  have hg : Continuous g := continuous_iff_continuousAt.2 fun z => EMetric.tendsto_nhds.2
    fun ε hε => by
      have h1 : Continuous fun z : T.FieldSpace {z : Λ' × (M → FormSpace) | z.2 ∈ S} => z.1.1 :=
        LipschitzWith.continuous (K := 1) fun z w => by
          rw [ENNReal.coe_one, one_mul]
          exact le_max_left _ _
      filter_upwards [EMetric.tendsto_nhds.1 ((hf.continuous.comp h1).tendsto z) ε hε,
        Metric.eball_mem_nhds z hε] with w h2 h3
      exact max_lt h2 ((le_max_right _ _).trans_lt h3)
  have hD (z : T.FieldSpace {z : Λ' × (M → FormSpace) | z.2 ∈ S}) :
      (P.problem fun _ _ => ()).fieldOperator (g z).1 =
        ((P.comp hf).problem fun _ _ => ()).fieldOperator z.1 := P.fieldOperator_comp hf z.1
  { sign := fun z => o.sign (g z)
    sign_eq_one_or := fun hS => o.sign_eq_one_or (hS.trans (hD _).symm)
    sign_eq_mul_relSign := fun hS hS' =>
      o.sign_eq_mul_relSign (hS.trans (hD _).symm) (hS'.trans (hD _).symm)
    eventually_sign_eq := fun hS hSi => ((o.comap hg).eventually_sign_eq
      (hS.trans (hD _).symm) hSi).mono fun _ hx h => hx (h.trans (hD _).symm) }

theorem Signs.sgn_comp (o : P.Signs S) (hf : ContDiff ℝ ∞ f) {Ψ : Type*} [NormedAddCommGroup Ψ]
    [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ] {z : Λ' × (M → FormSpace)} (hz : z.2 ∈ S)
    (L : Λ' × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Ψ) :
    (o.comp hf).sgn z L = o.signOf
      (⟨(f z.1, z.2), hz⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S}) L :=
  dif_pos hz

/-- Gauge transformations keep the signs also for other parameters. -/
theorem Signs.IsInvariant.comp {o : P.Signs S} (ho : o.IsInvariant) (hf : ContDiff ℝ ∞ f) :
    (o.comp hf).IsInvariant := by
  intro g z z' hz hz' p q L hL hi
  have h1 : (f z'.1.1, z'.1.2) = (f z.1.1, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.1.2) :=
    congrArg (fun z : Λ' × (M → FormSpace) => (f z.1, z.2)) hz'
  exact ho g ⟨(f z.1.1, z.1.2), z.2⟩ ⟨(f z'.1.1, z'.1.2), z'.2⟩ hz h1
    (hL.trans (P.fieldOperator_comp hf z.1).symm) hi

end Family

end FurtherProofs.InstantonKnot
