/-
Regular solutions for one metric of a family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.TamePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume

/-!
# Regular solutions for one metric of a family

A family of perturbed equations on a closed four-manifold has a metric and a perturbation for each
parameter.  A solution for one parameter is one of the perturbed equation for this metric.  If it is
regular there, then the linearised equation of the family is onto for the fixed parameter.

## Main results

* `FurtherProofs.InstantonKnot.Family.isSolution_components_iff`: the solutions correspond.
* `FurtherProofs.InstantonKnot.Perturbation.IsRegularPoint.surjective_linearization`: the
  linearised equation.
* `FurtherProofs.InstantonKnot.Perturbation.IsRegularPoint.hasDimension`: the dimension.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l : Λ} {A : M → FormSpace}
  [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [I.Boundaryless] [T2Space M] in
/-- Solutions for the metric of the frames. -/
theorem Family.isSolution_iff_of_eq_one (hl : ∀ x, (P.metric l).toFun x = 1) {Q : Perturbation F}
    (hQ : Q.toFun = P.term l) :
    F.IsSolution Q.toFun A ↔ (P.problem fun _ _ => ()).IsSolution (l, A) := by
  refine ⟨fun hA => ?_, Family.isSolution_of_metric_eq_one hl hQ⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    hA.isConnection.1.continuous_norm.continuousOn
  refine ⟨⟨hA.isConnection, C, fun x => by simpa using hC x (mem_univ x)⟩, funext fun x => ?_, rfl⟩
  show F.theory.equation (P.metric l) A x + P.term l A x = 0
  rw [QuaternionBundle.equation_of_eq_one hl (hA.isConnection.1.isSmoothAt x), ← hQ]
  exact congrFun (Perturbation.isSolution_iff.1 hA).2 x

/-- **Solutions for one parameter** are those of the equation for its metric. -/
theorem Family.isSolution_components_iff {Q : Perturbation (F.stretch (P.metric l))}
    (hQ : Q.toFun = (P.rebase l).term l) :
    (F.stretch (P.metric l)).IsSolution Q.toFun ((P.metric l).components A) ↔
      (P.problem fun _ _ => ()).IsSolution (l, A) := by
  rw [isSolution_iff_of_eq_one (P.rebase_metric_self l) hQ]
  have h1 := ((P.problem fun _ _ => ()).transferRebase P.isCompact_core
    fun _ => P.metric_eq_one l).isomorphism.isSolution_iff l A
  rwa [Problem.transferRebase_field] at h1

namespace Perturbation.IsRegularPoint

/-- Regular solutions are regular for fixed parameters, for the metric of the frames. -/
theorem surjective_of_eq_one {Q : Perturbation F} {k : ℕ}
    (h : Q.IsRegularPoint k A) (hl : ∀ x, (P.metric l).toFun x = 1) (hQ : Q.toFun = P.term l)
    {c : Λ → (M → FormSpace) → Unit} (hz : (P.problem c).IsSolution (l, A))
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem c).IsLinearization (l, A) L) : Surjective fun J => L (0, J) := by
  obtain ⟨B, hB⟩ := T.exists_isSobolevPiece_of_isCompact (isCompact_univ (X := M))
  have hC := F.imaginaryForms.isEmbedded hB
  intro y
  obtain ⟨J, hJ⟩ := (h.isFredholm_sliceDeriv hz.isField.1 hz.isField.2 hC).2.1 y.1
  exact ⟨J, Prod.ext ((Family.linearization_apply_zero hl hQ hz.isField.1 hL hz.isField.2 hC
    J).trans hJ) rfl⟩

variable {Q : Perturbation (F.stretch (P.metric l))} {k : ℕ}
  (h : Q.IsRegularPoint k ((P.metric l).components A))
  (hz : (P.problem fun _ _ => ()).IsSolution (l, A))
include h hz

/-- **Regular solutions** for the metric and the term of one parameter are regular for this
parameter. -/
theorem surjective_linearization (hQ : Q.toFun = (P.rebase l).term l)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (l, A) L) : Surjective fun J => L (0, J) := by
  obtain ⟨e, v, L', -, hL', hz', hL''⟩ := P.exists_rebase hz hL
  intro y
  obtain ⟨K, hK⟩ := h.surjective_of_eq_one (P.rebase_metric_self l) hQ hz' hL'' (v y.1, y.2)
  obtain ⟨K, rfl⟩ := e.surjective K
  exact ⟨K, Prod.ext (v.injective (congrArg Prod.fst ((hL' 0 K).symm.trans hK))) rfl⟩

/-- **The dimension** with free parameters. -/
theorem hasDimension [FiniteDimensional ℝ Λ] :
    (P.problem fun _ _ => ()).HasDimension (l, A) (k + finrank ℝ Λ) := by
  obtain ⟨L, hL, hL', hi, -⟩ := h
  have hA := (F.isConnection_components (P.metric l)).2 hz.isField.1
  have h1 := Family.hasDimension_of_hasDimension (P := Q.family Unit) (l := ()) (d := k)
    (P' := P.rebase l) (l' := l)
    ⟨L, hL, hL', by rw [finrank_zero_of_subsingleton, Nat.cast_zero, add_zero, hi]⟩
    (fun x => ?_) hA (fun x => ?_) hA
  · refine (((P.problem fun _ _ => ()).transferRebase P.isCompact_core
      fun _ => P.metric_eq_one l).isomorphism.hasDimension_iff hz).1 ?_
    rw [Problem.Isomorphism.pairs, Equiv.prodCongr_apply, Prod.map_apply,
      Problem.transferRebase_field]
    exact h1
  · exact Matrix.PosDef.one
  · rw [P.rebase_metric_self l]
    exact Matrix.PosDef.one

end Perturbation.IsRegularPoint

end FurtherProofs.InstantonKnot
