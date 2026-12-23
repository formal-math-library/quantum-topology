/-
Equations without parameters as families of equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Solution
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut

/-!
# Problems without parameters

The linearised problem of a family of perturbations without parameters and without conditions is the
linearised equation with gauge fixing.

## Main results

* `FurtherProofs.Orbifold.Family.isSolution_problem_iff`: the solutions.
* `FurtherProofs.Orbifold.Family.isLinearization_sliceDeriv`: the linearised problem.
-/

open scoped Manifold NNReal
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [Subsingleton Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [Subsingleton Φ] {P : Family F Λ} {l : Λ} {Q : Perturbation F}
  {A : M → FormSpace}

omit [T2Space M] [Subsingleton Λ] [NormedSpace ℝ Φ] in
/-- **The solutions** without conditions. -/
theorem isSolution_problem_iff (c : Λ → (M → FormSpace) → Φ) (hl : ∀ x, (P.metric l).toFun x = 1) :
    (P.problem c).IsSolution (l, A) ↔ F.IsSolution (P.term l) A ∧ ∃ K, ∀ x, ‖A x‖ ≤ K := by
  have h1 (hA : F.IsConnection A) (x : M) : (P.problem c).equation (l, A) x =
      WithLp.toLp 2 (Fin.cons 0 fun i => F.selfDualCurvature A i x) + P.term l A x :=
    congrArg (· + _) (QuaternionBundle.equation_of_eq_one hl (hA.1.isSmoothAt x))
  refine ⟨fun h => ⟨⟨h.isField.1, fun i x => ?_⟩, h.isField.2⟩, fun ⟨h, hb⟩ =>
    ⟨⟨h.isConnection, hb⟩, funext fun x => ?_, Subsingleton.elim _ _⟩⟩
  · exact congrArg (fun v : FormSpace => v i.succ)
      ((h1 h.isField.1 x).symm.trans (congrFun h.equation_eq_zero x))
  · obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
    refine (h1 h.isConnection x).trans (PiLp.ext (Fin.cases ?_ fun i =>
      h.selfDualCurvature_add i x))
    rw [← hQ]
    exact (zero_add _).trans (Q.apply_zero x h.isConnection)

/-- **The linearised problem** without parameters and conditions. -/
theorem isLinearization_sliceDeriv (c : Λ → (M → FormSpace) → Φ)
    (hl : ∀ x, (P.metric l).toFun x = 1) (hQ : Q.toFun = P.term l) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) :
    (P.problem c).IsLinearization (l, A)
      ((Q.sliceDeriv hA hb hC 0 ∘L .snd ℝ Λ F.imaginaryForms.jets).prod 0) := by
  intro l' J w hJ
  obtain rfl : l' = 0 := Subsingleton.elim _ _
  refine ⟨?_, (hasDerivAt_const (0 : ℝ) (0 : Φ)).congr_of_eventuallyEq
    (.of_forall fun _ => Subsingleton.elim _ _)⟩
  have ha := QuaternionBundle.isConnection_toForm hJ.isSmooth
  have h1 : eLpNorm (fun y => toForm (w y)) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (w x)),
      ← eLpNorm_congr_ae hJ.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  filter_upwards [Q.toForm_sliceDeriv hA hb hC hJ, Perturbation.ae_majorant_ne_top (P := Q) ha.1 h1]
    with x h2 h3
  exact (hasDerivAt_sliceEquation hl hQ hA ha h3).congr_deriv h2.symm

end FurtherProofs.Orbifold.Family
