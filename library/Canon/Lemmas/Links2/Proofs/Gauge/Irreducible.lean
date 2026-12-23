/-
Irreducible connections on the trivial SU(n)-bundle.
-/
import Canon.Lemmas.Gauge.Irreducible
import Canon.Lemmas.Links2.Gauge.Conjugation
import Canon.Lemmas.Links2.Gauge.ExpConjugation
import Canon.Lemmas.Links2.Gauge.SpecialUnitary
import Canon.Lemmas.Links2.Proofs.Gauge.CovariantDifferential

/-!
# Irreducible connections on the trivial `SU(n)`-bundle

In the proofs an `SU(n)`-connection is irreducible when no section of the adjoint bundle other than
zero is covariantly constant.  Officially it is irreducible when the gauge transformations that fix
it are the locally constant maps to the centre of `SU(n)`.  The two notions agree: the exponentials
of a covariantly constant section fix the connection, and the parts in the Lie algebra of a gauge
transformation that fixes the connection are covariantly constant.

## Main results

* `Published2.Links.Gauge.isIrreducible_iff_forall_parallelSections`: irreducibility and the
  parallel sections.
* `Published2.Links.Gauge.isIrreducibleConnection_iff`: the two notions agree.
-/

open Gauge Published2.GaugeTheory Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exponential of a parallel section is a gauge transformation which fixes the connection. -/
theorem exists_exp_carries {B : Connection I M (specialUnitaryGroup (Fin n) ℂ)}
    {f : M → Matrix (Fin n) (Fin n) ℂ} (hf : f ∈ parallelSections B) (t : ℝ) :
    ∃ g : GaugeTransformation I M (specialUnitaryGroup (Fin n) ℂ),
      (∀ x, g x = NormedSpace.exp (t • f x)) ∧ g.Carries B B := by
  let _ : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hG : ∀ x, f x ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ) := fun x =>
    (coe_span_lieAlgebra_specialUnitaryGroup (Fin n)).le (hf.1.2 x)
  let g : GaugeTransformation I M (specialUnitaryGroup (Fin n) ℂ) :=
    ⟨fun x => NormedSpace.exp (t • f x), contDiff_exp_algebra.comp_contMDiff
      ((t • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ)).contMDiff.comp hf.1.1),
      fun x => hG x t, fun x => NormedSpace.isUnit_exp _, fun x => by
        rw [Ring.inverse_exp, ← neg_smul]
        exact hG x (-t)⟩
  refine ⟨g, fun _ => rfl, (g.carries_self_iff B g.isUnit').2 fun x v => ?_⟩
  have hd : mvfderiv I f x v = f x * B x ![v] - B x ![v] * f x :=
    (eq_neg_of_add_eq_zero_left (hf.2 x v)).trans (neg_sub _ _)
  refine (mvfderiv_exp_smul_apply ((hf.1.1 x).mdifferentiableAt (by simp)) t v).trans ?_
  rw [hd, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, fderiv_exp_mul_sub_mul]

/-- An `SU(n)`-connection is irreducible exactly when zero is its only parallel section. -/
theorem isIrreducible_iff_forall_parallelSections
    (B : Connection I M (specialUnitaryGroup (Fin n) ℂ)) :
    B.IsIrreducible ↔ ∀ f ∈ parallelSections B, f = 0 := by
  rw [B.isIrreducible_iff]
  constructor
  · intro h f hf
    funext x
    obtain ⟨c, hc⟩ := exists_eq_smul_one_of_forall_commute (X := f x) fun U hU =>
      (mul_comm_of_forall_exp_smul fun t => by
        obtain ⟨g, hg, hB⟩ := exists_exp_carries hf t
        rw [← hg]
        exact ((h g hB).2 x U hU).symm).symm
    have htr : (f x).trace = 0 := ((mem_lieAlgebra_specialUnitaryGroup_iff _).1
      ((coe_span_lieAlgebra_specialUnitaryGroup (Fin n)).le (hf.1.2 x))).2
    rw [hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_eq_zero] at htr
    rcases htr with rfl | hn
    · rw [hc, zero_smul]
      rfl
    · obtain rfl : n = 0 := by exact_mod_cast hn
      exact Subsingleton.elim _ _
  · intro h g hg
    obtain ⟨P, hP, hPB, hP0⟩ := exists_projection_specialUnitary n
    have hdg : ∀ x (v : TangentSpace I x),
        mvfderiv I g x v = g x * B x ![v] - B x ![v] * g x :=
      (g.carries_self_iff B g.isUnit').1 hg
    -- the parts of `g` in the Lie algebra are parallel sections, so they vanish
    have key : ∀ (c : ℂ) x, P (c • g x) = 0 := fun c => by
      let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
        P ∘L (c • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ))
      refine congrFun (h (fun x => L (g x)) ⟨⟨L.contMDiff.comp g.smooth', fun x => ?_⟩,
        fun x v => ?_⟩)
      · exact (coe_span_lieAlgebra_specialUnitaryGroup (Fin n)).ge
          ((mem_lieAlgebra_specialUnitaryGroup_iff _).2 (hP _))
      · have h1 : mvfderiv I (fun z => L (g z)) x v = L (mvfderiv I g x v) :=
          congrArg (fun T : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T v) (L.hasMFDerivAt.comp x
            ((g.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        rw [h1, hdg]
        show P (c • (g x * B x ![v] - B x ![v] * g x)) +
          (B x ![v] * P (c • g x) - P (c • g x) * B x ![v]) = 0
        rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm,
          hPB _ _ ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (B.mem_lieAlgebra' x ![v])).1]
        abel
    have hs : ∀ x, ∃ c : ℂ, g x = c • 1 := fun x =>
      hP0 _ (by simpa using key 1 x) (key Complex.I x)
    have hcomm : ∀ x X, g x * X = X * g x := fun x X => by
      obtain ⟨c, hc⟩ := hs x
      rw [hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 <| Manifold.eventually_eq_of_extDeriv_eq_zero
      ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 g.smooth') <| funext fun x =>
        ContinuousAlternatingMap.ext_fin_one fun v => ?_, fun x U _ => hcomm x U⟩
    refine (Manifold.extDeriv_constOfIsEmpty_apply _ x
      ((g.smooth' x).mdifferentiableAt (by simp)) v).trans ((hdg x v).trans ?_)
    rw [hcomm, sub_self]
    rfl

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **Irreducible connections.** On a manifold without boundary a matrix of one-forms is an
irreducible `SU(n)`-connection, for the proofs, exactly when it is the form of an official
irreducible connection on the trivial `SU(n)`-bundle. -/
theorem isIrreducibleConnection_iff (A : Canon.MatrixOneForm I M n) :
    Canon.IsIrreducibleConnection A ↔ ∃ B : Connection I M (specialUnitaryGroup (Fin n) ℂ),
      (∀ x v, A x v = B x ![v]) ∧ B.IsIrreducible := by
  have key : ∀ B : Connection I M (specialUnitaryGroup (Fin n) ℂ), (∀ x v, A x v = B x ![v]) →
      (B.IsIrreducible ↔
        ∀ f, Canon.IsSUSection I f → Canon.covariantDifferential A f = 0 → f = 0) := by
    intro B hB
    rw [isIrreducible_iff_forall_parallelSections]
    refine forall_congr' fun f => ?_
    rw [← and_imp, isSUSection_iff]
    refine imp_congr (and_congr_right fun hf => ?_) Iff.rfl
    have h : ∀ x v, Canon.covariantDifferential A f x v =
        mvfderiv I f x v + (B x ![v] * f x - f x * B x ![v]) := fun x v =>
      (covariantDifferential_apply hB ((hf.1 x).mdifferentiableAt (by simp)) v).trans
        (B.covariantExtDeriv_constOfIsEmpty_apply f x ((hf.1 x).mdifferentiableAt (by simp)) v)
    exact ⟨fun h0 => funext fun x => LinearMap.ext fun v => (h x v).trans (h0 x v),
      fun h0 x v => (h x v).symm.trans (congrArg (fun L : Canon.MatrixOneForm I M n => L x v) h0)⟩
  constructor
  · rintro ⟨hA, hf⟩
    let B : Connection I M (specialUnitaryGroup (Fin n) ℂ) :=
      ⟨FlatConnection.toForm A, (FlatConnection.isSmooth_iff A).1 hA.contDiffOn, fun x v =>
        (mem_lieAlgebra_specialUnitaryGroup_iff _).2
          ⟨hA.conjTranspose_eq_neg x (v 0), hA.trace_eq_zero x (v 0)⟩⟩
    exact ⟨B, fun _ _ => rfl, (key B fun _ _ => rfl).2 hf⟩
  · rintro ⟨B, hB, hirr⟩
    have hBA : B.toFun = FlatConnection.toForm A :=
      funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => (hB x v).symm
    have hmem : ∀ x v, (A x v).conjTranspose = -A x v ∧ (A x v).trace = 0 := fun x v =>
      (mem_lieAlgebra_specialUnitaryGroup_iff _).1 (hB x v ▸ B.mem_lieAlgebra' x ![v])
    exact ⟨⟨fun x v => (hmem x v).1, fun x v => (hmem x v).2,
      (FlatConnection.isSmooth_iff A).2 (hBA ▸ B.smooth')⟩, (key B hB).1 hirr⟩

end Published2.Links.Gauge

end
