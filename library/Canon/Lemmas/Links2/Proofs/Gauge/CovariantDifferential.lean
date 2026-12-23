/-
Sections of the adjoint bundle of SU(n) and the covariant differential.
-/
import Canon.Bridge.Proofs.Gauge.Connection
import Canon.Lemmas.Gauge.CovariantZeroForm
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Links2.Proofs.Gauge.FlatConnection
import Canon.Lemmas.Links2.Proofs.Gauge.GaugeTransformation
import Canon.Published2.GaugeTheory.ParallelSections

/-!
# The covariant differential in the proofs and officially

The proofs on the trivial `SU(n)`-bundle over a manifold write its connections as matrices of
one-forms.  Their sections of the adjoint bundle are the official infinitesimal gauge
transformations, and their covariant differentials of functions and of one-forms are the official
covariant exterior derivative in degrees zero and one.

## Main results

* `Published2.Links.Gauge.isSUSection_iff`: the sections of the adjoint bundle.
* `Published2.Links.Gauge.covariantDifferential_apply`: the covariant differential of a function.
* `Published2.Links.Gauge.twistedDifferential_eq`: the covariant differential of a one-form.
* `Published2.Links.Gauge.isCovariantlyClosed_iff`: the covariantly closed one-forms.
-/

open Gauge Published2.GaugeTheory Filter Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- **Sections of the adjoint bundle.** A map from a manifold to the complex matrices is a section
of the bundle with fibre `𝔰𝔲(n)`, for the proofs, exactly when it is an official infinitesimal gauge
transformation for `SU(n)`. -/
theorem isSUSection_iff (f : M → Matrix (Fin n) (Fin n) ℂ) :
    Canon.IsSUSection I f ↔ f ∈ infinitesimalGauge I M (Matrix.specialUnitaryGroup (Fin n) ℂ) := by
  have hspan : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin n) ℂ)) ↔
        X.conjTranspose = -X ∧ X.trace = 0 := fun X => by
    rw [← SetLike.mem_coe, coe_span_lieAlgebra_specialUnitaryGroup,
      mem_lieAlgebra_specialUnitaryGroup_iff]
  constructor
  · intro h
    refine ⟨?_, fun x => (hspan _).2 ⟨h.conjTranspose_eq_neg x, h.trace_eq_zero x⟩⟩
    rw [show f = fun x ↦ ∑ i, ∑ j,
      LinearMap.toContinuousLinearMap (Matrix.singleLinearMap ℝ i j) (f x i j) from
        funext fun x ↦ Matrix.matrix_eq_sum_single (f x)]
    exact contMDiff_finsetSum fun i _ ↦ contMDiff_finsetSum fun j _ ↦
      (ContinuousLinearMap.contMDiff _).comp (h.smooth i j)
  · intro h
    exact ⟨fun x => ((hspan _).1 (h.2 x)).1, fun x => ((hspan _).1 (h.2 x)).2,
      fun i j => (entry i j).contMDiff.comp h.1⟩

/-- **Covariant differentials of functions.** Let `A` be the matrix of one-forms of a connection
`B`. At every point where the function `f` with values in the matrices is differentiable, its
covariant differential for the proofs is the official covariant exterior derivative of `f`, as a
form of degree zero. -/
theorem covariantDifferential_apply {A : Canon.MatrixOneForm I M n} {B : Connection I M G}
    (hB : ∀ x v, A x v = B x ![v]) {f : M → Matrix (Fin n) (Fin n) ℂ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) f x) (v : TangentSpace I x) :
    Canon.covariantDifferential A f x v = B.covariantExtDeriv
      (fun y => .constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) x ![v] := by
  have h : Canon.matrixDifferential I f x v = NormedSpace.fromTangentSpace (f x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) f x v) := Matrix.ext fun i j =>
    congrArg (fun L : E →L[ℝ] ℂ ↦ L v) ((entry i j).hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv
  rw [B.covariantExtDeriv_constOfIsEmpty_apply f x hf v, ← h, ← hB]
  exact add_sub_assoc _ _ _

/-- **Covariant differentials of one-forms.** On a vector space let `B` be a connection and `η` a
one-form with values in the matrices which is differentiable at the point `y`. The covariant
differential of `η` for the proofs, on two constant vectors, is the official one. -/
theorem twistedDifferential_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : Connection 𝓘(ℝ, V) V G) (η : V → V [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) {y : V}
    (hη : DifferentiableAt ℝ η y) (u w : V) :
    Canon.twistedDifferential (fun z v => B z ![v]) (fun z v => η z ![v]) y u w =
      B.covariantExtDeriv η y ![u, w] := by
  have key : ∀ p q : V, Canon.directionalDerivative (fun z v => η z ![v]) y q p =
      fderiv ℝ (fun z => η z ![p]) y q := by
    intro p q
    let ev : (V [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      ContinuousAlternatingMap.apply ℝ V (Matrix (Fin n) (Fin n) ℂ) ![p]
    have hp : HasFDerivAt (fun z => η z ![p]) (ev.comp (fderiv ℝ η y)) y :=
      (ev.hasFDerivAt (x := η y)).comp y hη.hasFDerivAt
    refine Matrix.ext fun i j => ?_
    rw [hp.fderiv]
    exact congrArg (fun L : V →L[ℝ] ℂ => L q) ((entry i j).hasFDerivAt.comp y hp).fderiv
  have h := congrArg₂ (· + ·) (Manifold.extDeriv_oneForm_apply hη u w)
    (Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, V)) (commutator (Matrix (Fin n) (Fin n) ℂ)) B.toFun η y
      u w)
  refine Eq.trans ?_ h.symm
  rw [Canon.twistedDifferential, key, key]
  exact add_sub_assoc _ _ _

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **Covariantly closed one-forms.** Let `A` be the matrix of one-forms of a connection `B` on a
manifold without boundary. A one-form with values in the matrices is closed for `A`, for the proofs,
exactly when it is officially covariantly closed for `B`. -/
theorem isCovariantlyClosed_iff {A a : Canon.MatrixOneForm I M n} {B : Connection I M G}
    (hB : ∀ x v, A x v = B x ![v]) {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ]
      Matrix (Fin n) (Fin n) ℂ} (hη : ∀ x v, a x v = η x ![v]) :
    Canon.IsCovariantlyClosed A a ↔ IsCovariantlyClosed B η := by
  have hBA : B.toFun = FlatConnection.toForm A :=
    funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => (hB x v).symm
  have hηa : η = FlatConnection.toForm a :=
    funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => (hη x v).symm
  have hA : A.IsSmooth := (FlatConnection.isSmooth_iff A).2 (hBA ▸ B.smooth')
  refine (and_iff_right hA).trans ?_
  refine (and_congr_left' (FlatConnection.isSmooth_iff a)).trans
    (hηa ▸ and_congr_right fun hs => ?_)
  -- the form is a connection for the group of all matrices
  let C : Connection I M (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :=
    ⟨η, hηa ▸ hs, fun _ _ _ => trivial⟩
  have key : ∀ (x₀ : M) {z : E}, z ∈ (extChartAt I x₀).target → ∀ u w : E,
      B.covariantExtDeriv η ((extChartAt I x₀).symm z)
          ![mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z u,
            mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z w] =
        Canon.twistedDifferential (A.pullback (extChartAt I x₀).symm)
          (a.pullback (extChartAt I x₀).symm) z u w := by
    intro x₀ z hz u w
    have h := C.extDeriv_eq_of_pullback (V := E) (g := (extChartAt I x₀).symm) (t := z)
      (a := a.pullback (extChartAt I x₀).symm) ?_ (.of_forall fun y v => hη _ _) u w
    · have h' := congrArg₂ (· + ·) h (Manifold.wedgeOne_apply_one (I := I)
        (commutator (Matrix (Fin n) (Fin n) ℂ)) B.toFun η ((extChartAt I x₀).symm z)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z u)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z w))
      refine h'.trans ?_
      rw [← hB, ← hB, ← hη, ← hη]
      exact (add_sub_assoc _ _ _).symm
    · filter_upwards [(Canon.isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hz] with y hy
      exact (contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((Canon.isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hy)
  refine ⟨fun hc => funext fun x => ?_, fun hc x z hz u w => ?_⟩
  · set e := extChartAt I x
    have hz : e x ∈ e.target := e.map_source (mem_extChartAt_source _)
    have hx : e.symm (e x) = x := e.left_inv (mem_extChartAt_source _)
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) I e.symm (e x)) := fun w => by
      refine ⟨w, (DFunLike.congr_fun (FlatConnection.mfderiv_extChartAt_symm x hz) w).trans ?_⟩
      rw [hx]
      exact tangentCoordChange_self (I := I) (v := (w : E)) (mem_extChartAt_source _)
    rw [← hx]
    refine ContinuousAlternatingMap.ext_fin_two fun p q => ?_
    obtain ⟨u, rfl⟩ := hsurj p
    obtain ⟨w, rfl⟩ := hsurj q
    exact (key x hz u w).trans (hc _ _ hz u w)
  · rw [← key x hz u w, hc]
    rfl

end Published2.Links.Gauge

end
