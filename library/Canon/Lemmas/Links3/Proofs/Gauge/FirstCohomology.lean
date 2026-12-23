/-
The vanishing of the first cohomology of a flat `SU(n)`-connection in its two versions.
-/
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Links3.Proofs.Gauge.MatrixOneForm
import Canon.Other.Proofs.Lemmas.Manifold.GaugeTransformation

/-!
# The first cohomology of a flat connection

For a connection `A` on the trivial `SU(n)`-bundle the published definitions give the cohomology
`H^k(M, d_A)` of the complex of forms with values in the Lie algebra
(`Gauge.Connection.twistedCohomology`).  The proofs use the condition
`Canon.HasVanishingFirstCohomology`, on matrices of one-forms.  It says that `A` is flat and that
`H¹(M, d_A)` vanishes.

## Main results

* `covariantDifferential_toMatrixOneForm`: the derivative `d_A f` of a function.
* `isCovariantlyClosed_iff`: the closed one-forms.
* `hasVanishingFirstCohomology_iff`: the vanishing of `H¹(M, d_A)`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.SUConnection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The real span of the Lie algebra of `SU(n)` consists of the skew-Hermitian matrices of trace
zero. -/
theorem mem_span_lieAlgebra_iff (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ Submodule.span ℝ (Gauge.lieAlgebra (specialUnitaryGroup (Fin n) ℂ)) ↔
      Xᴴ = -X ∧ X.trace = 0 := by
  rw [← SetLike.mem_coe, Gauge.coe_span_lieAlgebra_specialUnitaryGroup,
    Gauge.mem_lieAlgebra_specialUnitaryGroup_iff]

variable (I) in
/-- A function to the matrices as a form of degree zero. -/
abbrev zeroForm (f : M → Matrix (Fin n) (Fin n) ℂ) :
    (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun x =>
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)

/-- The smooth sections of the bundle with fibre `𝔰𝔲(n)` are the smooth forms of degree zero with
values in the Lie algebra of `SU(n)`. -/
theorem isSUSection_iff (f : M → Matrix (Fin n) (Fin n) ℂ) :
    Canon.IsSUSection I f ↔
      zeroForm I f ∈ Gauge.lieAlgebraForms I M (specialUnitaryGroup (Fin n) ℂ) 0 := by
  constructor
  · intro h
    exact ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff f).2 (contMDiff_matrix_iff.2 h.smooth),
      fun x _ => (mem_span_lieAlgebra_iff _).2 ⟨h.conjTranspose_eq_neg x, h.trace_eq_zero x⟩⟩
  · intro h
    have hx := fun x => (mem_span_lieAlgebra_iff (f x)).1 (h.2 x ![])
    exact ⟨fun x => (hx x).1, fun x => (hx x).2,
      contMDiff_matrix_iff.1 ((Manifold.isSmoothForm_constOfIsEmpty_iff f).1 h.1)⟩

/-- The derivative `d_A f = df + [A, f]` of a smooth function is the same in both versions. -/
theorem covariantDifferential_toMatrixOneForm
    (A : Gauge.Connection I M (specialUnitaryGroup (Fin n) ℂ))
    {f : M → Matrix (Fin n) (Fin n) ℂ}
    (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f) :
    Canon.covariantDifferential (toMatrixOneForm A.toFun) f =
      toMatrixOneForm (A.covariantExtDeriv (zeroForm I f)) := by
  funext x
  ext1 v
  rw [toMatrixOneForm_apply, A.covariantExtDeriv_constOfIsEmpty_apply f x
    (hf.mdifferentiable (by simp) x), Canon.covariantDifferential_apply,
    matrixDifferential_apply_eq (hf.mdifferentiable (by simp) x), toMatrixOneForm_apply]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- The smooth one-forms with values in `𝔰𝔲(n)` are the same in both versions. -/
theorem isSUConnection_iff_mem_lieAlgebraForms
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    Canon.IsSUConnection (toMatrixOneForm η) ↔
      η ∈ Gauge.lieAlgebraForms I M (specialUnitaryGroup (Fin n) ℂ) 1 := by
  rw [isSUConnection_toMatrixOneForm_iff]
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.smooth', fun x v => Submodule.subset_span (A.mem_lieAlgebra' x v)⟩
  · intro h
    exact ⟨⟨η, h.1, fun x v => (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).2
      ((mem_span_lieAlgebra_iff _).1 (h.2 x v))⟩, rfl⟩

/-- The one-forms that are closed for a connection are the same in both versions. -/
theorem isCovariantlyClosed_iff (A B : Gauge.Connection I M (specialUnitaryGroup (Fin n) ℂ)) :
    Canon.IsCovariantlyClosed (toMatrixOneForm A.toFun) (toMatrixOneForm B.toFun) ↔
      A.covariantExtDeriv B.toFun = 0 := by
  have key : ∀ (x₀ : M) {y : E}, y ∈ (extChartAt I x₀).target → ∀ u v : E,
      A.covariantExtDeriv B.toFun ((extChartAt I x₀).symm y)
          ![mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y u,
            mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v] =
        Canon.twistedDifferential ((toMatrixOneForm A.toFun).pullback (extChartAt I x₀).symm)
          ((toMatrixOneForm B.toFun).pullback (extChartAt I x₀).symm) y u v := by
    intro x₀ y hy u v
    have h1 := B.extDeriv_eq_of_pullback (eventually_contMDiffAt_extChartAt_symm hy)
      (Filter.Eventually.of_forall fun z w => toMatrixOneForm_apply B.toFun _ _) u v
    rw [Gauge.Connection.covariantExtDeriv, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      Manifold.wedgeOne_apply_one, Canon.twistedDifferential, add_sub_assoc]
    refine congrArg₂ (· + ·) h1 ?_
    simp only [Canon.MatrixOneForm.pullback, toMatrixOneForm_apply]
    rfl
  constructor
  · intro h
    funext x
    refine ContinuousAlternatingMap.ext_fin_two fun u v => ?_
    have h1 := (key x (mem_extChartAt_target x) u v).trans
      (h.2.2 x _ (mem_extChartAt_target x) u v)
    have h2 : ∀ p : M, p = x → ∀ a b : E,
        A.covariantExtDeriv B.toFun p ![a, b] = A.covariantExtDeriv B.toFun x ![a, b] := by
      rintro _ rfl a b
      rfl
    have h3 := mfderiv_extChartAt_symm_self (I := I) x
    exact (((h2 _ (extChartAt_to_inv x) _ _).trans (congrArg₂ (fun a b : E =>
      A.covariantExtDeriv B.toFun x ![a, b]) (h3 u) (h3 v))).symm.trans h1)
  · intro h
    refine ⟨(isSmooth_toMatrixOneForm_iff _).2 A.smooth',
      (isSmooth_toMatrixOneForm_iff _).2 B.smooth', fun x₀ y hy u v => ?_⟩
    rw [← key x₀ hy u v, h]
    rfl

/-- **The condition of the proofs says that the connection is flat and that its first cohomology
vanishes.** -/
theorem hasVanishingFirstCohomology_iff
    (A : Gauge.Connection I M (specialUnitaryGroup (Fin n) ℂ)) :
    Canon.HasVanishingFirstCohomology (toMatrixOneForm A.toFun) ↔
      A.IsFlat ∧ Subsingleton (A.twistedCohomology 1) := by
  rw [A.subsingleton_twistedCohomology_succ_iff 0]
  constructor
  · rintro ⟨-, hflat, h⟩
    refine ⟨(isFlatConnection_toMatrixOneForm_iff A).1 hflat, fun η hη hd => ?_⟩
    have hη' := (isSUConnection_iff_mem_lieAlgebraForms η).2 hη
    obtain ⟨B, rfl⟩ := (isSUConnection_toMatrixOneForm_iff η).1 hη'
    obtain ⟨f, hf, hfB⟩ := h _ hη' ((isCovariantlyClosed_iff A B).2 hd)
    refine ⟨zeroForm I f, (isSUSection_iff f).1 hf, matrixOneFormEquiv.injective ?_⟩
    exact (covariantDifferential_toMatrixOneForm A (contMDiff_matrix_iff.2 hf.smooth)).symm.trans
      hfB
  · rintro ⟨hflat, h⟩
    refine ⟨(isSUConnection_toMatrixOneForm_iff _).2 ⟨A, rfl⟩,
      (isFlatConnection_toMatrixOneForm_iff A).2 hflat, fun a ha hclosed => ?_⟩
    obtain ⟨η, rfl⟩ := matrixOneFormEquiv.surjective a
    obtain ⟨B, rfl⟩ := (isSUConnection_toMatrixOneForm_iff η).1 ha
    obtain ⟨ζ, hζ, hd⟩ := h B.toFun ((isSUConnection_iff_mem_lieAlgebraForms _).1 ha)
      ((isCovariantlyClosed_iff A B).1 hclosed)
    rw [Manifold.eq_constOfIsEmpty ζ] at hζ hd
    have hf := (isSUSection_iff _).2 hζ
    exact ⟨_, hf, (covariantDifferential_toMatrixOneForm A
      (contMDiff_matrix_iff.2 hf.smooth)).trans (congrArg toMatrixOneForm hd)⟩

end Published3.Links.SUConnection
