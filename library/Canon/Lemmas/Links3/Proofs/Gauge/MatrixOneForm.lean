/-
Matrix-valued one-forms on a manifold in their two versions.
-/
import Canon.Bridge.Proofs.Gauge.Connection
import Canon.Gauge.SUConnection
import Canon.Other.Proofs.Manifold.GaugeTransformation

/-!
# Matrix-valued one-forms

A one-form on a manifold with values in the complex `n × n` matrices is a family of alternating
maps of one vector in the published definitions (`Gauge.Connection`, `Gauge.IsSUConnection`), and
a family of linear maps in the proofs (`Canon.MatrixOneForm`).  The two are the same thing when the
manifold has finite dimension, and smoothness, the conditions for an `SU(n)`-connection and
flatness then say the same.

## Main definitions

* `toMatrixOneForm η`: the linear maps `v ↦ η x (v)` of a one-form `η`.
* `matrixOneFormEquiv`: the bijection of the two kinds of one-forms.

## Main results

* `isSmooth_toMatrixOneForm_iff`: the same forms are smooth.
* `isSUConnection_toMatrixOneForm_iff`: the same forms are `SU(n)`-connections.
* `isFlatConnection_toMatrixOneForm_iff`: the same connections are flat.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.SUConnection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The one-form `η`, a family of alternating maps of one vector, as a family of linear maps. -/
def toMatrixOneForm (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    Canon.MatrixOneForm I M n := fun x =>
  ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) (Matrix (Fin n) (Fin n) ℂ)
    (0 : Fin 1)).symm (η x)).toLinearMap

/-- The value of the linear map at `x` on `v` is `η x (v)`. -/
theorem toMatrixOneForm_apply
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) (x : M)
    (v : TangentSpace I x) : toMatrixOneForm η x v = η x ![v] := by
  refine congrArg (η x) (funext fun k => ?_)
  fin_cases k
  rfl

/-- On a manifold of finite dimension the two kinds of matrix-valued one-forms correspond. -/
def matrixOneFormEquiv [FiniteDimensional ℝ E] :
    ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) ≃
      Canon.MatrixOneForm I M n where
  toFun := toMatrixOneForm
  invFun A x := ContinuousAlternatingMap.ofSubsingleton ℝ E (Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)
    (LinearMap.toContinuousLinearMap (A x : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ))
  left_inv η := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    exact (toMatrixOneForm_apply η x (v 0)).trans
      (congrArg (η x) (funext fun k => by fin_cases k; rfl))
  right_inv A := rfl

/-- A map to the matrices is smooth exactly when its entries are. -/
theorem contMDiff_matrix_iff {g : M → Matrix (Fin n) (Fin n) ℂ} :
    ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ g ↔
      ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => g x i j := by
  let entry (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  let e : (Fin n → Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  exact ⟨fun h i j => (entry i j).contMDiff.comp h, fun h => e.contMDiff.comp
    (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 (h i))⟩

/-- The derivative of a differentiable map to the matrices, taken entry by entry, is its
derivative. -/
theorem matrixDifferential_apply_eq {g : M → Matrix (Fin n) (Fin n) ℂ} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x) (v : TangentSpace I x) :
    Canon.matrixDifferential I g x v =
      NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x v) := by
  ext i j
  let entry : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact DFunLike.congr_fun (entry.hasMFDerivAt.comp x hg.hasMFDerivAt).mfderiv v

variable [IsManifold I ∞ M]

/-- The pull-back of a one-form along the inverse of a preferred chart, in both descriptions. -/
theorem pullback_toMatrixOneForm_extChartAt [BoundarylessManifold I M]
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (v : E) :
    (toMatrixOneForm η).pullback (extChartAt I x₀).symm y v =
      Manifold.formInChartB I x₀ η y ![v] := by
  refine (toMatrixOneForm_apply η _ _).trans (congrArg _ (funext fun k => ?_))
  fin_cases k
  exact DFunLike.congr_fun (Canon.mfderiv_extChartAt_symm hy) v

/-- The entry `(i, j)` of a matrix, as a continuous linear map. -/
private def entry (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

/-- A map to the matrices is smooth on a set exactly when its entries are. -/
theorem contDiffOn_matrix_iff {f : E → Matrix (Fin n) (Fin n) ℂ} {s : Set E} :
    ContDiffOn ℝ ∞ f s ↔ ∀ i j, ContDiffOn ℝ ∞ (fun y => f y i j) s := by
  refine ⟨fun h i j => (entry i j).contDiff.comp_contDiffOn h, fun h => ?_⟩
  have hsum : ∀ y ∈ s, f y = ∑ i, ∑ j, f y i j • Matrix.single i j (1 : ℂ) := fun y _ => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f y)]
    simp [Matrix.smul_single]
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (h i j).smul_const _).congr hsum

/-- A matrix-valued one-form is smooth in one description exactly when it is in the other. -/
theorem isSmooth_toMatrixOneForm_iff [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    (toMatrixOneForm η).IsSmooth ↔ Manifold.IsSmoothForm I η := by
  refine forall_congr' fun x₀ => ?_
  have hentry : ∀ v : E, (∀ i j, ContDiffOn ℝ ∞
      (fun y => (toMatrixOneForm η).pullback (extChartAt I x₀).symm y v i j)
        (extChartAt I x₀).target) ↔
      ContDiffOn ℝ ∞ (fun y => Manifold.formInChartB I x₀ η y ![v])
        (extChartAt I x₀).target := fun v =>
    contDiffOn_matrix_iff.symm.trans (contDiffOn_congr fun y hy =>
      pullback_toMatrixOneForm_extChartAt η x₀ hy v)
  simp only [hentry]
  let L := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)
  have hL : ∀ (ζ : E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) (v : E), L.symm ζ v = ζ ![v] :=
    fun ζ v => congrArg ζ (funext fun k => by fin_cases k; rfl)
  constructor
  · intro h
    have hl : ContDiffOn ℝ ∞ (fun y => L.symm (Manifold.formInChartB I x₀ η y))
        (extChartAt I x₀).target :=
      contDiffOn_clm_apply.2 fun v => (h v).congr fun y _ => hL _ v
    exact (L.contDiff.comp_contDiffOn hl).congr fun y _ => (L.apply_symm_apply _).symm
  · intro h v
    exact ((L.symm.contDiff.comp_contDiffOn h).clm_apply contDiffOn_const).congr
      fun y _ => (hL _ v).symm

/-- A one-form is a connection on the trivial `SU(n)`-bundle in one sense exactly when it is in
the other. -/
theorem isSUConnection_toMatrixOneForm_iff [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    Canon.IsSUConnection (toMatrixOneForm η) ↔ Gauge.IsSUConnection I M n η := by
  have hv : ∀ (x : M) (v : Fin 1 → TangentSpace I x), η x v = toMatrixOneForm η x (v 0) :=
    fun x v => ((toMatrixOneForm_apply η x (v 0)).trans
      (congrArg (η x) (funext fun k => by fin_cases k; rfl))).symm
  constructor
  · intro h
    refine ⟨⟨η, (isSmooth_toMatrixOneForm_iff η).1 h.contDiffOn, fun x v => ?_⟩, rfl⟩
    rw [Gauge.mem_lieAlgebra_specialUnitaryGroup_iff, hv]
    exact ⟨h.conjTranspose_eq_neg _ _, h.trace_eq_zero _ _⟩
  · rintro ⟨A, rfl⟩
    have hA := fun (x : M) (v : TangentSpace I x) =>
      (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A.mem_lieAlgebra' x ![v])
    exact ⟨fun x v => toMatrixOneForm_apply A.toFun x v ▸ (hA x v).1,
      fun x v => toMatrixOneForm_apply A.toFun x v ▸ (hA x v).2,
      (isSmooth_toMatrixOneForm_iff A.toFun).2 A.smooth'⟩

/-- Near a point of the image of a preferred chart the inverse of the chart is smooth. -/
theorem eventually_contMDiffAt_extChartAt_symm [BoundarylessManifold I M] {x₀ : M} {y : E}
    (hy : y ∈ (extChartAt I x₀).target) :
    ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I x₀).symm z :=
  Filter.mem_of_superset ((Canon.isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hy)
    fun _ hz =>
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((Canon.isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hz)

/-- At the coordinates of its own centre the inverse of a preferred chart has derivative one. -/
theorem mfderiv_extChartAt_symm_self [BoundarylessManifold I M] (x : M) (v : E) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x) : E →L[ℝ] E) v = v := by
  rw [Canon.mfderiv_extChartAt_symm (mem_extChartAt_target x), extChartAt_to_inv]
  exact tangentCoordChange_self (I := I) (mem_extChartAt_source x)

/-- A connection on the trivial `SU(n)`-bundle is flat in one sense exactly when it is in the
other. -/
theorem isFlatConnection_toMatrixOneForm_iff [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (A : Gauge.Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)) :
    Canon.IsFlatConnection (toMatrixOneForm A.toFun) ↔ A.IsFlat := by
  have key : ∀ (x₀ : M) {y : E}, y ∈ (extChartAt I x₀).target → ∀ u v : E,
      A.curvature ((extChartAt I x₀).symm y)
          ![mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y u,
            mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v] =
        Canon.curvature ((toMatrixOneForm A.toFun).pullback (extChartAt I x₀).symm) y u v :=
    fun x₀ y hy u v => A.curvature_eq_of_pullback (eventually_contMDiffAt_extChartAt_symm hy)
      (Filter.Eventually.of_forall fun z w => toMatrixOneForm_apply A.toFun _ _) u v
  constructor
  · intro h x
    refine ContinuousAlternatingMap.ext_fin_two fun u v => ?_
    have h1 := (key x (mem_extChartAt_target x) u v).trans (h.2 x _ (mem_extChartAt_target x) u v)
    have h2 : ∀ p : M, p = x → ∀ a b : E, A.curvature p ![a, b] = A.curvature x ![a, b] := by
      rintro _ rfl a b
      rfl
    have h3 := mfderiv_extChartAt_symm_self (I := I) x
    refine (((h2 _ (extChartAt_to_inv x) _ _).trans (congrArg₂ (fun a b : E =>
      A.curvature x ![a, b]) (h3 u) (h3 v))).symm.trans h1)
  · intro h
    refine ⟨(isSmooth_toMatrixOneForm_iff A.toFun).2 A.smooth', fun x₀ y hy u v => ?_⟩
    rw [← key x₀ hy u v, h]
    rfl

end Published3.Links.SUConnection
