import Canon.Bridge.Proofs.Gauge.Connection
import Canon.Gauge.MatrixBundle

/-!
# Flat connections on a trivial bundle

The proofs write a connection on a trivial bundle over a manifold as a matrix of one-forms, and
call it flat when it is smooth and its curvature vanishes in every chart
(`Canon.IsFlatConnection`).  Officially a connection lives on a bundle given by transition functions
for a group `G` of matrices, and it is flat when its curvature vanishes
(`Gauge.MatrixBundle.Connection.IsFlat`).  On a manifold without boundary the two agree for every
matrix of one-forms with values in the Lie algebra of `G`, regarded as a connection on the bundle
with one member in its cover.

## Main results

* `isSmooth_iff`: the two notions of smoothness of the connection form agree.
* `isFlatConnection_iff_exists_connection`: flatness, for connections on the trivial bundle without
  transition functions (`Gauge.Connection`).
* `isFlatConnection_iff_exists_matrixBundle`: flatness, for connections on the trivial bundle with
  one member in its cover.
-/

open Set Filter Canon
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.FlatConnection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A matrix of one-forms as an official differential form. -/
def toForm (A : MatrixOneForm I M n) (x : M) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E (Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)
    (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ from A x))

/-- The values of the form. -/
theorem toForm_apply (A : MatrixOneForm I M n) (x : M) (v : Fin 1 → TangentSpace I x) :
    toForm A x v = A x (v 0) := rfl

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] in
/-- The derivative of the inverse of a chart of a manifold without boundary is the change of
coordinates of tangent vectors. -/
theorem mfderiv_extChartAt_symm (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z =
      tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) := by
  have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) (x₀ := x₀)
    (x := (extChartAt I x₀).symm z)
    (by rw [← extChartAt_source (I := I)]; exact (extChartAt I x₀).map_target hz)
  rw [(extChartAt I x₀).right_inv hz, mfderivWithin_of_mem_nhds] at h
  · exact h
  · exact mem_of_superset ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hz)
      (extChartAt_target_subset_range x₀)

/-- Read in a chart, the form is the pull-back along the inverse of the chart. -/
theorem formInChartB_toForm (A : MatrixOneForm I M n) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) (v : Fin 1 → E) :
    Manifold.formInChartB I x₀ (toForm A) z v = A.pullback (extChartAt I x₀).symm z (v 0) := by
  rw [MatrixOneForm.pullback, mfderiv_extChartAt_symm x₀ hz]
  rfl

/-- The matrix of one-forms is smooth exactly when the official form is. -/
theorem isSmooth_iff (A : MatrixOneForm I M n) :
    A.IsSmooth ↔ Manifold.IsSmoothForm I (toForm A) := by
  constructor
  · intro hA x₀
    let l : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun z => LinearMap.toContinuousLinearMap
      ((A ((extChartAt I x₀).symm z)).comp
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z).toLinearMap)
    have hl : ContDiffOn ℝ ∞ l (extChartAt I x₀).target := by
      refine contDiffOn_clm_apply.2 fun w => ?_
      have hmat : ∀ X : Matrix (Fin n) (Fin n) ℂ,
          X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℂ) := fun X => by
        conv_lhs => rw [Matrix.matrix_eq_sum_single X]
        simp [Matrix.smul_single]
      exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (hA x₀ w i j).smul_const (Matrix.single i j (1 : ℂ))).congr fun y _ => hmat _
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
      (F := Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)).contDiff.comp_contDiffOn hl).congr
        fun z hz => ContinuousAlternatingMap.ext fun v => formInChartB_toForm A x₀ hz v
  · intro hA x₀ v i j
    let ev : (E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℂ :=
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).comp
        (ContinuousAlternatingMap.apply ℝ _ _ ![v])
    exact (ev.contDiff.comp_contDiffOn (hA x₀)).congr fun z hz =>
      congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X i j) (formInChartB_toForm A x₀ hz ![v]).symm

variable {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- **Flat connections on a trivial bundle.**  Let `G` be a group of matrices and `A` a matrix of
one-forms with values in its Lie algebra.  Then `A` is flat for the proofs exactly when it is the
form of an official flat connection on the trivial `G`-bundle. -/
theorem isFlatConnection_iff_exists_connection {A : MatrixOneForm I M n}
    (hA : ∀ x v, A x v ∈ Gauge.lieAlgebra G) :
    IsFlatConnection A ↔
      ∃ B : Gauge.Connection I M G, (∀ x v, B x ![v] = A x v) ∧ B.IsFlat := by
  have key : ∀ B : Gauge.Connection I M G, (∀ x v, B x ![v] = A x v) →
      ∀ (x₀ : M) {z : E}, z ∈ (extChartAt I x₀).target → ∀ u w : E,
        B.curvature ((extChartAt I x₀).symm z)
          ![mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z u,
            mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z w] =
          curvature (V := E) (A.pullback (extChartAt I x₀).symm) z u w := by
    intro B hB x₀ z hz u w
    refine B.curvature_eq_of_pullback (V := E) (g := (extChartAt I x₀).symm) (t := z) ?_
      (.of_forall fun y v => (hB _ _).symm) u w
    filter_upwards [(isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hz] with y hy
    exact (contMDiffOn_extChartAt_symm x₀).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hy)
  constructor
  · rintro ⟨hs, hc⟩
    let B : Gauge.Connection I M G :=
      ⟨toForm A, (isSmooth_iff A).1 hs, fun x v => hA x (v 0)⟩
    refine ⟨B, fun x v => rfl, fun x => ?_⟩
    set e := extChartAt I x
    have hz : e x ∈ e.target := e.map_source (mem_extChartAt_source _)
    have hx : e.symm (e x) = x := e.left_inv (mem_extChartAt_source _)
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) I e.symm (e x)) := fun w => by
      refine ⟨w, (DFunLike.congr_fun (mfderiv_extChartAt_symm x hz) w).trans ?_⟩
      rw [hx]
      exact tangentCoordChange_self (I := I) (v := (w : E)) (mem_extChartAt_source _)
    rw [← hx]
    refine ContinuousAlternatingMap.ext_fin_two fun p q => ?_
    obtain ⟨u, rfl⟩ := hsurj p
    obtain ⟨w, rfl⟩ := hsurj q
    exact (key B (fun _ _ => rfl) x hz u w).trans (hc _ _ hz u w)
  · rintro ⟨B, hB, hc⟩
    have e : B.toFun = toForm A := by
      funext x
      refine ContinuousAlternatingMap.ext_fin_one fun v => hB x v
    refine ⟨(isSmooth_iff A).2 (e ▸ B.smooth'), fun x₀ z hz u w => ?_⟩
    exact (key B hB x₀ hz u w).symm.trans (DFunLike.congr_fun (hc _) _)

variable (I M G) in
omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The trivial `G`-bundle, with one member in its cover. -/
def product : Gauge.MatrixBundle.{0} I M G where
  ι := PUnit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨PUnit.unit, mem_univ _⟩
  transition _ _ _ := 1
  contMDiffOn_transition _ _ := contMDiffOn_const
  transition_mem _ _ _ _ := G.one_mem
  transition_self _ _ _ := rfl
  transition_mul _ _ _ _ _ := one_mul 1

/-- **Flat connections and bundles.**  Let `G` be a group of matrices and `A` a matrix of one-forms
with values in its Lie algebra, on a manifold without boundary.  Then `A` is flat for the proofs
exactly when it is the form of an official flat connection on the trivial `G`-bundle. -/
theorem isFlatConnection_iff_exists_matrixBundle {A : MatrixOneForm I M n}
    (hA : ∀ x v, A x v ∈ Gauge.lieAlgebra G) :
    IsFlatConnection A ↔
      ∃ B : (product I M G).Connection,
        (∀ x v, B.form PUnit.unit x ![v] = A x v) ∧ B.IsFlat := by
  rw [isFlatConnection_iff_exists_connection hA]
  constructor
  · rintro ⟨B, hB, hc⟩
    let C : (product I M G).Connection :=
      { form := fun _ => B
        smoothOn := fun _ x₀ => (B.smooth' x₀).mono inter_subset_left
        mem_lieAlgebra := fun _ x _ v => B.mem_lieAlgebra' x v
        form_eq_zero := fun _ _ h => (h trivial).elim
        compatible := fun _ _ x _ v => by
          simp only [product, mfderiv_const, one_mul, mul_one]
          exact (add_zero _).symm }
    exact ⟨C, hB, fun _ x _ => hc x⟩
  · rintro ⟨B, hB, hc⟩
    exact ⟨⟨B.form PUnit.unit,
      fun x₀ => (B.smoothOn PUnit.unit x₀).mono fun _ hz => ⟨hz, trivial⟩,
      fun x => B.mem_lieAlgebra PUnit.unit x trivial⟩, hB,
      fun x => hc PUnit.unit x trivial⟩

end Published2.Links.FlatConnection
