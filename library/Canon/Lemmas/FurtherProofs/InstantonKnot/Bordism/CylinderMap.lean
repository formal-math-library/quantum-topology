/-
Maps of cylinders which change the time and the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend

/-!
# Maps of cylinders

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isPositive_prod`: the orientation.
* `FurtherProofs.InstantonKnot.MetricBundle.IsCovered.prod`: the bundles.
* `FurtherProofs.InstantonKnot.MetricBundle.IsCovered.regauge`: other identifications of fibres.
-/

open scoped Manifold ContDiff Topology MeasureTheory
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {g : OpenPartialHomeomorph N M} {τ : OpenPartialHomeomorph ℝ ℝ}

/-- A change of the time, together with a map of the slices, keeps the orientation of the cylinder
if both keep it or both reverse it. -/
theorem MetricFrame.isPositive_prod (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) (hg : ContMDiffOn I' I ∞ g g.source)
    (hg' : ContMDiffOn I I' ∞ g.symm g.target)
    (h : ∀ t ∈ τ.source, ∀ x ∈ g.source, ∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < deriv τ t * B.det ∧
      ∀ i, mfderiv I' I g x (T'.frame i x) = ∑ l, B i l • T.frame l (g x)) :
    T'.cylinder.IsPositive T.cylinder (τ.prod g) where
  contMDiffOn := hτ.contMDiffOn.prodMap hg
  contMDiffOn_symm := hτ'.contMDiffOn.prodMap hg'
  exists_matrix p hp := by
    obtain ⟨B, hB, hB'⟩ := h p.1 hp.1 p.2 hp.2
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of (Fin.cons (Fin.cons (deriv τ p.1) 0) fun i => Fin.cons 0 (B i))
    refine ⟨C, ?_, fun i => ?_⟩
    · have h0 : C.submatrix Fin.succ (Fin.succAbove 0) = B := rfl
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h0]
      simpa [C] using hB
    have h1 := (hτ.contDiffAt (τ.open_source.mem_nhds hp.1)).differentiableAt (n := ∞) (by simp)
    have h2 := (h1.mdifferentiableAt.hasMFDerivAt.prodMap ((hg.contMDiffAt
      (g.open_source.mem_nhds hp.2)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine (congrArg (fun L : ℝ × E' →L[ℝ] ℝ × E => L (cylinderFrame T'.frame i p)) h2).trans ?_
    refine Eq.trans ?_ (sum_smul_cylinderFrame _ _).symm
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ p.1 (1 : ℝ) = deriv τ p.1
      rw [mfderiv_eq_fderiv]
      rfl
    · show mfderiv I' I g p.2 0 = ∑ l, (0 : ℝ) • (T.frame l (g p.2) : E)
      rw [map_zero]
      simp
    · exact map_zero (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) τ p.1)
    · exact hB' i

/-- Other frames at the points have the same orientation. -/
theorem MetricFrame.isPositive_regauge {S : M → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i k, Measurable[borel M] fun x => S x i k) :
    T.IsPositive (T.regauge S hS hm) (.refl M) := by
  refine MetricFrame.IsPositive.symm (j := .refl M) ⟨contMDiff_id.contMDiffOn,
    contMDiff_id.contMDiffOn, fun x _ => ⟨S x, ?_, fun i => ?_⟩⟩
  · rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).2]
    exact one_pos
  · show mfderiv I I id x (∑ l, S x i l • T.frame l x) = _
    rw [mfderiv_id]
    rfl

namespace MetricBundle.IsCovered

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {U : N → V ≃ₗᵢ[ℝ] V}

/-- An isomorphism of bundles over slices gives one over cylinders. -/
theorem prod (h : F'.IsCovered F g U) (τ : OpenPartialHomeomorph ℝ ℝ) :
    F'.cylinder.IsCovered F.cylinder (τ.prod g) fun p => U p.2 :=
  fun k l p hp hk hl => (h k l p.2 hp.2 hk hl).comp p contMDiffAt_snd

variable {j : OpenPartialHomeomorph N M}

theorem congr (h : F'.IsCovered F j U) {U' : N → V ≃ₗᵢ[ℝ] V} (hU : ∀ x ∈ j.source, U' x = U x) :
    F'.IsCovered F j U' := fun k l x hx hk hl =>
  (h k l x hx hk hl).congr_of_eventuallyEq <| by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    rw [readMap, hU y hy]
    rfl

variable {S : M → Matrix (Fin n) (Fin n) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i k, Measurable[borel M] fun x => S x i k) {R : M → V ≃ₗᵢ[ℝ] V}
  (hR : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((R x).symm p))

/-- A change of the identifications of the fibres of the second bundle. -/
theorem regauge (h : F'.IsCovered F j U) :
    F'.IsCovered (F.regauge hS hm R hR) j fun x => (U x).trans (R (j x)) := fun k l x hx hk hl =>
  (h k l x hx hk hl).congr_of_eventuallyEq <| .of_forall fun y =>
    ContinuousLinearMap.ext fun _ => congrArg (F.turn k (j y)) ((R (j y)).symm_apply_apply _)

/-- A change of the identifications of the fibres of both bundles. -/
theorem regauge_regauge (h : F'.IsCovered F j U) {S' : N → Matrix (Fin n) (Fin n) ℝ}
    (hS' : ∀ x, S' x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm' : ∀ i k, Measurable[borel N] fun x => S' x i k) {R' : N → V ≃ₗᵢ[ℝ] V}
    (hR' : ∀ k p, @Measurable N V (borel N) (borel V) fun x => F'.turn k x ((R' x).symm p)) :
    (F'.regauge hS' hm' R' hR').IsCovered (F.regauge hS hm R hR) j
      fun x => (R' x).symm.trans ((U x).trans (R (j x))) := fun k l x hx hk hl =>
  (h k l x hx hk hl).congr_of_eventuallyEq <| .of_forall fun y =>
    ContinuousLinearMap.ext fun _ => congrArg (F.turn k (j y)) <|
      ((R (j y)).symm_apply_apply _).trans (congrArg (U y) ((R' y).symm_apply_apply _))

end MetricBundle.IsCovered

end FurtherProofs.InstantonKnot
