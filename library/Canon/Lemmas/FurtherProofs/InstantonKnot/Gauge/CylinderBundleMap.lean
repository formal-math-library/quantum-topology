/-
Maps of bundles over cylinders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms

/-!
# Maps of bundles over cylinders

A map of bundles of quaternion algebras gives a map of the bundles over the cylinders which does not
depend on the time.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.cylinder`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : N → Matrix (Fin n) (Fin n) ℝ}
  {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- Differentiable sections over the cylinder are carried to differentiable sections. -/
private theorem isDiffAt_cylinder (h : IsBundleMap F' F j U B b) {φ : ℝ × M → ℍ[ℝ]} {p : ℝ × N}
    (hp : p.2 ∈ j.source) (hφ : F.cylinder.IsDiffAt φ (p.1, j p.2)) :
    F'.cylinder.IsDiffAt (fun q => (U q.2).symm (φ (q.1, j q.2))) p := by
  have h1 := (MetricBundle.IsCovered.symm h.isCovered h.contMDiffOn_symm) (T'.index p.2)
    (T.index (j p.2)) (j p.2) (j.map_source hp)
    (by rw [j.left_inv hp]; exact T'.mem_source_index _) (T.mem_source_index _)
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod I) (Prod.map id j) p :=
    mdifferentiableAt_id.prodMap ((h.contMDiffAt hp).mdifferentiableAt (by simp))
  have h3 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ])
      (F.cylinder.read (T.index (j p.2)) φ) (Prod.map id j p) := hφ
  refine ((((h1.comp p.2 (h.contMDiffAt hp)).comp p contMDiffAt_snd).mdifferentiableAt
    (by simp)).clm_apply (h3.comp p h2)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (j.open_source.mem_nhds hp)] with q hq
  show F'.turn (T'.index p.2) q.2 ((U q.2).symm (φ (q.1, j q.2))) =
    F'.turn (T'.index p.2) (j.symm (j q.2)) ((U (j.symm (j q.2))).symm
      ((F.turn (T.index (j p.2)) (j q.2)).symm (F.turn (T.index (j p.2)) (j q.2)
        (φ (q.1, j q.2)))))
  rw [j.left_inv hq, LinearIsometryEquiv.symm_apply_apply]

/-- **The product of the line with a map of bundles.** -/
theorem cylinder (h : IsBundleMap F' F j U B b) :
    IsBundleMap F'.cylinder F.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) (fun p => U p.2)
      (fun p => cylinderTurn (B p.2)) fun p => headForm n ℍ[ℝ] (b p.2) where
  contMDiffOn := contMDiff_id.contMDiffOn.prodMap h.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn.prodMap h.contMDiffOn_symm
  mfderiv_frame {p} i hp := by
    have h1 : mfderiv (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod I) (Prod.map id j) p =
        (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv I' I j p.2) := by
      rw [mfderiv_prodMap mdifferentiableAt_id ((h.contMDiffAt hp.2).mdifferentiableAt (by simp)),
        mfderiv_id]
      rfl
    refine (congrArg (fun L : ℝ × E' →L[ℝ] ℝ × E => L (cylinderFrame T'.frame i p)) h1).trans
      (Eq.trans ?_ (sum_smul_cylinderFrame _ _).symm)
    refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl (h.mfderiv_frame i hp.2)) i
    show mfderiv I' I j p.2 0 = ∑ l, (0 : ℝ) • (T.frame l (j p.2) : E)
    rw [map_zero]
    simp
  map_mul p := h.map_mul p.2
  isCovered := MetricBundle.IsCovered.prod h.isCovered _
  re_eq_zero p i := Fin.cases rfl (h.re_eq_zero p.2) i
  deriv_comp {p φ} i hp hφ := by
    have hφ' : F.cylinder.IsDiffAt φ (p.1, j p.2) := hφ
    have h1 := h.isDiffAt_cylinder hp.2 hφ'
    refine Fin.cases ?_ (fun i => ?_) i
    · refine ((MetricBundle.cylinder_deriv_zero h1).trans ((U p.2).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt p.1
          (MetricBundle.hasDerivAt_cylinder (p := (p.1, j p.2)) hφ')).deriv).trans ?_
      have h2 : headForm n ℍ[ℝ] (b p.2) 0 = 0 := rfl
      rw [Fin.sum_univ_succ, h2, Ring.lie_def]
      simp only [cylinderTurn_zero_zero, one_smul, cylinderTurn_zero_succ, zero_smul,
        Finset.sum_const_zero, add_zero, zero_mul, mul_zero, sub_self, sub_zero]
      rfl
    · refine ((MetricBundle.cylinder_deriv_succ h1 i).trans (h.deriv_comp i hp.2
        (φ := fun y => φ (p.1, y)) (MetricBundle.IsDiffAt.slice hφ'))).trans ?_
      have h2 (l : Fin n) := MetricBundle.cylinder_deriv_succ (p := (p.1, j p.2)) hφ' l
      rw [Fin.sum_univ_succ]
      simp only [cylinderTurn_succ_zero, zero_smul, zero_add, cylinderTurn_succ_succ, ← h2]
      rfl

end FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap
