/-
Sections over a cylinder with reversed time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceHessian

/-!
# Reversed time

The reflection of the line acts on the sections over a cylinder.  It changes the sign of the
derivative in the direction of the line and keeps the sizes of all covariant derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.cylinder_deriv_zero_comp_neg`: the derivative in the
  direction of the line.
* `FurtherProofs.InstantonKnot.MetricBundle.orderSize_comp_neg`: the sizes.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- Sections with reversed time are smooth. -/
theorem IsSmooth.comp_neg {F : MetricBundle T V} {f : ℝ × N → V} (hf : F.cylinder.IsSmooth f) :
    F.cylinder.IsSmooth fun p => f (-p.1, p.2) := fun k =>
  (hf k).comp (contMDiff_fst.neg.prodMk contMDiff_snd).contMDiffOn fun _ hp => hp

variable {F : MetricBundle T V} {f : ℝ × N → V}

/-- **The derivative in the direction of the line** changes its sign. -/
theorem cylinder_deriv_zero_comp_neg (hf : F.cylinder.IsSmooth f) (p : ℝ × N) :
    F.cylinder.deriv 0 (fun p => f (-p.1, p.2)) p = -F.cylinder.deriv 0 f (-p.1, p.2) := by
  rw [cylinder_deriv_zero (hf.comp_neg.isDiffAt p), cylinder_deriv_zero (hf.isDiffAt _)]
  exact deriv_comp_neg (fun t => f (t, p.2)) p.1

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N] [FiniteDimensional ℝ V]

/-- Parallel isometries keep the sizes. -/
private theorem orderSize_isometry {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M n} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
    {L : V ≃ₗᵢ[ℝ] W} (hL : IsParallel F F' L.toLinearEquiv.toLinearMap)
    {f : M → V} (hf : F.IsSmooth f) (m : ℕ) (x : M) :
    F'.orderSize m (fun y => L (f y)) x = F.orderSize m f x := by
  refine (hL.orderSize_le (fun v => (L.norm_map v).le) m hf x).antisymm ?_
  have h := hL.symm.orderSize_le (fun v => (L.symm.norm_map v).le) m (hL.isSmooth hf) x
  exact (congrArg (F.orderSize m · x) (funext fun y => (L.symm_apply_apply (f y)).symm)).trans_le h

/-- **The sizes of the covariant derivatives** do not change. -/
theorem orderSize_comp_neg (hf : F.cylinder.IsSmooth f) (m : ℕ) (p : ℝ × N) :
    F.cylinder.orderSize m (fun p => f (-p.1, p.2)) p = F.cylinder.orderSize m f (-p.1, p.2) := by
  induction m generalizing V p with
  | zero => rfl
  | succ m ih =>
    let K := LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ (E := V))
      (LinearIsometryEquiv.refl ℝ (PiLp 2 fun _ : Fin n => V))
    have hK : IsParallel (F.prod F.forms).cylinder (F.prod F.forms).cylinder
        K.toLinearEquiv.toLinearMap := by
      refine IsParallel.cylinder ⟨fun {k x} _ v => WithLp.ofLp_injective 2 (Prod.ext ?_ rfl),
        fun {k x} _ i v => WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)⟩
      exacts [map_neg (F.turn k x) v.fst, map_neg (F.form k i x) v.fst]
    have hg := F.isParallel_consForm.symm.isSmooth (isSmooth_gradient hf)
    have h1 : F.cylinder.gradient (fun p => f (-p.1, p.2)) = fun p =>
        consForm n V (K ((consForm n V).symm (F.cylinder.gradient f (-p.1, p.2)))) := by
      refine funext fun p => PiLp.ext fun i => ?_
      refine Fin.cases (cylinder_deriv_zero_comp_neg hf p) (fun i => ?_) i
      exact (cylinder_deriv_succ (hf.comp_neg.isDiffAt p) i).trans
        (cylinder_deriv_succ (hf.isDiffAt (-p.1, p.2)) i).symm
    rw [orderSize_succ, orderSize_succ, h1]
    exact congrArg (_ + ·) ((orderSize_isometry F.isParallel_consForm (hK.isSmooth hg.comp_neg)
      m p).trans ((orderSize_isometry hK hg.comp_neg m p).trans ((ih hg p).trans
        (orderSize_isometry F.isParallel_consForm.symm (isSmooth_gradient hf) m _))))

omit [BoundarylessManifold I N] in
/-- One-forms with reversed time are smooth. -/
theorem isSmooth_forms_comp_neg {f : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => V}
    (hf : F.cylinder.forms.IsSmooth f) : F.cylinder.forms.IsSmooth fun p => f (-p.1, p.2) :=
  fun k => (hf k).comp (contMDiff_fst.neg.prodMk contMDiff_snd).contMDiffOn fun _ hp => hp

/-- **The sizes of the covariant derivatives** of one-forms, whose components in the direction of
the line are kept. -/
theorem orderSize_forms_comp_neg {f : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => V}
    (hf : F.cylinder.forms.IsSmooth f) (m : ℕ) (p : ℝ × N) :
    F.cylinder.forms.orderSize m (fun p => f (-p.1, p.2)) p =
      F.cylinder.forms.orderSize m f (-p.1, p.2) :=
  (orderSize_isometry F.isParallel_consForm.symm (isSmooth_forms_comp_neg hf) m p).symm.trans
    ((orderSize_comp_neg (F.isParallel_consForm.symm.isSmooth hf) m p).trans
      (orderSize_isometry F.isParallel_consForm.symm hf m _))

end FurtherProofs.InstantonKnot.MetricBundle
