/-
Covariant derivatives of sections over a cylinder which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize

/-!
# Constant paths of sections

A section over a closed manifold is a section over the cylinder which does not depend on the time.
Its covariant derivatives of all orders on the cylinder have the norms of those on the slice.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.orderSize_cylinder`.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A one-form on the slices as one on the cylinder. -/
private theorem isParallel_toCylinder (F : MetricBundle T V) :
    IsParallel F.forms.cylinder F.cylinder.forms ((consForm n V).toLinearEquiv.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (V × PiLp 2 fun _ : Fin n => V)).symm.toLinearMap ∘ₗ
        .inr ℝ V (PiLp 2 fun _ : Fin n => V)) := by
  refine F.isParallel_consForm.comp (F' := (F.prod F.forms).cylinder) ⟨fun {k p} _ a => ?_,
    fun {k p} _ i a => ?_⟩
  · exact WithLp.ofLp_injective 2 (Prod.ext (map_zero (F.turn k p.2)) rfl)
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact Fin.cases rfl (fun i => map_zero (F.form k i p.2)) i
    · exact Fin.cases rfl (fun i => rfl) i

/-- The restriction of a one-form on the cylinder to the slices. -/
private theorem isParallel_ofCylinder (F : MetricBundle T V) :
    IsParallel F.cylinder.forms F.forms.cylinder
      ((WithLp.sndL 2 ℝ V (PiLp 2 fun _ : Fin n => V)).toLinearMap ∘ₗ
        (consForm n V).symm.toLinearEquiv.toLinearMap) := by
  refine IsParallel.comp (F' := (F.prod F.forms).cylinder) ⟨fun {k p} _ a => rfl,
    fun {k p} _ i a => Fin.cases rfl (fun i => rfl) i⟩ F.isParallel_consForm.symm

/-- **Sections which do not depend on the time.** -/
theorem orderSize_cylinder (F : MetricBundle T V) (m : ℕ) {f : N → V} (hf : F.IsSmooth f)
    (p : ℝ × N) : F.cylinder.orderSize m (fun q => f q.2) p = F.orderSize m f p.2 := by
  induction m generalizing V with
  | zero => rfl
  | succ m ih =>
    have hg := isSmooth_gradient hf
    have h1 : F.cylinder.gradient (fun q => f q.2) =
        fun q => consForm n V (WithLp.toLp 2 (0, F.gradient f q.2)) := funext fun q => by
      have hd := hf.comp_snd.isDiffAt q
      refine PiLp.ext (Fin.cases ?_ fun i => ?_)
      · exact (cylinder_deriv_zero hd).trans (deriv_const q.1 (f q.2))
      · exact cylinder_deriv_succ hd i
    rw [orderSize_succ, orderSize_succ, h1, ← ih F.forms hg]
    refine congrArg (‖f p.2‖ₑ + ·) (le_antisymm ?_ ?_)
    · exact F.isParallel_toCylinder.orderSize_le (fun a => by simp) m hg.comp_snd p
    · refine F.isParallel_ofCylinder.orderSize_le (fun a => ?_) m
        (F.isParallel_toCylinder.isSmooth hg.comp_snd) p
      refine le_trans ?_ ((consForm n V).symm.norm_map a).le
      exact (WithLp.norm_snd_le _ _)

end FurtherProofs.InstantonKnot.MetricBundle
