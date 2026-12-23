/-
The covariant derivatives of a section over a cylinder by those of its slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SlicePath

/-!
# Derivatives on a cylinder by those on the slices

The covariant derivatives of a section over a cylinder are bounded by the covariant derivatives,
along the slices, of its derivatives in the direction of the line.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.deriv_zero_gradient_slice`: derivatives along the line
  and along the slices commute.
* `FurtherProofs.InstantonKnot.MetricBundle.orderSize_le_sum_slices`: the bound.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : ℝ × N → V}

/-- Derivatives in the direction of the line are smooth. -/
theorem IsSmooth.iterate_deriv_zero (hf : F.cylinder.IsSmooth f) (j : ℕ) :
    F.cylinder.IsSmooth ((F.cylinder.deriv 0)^[j] f) := by
  induction j generalizing f with
  | zero => exact hf
  | succ j ih => exact ih hf.cylinder_deriv_zero

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- A section over the cylinder as a family of sections over the slice. -/
theorem IsSmooth.isSmoothFamily_slice (hf : F.cylinder.IsSmooth f) :
    F.IsSmoothFamily univ fun t y => f (t, y) := fun k => (hf k).mono fun _ hz => hz.2

/-- The covariant derivatives of the slices are smooth. -/
theorem IsSmooth.gradient_slice (hf : F.cylinder.IsSmooth f) :
    F.forms.cylinder.IsSmooth fun q => F.gradient (fun y => f (q.1, y)) q.2 :=
  fun k => ((hf.isSmoothFamily_slice.gradient isOpen_univ) k).mono fun _ hz => ⟨mem_univ _, hz⟩

variable [I.Boundaryless]

/-- **Derivatives along the line and along the slices commute.** -/
theorem deriv_zero_gradient_slice (hf : F.cylinder.IsSmooth f) :
    F.forms.cylinder.deriv 0 (fun q => F.gradient (fun y => f (q.1, y)) q.2) =
      fun q => F.gradient (fun y => F.cylinder.deriv 0 f (q.1, y)) q.2 := by
  refine funext fun q => PiLp.ext fun i => ?_
  have h1 := ((PiLp.proj 2 (fun _ : Fin n => V) i : _ →L[ℝ] V).hasFDerivAt.comp_hasDerivAt q.1
    (hasDerivAt_cylinder (hf.gradient_slice.isDiffAt q))).deriv
  refine h1.symm.trans ((hf.isSmoothFamily_slice.fderiv_deriv isOpen_univ (mem_univ q.1) 1 i
    q.2).trans (congrArg (fun g => F.deriv i g q.2) (funext fun y => ?_)))
  exact (hasDerivAt_cylinder (hf.isDiffAt (q.1, y))).deriv

/-- Iterated derivatives along the line and derivatives along the slices commute. -/
theorem iterate_deriv_zero_gradient_slice (hf : F.cylinder.IsSmooth f) (j : ℕ) :
    (F.forms.cylinder.deriv 0)^[j] (fun q => F.gradient (fun y => f (q.1, y)) q.2) =
      fun q => F.gradient (fun y => (F.cylinder.deriv 0)^[j] f (q.1, y)) q.2 := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, deriv_zero_gradient_slice hf, ih hf.cylinder_deriv_zero]
    rfl

/-- A vector as the component of a one-form in the direction of the line. -/
private theorem isParallel_lineForm (F : MetricBundle T V) :
    IsParallel F.cylinder F.cylinder.forms ((consForm n V).toLinearEquiv.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (V × PiLp 2 fun _ : Fin n => V)).symm.toLinearMap ∘ₗ
        .inl ℝ V (PiLp 2 fun _ : Fin n => V)) := by
  refine F.isParallel_consForm.comp (F' := (F.prod F.forms).cylinder) ⟨fun {k p} _ a => ?_,
    fun {k p} _ i a => ?_⟩
  · exact WithLp.ofLp_injective 2 (Prod.ext rfl (map_zero (F.forms.turn k p.2)))
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact Fin.cases rfl (fun i => rfl) i
    · exact Fin.cases rfl (fun i => map_zero (F.forms.form k i p.2)) i

/-- The covariant derivative over the cylinder has a part along the line and one along the
slices. -/
private theorem orderSize_gradient_le (m : ℕ) (hf : F.cylinder.IsSmooth f) (p : ℝ × N) :
    F.cylinder.forms.orderSize m (F.cylinder.gradient f) p ≤
      F.cylinder.orderSize m (F.cylinder.deriv 0 f) p +
        F.forms.cylinder.orderSize m (fun q => F.gradient (fun y => f (q.1, y)) q.2) p := by
  have h1 : F.cylinder.gradient f = fun q =>
      (consForm n V (WithLp.toLp 2 (F.cylinder.deriv 0 f q, 0))) +
        headForm n V (F.gradient (fun y => f (q.1, y)) q.2) := funext fun q => by
    refine PiLp.ext (Fin.cases (add_zero _).symm fun i => ?_)
    exact (cylinder_deriv_succ (hf.isDiffAt q) i).trans (zero_add _).symm
  rw [h1]
  refine (orderSize_add_le m (F.isParallel_lineForm.isSmooth hf.cylinder_deriv_zero)
    (F.isParallel_headForm.isSmooth hf.gradient_slice) p).trans (add_le_add ?_ ?_)
  · exact F.isParallel_lineForm.orderSize_le (fun a => by simp) m hf.cylinder_deriv_zero p
  · exact F.isParallel_headForm.orderSize_le (fun b => (norm_headForm b).le) m hf.gradient_slice p

/-- **The covariant derivatives over the cylinder** are bounded by those of the slices of the
derivatives in the direction of the line. -/
theorem orderSize_le_sum_slices (m : ℕ) (hf : F.cylinder.IsSmooth f) (p : ℝ × N) :
    F.cylinder.orderSize m f p ≤ 2 ^ m * ∑ j ∈ Finset.range (m + 1),
      F.orderSize m (fun y => (F.cylinder.deriv 0)^[j] f (p.1, y)) p.2 := by
  induction m generalizing V with
  | zero => simp [orderSize_zero]
  | succ m ih =>
    have h1 := ih hf.cylinder_deriv_zero
    have h2 := ih hf.gradient_slice
    simp only [iterate_deriv_zero_gradient_slice hf] at h2
    simp only [← Function.iterate_succ_apply] at h1
    set D := fun j y => (F.cylinder.deriv 0)^[j] f (p.1, y)
    have h3 : ‖f p‖ₑ ≤ 2 ^ m * ∑ j ∈ Finset.range (m + 1), ‖D j p.2‖ₑ :=
      (Finset.single_le_sum (f := fun j => ‖D j p.2‖ₑ) (fun _ _ => zero_le)
        (Finset.mem_range.2 m.succ_pos)).trans (le_mul_of_one_le_left zero_le
          (one_le_pow₀ one_le_two))
    have h4 : ∑ j ∈ Finset.range (m + 1), F.orderSize m (D (j + 1)) p.2 ≤
        ∑ j ∈ Finset.range (m + 2), F.orderSize (m + 1) (D j) p.2 := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      exact (Finset.sum_le_sum fun j _ => F.orderSize_le_orderSize m.le_succ).trans le_self_add
    have h5 : ∑ j ∈ Finset.range (m + 1), ‖D j p.2‖ₑ + ∑ j ∈ Finset.range (m + 1),
        F.forms.orderSize m (F.gradient (D j)) p.2 ≤
          ∑ j ∈ Finset.range (m + 2), F.orderSize (m + 1) (D j) p.2 := by
      rw [Finset.sum_range_succ _ (m + 1), ← Finset.sum_add_distrib]
      exact le_self_add
    rw [orderSize_succ, pow_succ', mul_assoc, two_mul]
    refine (add_le_add h3 ((orderSize_gradient_le m hf p).trans (add_le_add h1 h2))).trans ?_
    rw [add_left_comm, ← mul_add]
    exact add_le_add (mul_le_mul' le_rfl h4) (mul_le_mul' le_rfl h5)

end FurtherProofs.InstantonKnot.MetricBundle
