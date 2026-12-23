/-
One Riemannian metric on a manifold with frames relative to another one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces

/-!
# Relative metrics

Two metrics on a manifold with frames are given by fields of matrices.  The second one may also be
described by a field of matrices with respect to the frames of the first one.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.relative G G'`: the metric `G'` with respect to
  the frames of the metric `G`.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.relative_components`: components of one-forms.
* `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_relative`: the bundle with the two
  metrics is the same for both descriptions.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.relative`: smooth families of metrics.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace MetricFrame.Stretch

variable (G G' : T.Stretch)

/-- The matrices of the relative metric in a gauge. -/
private theorem turned_mul_turned_inv (k : T.Index) (x : M) :
    T.turn k x * (G'.toFun x * (G.toFun x)⁻¹) * (T.turn k x)ᵀ =
      G'.turned k x * G.inv.turned k x := by
  have h1 : G.inv.turned k x = T.turn k x * (G.toFun x)⁻¹ * (T.turn k x)ᵀ := rfl
  calc _ = T.turn k x * G'.toFun x * (1 : Matrix (Fin n) (Fin n) ℝ) * (G.toFun x)⁻¹ *
        (T.turn k x)ᵀ := by simp only [Matrix.mul_assoc, one_mul]
    _ = _ := by
        rw [h1, ← transpose_mul_of_mem (T.turn_mem k x), turned]
        simp only [Matrix.mul_assoc]

/-- The metric `G'` with respect to the frames of the metric `G`. -/
def relative : (T.stretch G).Stretch where
  toFun x := G'.toFun x * (G.toFun x)⁻¹
  det_pos x := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (G'.det_pos x) (inv_pos.2 (G.det_pos x))
  contMDiffOn := fun (k : T.Index) i j => by
    have h1 (x : M) : (T.turn k x * (G'.toFun x * (G.toFun x)⁻¹) * (T.turn k x)ᵀ) i j =
        ∑ l, G'.turned k x i l * G.inv.turned k x l j := by
      rw [turned_mul_turned_inv, Matrix.mul_apply]
    refine ContMDiffOn.congr (f := fun x => ∑ l, G'.turned k x i l * G.inv.turned k x l j) ?_
      fun x _ => h1 x
    exact contMDiffOn_finsetSum fun l _ =>
      (G'.contMDiffOn_turned k i l).mul (G.inv.contMDiffOn_turned k l j)

/-- The metrics agree where they do with respect to the frames of the first one. -/
theorem relative_toFun_eq_one {x : M} (h : G'.toFun x = G.toFun x) :
    (G.relative G').toFun x = 1 := by
  show G'.toFun x * (G.toFun x)⁻¹ = 1
  rw [h, Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit]

/-- The matrices of the second metric. -/
theorem relative_toFun_mul (x : M) : (G.relative G').toFun x * G.toFun x = G'.toFun x := by
  show G'.toFun x * (G.toFun x)⁻¹ * G.toFun x = G'.toFun x
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit, mul_one]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The components along the frames of the second metric. -/
theorem relative_components (a : M → PiLp 2 fun _ : Fin n => V) :
    (G.relative G').components (G.components a) = G'.components a := by
  funext x
  ext i : 1
  have h := sum_mul_smul ((G.relative G').toFun x) (G.toFun x) (fun j => a x j) i
  rw [relative_toFun_mul] at h
  exact h.symm

end MetricFrame.Stretch

variable {G : T.Stretch} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **A bundle with two metrics** is the same over both descriptions of the second metric. -/
theorem MetricBundle.isIdentification_relative [FiniteDimensional ℝ V] (F : MetricBundle T V)
    (G G' : T.Stretch) :
    ((F.stretch G).stretch (G.relative G')).IsIdentification (F.stretch G')
      (OpenPartialHomeomorph.refl M) := by
  refine isIdentification_of_gauge ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
    fun i x hx => ?_⟩ id (fun k x _ hk => hk) (fun _ _ _ => rfl) fun k i x hx => ?_
  · show mfderiv I I id x (∑ l, (G.relative G').toFun x i l • ∑ j, G.toFun x l j • T.frame j x) =
      ∑ l, G'.toFun x i l • T.frame l x
    rw [mfderiv_id, ← sum_mul_smul, G.relative_toFun_mul]
    rfl
  · show ∑ l, G'.toFun x i l • F.form k l x =
      ∑ l, (G.relative G').toFun x i l • ∑ j, G.toFun x l j • F.form k j x
    rw [← sum_mul_smul, G.relative_toFun_mul]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G' : P → T.Stretch}

/-- Smooth families of metrics are smooth with respect to one metric. -/
theorem MetricFrame.IsSmoothFamily.relative (h : IsSmoothFamily G') (G : T.Stretch) :
    IsSmoothFamily fun s => G.relative (G' s) := fun (k : T.Index) i j => by
  have h1 (z : P × M) : (T.turn k z.2 * ((G' z.1).toFun z.2 * (G.toFun z.2)⁻¹) *
      (T.turn k z.2)ᵀ) i j = ∑ l, (G' z.1).turned k z.2 i l * G.inv.turned k z.2 l j := by
    rw [Stretch.turned_mul_turned_inv, Matrix.mul_apply]
  refine ContMDiffOn.congr (f := fun z : P × M => ∑ l, (G' z.1).turned k z.2 i l *
    G.inv.turned k z.2 l j) ?_ fun z _ => h1 z
  exact contMDiffOn_finsetSum fun l _ => (h k i l).mul
    ((G.inv.contMDiffOn_turned k l j).comp contMDiffOn_snd fun _ hz => hz.2)

end FurtherProofs.InstantonKnot
