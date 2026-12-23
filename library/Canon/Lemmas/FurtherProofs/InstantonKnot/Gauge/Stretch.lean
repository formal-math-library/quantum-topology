/-
Other Riemannian metrics on a manifold with frames, with the same gauges.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge

/-!
# Change of the metric

Let `G` be a smooth field of matrices of positive determinant along a manifold with frames.  The
combinations of the frames with the rows of `G` are orthonormal for another Riemannian metric.
It has the same gauges, and over it a bundle has the same sections, so in a family of metrics all
functions stay what they are.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch`: the fields of matrices.
* `FurtherProofs.InstantonKnot.MetricFrame.stretch`: the manifold with the new frames.
* `FurtherProofs.InstantonKnot.MetricBundle.stretch`: a bundle over it.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_stretch`: the smooth sections are the same.
* `FurtherProofs.InstantonKnot.MetricBundle.deriv_stretch`: the covariant derivative along the
  new frames.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace MeasureTheory Matrix
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The combinations of a smooth frame with the rows of a smooth field of invertible matrices are
a smooth frame. -/
theorem isLocalFrameOn_sum_smul {e : Fin n → (x : M) → TangentSpace I x} {u : Set M}
    (he : IsLocalFrameOn I E ∞ e u) {A : M → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => A x i j) u) (hdet : ∀ x ∈ u, (A x).det ≠ 0) :
    IsLocalFrameOn I E ∞ (fun i x => ∑ j, A x i j • e j x) u := by
  have h (x : M) (hx : x ∈ u) : LinearIndependent ℝ (fun i => ∑ j, A x i j • e j x) ∧
      Submodule.span ℝ (range fun i => ∑ j, A x i j • e j x) = ⊤ := by
    have h1 : (fun i => ∑ j, A x i j • e j x) =
        fun i => ∑ j, A x i j • (he.toBasisAt hx) j := by simp
    rw [h1]
    generalize he.toBasisAt hx = b
    have h2 : (b.toMatrix fun i => ∑ j, A x i j • b j)ᵀ = A x := by
      ext i j
      rw [Matrix.transpose_apply, Basis.toMatrix_apply, map_sum]
      simp [Finsupp.single_apply]
    rw [b.is_basis_iff_det, Basis.det_apply, ← Matrix.det_transpose, h2]
    exact isUnit_iff_ne_zero.2 (hdet x hx)
  exact ⟨fun {x} hx => (h x hx).1, fun {x} hx => (h x hx).2.ge, fun i =>
    ContMDiffOn.sum_section fun j _ => (hA i j).smul_section (he.contMDiffOn j)⟩

namespace MetricFrame

/-- A field of matrices of positive determinant along a manifold with frames which is smooth in
the gauges. -/
structure Stretch (T : MetricFrame I M n) where
  /-- The matrices, in the frames of the manifold. -/
  toFun : M → Matrix (Fin n) (Fin n) ℝ
  det_pos (x : M) : 0 < (toFun x).det
  contMDiffOn (k : T.Index) (i j : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => (T.turn k x * toFun x * (T.turn k x)ᵀ) i j) (T.source k)

variable (T : MetricFrame I M n) (G : T.Stretch)

/-- The manifold with the metric for which the combinations of the frames with the rows of the
matrices are orthonormal. -/
def stretch : MetricFrame I M n where
  frame i x := ∑ j, G.toFun x i j • T.frame j x
  Index := T.Index
  countable_index := T.countable_index
  source := T.source
  isOpen_source := T.isOpen_source
  exists_mem_source := T.exists_mem_source
  turn := T.turn
  turn_mem := T.turn_mem
  measurable_turn := T.measurable_turn
  isLocalFrameOn k := by
    refine (isLocalFrameOn_sum_smul (T.isLocalFrameOn k) (G.contMDiffOn k) fun x _ => ?_).congr
      fun i x _ => ?_
    · have h := (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h, one_mul, mul_one]
      exact (G.det_pos x).ne'
    · rw [← sum_mul_smul, ← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k x),
        mul_one]

end MetricFrame

variable {T : MetricFrame I M n} (G : T.Stretch) {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

theorem frameDeriv_stretch (i : Fin n) (f : M → V) (x : M) :
    frameDeriv (T.stretch G).frame i f x = ∑ j, G.toFun x i j • frameDeriv T.frame j f x :=
  (map_sum (mfderiv I 𝓘(ℝ, V) f x) (fun j => G.toFun x i j • T.frame j x) Finset.univ).trans
    (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)

namespace MetricBundle

/-- A bundle over a manifold with another metric. -/
def stretch (F : MetricBundle T V) : MetricBundle (T.stretch G) V where
  turn := F.turn
  measurable_turn := F.measurable_turn
  contMDiffOn_turn := F.contMDiffOn_turn
  form k i x := ∑ j, G.toFun x i j • F.form k j x
  contMDiffOn_form k i p := by
    have h (j : Fin n) : ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x =>
        (T.turn k x * G.toFun x * (T.turn k x)ᵀ) i j • ∑ l, T.turn k x j l • F.form k l x p)
          (T.source k) := (G.contMDiffOn k i j).smul (F.contMDiffOn_form k j p)
    refine (contMDiffOn_finsetSum (t := Finset.univ) fun j _ => h j).congr fun x _ => ?_
    have h1 := sum_mul_smul (T.turn k x * G.toFun x * (T.turn k x)ᵀ) (T.turn k x)
      (fun l => F.form k l x p) i
    rw [Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k x), mul_one, sum_mul_smul] at h1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact h1
  inner_form k i x p q := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, ← Finset.sum_add_distrib, RCLike.conj_to_real, ← mul_add]
    exact Finset.sum_eq_zero fun j _ => by rw [F.inner_form k j x p q, mul_zero]
  turn_form k l i x p hk hl := by
    rw [frameDeriv_stretch]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      ← Finset.sum_add_distrib, ← smul_add, F.turn_form k l _ x _ hk hl]

variable (F : MetricBundle T V)

theorem read_stretch (k : T.Index) (f : M → V) : (F.stretch G).read k f = F.read k f := rfl

/-- The smooth sections are the same. -/
theorem isSmooth_stretch {f : M → V} : (F.stretch G).IsSmooth f ↔ F.IsSmooth f := Iff.rfl

/-- The covariant derivative along the new frames. -/
theorem deriv_stretch (i : Fin n) (f : M → V) (x : M) :
    (F.stretch G).deriv i f x = ∑ j, G.toFun x i j • F.deriv j f x := by
  have h : (F.stretch G).deriv i f x = (F.turn (T.index x) x).symm
      (frameDeriv (T.stretch G).frame i (F.read (T.index x) f) x +
        (∑ j, G.toFun x i j • F.form (T.index x) j x) (F.read (T.index x) f x)) := rfl
  rw [h, frameDeriv_stretch]
  simp only [deriv, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul,
    smul_add, Finset.sum_add_distrib]

end MetricBundle

/-- A bundle of quaternion algebras over a manifold with another metric. -/
def QuaternionBundle.stretch (F : QuaternionBundle T) : QuaternionBundle (T.stretch G) where
  toMetricBundle := F.toMetricBundle.stretch G
  turn_mul := F.turn_mul
  form_mul k i x p q := by
    simp only [MetricBundle.stretch, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [F.form_mul k j x p q, smul_add]

end FurtherProofs.InstantonKnot
