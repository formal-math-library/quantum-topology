/-
Other frames of a Riemannian manifold and of a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic

/-!
# Change of the chosen frames

The frames at the points of a Riemannian manifold, and the identifications of the fibres of a
bundle with one space, are chosen without continuity.  So any other measurable choice is as good:
it has the same gauges.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.regauge`: another frame at each point.
* `FurtherProofs.InstantonKnot.MetricBundle.regauge`: another identification of each fibre.
* `FurtherProofs.InstantonKnot.QuaternionBundle.regauge`: the same by automorphisms.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_regauge`: the smooth sections are the same.
* `FurtherProofs.InstantonKnot.MetricBundle.deriv_regauge`: so are their derivatives.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace MeasureTheory Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- A turn of a turned family of vectors. -/
theorem sum_mul_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → V) (i : Fin n) : ∑ j, (A * B) i j • v j = ∑ j, A i j • ∑ l, B j l • v l := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- The transpose of a rotation is its inverse. -/
theorem transpose_mul_of_mem {R : Matrix (Fin n) (Fin n) ℝ}
    (h : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) : Rᵀ * R = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 h).1

/-- The transpose of a rotation is a rotation. -/
theorem transpose_mem {R : Matrix (Fin n) (Fin n) ℝ}
    (h : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 ?_,
    (Matrix.det_transpose R).trans (Matrix.mem_specialOrthogonalGroup_iff.1 h).2⟩
  exact (congrArg (Rᵀ * ·) (Matrix.transpose_transpose R)).trans (transpose_mul_of_mem h)

/-- The same Riemannian manifold with the frames turned by the rotations `S`. -/
def MetricFrame.regauge (T : MetricFrame I M n) (S : M → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel M] fun x => S x i j) : MetricFrame I M n where
  frame i x := ∑ j, S x i j • T.frame j x
  Index := T.Index
  countable_index := T.countable_index
  source := T.source
  isOpen_source := T.isOpen_source
  exists_mem_source := T.exists_mem_source
  turn k x := T.turn k x * (S x)ᵀ
  turn_mem k x := mul_mem (T.turn_mem k x) (transpose_mem (hS x))
  measurable_turn k i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun l _ => (T.measurable_turn k i l).mul (hm j l)
  isLocalFrameOn k := (T.isLocalFrameOn k).congr fun i x _ => by
    rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (hS x), mul_one]

variable {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : M → Matrix (Fin n) (Fin n) ℝ} (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i j, Measurable[borel M] fun x => S x i j)

theorem frameDeriv_regauge (i : Fin n) (f : M → V) (x : M) :
    frameDeriv (T.regauge S hS hm).frame i f x = ∑ j, S x i j • frameDeriv T.frame j f x :=
  (map_sum (mfderiv I 𝓘(ℝ, V) f x) (fun j => S x i j • T.frame j x) Finset.univ).trans
    (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)

namespace MetricBundle

/-- The same bundle with other frames of the manifold and other identifications of the fibres. -/
def regauge (F : MetricBundle T V) (U : M → V ≃ₗᵢ[ℝ] V)
    (hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p)) :
    MetricBundle (T.regauge S hS hm) V where
  turn k x := (U x).symm.trans (F.turn k x)
  measurable_turn := hU
  contMDiffOn_turn k l p := (F.contMDiffOn_turn k l p).congr fun x _ => by simp
  form k i x := ∑ j, S x i j • F.form k j x
  contMDiffOn_form k i p := (F.contMDiffOn_form k i p).congr fun x _ => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine (sum_mul_smul (T.turn k x * (S x)ᵀ) (S x) _ i).symm.trans ?_
    rw [Matrix.mul_assoc, transpose_mul_of_mem (hS x), mul_one]
  inner_form k i x p q := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, ← Finset.sum_add_distrib, RCLike.conj_to_real, ← mul_add]
    exact Finset.sum_eq_zero fun j _ => by rw [F.inner_form k j x p q, mul_zero]
  turn_form k l i x p hk hl := by
    rw [frameDeriv_regauge]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply,
      ← Finset.sum_add_distrib, ← smul_add, F.turn_form k l _ x _ hk hl]

variable (F : MetricBundle T V) (U : M → V ≃ₗᵢ[ℝ] V)
  (hU : ∀ k p, @Measurable M V (borel M) (borel V) fun x => F.turn k x ((U x).symm p))

theorem read_regauge (k : T.Index) (f : M → V) :
    (F.regauge hS hm U hU).read k (fun x => U x (f x)) = F.read k f :=
  funext fun x => congrArg (F.turn k x) ((U x).symm_apply_apply (f x))

/-- The smooth sections are the same. -/
theorem isSmooth_regauge {f : M → V} :
    (F.regauge hS hm U hU).IsSmooth (fun x => U x (f x)) ↔ F.IsSmooth f :=
  forall_congr' fun k => by rw [F.read_regauge hS hm U hU k f]; rfl

/-- The covariant derivatives are the same. -/
theorem deriv_regauge (i : Fin n) (f : M → V) (x : M) :
    (F.regauge hS hm U hU).deriv i (fun y => U y (f y)) x =
      U x (∑ j, S x i j • F.deriv j f x) := by
  have h : (F.regauge hS hm U hU).deriv i (fun y => U y (f y)) x =
      U x ((F.turn (T.index x) x).symm
        (frameDeriv (T.regauge S hS hm).frame i (F.read (T.index x) f) x +
          (∑ j, S x i j • F.form (T.index x) j x) (F.read (T.index x) f x))) := by
    rw [← F.read_regauge hS hm U hU]
    rfl
  rw [h, frameDeriv_regauge]
  simp only [deriv, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul,
    smul_add, Finset.sum_add_distrib]

end MetricBundle

/-- The same bundle of quaternion algebras with other frames of the manifold and other
identifications of the fibres. -/
def QuaternionBundle.regauge (F : QuaternionBundle T) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (hU : ∀ k p, @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x => F.turn k x ((U x).symm p))
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) : QuaternionBundle (T.regauge S hS hm) where
  toMetricBundle := F.toMetricBundle.regauge hS hm U hU
  turn_mul k x p q := by
    have h : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
      (U x).injective (by simp [hmul])
    exact (congrArg (F.turn k x) h).trans (F.turn_mul k x _ _)
  form_mul k i x p q := by
    simp only [MetricBundle.regauge, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [F.form_mul k j x p q, smul_add]

end FurtherProofs.InstantonKnot
