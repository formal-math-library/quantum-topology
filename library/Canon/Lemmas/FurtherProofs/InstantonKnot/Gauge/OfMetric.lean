/-
Orthonormal frames for metrics glued by a partition of unity.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Matrix.SmoothSqrt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch

/-!
# Riemannian metrics on oriented manifolds

An oriented manifold is given by smooth frames on the sets of an open cover, which differ by
matrices of positive determinant.  A Riemannian metric is given by its matrices on the dual frames,
and the rows of their square roots make the frames orthonormal.  Metrics are glued by a partition
of unity, so a metric is prescribed on a closed set.

## Main definitions

* `FurtherProofs.InstantonKnot.PositiveCover I M n`: frames of one orientation.
* `FurtherProofs.InstantonKnot.PositiveCover.Metric`: a metric in these frames.
* `FurtherProofs.InstantonKnot.PositiveCover.toFrameCover`: orthonormal frames.

## Main results

* `FurtherProofs.InstantonKnot.PositiveCover.exists_metric`: a metric for which given frames are
  orthonormal near a closed set.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The coefficients of combinations of independent vectors are unique. -/
theorem eq_of_sum_smul_eq {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] {v : Fin n → V}
    (hv : LinearIndependent ℝ v) {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, ∑ j, A i j • v j = ∑ j, B i j • v j) : A = B := by
  ext i j
  refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hv (fun j => A i j - B i j) ?_ j)
  simp only [sub_smul, Finset.sum_sub_distrib, h i, sub_self]

/-- Smooth frames of the same orientation on the sets of a countable open cover of a manifold. -/
structure PositiveCover (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (n : ℕ) where
  /-- The index set of the cover. -/
  Index : Type
  countable_index : Countable Index
  /-- The sets of the cover. -/
  source : Index → Set M
  isOpen_source (k : Index) : IsOpen (source k)
  exists_mem_source (x : M) : ∃ k, x ∈ source k
  /-- The frame on a set of the cover. -/
  frame : Index → Fin n → (x : M) → TangentSpace I x
  isLocalFrameOn (k : Index) : IsLocalFrameOn I E ∞ (frame k) (source k)
  exists_change (k l : Index) (x : M) : x ∈ source k → x ∈ source l →
    ∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧ ∀ i, frame k i x = ∑ j, B i j • frame l j x

namespace PositiveCover

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (C : PositiveCover I M n)

/-- The matrix of the frame on the set `k` in that on the set `l`. -/
def change (k l : C.Index) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (C.isLocalFrameOn l).coeff j x (C.frame k i x)

variable {C} {k l : C.Index} {x : M}

theorem frame_eq_sum (hl : x ∈ C.source l) (i : Fin n) :
    C.frame k i x = ∑ j, C.change k l x i j • C.frame l j x :=
  (C.isLocalFrameOn l).coeff_sum_eq (C.frame k i) hl

theorem change_eq (hl : x ∈ C.source l) {B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, C.frame k i x = ∑ j, B i j • C.frame l j x) : C.change k l x = B :=
  eq_of_sum_smul_eq ((C.isLocalFrameOn l).linearIndependent hl) fun i =>
    (frame_eq_sum hl i).symm.trans (h i)

theorem det_change_pos (hk : x ∈ C.source k) (hl : x ∈ C.source l) :
    0 < (C.change k l x).det := by
  obtain ⟨B, hB, h⟩ := C.exists_change k l x hk hl
  rwa [change_eq hl h]

theorem contMDiffOn_change (k l : C.Index) (i j : Fin n) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
    (fun x => C.change k l x i j) (C.source k ∩ C.source l) := fun _ hx =>
  (contMDiffAt_coeff (C.isLocalFrameOn l) (C.isOpen_source l) hx.2
    ((C.isLocalFrameOn k).contMDiffAt (C.isOpen_source k) hx.1 i) j).contMDiffWithinAt

variable (C)

/-- A Riemannian metric, given by its matrices on the duals of the frames. -/
structure Metric where
  /-- The matrix of the metric on the dual of the frame on a set of the cover. -/
  gram : C.Index → M → Matrix (Fin n) (Fin n) ℝ
  posDef (k : C.Index) (x : M) : x ∈ C.source k → (gram k x).PosDef
  contMDiffOn_gram (k : C.Index) (i j : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => gram k x i j) (C.source k)
  gram_eq (k l : C.Index) (x : M) : x ∈ C.source k → x ∈ C.source l →
    gram k x = (C.change l k x)ᵀ * gram l x * C.change l k x

variable {C} (g : C.Metric)

/-- The square root of the matrix of a metric. -/
def Metric.root (k : C.Index) : M → Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.exists_contMDiffOn_sqrt (g.contMDiffOn_gram k) (g.posDef k)).choose

theorem Metric.contMDiffOn_root (k : C.Index) (i j : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => g.root k x i j) (C.source k) :=
  (Matrix.exists_contMDiffOn_sqrt (g.contMDiffOn_gram k) (g.posDef k)).choose_spec.1 i j

theorem Metric.posDef_root (hk : x ∈ C.source k) : (g.root k x).PosDef :=
  ((Matrix.exists_contMDiffOn_sqrt (g.contMDiffOn_gram k) (g.posDef k)).choose_spec.2 x hk).1

theorem Metric.root_mul_root (hk : x ∈ C.source k) : g.root k x * g.root k x = g.gram k x :=
  ((Matrix.exists_contMDiffOn_sqrt (g.contMDiffOn_gram k) (g.posDef k)).choose_spec.2 x hk).2

/-- **Orthonormal frames of a metric.** -/
def toFrameCover : FrameCover I M n where
  Index := C.Index
  countable_index := C.countable_index
  source := C.source
  isOpen_source := C.isOpen_source
  exists_mem_source := C.exists_mem_source
  frame k i x := ∑ j, g.root k x i j • C.frame k j x
  isLocalFrameOn k := isLocalFrameOn_sum_smul (C.isLocalFrameOn k) (g.contMDiffOn_root k)
    fun x hx => (g.posDef_root hx).det_pos.ne'
  exists_turn k l x hk hl := by
    have hPk := g.posDef_root hk
    have hPl := g.posDef_root hl
    have hu : IsUnit (g.root l x).det := hPl.det_pos.ne'.isUnit
    have hkT : (g.root k x)ᵀ = g.root k x := by simpa using hPk.isHermitian.eq
    have hlT : (g.root l x)ᵀ = g.root l x := by simpa using hPl.isHermitian.eq
    have h1 : (g.root k x * C.change k l x * (g.root l x)⁻¹)ᵀ *
        (g.root k x * C.change k l x * (g.root l x)⁻¹) = 1 := by
      have h2 := g.gram_eq l k x hl hk
      rw [← g.root_mul_root hk, ← g.root_mul_root hl] at h2
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hkT, hlT]
      calc (g.root l x)⁻¹ * ((C.change k l x)ᵀ * g.root k x) *
            (g.root k x * C.change k l x * (g.root l x)⁻¹)
          = (g.root l x)⁻¹ * ((C.change k l x)ᵀ * (g.root k x * g.root k x) * C.change k l x) *
            (g.root l x)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (g.root l x)⁻¹ * (g.root l x * g.root l x) * (g.root l x)⁻¹ := by rw [← h2]
        _ = 1 := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul,
            Matrix.mul_nonsing_inv _ hu]
    refine ⟨g.root k x * C.change k l x * (g.root l x)⁻¹,
      Matrix.mem_specialOrthogonalGroup_iff.2
        ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 h1, ?_⟩, fun i => ?_⟩
    · have h3 := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
      refine (mul_self_eq_one_iff.1 h3).resolve_right fun h4 => ?_
      have h5 : 0 < (g.root k x * C.change k l x * (g.root l x)⁻¹).det := by
        rw [Matrix.det_mul, Matrix.det_mul]
        exact mul_pos (mul_pos hPk.det_pos (det_change_pos hk hl)) hPl.inv.det_pos
      linarith
    · simp only [frame_eq_sum (k := k) hl]
      rw [← sum_mul_smul, ← sum_mul_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_one]

/-- Where the frame on a set of the cover is orthonormal, it is the new one. -/
theorem toFrameCover_frame_eq (hk : x ∈ C.source k) (h : g.gram k x = 1) (i : Fin n) :
    (C.toFrameCover g).frame k i x = C.frame k i x := by
  have h1 : g.root k x = 1 := by
    have h2 : (g.root k x - 1) * (g.root k x + 1) = 0 := by
      rw [sub_mul, mul_add, g.root_mul_root hk, h, mul_one, one_mul, add_comm, sub_self]
    have h3 : IsUnit (g.root k x + 1) := ((g.posDef_root hk).add Matrix.PosDef.one).isUnit
    exact sub_eq_zero.1 (h3.mul_left_eq_zero.1 h2)
  have h2 : (C.toFrameCover g).frame k i x = ∑ j, g.root k x i j • C.frame k j x := rfl
  rw [h2, h1]
  simp [Matrix.one_apply]

variable (C)

/-- **A Riemannian metric which is prescribed near a closed set.** -/
theorem exists_metric [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {A : Set C.Index}
    (hA : ∀ k ∈ A, ∀ l ∈ A, ∀ x ∈ C.source k ∩ C.source l,
      C.change k l x ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {K : Set M} (hK : IsClosed K) (hKA : K ⊆ ⋃ k ∈ A, C.source k) :
    ∃ g : C.Metric, ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ k ∈ A, ∀ x ∈ W ∩ C.source k, g.gram k x = 1 := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨W, hW, hKW, hWA⟩ := normal_exists_closure_subset hK
    (isOpen_biUnion fun k _ => C.isOpen_source k) hKA
  let V : C.Index → Set M := fun k => if k ∈ A then C.source k else C.source k \ closure W
  have hVs (k : C.Index) : V k ⊆ C.source k := by
    unfold V
    split_ifs
    · exact subset_rfl
    · exact sdiff_subset
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ V (fun k => by
    unfold V
    split_ifs
    · exact C.isOpen_source k
    · exact (C.isOpen_source k).sdiff isClosed_closure) fun x _ => by
    by_cases hx : x ∈ closure W
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hWA hx)
      exact mem_iUnion.2 ⟨k, by simpa [V, hk] using hxk⟩
    · obtain ⟨k, hk⟩ := C.exists_mem_source x
      refine mem_iUnion.2 ⟨k, ?_⟩
      unfold V
      split_ifs
      · exact hk
      · exact ⟨hk, hx⟩
  have hmem {x : M} {m : C.Index} (hm : m ∈ ρ.finsupport x) : x ∈ V m :=
    hρ m (subset_tsupport _ ((ρ.mem_finsupport x).1 hm))
  have hne (x : M) : (ρ.finsupport x).Nonempty := by
    obtain ⟨m, hm⟩ := ρ.exists_pos_of_mem (mem_univ x)
    exact ⟨m, (ρ.mem_finsupport x).2 hm.ne'⟩
  refine ⟨⟨fun k x => ∑ m ∈ ρ.finsupport x, ρ m x • ((C.change m k x)ᵀ * C.change m k x), ?_, ?_,
    ?_⟩, W, hW, hKW, fun k hk x hx => ?_⟩
  · intro k x hk
    refine Matrix.posDef_sum (hne x) fun m hm => Matrix.PosDef.smul ?_
      ((ρ.nonneg m x).lt_of_ne' ((ρ.mem_finsupport x).1 hm))
    have h1 := (det_change_pos (hVs m (hmem hm)) hk).ne'
    simpa using Matrix.PosDef.conjTranspose_mul_self (C.change m k x)
      (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h1.isUnit))
  · intro k i j x hx
    have h1 : (fun y => (∑ m ∈ ρ.finsupport y, ρ m y • ((C.change m k y)ᵀ * C.change m k y)) i j) =
        fun y => ∑ᶠ m, ρ m y • ((C.change m k y)ᵀ * C.change m k y) i j := by
      funext y
      rw [← ρ.sum_finsupport_smul_eq_finsum y fun m y => ((C.change m k y)ᵀ * C.change m k y) i j,
        Matrix.sum_apply]
      rfl
    rw [h1]
    refine (ρ.contMDiffAt_finsum fun m hm => ?_).contMDiffWithinAt
    have h2 := ((C.isOpen_source m).inter (C.isOpen_source k)).mem_nhds ⟨hVs m (hρ m hm), hx⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact contMDiffAt_finsetSum fun l _ => ((contMDiffOn_change m k l i).contMDiffAt h2).mul
      ((contMDiffOn_change m k l j).contMDiffAt h2)
  · intro k l x hk hl
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h1 : C.change m k x = C.change m l x * C.change l k x := change_eq hk fun i => by
      rw [sum_mul_smul, frame_eq_sum (k := m) hl]
      exact Finset.sum_congr rfl fun j _ => by rw [frame_eq_sum (k := l) hk j]
    rw [h1, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  · have h1 (m : C.Index) (hm : m ∈ ρ.finsupport x) :
        (C.change m k x)ᵀ * C.change m k x = 1 := by
      have hmA : m ∈ A := by
        by_contra h
        have h2 := hmem hm
        simp only [V, if_neg h] at h2
        exact h2.2 (subset_closure hx.1)
      exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
        (hA m hmA k hk x ⟨hVs m (hmem hm), hx.2⟩)
    refine (Finset.sum_congr rfl fun m hm => congrArg (ρ m x • ·) (h1 m hm)).trans ?_
    rw [← Finset.sum_smul, ρ.sum_finsupport x (mem_univ x), one_smul]

end PositiveCover

end FurtherProofs.InstantonKnot
