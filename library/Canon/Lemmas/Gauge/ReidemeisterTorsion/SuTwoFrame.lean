/-
An orthonormal basis of the Lie algebra of `SU(2)` and the triangulation of a point.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Triangulation.Basic

/-!
# An orthonormal basis of the Lie algebra of `SU(2)`

The matrices `Gauge.suTwoFrame`, a basis of the Lie algebra of `SU(2)` that is orthonormal for
`-tr (X Y)`, the bases `Gauge.rotatedFrame P` obtained from it by a matrix `P`, and the
triangulation `Gauge.pointTriangulation` of the one-point manifold by one vertex.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

/-- The coordinates of a real combination of matrices that are orthonormal for `-tr (X Y)`. -/
theorem neg_trace_mul_sum_smul {r n : ℕ} (u : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ i j, -(u i * u j).trace = if i = j then 1 else 0) (c : Fin r → ℝ) (i : Fin r) :
    -(u i * ∑ l, c l • u l).trace = (c i : ℂ) := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    ← Finset.sum_neg_distrib, ← smul_neg, hu]
  simp

/-- The point of the realisation of the full complex on one vertex. -/
noncomputable def pointVertex : (⊤ : AbstractSimplicialComplex (Fin 1)).stdRealization :=
  ⟨fun _ => 1, by
    refine Set.mem_iUnion₂.2 ⟨{0}, Finset.singleton_nonempty 0, ?_, ?_⟩
    · exact ⟨fun _ => zero_le_one, by simp⟩
    · intro i hi
      exact absurd (by simp [Subsingleton.elim i 0]) hi⟩

/-- The realisation of the full complex on one vertex is a point. -/
theorem eq_pointVertex (y : (⊤ : AbstractSimplicialComplex (Fin 1)).stdRealization) :
    y = pointVertex := by
  obtain ⟨x, hx⟩ := y
  obtain ⟨s, -, hxs⟩ := Set.mem_iUnion₂.1 hx
  apply Subtype.ext
  funext i
  have h1 := hxs.1.2
  simp only [Fin.sum_univ_one] at h1
  change x i = 1
  rw [Subsingleton.elim i 0, h1]

/-- The triangulation of the one-point manifold `Fin 0 → ℝ` by one vertex. -/
noncomputable def pointTriangulation : TriangulationB (Fin 0 → ℝ) :=
  TriangulationB.ofHomeomorph (⊤ : AbstractSimplicialComplex (Fin 1))
    (@Homeomorph.homeomorphOfUnique _ _ _ _ ⟨⟨pointVertex⟩, eq_pointVertex⟩ _)


/-- The number `1 / √2`, as a complex number. -/
noncomputable def invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- The square of `invSqrtTwo` is `1 / 2`. -/
theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  unfold invSqrtTwo
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Complex conjugation fixes the number `invSqrtTwo`. -/
theorem conj_invSqrtTwo : (starRingEnd ℂ) invSqrtTwo = invSqrtTwo := Complex.conj_ofReal _

/-- A basis of the Lie algebra of `SU(2)`, orthonormal for `-tr (X Y)`: the matrices
`i σ₃ / √2`, `i σ₂ / √2` and `i σ₁ / √2`, where `σ₁`, `σ₂`, `σ₃` are the Pauli matrices. -/
noncomputable def suTwoFrame : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![invSqrtTwo * Complex.I, 0; 0, -(invSqrtTwo * Complex.I)], !![0, invSqrtTwo; -invSqrtTwo, 0],
    !![0, invSqrtTwo * Complex.I; invSqrtTwo * Complex.I, 0]]

/-- The matrices of the frame lie in the Lie algebra of `SU(2)`. -/
theorem suTwoFrame_mem_lieAlgebra (i : Fin 3) :
    suTwoFrame i ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  rw [mem_lieAlgebra_specialUnitaryGroup_iff]
  constructor
  · ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [suTwoFrame, Matrix.conjTranspose_apply, conj_invSqrtTwo]
  · fin_cases i <;> simp [suTwoFrame, Matrix.trace_fin_two]

/-- The frame is orthonormal for `-tr (X Y)`. -/
theorem suTwoFrame_orthonormal (i j : Fin 3) :
    -(suTwoFrame i * suTwoFrame j).trace = if i = j then 1 else 0 := by
  have h2 : invSqrtTwo ^ 2 = 1 / 2 := by rw [sq, invSqrtTwo_mul_self]
  fin_cases i <;> fin_cases j <;>
    simp [suTwoFrame, Matrix.trace_fin_two] <;> ring_nf <;>
    simp [h2, Complex.I_sq]

/-- Every skew-Hermitian matrix of trace zero of size two is a real combination of the frame. -/
theorem exists_coordinates_suTwoFrame {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Yᴴ = -Y)
    (ht : Y.trace = 0) : ∃ a : Fin 3 → ℝ, Y = ∑ i, a i • suTwoFrame i := by
  have h00 := congrFun (congrFun hY 0) 0
  have h01 := congrFun (congrFun hY 0) 1
  have h10 := congrFun (congrFun hY 1) 0
  rw [Matrix.trace_fin_two] at ht
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, RCLike.star_def] at h00 h01 h10
  have k00 := Complex.ext_iff.1 h00
  have k01 := Complex.ext_iff.1 h01
  have kt := Complex.ext_iff.1 ht
  simp only [Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
    Complex.add_im, Complex.zero_re, Complex.zero_im] at k00 k01 kt
  refine ⟨![Real.sqrt 2 * (Y 0 0).im, Real.sqrt 2 * (Y 0 1).re, Real.sqrt 2 * (Y 0 1).im], ?_⟩
  ext a b
  have e : ∀ u : ℝ, Real.sqrt 2 * (u * (Real.sqrt 2 / 2)) = u := by
    intro u
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show Real.sqrt 2 * (u * (Real.sqrt 2 / 2)) = u * (Real.sqrt 2 * Real.sqrt 2) / 2 by ring,
      hs2]
    ring
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, suTwoFrame, invSqrtTwo, Complex.ext_iff, mul_assoc, e] <;>
    first
      | linarith [k00.1, k01.1, k01.2, kt.1, kt.2]
      | (constructor <;> linarith [k00.1, k01.1, k01.2, kt.1, kt.2])

/-- The frame is linearly independent over the real numbers. -/
theorem linearIndependent_suTwoFrame : LinearIndependent ℝ suTwoFrame := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h := congrArg (fun Y : Matrix (Fin 2) (Fin 2) ℂ => -(suTwoFrame i * Y).trace) ha
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.mul_zero, Matrix.trace_zero, neg_zero, ← Finset.sum_neg_distrib, ← smul_neg,
    suTwoFrame_orthonormal] at h
  simpa using h


/-- The basis of the Lie algebra of `SU(2)` obtained from `suTwoFrame` by a matrix `P`: its
`j`-th vector is `∑ i, P i j • suTwoFrame i`.  It is orthonormal for `-tr (X Y)` when `P` is
orthogonal. -/
noncomputable def rotatedFrame (P : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i, P i j • suTwoFrame i

/-- The identity matrix gives the frame `suTwoFrame`. -/
theorem rotatedFrame_one : rotatedFrame 1 = suTwoFrame := by
  funext j
  simp [rotatedFrame, Matrix.one_apply]

/-- The coordinates of the rotated frame in the frame `suTwoFrame` are the entries of `P`. -/
theorem neg_trace_suTwoFrame_mul_rotatedFrame (P : Matrix (Fin 3) (Fin 3) ℝ) (k j : Fin 3) :
    -(suTwoFrame k * rotatedFrame P j).trace = ((P k j : ℝ) : ℂ) :=
  neg_trace_mul_sum_smul suTwoFrame suTwoFrame_orthonormal (fun l => P l j) k

/-- For an orthogonal matrix the rotated frame is orthonormal for `-tr (X Y)`. -/
theorem rotatedFrame_orthonormal {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : Pᵀ * P = 1)
    (i j : Fin 3) : -(rotatedFrame P i * rotatedFrame P j).trace = if i = j then 1 else 0 := by
  have h2 : -(rotatedFrame P i * rotatedFrame P j).trace =
      ∑ k, ((P k i : ℝ) : ℂ) * ((P k j : ℝ) : ℂ) := by
    conv_lhs => rw [rotatedFrame]
    simp only [Finset.sum_mul, Matrix.trace_sum, smul_mul_assoc, Matrix.trace_smul,
      ← Finset.sum_neg_distrib, Complex.real_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_neg, neg_trace_suTwoFrame_mul_rotatedFrame]
  rw [h2]
  have h3 := congrFun (congrFun hP i) j
  rw [Matrix.mul_apply] at h3
  simp only [Matrix.transpose_apply] at h3
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, h3, Matrix.one_apply]
  split_ifs <;> simp

/-- The vectors of the rotated frame lie in the Lie algebra of `SU(2)`. -/
theorem rotatedFrame_mem_span (P : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    rotatedFrame P j ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
  Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (suTwoFrame_mem_lieAlgebra i))

/-- For an orthogonal matrix, the frame `suTwoFrame` is recovered from the rotated frame. -/
theorem suTwoFrame_eq_sum_rotatedFrame {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P * Pᵀ = 1)
    (i : Fin 3) : suTwoFrame i = ∑ j, P i j • rotatedFrame P j := by
  simp only [rotatedFrame, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h3 : ∀ k, ∑ j, P i j * P k j = if i = k then 1 else 0 := by
    intro k
    have := congrFun (congrFun hP i) k
    rw [Matrix.mul_apply] at this
    simpa [Matrix.one_apply] using this
  simp only [← Finset.sum_smul, h3]
  simp

/-- For an orthogonal matrix the rotated frame is linearly independent. -/
theorem linearIndependent_rotatedFrame {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : Pᵀ * P = 1) :
    LinearIndependent ℝ (rotatedFrame P) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h := congrArg (fun Y : Matrix (Fin 2) (Fin 2) ℂ => -(rotatedFrame P i * Y).trace) ha
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.mul_zero, Matrix.trace_zero, neg_zero, ← Finset.sum_neg_distrib, ← smul_neg,
    rotatedFrame_orthonormal hP] at h
  simpa using h

/-- The transition between two rotated frames: the frame of `P` has the coordinates
`P'ᵀ * P` in the frame of an orthogonal matrix `P'`. -/
theorem rotatedFrame_eq_sum (P : Matrix (Fin 3) (Fin 3) ℝ) {P' : Matrix (Fin 3) (Fin 3) ℝ}
    (hP' : P' * P'ᵀ = 1) (j : Fin 3) :
    rotatedFrame P j = ∑ i, (P'ᵀ * P) i j • rotatedFrame P' i := by
  conv_lhs => rw [rotatedFrame]
  simp only [suTwoFrame_eq_sum_rotatedFrame hP', Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_apply, mul_comm]

/-- A triangulation of a one-point space has exactly one vertex. -/
theorem numVertices_eq_one {M : Type*} [TopologicalSpace M] [Subsingleton M] [Nonempty M]
    (T : TriangulationB M) : T.numVertices = 1 := by
  have hsub : Subsingleton ↥(⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s) :=
    T.toHomeomorph.injective.subsingleton
  have hv : ∀ v : Fin T.numVertices, (Pi.single v (1 : ℝ) : Fin T.numVertices → ℝ) ∈
      ⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s := by
    intro v
    refine Set.mem_iUnion₂.2 ⟨{v}, T.singleton_mem v, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> norm_num
    · simp
    · rw [Finset.mem_singleton] at hi
      simp [hi]
  have h1 : ∀ v w : Fin T.numVertices, v = w := by
    intro v w
    by_contra hne
    have h := congrFun (congrArg Subtype.val (hsub.elim ⟨_, hv v⟩ ⟨_, hv w⟩)) v
    simp [hne] at h
  have h2 : 0 < T.numVertices := by
    obtain ⟨x, hx⟩ := T.toHomeomorph.symm (Classical.arbitrary M)
    obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨v, -⟩ := T.nonempty_of_mem s hs
    exact v.pos
  have h3 : T.numVertices ≤ 1 := by
    by_contra hlt
    have hlt' : 1 < T.numVertices := not_le.1 hlt
    exact absurd (h1 ⟨0, by omega⟩ ⟨1, hlt'⟩) (by simp [Fin.ext_iff])
  omega

end Gauge
