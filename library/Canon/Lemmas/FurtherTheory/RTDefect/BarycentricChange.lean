/-
The sign of a simplex inside a simplex.
-/
import Canon.DefectTQFT.RTDefect.SimplexSign
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Triangulation.StdSimplexMap

/-!
# The sign of a smaller simplex

If the points of one simplex of top dimension of a triangulated oriented manifold are, in
barycentric coordinates, a linear image of those of another one, with a matrix of nonzero
determinant, then the signs of the two listed simplices differ by the sign of that determinant.

## Main results

* `FurtherTheory.RTDefect.hasSimplexSign_of_barycentric`: this statement.
-/

open scoped Manifold ContDiff
open Finset
open DefectTQFT.RTDefect AbstractSimplicialComplex

noncomputable section

namespace FurtherTheory.RTDefect

/-- The determinant of a matrix whose rows sum to `1` is that of the differences of its rows from
the first one. -/
theorem det_sub_row_zero {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hrow : ∀ i, ∑ j, M i j = 1) :
    (Matrix.of fun i j : Fin d => M i.succ j.succ - M 0 j.succ).det = M.det := by
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j => if j = 0 ∨ i = j then 1 else 0
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i =>
    Fin.cons (if i = 0 then 1 else 0) fun j => M i j.succ - if i = 0 then 0 else M 0 j.succ
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U fun i j hij => ?_]
    · simp [U]
    · have hij : i < j := hij
      simp [U, hij.ne, (Fin.pos_of_ne_zero (Fin.ne_zero_of_lt hij)).ne']
  have hB : B.det = (Matrix.of fun i j : Fin d => M i.succ j.succ - M 0 j.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ,
      sum_eq_zero fun i _ => by simp [B, Fin.succ_ne_zero]]
    simp [B, Matrix.submatrix, Fin.succ_ne_zero]
  have hMU : M * U = U * B := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ (f := fun l => U i l * B l j)]
    induction j using Fin.cases with
    | zero => simp [U, B, hrow, Fin.succ_ne_zero]
    | succ j =>
      induction i using Fin.cases with
      | zero => simp [U, B, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
      | succ i => simp [U, B, Fin.succ_ne_zero]
  rw [← hB, ← one_mul B.det, ← hU, ← Matrix.det_mul, ← hMU, Matrix.det_mul, hU, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {o : Manifold.Orientation I X} {d : ℕ}

/-- A listed simplex whose points go, by a matrix `M` on barycentric coordinates, to those of a
listed simplex of sign `ε` has the sign `ε'` with `ε * ε' * det M` positive. -/
theorem hasSimplexSign_of_barycentric {T T' : TriangulationB X}
    {a : Fin (d + 1) → Fin T'.numVertices} {c : Fin (d + 1) → Fin T.numVertices} {ε ε' : ℤˣ}
    (h : HasSimplexSign T o c ε) (ha : Function.Injective a) (haf : univ.image a ∈ T'.faces)
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (h0 : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j, M i j = 1)
    (hmap : ∀ (b b' : stdSimplex ℝ (Fin (d + 1))) (hm) (hm'),
      (∀ j, (b' : Fin (d + 1) → ℝ) j = ∑ i, (b : Fin (d + 1) → ℝ) i * M i j) →
        T'.toHomeomorph ⟨stdSimplex.map a b, hm⟩ = T.toHomeomorph ⟨stdSimplex.map c b', hm'⟩)
    (hdet : 0 < ((ε : ℤ) : ℝ) * ((ε' : ℤ) : ℝ) * M.det) : HasSimplexSign T' o a ε' := by
  obtain ⟨-, hcf, F, hF, hpres⟩ := h
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ∑ i, (EuclideanSpace.proj i).smulRight
      (WithLp.toLp 2 fun j : Fin d => M i.succ j.succ - M 0 j.succ)
  let c₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d => M 0 j.succ
  have hDt : ∀ (t : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      D t j = ∑ i, t i * (M i.succ j.succ - M 0 j.succ) := fun t j => by
    simp [D]
  have hD : LinearMap.det (D : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) = M.det := by
    rw [← det_sub_row_zero M hrow,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, hDt]
  have hpos : ∀ j, ∃ i, 0 < M i j := fun j => by
    by_contra hne
    push Not at hne
    have hd : M.det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero j fun i => le_antisymm (hne i) (h0 i j)
    simp [hd] at hdet
  let b : EuclideanSpace ℝ (Fin d) → Fin (d + 1) → ℝ := fun t =>
    Fin.cons (1 - ∑ i, t i) fun i => t i
  have hbsum : ∀ t, ∑ i, b t i = 1 := fun t => by simp [b, Fin.sum_univ_succ]
  have hbary : ∀ (t : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      (D t + c₀) j = ∑ i, b t i * M i j.succ := fun t j => by
    rw [PiLp.add_apply, hDt, Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.cons_succ, c₀, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  have hbary0 : ∀ t : EuclideanSpace ℝ (Fin d),
      1 - ∑ j, (D t + c₀) j = ∑ i, b t i * M i 0 := fun t => by
    have h1 : ∑ j, ∑ i, b t i * M i j = 1 := by
      rw [sum_comm, ← hbsum t]
      exact sum_congr rfl fun i _ => by rw [← mul_sum, hrow, mul_one]
    rw [Fin.sum_univ_succ] at h1
    simp only [hbary]
    linarith
  have hmem : ∀ t ∈ TriangulationB.openSimplex d,
      D t + c₀ ∈ TriangulationB.openSimplex d := fun t ht => by
    have hb : ∀ i, 0 < b t i := fun i => by
      induction i using Fin.cases with
      | zero => simpa [b] using ht.2
      | succ i => simpa [b] using ht.1 i
    have hp : ∀ j, 0 < ∑ i, b t i * M i j := fun j => by
      obtain ⟨i, hi⟩ := hpos j
      exact sum_pos' (fun l _ => mul_nonneg (hb l).le (h0 l j)) ⟨i, mem_univ i, mul_pos (hb i) hi⟩
    exact ⟨fun j => (hbary t j).symm ▸ hp j.succ, sub_pos.1 ((hbary0 t).symm ▸ hp 0)⟩
  let Λ : TriangulationB.openSimplex d → TriangulationB.openSimplex d :=
    fun t => ⟨D t.1 + c₀, hmem _ t.2⟩
  have hjd : ∀ x, MDifferentiableAt (𝓡 d) (𝓡 d) (fun z => D z + c₀) x :=
    fun x => (D.differentiableAt.add_const c₀).mdifferentiableAt
  have hΛd : ∀ t, MDifferentiableAt (𝓡 d) (𝓡 d) Λ t := fun t => by
    have hc : ContinuousAt Λ t :=
      (((D.continuous.add continuous_const).comp continuous_subtype_val).subtype_mk _).continuousAt
    have hv := Manifold.isLocalDiffeomorph_subtype_val (n := 1) (I := 𝓡 d)
      (TriangulationB.openSimplex d) (Λ t)
    have he : Λ =ᶠ[nhds t] fun u => hv.localInverse (D u.1 + c₀) :=
      (hc.eventually hv.localInverse_eventuallyEq_left).mono fun u hu => hu.symm
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ he
    exact (hv.localInverse_contMDiffAt.mdifferentiableAt one_ne_zero).comp t
      ((hjd _).comp t ((contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero))
  have hjD : ∀ x, mfderiv (𝓡 d) (𝓡 d) (fun z => D z + c₀) x = D :=
    fun x => (D.hasFDerivAt.add_const c₀).hasMFDerivAt.mfderiv
  have hd : ∀ t, MDifferentiableAt (𝓡 d) I F (Λ t) := fun t => by
    rcases d with _ | d
    · exact mdifferentiable_of_subsingleton _
    by_contra hd
    obtain ⟨A, hA, -⟩ := hpres (Λ t)
    have h1 : A (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) = 0 :=
      (hA _).trans (by rw [mfderiv_zero_of_not_mdifferentiableAt hd]; rfl)
    have : EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) = 0 := A.map_eq_zero_iff.1 h1
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z 0) this
  refine ⟨ha, haf, F ∘ Λ, fun t => ?_, fun t => ?_⟩
  · refine (hF (Λ t)).trans (hmap (TriangulationB.barycentric t)
      (TriangulationB.barycentric (Λ t)) _ _ fun j => ?_).symm
    change (Fin.cons (1 - ∑ i, (D t.1 + c₀) i) (fun i => (D t.1 + c₀) i) : Fin (d + 1) → ℝ) j =
      ∑ i, b t.1 i * M i j
    induction j using Fin.cases with
    | zero => exact hbary0 t.1
    | succ j => exact hbary t.1 j
  · rcases Int.units_eq_one_or (ε * ε') with he | he
    · obtain rfl : ε' = ε := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          rcases Int.units_eq_one_or ε' with rfl | rfl <;> first | rfl | simp at he
      have hp : (Manifold.Orientation.euclidean d).Preserves (Manifold.Orientation.euclidean d)
          fun z => D z + c₀ := fun x => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
        (hjD x) (by
          have : ((ε' : ℤ) : ℝ) * ((ε' : ℤ) : ℝ) = 1 := by
            rcases Int.units_eq_one_or ε' with rfl | rfl <;> simp
          rw [this, one_mul] at hdet
          rwa [hD])
      exact Manifold.Orientation.PreservesAt.comp (hpres (Λ t))
        (Manifold.Orientation.preserves_restrictOpens_of_comp (Φ := Λ) (fun _ => rfl) hΛd
          (fun x _ => hjd x) (fun x _ => hp x) t) (hd t) (hΛd t)
    · obtain rfl : ε' = -ε := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          rcases Int.units_eq_one_or ε' with rfl | rfl <;> first | rfl | simp at he
      have hp : ∀ x, (Manifold.Orientation.euclidean d).PreservesAt
          (-Manifold.Orientation.euclidean d) (fun z => D z + c₀) x := fun x =>
        Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl (hjD x) (by
          rw [hD]
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at hdet <;> linarith)
      have hg := Manifold.Orientation.preservesAt_neg_neg_iff.2 (hpres (Λ t))
      rw [show (if -ε = 1 then o else -o) = -(if ε = 1 then o else -o) by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [Manifold.Orientation.neg_neg]]
      exact Manifold.Orientation.PreservesAt.comp hg
        (Manifold.Orientation.preserves_restrictOpens_of_comp (Φ := Λ) (fun _ => rfl) hΛd
          (fun x _ => hjd x) (fun x _ => hp x) t) (hd t) (hΛd t)

end FurtherTheory.RTDefect

end
