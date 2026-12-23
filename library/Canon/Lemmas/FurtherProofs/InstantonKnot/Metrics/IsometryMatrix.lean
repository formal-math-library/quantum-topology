/-
Isometries between Riemannian manifolds in terms of matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap

/-!
# The matrices of isometries

Two Riemannian metrics are given by matrices, in the frames of two manifolds.  A map is an isometry
if these matrices correspond by its derivative, up to rotations.  If the matrix of the first metric
is positive and symmetric, then the map and the other metric determine it.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.derivMatrix_comp`: the derivative of a composite.
* `FurtherProofs.InstantonKnot.MetricFrame.mfderiv_stretch_eq_iff`: isometries.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.toFun_eq`: the metric is determined.
-/

open scoped Manifold ContDiff Topology Matrix MatrixOrder
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {K : Type*} [TopologicalSpace K] [ChartedSpace H'' K]
  [IsManifold I'' ∞ K] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {T'' : MetricFrame I'' K n}

/-- **The derivative of a composite.** -/
theorem derivMatrix_comp {f : K → N} {g : N → M} {x : K} (hg : MDifferentiableAt I' I g (f x))
    (hf : MDifferentiableAt I'' I' f x) :
    T''.derivMatrix T (g ∘ f) x = T''.derivMatrix T' f x * T'.derivMatrix T g (f x) := by
  refine T.eq_of_sum_smul_frame_eq (x := g (f x)) fun i => ?_
  refine (mfderiv_frame_eq_sum T'' T (g ∘ f) x i).symm.trans ?_
  rw [mfderiv_comp x hg hf, sum_mul_smul]
  refine (congrArg (mfderiv I' I g (f x)) (mfderiv_frame_eq_sum T'' T' f x i)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
    (congrArg (_ • ·) (mfderiv_frame_eq_sum T' T g (f x) j))

theorem derivMatrix_congr {f g : N → M} {x : N} (h : f =ᶠ[𝓝 x] g) :
    T'.derivMatrix T f x = T'.derivMatrix T g x := by
  ext i j
  show T.coeff j (f x) (mfderiv I' I f x _) = T.coeff j (g x) (mfderiv I' I g x _)
  rw [h.mfderiv_eq]
  exact congrArg (fun y => (T.coeff j y : E →ₗ[ℝ] ℝ) (mfderiv I' I g x (T'.frame i x) : E))
    h.eq_of_nhds

/-- The derivative of a map with an inverse is invertible. -/
theorem det_derivMatrix_ne_zero {f : N → M} {g : M → N} {x : N}
    (hf : MDifferentiableAt I' I f x) (hg : MDifferentiableAt I I' g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] id) : (T'.derivMatrix T f x).det ≠ 0 := by
  have h1 := congrArg Matrix.det ((derivMatrix_comp (T := T') (T' := T) hg hf).symm.trans
    (derivMatrix_eq_one h))
  rw [Matrix.det_mul, Matrix.det_one] at h1
  exact left_ne_zero_of_mul_eq_one h1

/-- A map carries the frames of two metrics to each other, up to the matrix `R`. -/
theorem mfderiv_stretch_eq_iff {G : T.Stretch} {G' : T'.Stretch} {f : N → M} {x : N}
    {R : Matrix (Fin n) (Fin n) ℝ} :
    (∀ i, mfderiv I' I f x ((T'.stretch G').frame i x) =
      ∑ l, R i l • (T.stretch G).frame l (f x)) ↔
        G'.toFun x * T'.derivMatrix T f x = R * G.toFun (f x) := by
  have h1 (i : Fin n) : mfderiv I' I f x ((T'.stretch G').frame i x) =
      ∑ l, (G'.toFun x * T'.derivMatrix T f x) i l • T.frame l (f x) := by
    rw [sum_mul_smul]
    show mfderiv I' I f x (∑ l, G'.toFun x i l • T'.frame l x) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => (map_smul (mfderiv I' I f x) _ _).trans
      (congrArg (_ • ·) (mfderiv_frame_eq_sum T' T f x l))
  have h2 (i : Fin n) : ∑ l, R i l • (T.stretch G).frame l (f x) =
      ∑ l, (R * G.toFun (f x)) i l • T.frame l (f x) :=
    (sum_mul_smul R (G.toFun (f x)) (fun l => T.frame l (f x)) i).symm
  exact ⟨fun h => T.eq_of_sum_smul_frame_eq fun i => (h1 i).symm.trans ((h i).trans (h2 i)),
    fun h i => (h1 i).trans ((congrArg (fun A : Matrix (Fin n) (Fin n) ℝ =>
      ∑ l, A i l • T.frame l (f x)) h).trans (h2 i).symm)⟩

namespace IsIsometry

variable {G : T.Stretch} {G₁ G₂ : T'.Stretch} {i j : OpenPartialHomeomorph N M} {x : N}

/-- The matrices of two metrics which are carried to each other. -/
theorem exists_mul_derivMatrix_eq (h : (T'.stretch G₁).IsIsometry (T.stretch G) j)
    (hx : x ∈ j.source) : ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      G₁.toFun x * T'.derivMatrix T j x = R * G.toFun (j x) :=
  (h.exists_turn x hx).imp fun _ h1 => h1.imp_right mfderiv_stretch_eq_iff.1

/-- **The metric is determined** by an isometry near a point. -/
theorem toFun_eq (h₁ : (T'.stretch G₁).IsIsometry (T.stretch G) i)
    (h₂ : (T'.stretch G₂).IsIsometry (T.stretch G) j) (hi : x ∈ i.source) (hj : x ∈ j.source)
    (hij : i =ᶠ[𝓝 x] j) (h1 : (G₁.toFun x).PosDef) (h2 : (G₂.toFun x).PosDef) :
    G₁.toFun x = G₂.toFun x := by
  obtain ⟨R₁, hR₁, h3⟩ := h₁.exists_mul_derivMatrix_eq hi
  obtain ⟨R₂, hR₂, h4⟩ := h₂.exists_mul_derivMatrix_eq hj
  rw [derivMatrix_congr hij, hij.eq_of_nhds] at h3
  have hD : IsUnit (T'.derivMatrix T j x).det := by
    have h5 := congrArg Matrix.det h4
    rw [Matrix.det_mul, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 hR₂).2,
      one_mul] at h5
    exact (right_ne_zero_of_mul (h5.trans_ne (G.det_pos _).ne')).isUnit
  have h5 {A R : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
      (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (h : A * T'.derivMatrix T j x = R * G.toFun (j x)) :
      A = CFC.sqrt ((G.comapMatrix T' j x)ᵀ * G.comapMatrix T' j x) := by
    have h6 : A = R * G.comapMatrix T' j x := by
      rw [Stretch.comapMatrix, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hD, mul_one]
    have h7 : Aᵀ = A := by simpa using hA.isHermitian.eq
    refine (CFC.sqrt_unique ?_ hA.posSemidef.nonneg).symm
    nth_rw 1 [← h7]
    rw [h6, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ,
      transpose_mul_of_mem hR, one_mul]
  exact (h5 h1 hR₁ h3).trans (h5 h2 hR₂ h4).symm

end IsIsometry

end FurtherProofs.InstantonKnot.MetricFrame
