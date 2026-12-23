/-
Frames which are orthonormal for bilinear forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gram
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.OperatorFamily

/-!
# Riemannian metrics as bilinear forms

A Riemannian metric on an oriented manifold is a smooth field of positive definite symmetric
bilinear forms.  It has orthonormal frames, and the diffeomorphisms which keep the forms and the
orientation are the isometries.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.IsOrthonormal`: the frames are orthonormal.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_isOrthonormal_stretch`: orthonormal frames.
* `FurtherProofs.InstantonKnot.MetricFrame.IsOrthonormal.derivMatrix_mem`: isometries.
-/

open scoped Manifold ContDiff Matrix MatrixOrder
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section BilinForm

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (b : LinearMap.BilinForm ℝ V)
  (v : Fin n → V)

/-- The matrix of a bilinear form in combinations of vectors. -/
theorem apply_sum_smul_sum_smul (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    b (∑ l, A i l • v l) (∑ l, B j l • v l) =
      (A * Matrix.of (fun i j => b (v i) (v j)) * Bᵀ) i j := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

variable {b v}

/-- The matrix of a positive definite form is positive definite. -/
theorem posDef_of_linearIndependent (hsymm : ∀ u v, b u v = b v u) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    (hv : LinearIndependent ℝ v) : (Matrix.of fun i j => b (v i) (v j)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => hsymm _ _) fun c hc => ?_
  have h1 : (∑ i, c i • v i) ≠ 0 := fun h => hc (funext (Fintype.linearIndependent_iff.1 hv c h))
  refine (hpos _ h1).trans_eq ?_
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct,
    Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, star_trivial]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm]; ring

/-- The rows of the square root of the inverse matrix are orthonormal. -/
theorem sqrt_inv_mul_mul_transpose {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    CFC.sqrt P⁻¹ * P * (CFC.sqrt P⁻¹)ᵀ = 1 := by
  have h1 := CFC.sqrt_mul_sqrt_self P⁻¹ hP.inv.posSemidef.nonneg
  have h2 : (CFC.sqrt P⁻¹)ᵀ = CFC.sqrt P⁻¹ := by simpa using (posDef_sqrt hP.inv).isHermitian.eq
  have h3 : CFC.sqrt P⁻¹ * (CFC.sqrt P⁻¹ * P) = 1 := by
    rw [← Matrix.mul_assoc, h1, Matrix.nonsing_inv_mul _ hP.det_pos.ne'.isUnit]
  rw [h2]
  exact mul_eq_one_comm.1 h3

end BilinForm

namespace MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {g : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}

/-- The frames are orthonormal for the bilinear forms. -/
def IsOrthonormal (T : MetricFrame I M n) (g : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    Prop :=
  ∀ x i j, g x (T.frame i x) (T.frame j x) = (1 : Matrix (Fin n) (Fin n) ℝ) i j

/-- **Orthonormal frames.** -/
theorem exists_isOrthonormal_stretch (T : MetricFrame I M n)
    (hsymm : ∀ x (u v : TangentSpace I x), g x u v = g x v u)
    (hpos : ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < g x v v)
    (hs : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => g x (T.gauge k i x) (T.gauge k j x))
      (T.source k)) : ∃ G : T.Stretch, (T.stretch G).IsOrthonormal g := by
  let P (x : M) : Matrix (Fin n) (Fin n) ℝ := .of fun i j => g x (T.frame i x) (T.frame j x)
  have hP (x : M) : (P x).PosDef := by
    refine posDef_of_linearIndependent (hsymm x) (hpos x)
      (Fintype.linearIndependent_iff.2 fun c hc i => ?_)
    refine congrFun (congrFun (T.eq_of_sum_smul_frame_eq (x := x) (A := fun _ => c) (B := 0)
      fun i => ?_) i) i
    simpa using hc
  have hk (k : T.Index) (x : M) (i j : Fin n) : g x (T.gauge k i x) (T.gauge k j x) =
      (T.turn k x * P x * (T.turn k x)ᵀ) i j := apply_sum_smul_sum_smul _ _ _ _ _ _
  refine ⟨.ofGram T (fun x => (P x)⁻¹) (fun x => (hP x).inv) fun k i j x hx => ?_, fun x i j => ?_⟩
  · have h1 (y : M) : T.turn k y * (P y)⁻¹ * (T.turn k y)ᵀ =
        (T.turn k y * P y * (T.turn k y)ᵀ)⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (T.turn_mul_transpose k y),
        Matrix.inv_eq_left_inv (T.transpose_mul_turn k y), Matrix.mul_assoc]
    simp only [h1]
    refine (contMDiffAt_matrix_inv_apply (fun i j => ?_) ?_ i j).contMDiffWithinAt
    · exact (((hs k i j).congr fun y _ => (hk k y i j).symm).contMDiffAt
        ((T.isOpen_source k).mem_nhds hx))
    · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2, one_mul, mul_one]
      exact (hP x).det_pos.ne'
  · have h1 := congrFun (congrFun (sqrt_inv_mul_mul_transpose (hP x)) i) j
    exact (apply_sum_smul_sum_smul _ _ _ _ _ _).trans h1

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {g' : (x : N) → LinearMap.BilinForm ℝ (TangentSpace I' x)} {f : N → M} {x : N}

/-- **The derivative is a rotation** if it keeps the forms and the orientation. -/
theorem IsOrthonormal.derivMatrix_mem (hT' : T'.IsOrthonormal g') (hT : T.IsOrthonormal g)
    (h : ∀ u v : TangentSpace I' x, g (f x) (mfderiv I' I f x u) (mfderiv I' I f x v) = g' x u v)
    (hd : 0 < (T'.derivMatrix T f x).det) :
    T'.derivMatrix T f x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have h1 : T'.derivMatrix T f x * (T'.derivMatrix T f x)ᵀ = 1 := by
    ext i l
    have h2 := apply_sum_smul_sum_smul (g (f x)) (fun i => T.frame i (f x))
      (T'.derivMatrix T f x) (T'.derivMatrix T f x) i l
    rw [← mfderiv_frame_eq_sum, ← mfderiv_frame_eq_sum, h, hT' x, show Matrix.of (fun i l =>
      g (f x) (T.frame i (f x)) (T.frame l (f x))) = 1 from Matrix.ext (hT (f x)), mul_one] at h2
    exact h2.symm
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ ℝ).2 h1, ?_⟩
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
  exact (mul_self_eq_one_iff.1 h3).resolve_right fun h4 => by linarith

end MetricFrame

end FurtherProofs.InstantonKnot
