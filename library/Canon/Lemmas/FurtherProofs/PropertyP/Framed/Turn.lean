/-
Forms on a framed four-manifold in a second frame of the same metric.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Rotation

/-!
# Turning the frame

Two frames `e` and `f` of a four-manifold with `f i = ∑ j, R i j • e j`, where `R` is a rotation at
each point, belong to the same metric and orientation.

## Main definitions

* `FurtherProofs.PropertyP.formIn he f a`: the components in `f` of the one-form with the
  components `a` in `e`.

## Main results

* `FurtherProofs.PropertyP.extDeriv_formIn`, `FurtherProofs.PropertyP.curvature_formIn`,
  `FurtherProofs.PropertyP.covExtDeriv_formIn`: derivatives of forms.
* `FurtherProofs.PropertyP.covDivergence_formIn`: the divergence.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x}

/-- The components in the frame `f` of the one-form with the components `a` in the frame `e`. -/
def formIn (he : IsLocalFrameOn I E ∞ e univ) (f : Fin 4 → (x : M) → TangentSpace I x)
    (a : Fin 4 → M → ℍ[ℝ]) (i : Fin 4) (x : M) : ℍ[ℝ] :=
  ∑ j, frameMatrix he f x i j • a j x

variable {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ}
  {A a : Fin 4 → M → ℍ[ℝ]} {x : M}

omit [CompleteSpace E] in
/-- The matrix of the second frame from its fields. -/
theorem frameMatrix_eq {ι : Type*} [Fintype ι] {e f : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {R : Matrix ι ι ℝ}
    (hR : ∀ i, f i x = ∑ j, R i j • e j x) : frameMatrix he f x = R := by
  ext i j
  rw [frameMatrix, Matrix.of_apply, hR]
  exact he.coeff_sum_smul (mem_univ x) (R i) j

omit [CompleteSpace E] in
/-- **Gauge transforms in the second frame.** -/
theorem gaugeTransform_formIn (he : IsLocalFrameOn I E ∞ e univ)
    (f : Fin 4 → (x : M) → TangentSpace I x) (u : M → ℍ[ℝ]) (A : Fin 4 → M → ℍ[ℝ]) :
    gaugeTransform f u (formIn he f A) = formIn he f (gaugeTransform e u A) := by
  funext i x
  simp only [gaugeTransform, formIn, frameDeriv_eq_sum_frameMatrix_smul he f i u, smul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

omit [CompleteSpace E] in
/-- The derivatives of the components. -/
theorem frameDeriv_formIn (hf : IsLocalFrameOn I E ∞ f univ)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) (i j : Fin 4) :
    frameDeriv f i (formIn he f a j) x =
      ∑ l, (frameMatrix he f x j l • ∑ k, frameMatrix he f x i k • frameDeriv e k (a l) x +
        frameDeriv f i (fun y => frameMatrix he f y j l) x • a l x) := by
  have hR (l) : MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix he f y j l) x :=
    (contMDiff_frameMatrix he hf j l x).mdifferentiableAt (by simp)
  refine (frameDeriv_finsetSum f i Finset.univ fun l _ => (hR l).smul (ha l)).trans ?_
  refine Finset.sum_congr rfl fun l _ => (frameDeriv_fun_smul f i (hR l) (ha l)).trans ?_
  rw [frameDeriv_eq_sum_frameMatrix_smul he f i (a l)]

/-- **The exterior derivative in the second frame.** -/
theorem extDeriv_formIn (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) (i j : Fin 4) :
    extDeriv hf (formIn he f a) i j x =
      rotated (frameMatrix he f x) (fun k l => extDeriv he a k l x) i j := by
  have h1 : ∑ m, structureFunction hf i j m x • formIn he f a m x =
      ∑ n, (∑ m, structureFunction hf i j m x * frameMatrix he f x m n) • a n x := by
    simp only [formIn, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  simp only [sum_structureFunction_mul_frameMatrix he hf i j] at h1
  rw [extDeriv, frameDeriv_formIn hf ha, frameDeriv_formIn hf ha, h1]
  generalize frameMatrix he f x = R
  have h2 (i j) : ∑ l, R j l • ∑ k, R i k • frameDeriv e k (a l) x =
      ∑ k, ∑ l, (R i k * R j l) • frameDeriv e k (a l) x := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  have h3 : ∑ k, ∑ l, (R j k * R i l) • frameDeriv e k (a l) x =
      ∑ k, ∑ l, (R i k * R j l) • frameDeriv e l (a k) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  have h4 : ∑ n, (∑ k, ∑ l, R i k * R j l * structureFunction he k l n x) • a n x =
      ∑ k, ∑ l, (R i k * R j l) • ∑ n, structureFunction he k l n x • a n x := by
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h2, h2, h3, h4, rotated]
  simp only [extDeriv, smul_sub, Finset.sum_sub_distrib]
  abel

omit [CompleteSpace E] in
/-- The bracket of two one-forms in the second frame. -/
theorem lie_formIn (f : Fin 4 → (x : M) → TangentSpace I x) (A a : Fin 4 → M → ℍ[ℝ])
    (i j : Fin 4) (x : M) : ⁅formIn he f A i x, formIn he f a j x⁆ =
      rotated (frameMatrix he f x) (fun k l => ⁅A k x, a l x⁆) i j := by
  simp only [formIn, rotated, Ring.lie_def, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

/-- **The curvature in the second frame.** -/
theorem curvature_formIn (hA : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x) (i j : Fin 4) :
    curvature hf (formIn he f A) i j x =
      rotated (frameMatrix he f x) (fun k l => curvature he A k l x) i j := by
  rw [curvature, extDeriv_formIn hA, lie_formIn]
  simp only [rotated, curvature, smul_add, Finset.sum_add_distrib]

/-- **The covariant exterior derivative in the second frame.** -/
theorem covExtDeriv_formIn (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) (i j : Fin 4) :
    covExtDeriv hf (formIn he f A) (formIn he f a) i j x =
      rotated (frameMatrix he f x) (fun k l => covExtDeriv he A a k l x) i j := by
  have h : rotated (frameMatrix he f x) (fun k l => ⁅A k x, a l x⁆) j i =
      rotated (frameMatrix he f x) (fun k l => ⁅A l x, a k x⁆) i j := by
    rw [rotated, rotated, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]
  rw [covExtDeriv, extDeriv_formIn ha, lie_formIn, lie_formIn, h]
  simp only [rotated, covExtDeriv, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]

section Divergence

omit [CompleteSpace E] in
/-- The columns of the matrix are orthonormal. -/
theorem sum_frameMatrix_mul_frameMatrix
    (hR : frameMatrix he f x ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (k l : Fin 4) :
    ∑ i, frameMatrix he f x i k * frameMatrix he f x i l = if k = l then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hR) k) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

omit [CompleteSpace E] in
/-- The derivative of the relation between the columns. -/
theorem sum_frameMatrix_mul_frameDeriv (hf : IsLocalFrameOn I E ∞ f univ)
    (hR : ∀ x, frameMatrix he f x ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (g : Fin 4 → (x : M) → TangentSpace I x) (k m n : Fin 4) (x : M) :
    ∑ i, (frameMatrix he f x i m * frameDeriv g k (fun y => frameMatrix he f y i n) x +
      frameDeriv g k (fun y => frameMatrix he f y i m) x * frameMatrix he f x i n) = 0 := by
  have hd (i l) : MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix he f y i l) x :=
    (contMDiff_frameMatrix he hf i l x).mdifferentiableAt (by simp)
  have h1 : frameDeriv g k (fun y => ∑ i, frameMatrix he f y i m • frameMatrix he f y i n) x =
      0 := by
    simp only [smul_eq_mul, sum_frameMatrix_mul_frameMatrix (hR _)]
    rw [frameDeriv, mfderiv_const]
    rfl
  rw [← h1]
  refine ((frameDeriv_finsetSum g k Finset.univ fun i _ => (hd i m).smul (hd i n)).trans ?_).symm
  exact Finset.sum_congr rfl fun i _ => frameDeriv_fun_smul g k (hd i m) (hd i n)

omit [CompleteSpace E] in
/-- The trace of a bilinear expression in the second frame. -/
theorem sum_frameMatrix_smul_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hR : frameMatrix he f x ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (Y : Fin 4 → Fin 4 → V) :
    ∑ i, ∑ l, frameMatrix he f x i l • ∑ k, frameMatrix he f x i k • Y k l = ∑ l, Y l l := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_frameMatrix_mul_frameMatrix hR, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **The divergences of the fields of the second frame.** -/
theorem frameDivergence_eq_of_orthogonal
    (hR : ∀ x, frameMatrix he f x ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (i : Fin 4) (x : M) :
    frameDivergence hf i x = ∑ l, frameMatrix he f x i l * frameDivergence he l x +
      ∑ n, frameDeriv e n (fun y => frameMatrix he f y i n) x := by
  have hrow (m j : Fin 4) : ∑ n, frameMatrix he f x m n * frameMatrix he f x j n =
      if m = j then 1 else 0 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 (hR x)) m) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have h1 : frameDivergence hf i x = ∑ j, ∑ n, frameMatrix he f x j n *
      ∑ m, structureFunction hf j i m x * frameMatrix he f x m n := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 (m) : ∑ n, frameMatrix he f x j n *
        (structureFunction hf j i m x * frameMatrix he f x m n) =
        structureFunction hf j i m x * if m = j then 1 else 0 := by
      rw [← hrow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h3 := sum_frameMatrix_smul_sum_smul (hR x) fun k n =>
    ∑ l, frameMatrix he f x i l * structureFunction he k l n x
  have h4 := sum_frameMatrix_smul_sum_smul (hR x) fun k n =>
    frameDeriv e k (fun y => frameMatrix he f y i n) x
  have h5 : ∑ j, ∑ n, frameMatrix he f x j n *
      frameDeriv f i (fun y => frameMatrix he f y j n) x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    have h6 := sum_frameMatrix_mul_frameDeriv hf hR f i n n x
    simp only [mul_comm (frameDeriv f i _ x), ← two_mul, ← Finset.mul_sum] at h6
    exact (mul_eq_zero.1 h6).resolve_left two_ne_zero
  simp only [h1, sum_structureFunction_mul_frameMatrix he hf, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, h5, sub_zero, smul_eq_mul,
    frameDeriv_eq_sum_frameMatrix_smul he f _ (fun y => frameMatrix he f y i _)]
  simp only [smul_eq_mul] at h3 h4
  rw [h4, add_left_inj]
  simp only [frameDivergence, Finset.mul_sum] at h3 ⊢
  rw [Finset.sum_comm (γ := Fin 4) (s := Finset.univ) (t := Finset.univ)
    (f := fun l j => frameMatrix he f x i l * structureFunction he j l j x), ← h3]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- **The covariant divergence does not depend on the frame.** -/
theorem covDivergence_formIn
    (hR : ∀ x, frameMatrix he f x ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (ha : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a i) x) :
    covDivergence hf (formIn he f A) (formIn he f a) x = covDivergence he A a x := by
  have h1 := sum_frameMatrix_smul_sum_smul (hR x) fun k l => frameDeriv e k (a l) x
  have h2 : ∑ i, (∑ l, frameMatrix he f x i l * frameDivergence he l x) • formIn he f a i x =
      ∑ l, frameDivergence he l x • a l x := by
    rw [← sum_frameMatrix_smul_sum_smul (hR x) fun k l => frameDivergence he l x • a k x]
    simp only [formIn, Finset.sum_smul]
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  have h3 : ∑ i, ⁅formIn he f A i x, formIn he f a i x⁆ = ∑ l, ⁅A l x, a l x⁆ := by
    rw [← sum_frameMatrix_smul_sum_smul (hR x) fun k l => ⁅A k x, a l x⁆]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_formIn, rotated, Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  have h4 : ∑ i, ∑ l, frameDeriv f i (fun y => frameMatrix he f y i l) x • a l x +
      ∑ i, (∑ n, frameDeriv e n (fun y => frameMatrix he f y i n) x) • formIn he f a i x = 0 := by
    simp only [formIn, frameDeriv_eq_sum_frameMatrix_smul he f _ (fun y => frameMatrix he f y _ _),
      Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_smul]
    have h5 : ∑ i, (∑ k, frameMatrix he f x i k •
          frameDeriv e k (fun y => frameMatrix he f y i l) x +
        (∑ n, frameDeriv e n (fun y => frameMatrix he f y i n) x) * frameMatrix he f x i l) =
        0 := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun k _ => sum_frameMatrix_mul_frameDeriv hf hR e k k l x
    rw [h5, zero_smul]
  have h5 : ∀ u v w z : ℍ[ℝ], u + v = 0 → w + u + (z + v) = w + z := fun u v w z h => by
    rw [add_add_add_comm, h, add_zero]
  simp only [covDivergence, Finset.sum_add_distrib, frameDeriv_formIn hf ha, h1, h3,
    frameDivergence_eq_of_orthogonal hR, add_smul, h2, h5 _ _ _ _ h4]

end Divergence

end FurtherProofs.PropertyP
