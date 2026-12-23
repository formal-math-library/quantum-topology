/-
The identity of Jacobi for the structure functions of a frame and the identity of Bianchi for the
curvature of a connection on a framed manifold.
-/
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# The Bianchi identity in a frame

## Main results

* `FurtherProofs.PropertyP.sum_structureFunction_mul`: the identity of Jacobi for the fields of
  a frame.
* `FurtherProofs.PropertyP.bianchi`: the covariant exterior derivative of the curvature is zero.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Antisymmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- The structure functions are antisymmetric. -/
theorem structureFunction_neg (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) :
    structureFunction he j i k x = -structureFunction he i j k x := by
  unfold structureFunction
  rw [VectorField.mlieBracket_swap_apply, map_neg]

/-- The curvature is antisymmetric. -/
theorem curvature_neg [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) (A : ι → M → ℍ[ℝ]) (i j : ι)
    (x : M) : curvature he A j i x = -curvature he A i j x := by
  simp only [curvature, extDeriv, structureFunction_neg he i j, neg_smul, Finset.sum_neg_distrib,
    Ring.lie_def]
  abel

/-- The zero form is flat. -/
theorem curvature_zero [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ) (i j : ι) (x : M) :
    curvature he 0 i j x = 0 := by
  have h : ∀ k, frameDeriv e k (0 : M → ℍ[ℝ]) x = 0 := fun k =>
    DFunLike.congr_fun (mfderiv_const (c := (0 : ℍ[ℝ]))) (e k x)
  simp [curvature, extDeriv, Ring.lie_def, h]

end Antisymmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The derivatives of the curvature along the frame. -/
theorem frameDeriv_curvature (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i j k : ι) (x : M) :
    frameDeriv e i (curvature he A j k) x =
      frameDeriv e i (frameDeriv e j (A k)) x - frameDeriv e i (frameDeriv e k (A j)) x -
        ∑ l, (structureFunction he j k l x • frameDeriv e i (A l) x +
          frameDeriv e i (structureFunction he j k l) x • A l x) +
        (⁅frameDeriv e i (A j) x, A k x⁆ + ⁅A j x, frameDeriv e i (A k) x⁆) := by
  have hd : ∀ k y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) y := fun k y =>
    (hA k y).mdifferentiableAt (by simp)
  have hdd : ∀ j k y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (frameDeriv e j (A k)) y := fun j k y =>
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn j)) (hA k) y).mdifferentiableAt
      (by simp)
  have hc : ∀ l, MDifferentiableAt I 𝓘(ℝ) (structureFunction he j k l) x := fun l =>
    (contMDiff_structureFunction he j k l x).mdifferentiableAt (by simp)
  have hcA : ∀ l, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
      (fun y => structureFunction he j k l y • A l y) x := fun l => (hc l).smul (hd l x)
  have hsum : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
      (fun y => ∑ l, structureFunction he j k l y • A l y) x :=
    (ContMDiff.sum fun l _ => (contMDiff_structureFunction he j k l).smul (hA l)).mdifferentiableAt
      (by simp)
  have hm : ∀ a b, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => A a y * A b y) x := fun a b =>
    ((hd a x).hasMFDerivAt.mul' (hd b x).hasMFDerivAt).mdifferentiableAt
  have h := ((((hdd j k x).hasMFDerivAt.sub (hdd k j x).hasMFDerivAt).sub
    hsum.hasMFDerivAt).add ((hm j k).hasMFDerivAt.sub (hm k j).hasMFDerivAt)).mfderiv
  have h' : frameDeriv e i (curvature he A j k) x =
      frameDeriv e i (frameDeriv e j (A k)) x - frameDeriv e i (frameDeriv e k (A j)) x -
        frameDeriv e i (fun y => ∑ l, structureFunction he j k l y • A l y) x +
        (frameDeriv e i (fun y => A j y * A k y) x - frameDeriv e i (fun y => A k y * A j y) x) :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x)) h
  have h1 := frameDeriv_finsetSum e i Finset.univ fun l _ => hcA l
  have h2 := frameDeriv_fun_mul e i (hd j x) (hd k x)
  have h3 := frameDeriv_fun_mul e i (hd k x) (hd j x)
  simp only [frameDeriv_fun_smul e i (hc _) (hd _ x)] at h1
  rw [h', h1, h2, h3, Ring.lie_def, Ring.lie_def]
  abel

/-- **The identity of Jacobi** for the fields of a frame. -/
theorem sum_structureFunction_mul (he : IsLocalFrameOn I E ∞ e univ) (i j k m : ι) (x : M) :
    frameDeriv e i (structureFunction he j k m) x + frameDeriv e j (structureFunction he k i m) x +
        frameDeriv e k (structureFunction he i j m) x =
      ∑ l, (structureFunction he j k l x * structureFunction he l i m x +
        structureFunction he k i l x * structureFunction he l j m x +
        structureFunction he i j l x * structureFunction he l k m x) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h3 : minSmoothness ℝ 3 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le h3
  have hE : ∀ l, ContMDiffAt I I.tangent ∞ (fun y => (⟨y, e l y⟩ : TangentBundle I M)) x :=
    fun l => (he.contMDiffOn l).contMDiffAt Filter.univ_mem
  have key : ∀ i j k, he.coeff m x (VectorField.mlieBracket I (e i)
      (VectorField.mlieBracket I (e j) (e k)) x) =
      frameDeriv e i (structureFunction he j k m) x -
        ∑ l, structureFunction he j k l x * structureFunction he l i m x := by
    intro i j k
    have h1 : VectorField.mlieBracket I (e j) (e k) =
        fun y => ∑ l, structureFunction he j k l y • e l y :=
      funext fun y => he.coeff_sum_eq (VectorField.mlieBracket I (e j) (e k)) (mem_univ y)
    rw [h1, mlieBracket_sum_fun_smul_right Finset.univ (e i)
      (fun l => (contMDiff_structureFunction he j k l x).mdifferentiableAt (by simp))
      (fun l => (hE l).mdifferentiableAt (by simp)), map_sum]
    have hc : ∀ l, he.coeff m x (e l x) = if l = m then 1 else 0 := fun l => by
      rw [he.coeff_apply_of_mem (mem_univ x) (e l) m, ← he.toBasisAt_coe (mem_univ x) l,
        Module.Basis.repr_self, Finsupp.single_apply]
    simp only [map_add, map_smul, hc, smul_eq_mul, Finset.sum_add_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun l _ => ?_)
    rw [structureFunction_neg he i l m x, mul_neg, neg_neg]
    rfl
  have h := congrArg (he.coeff m x) (VectorField.leibniz_identity_mlieBracket_apply
    ((hE i).of_le h2) ((hE j).of_le h2) ((hE k).of_le h2))
  rw [map_add, VectorField.mlieBracket_swap_apply (V := VectorField.mlieBracket I (e i) (e j)),
    map_neg, key, key, key] at h
  have hs : frameDeriv e j (structureFunction he i k m) x =
      -frameDeriv e j (structureFunction he k i m) x := by
    rw [show structureFunction he i k m = fun y => -structureFunction he k i m y from
      funext fun y => structureFunction_neg he k i m y]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e j x))
      (mfderiv_neg (I := I) (f := structureFunction he k i m) (x := x))
  simp only [hs, structureFunction_neg he k i, neg_mul, Finset.sum_neg_distrib] at h
  simp only [Finset.sum_add_distrib]
  linear_combination h

variable [BoundarylessManifold I M]

/-- **The identity of Bianchi**: the covariant exterior derivative of the curvature is zero. -/
theorem bianchi (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i j k : ι) (x : M) :
    frameDeriv e i (curvature he A j k) x + frameDeriv e j (curvature he A k i) x +
        frameDeriv e k (curvature he A i j) x + ⁅A i x, curvature he A j k x⁆ +
        ⁅A j x, curvature he A k i x⁆ + ⁅A k x, curvature he A i j x⁆ =
      ∑ l, (structureFunction he i j l x • curvature he A l k x +
        structureFunction he j k l x • curvature he A l i x +
        structureFunction he k i l x • curvature he A l j x) := by
  have hJ : ∑ m, (frameDeriv e i (structureFunction he j k m) x +
      frameDeriv e j (structureFunction he k i m) x +
      frameDeriv e k (structureFunction he i j m) x) • A m x =
      ∑ l, (structureFunction he j k l x • ∑ m, structureFunction he l i m x • A m x +
        structureFunction he k i l x • ∑ m, structureFunction he l j m x • A m x +
        structureFunction he i j l x • ∑ m, structureFunction he l k m x • A m x) := by
    simp only [sum_structureFunction_mul, Finset.sum_smul, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul]
    congr 1
    · congr 1 <;> exact Finset.sum_comm
    · exact Finset.sum_comm
  have h1 := frameDeriv_frameDeriv_sub he i j (hA k) x
  have h2 := frameDeriv_frameDeriv_sub he j k (hA i) x
  have h3 := frameDeriv_frameDeriv_sub he k i (hA j) x
  rw [frameDeriv_curvature he hA, frameDeriv_curvature he hA, frameDeriv_curvature he hA]
  simp only [curvature, extDeriv, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, add_smul] at hJ h1 h2 h3 ⊢
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, smul_sub, Finset.sum_sub_distrib, mul_assoc]
  linear_combination (norm := abel) h1 + h2 + h3 - hJ

end FurtherProofs.PropertyP
