import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentFrames
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Linear maps of tangent spaces as matrices

A solid framing takes the tangent spaces of a family of manifolds with walls injectively to `ℝ³`, so
a linear map of a tangent space is a matrix there.  It is unique if it takes the vectors orthogonal
to the image of the tangent space to zero, and it depends continuously on the map.

## Main definitions

* `HigherFusion.FramedFamily.IsTangentMatrix W w ν M`: the matrix `M` is the map `ν` of the tangent
  space at `w`.

## Main results

* `HigherFusion.FramedFamily.IsManifold.existsUnique_isTangentMatrix`
* `HigherFusion.FramedFamily.IsManifold.continuousOn_tangentMatrix`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

variable {A E M N : Matrix (Fin 3) (Fin 3) ℝ}

/-- The scalar products of the columns of a matrix that is injective on the image of a projection,
together with the complementary projection, are an invertible matrix. -/
theorem det_transpose_mul_self_add_ne_zero (hE : Eᵀ = E) (hE' : E * E = E)
    (hA : ∀ v, A *ᵥ v = 0 → E *ᵥ v = 0) : (Aᵀ * A + (1 - E)).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hq (B : Matrix (Fin 3) (Fin 3) ℝ) : v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h0 (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hE'' : (1 - E)ᵀ * (1 - E) = 1 - E := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hE, mul_sub, sub_mul, sub_mul, hE']
    simp
  have h1 : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) + ((1 - E) *ᵥ v) ⬝ᵥ ((1 - E) *ᵥ v) = 0 := by
    rw [← hq, ← hq, ← dotProduct_add, ← Matrix.add_mulVec, hE'', h, dotProduct_zero]
  have h3 : A *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by linarith [h0 (A *ᵥ v), h0 ((1 - E) *ᵥ v)])
  have h4 : (1 - E) *ᵥ v = 0 :=
    dotProduct_self_eq_zero.1 (by linarith [h0 (A *ᵥ v), h0 ((1 - E) *ᵥ v)])
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hA v h3, sub_zero] at h4
  exact hv h4

/-- There is exactly one matrix that takes the columns of `A` to those of `N` and the vectors
orthogonal to the former to zero. -/
theorem mul_eq_and_mulVec_eq_zero_iff (hE : Eᵀ = E) (hE' : E * E = E) (hAE : A * E = A)
    (hNE : N * E = N) (hA : ∀ v, A *ᵥ v = 0 → E *ᵥ v = 0) :
    (M * A = N ∧ ∀ u, Aᵀ *ᵥ u = 0 → M *ᵥ u = 0) ↔ M = N * (Aᵀ * A + (1 - E))⁻¹ * Aᵀ := by
  have hG := (det_transpose_mul_self_add_ne_zero hE hE' hA).isUnit
  set G := Aᵀ * A + (1 - E) with hGd
  have hEA : (1 - E) * Aᵀ = 0 := by
    rw [← hE, ← Matrix.transpose_one, ← Matrix.transpose_sub, ← Matrix.transpose_mul, mul_sub, hAE,
      mul_one, sub_self, Matrix.transpose_zero]
  have hEE : (1 - E) * (1 - E) = 1 - E := by
    rw [mul_sub, sub_mul, sub_mul, hE']
    simp
  have h1 : (1 - E) * G⁻¹ = 1 - E := by
    have h : (1 - E) * G = 1 - E := by rw [hGd, mul_add, ← mul_assoc, hEA, zero_mul, zero_add, hEE]
    nth_rw 1 [← h]
    exact Matrix.mul_nonsing_inv_cancel_right _ _ hG
  have h2 : G⁻¹ * (1 - E) = 1 - E := by
    have h : G * (1 - E) = 1 - E := by
      rw [hGd, add_mul, mul_assoc, mul_sub, hAE, mul_one, sub_self, mul_zero, zero_add, hEE]
    nth_rw 1 [← h]
    exact Matrix.nonsing_inv_mul_cancel_left _ _ hG
  have h3 : Aᵀ * A = G - (1 - E) := by rw [hGd, add_sub_cancel_right]
  constructor
  · rintro ⟨hM, hM0⟩
    have h4 : M * (1 - A * G⁻¹ * Aᵀ) = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
      rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
      refine (hM0 _ ?_).trans (by simp)
      rw [Matrix.mulVec_mulVec, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, h3, sub_mul,
        Matrix.mul_nonsing_inv _ hG, h1, sub_mul, hEA, one_mul, sub_zero, sub_self,
        Matrix.zero_mulVec]
    rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc, ← mul_assoc, hM] at h4
    exact h4
  · rintro rfl
    refine ⟨?_, fun u hu => by rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]⟩
    rw [mul_assoc, h3, mul_assoc, mul_sub, Matrix.nonsing_inv_mul _ hG, h2, sub_sub_cancel, hNE]

namespace FramedFamily

variable {Q : ParameterSpace} {W : FramedFamily Q} {B : Set Q.Point} {w : Q.Points W.dim}
  {ν ν' : (Fin W.dim → ℝ) → Fin 3 → ℝ}

/-- The matrix `M` takes the images under the solid framing of the vectors tangent at `w` to their
images under `ν`, and the vectors orthogonal to these images to zero. -/
structure IsTangentMatrix (W : FramedFamily Q) (w : Q.Points W.dim)
    (ν : (Fin W.dim → ℝ) → Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  mulVec_frame : ∀ v ∈ W.tangent w, M *ᵥ (W.frame w *ᵥ v) = ν v
  mulVec_eq_zero : ∀ u, (∀ v ∈ W.tangent w, u ⬝ᵥ (W.frame w *ᵥ v) = 0) → M *ᵥ u = 0

/-- Near every point the tangent spaces are the images of continuous matrices. -/
theorem IsManifold.exists_tangentColumns (hW : W.IsManifold B) (hw : w ∈ W.space) :
    ∃ (E : Matrix (Fin 3) (Fin 3) ℝ) (T : Q.Points W.dim → Matrix (Fin W.dim) (Fin 3) ℝ),
      Eᵀ = E ∧ E * E = E ∧ ContinuousAt T w ∧ ∀ᶠ z in 𝓝[W.space] w, T z * E = T z ∧
        (∀ v, W.frame z *ᵥ (T z *ᵥ v) = 0 → E *ᵥ v = 0) ∧ W.tangent z = range (T z *ᵥ ·) := by
  classical
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w hw
  let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun k => if m.1 = {0} ∧ k = 2 then 0 else 1
  let K : Q.Points W.dim → (Fin 3 → ℝ) →L[ℝ] (Fin W.dim → ℝ) := fun w =>
    (fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2)).comp (.inl ℝ _ _)
  have hE : E * E = E := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    split_ifs <;> simp
  have hEv : range (E *ᵥ ·) = {v | m.1 = {0} → v 2 = 0} := by
    ext v
    constructor
    · rintro ⟨v, rfl⟩ hm
      simp [E, Matrix.mulVec_diagonal, hm]
    · refine fun hv => ⟨v, funext fun k => ?_⟩
      simp only [E, Matrix.mulVec_diagonal]
      split_ifs with hk
      · rw [hk.2, hv hk.1, zero_mul]
      · rw [one_mul]
  refine ⟨E, fun z => LinearMap.toMatrix' (K z).toLinearMap * E, Matrix.diagonal_transpose _, hE,
    ?_, ?_⟩
  · have hK : ContinuousAt K w := (ContinuousAt.comp
      (f := fun w : Q.Points W.dim => (φ (Q.toVec w), Q.vec w.2))
        (h.contDiffAt_symm.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
          h.continuousAt).clm_comp continuousAt_const
    have hc : Continuous fun L : (Fin 3 → ℝ) →L[ℝ] (Fin W.dim → ℝ) =>
        LinearMap.toMatrix' L.toLinearMap * E := by
      refine Continuous.matrix_mul (continuous_matrix fun i j => ?_) continuous_const
      simp only [LinearMap.toMatrix'_apply]
      exact (continuous_apply i).comp' (continuous_id.clm_apply continuous_const)
    exact hc.continuousAt.comp' hK
  · filter_upwards [h.tangent_eq, eventually_mem_nhdsWithin] with z ⟨hK, ht⟩ hz
    have hT (v : Fin 3 → ℝ) : (LinearMap.toMatrix' (K z).toLinearMap * E) *ᵥ v = K z (E *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      rfl
    have ht' : W.tangent z = range ((LinearMap.toMatrix' (K z).toLinearMap * E) *ᵥ ·) := by
      rw [ht, ← hEv, ← range_comp]
      exact congrArg range (funext fun v => (hT v).symm)
    refine ⟨by rw [Matrix.mul_assoc, hE], fun v hv => ?_, ht'⟩
    have h0 := hW.injOn z hz (ht'.ge ⟨v, rfl⟩) (ht'.ge ⟨0, rfl⟩) (hv.trans (by simp))
    exact hK (((hT v).symm.trans h0).trans (by simp) : K z (E *ᵥ v) = K z 0)

/-- The matrix of a map of a tangent space in terms of columns. -/
theorem isTangentMatrix_iff {T : Matrix (Fin W.dim) (Fin 3) ℝ} {M N : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : W.tangent w = range (T *ᵥ ·)) (hN : ∀ v, ν (T *ᵥ v) = N *ᵥ v) :
    W.IsTangentMatrix w ν M ↔ M * (W.frame w * T) = N ∧
      ∀ u, (W.frame w * T)ᵀ *ᵥ u = 0 → M *ᵥ u = 0 := by
  have h (u : Fin 3 → ℝ) :
      (∀ v ∈ W.tangent w, u ⬝ᵥ (W.frame w *ᵥ v) = 0) ↔ (W.frame w * T)ᵀ *ᵥ u = 0 := by
    rw [hT, forall_mem_range, Matrix.mulVec_transpose, ← dotProduct_eq_zero_iff]
    simp only [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  refine ⟨fun hM => ⟨Matrix.mulVec_injective (funext fun v => ?_), fun u hu =>
    hM.mulVec_eq_zero u ((h u).2 hu)⟩, fun hM => ⟨fun v hv => ?_, fun u hu => hM.2 u ((h u).1 hu)⟩⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM.mulVec_frame _ (hT.ge ⟨v, rfl⟩), hN]
  · obtain ⟨v, rfl⟩ := hT.le hv
    rw [hN, ← hM.1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Linear maps of tangent spaces have exactly one matrix, which the columns determine. -/
theorem IsManifold.exists_isTangentMatrix_iff (hW : W.IsManifold B) (hw : w ∈ W.space) :
    ∃ (E : Matrix (Fin 3) (Fin 3) ℝ) (T : Q.Points W.dim → Matrix (Fin W.dim) (Fin 3) ℝ),
      Eᵀ = E ∧ ContinuousAt T w ∧ ∀ᶠ z in 𝓝[W.space] w, (∀ v, T z *ᵥ v ∈ W.tangent z) ∧
        ((W.frame z * T z)ᵀ * (W.frame z * T z) + (1 - E)).det ≠ 0 ∧
          ∀ (ν : (Fin W.dim → ℝ) → Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin W.dim) ℝ),
            (∀ v ∈ W.tangent z, ν v = V *ᵥ v) → ∀ M, W.IsTangentMatrix z ν M ↔
              M = V * T z * ((W.frame z * T z)ᵀ * (W.frame z * T z) + (1 - E))⁻¹ *
                (W.frame z * T z)ᵀ := by
  obtain ⟨E, T, hE, hE', hT, h⟩ := hW.exists_tangentColumns hw
  refine ⟨E, T, hE, hT, ?_⟩
  filter_upwards [h] with z ⟨hTE, hi, ht⟩
  have hi' : ∀ v, (W.frame z * T z) *ᵥ v = 0 → E *ᵥ v = 0 := fun v hv =>
    hi v ((Matrix.mulVec_mulVec ..).trans hv)
  refine ⟨fun v => ht.ge ⟨v, rfl⟩, det_transpose_mul_self_add_ne_zero hE hE' hi',
    fun ν V hν M => ?_⟩
  rw [isTangentMatrix_iff ht fun v => (hν _ (ht.ge ⟨v, rfl⟩)).trans (Matrix.mulVec_mulVec ..)]
  exact mul_eq_and_mulVec_eq_zero_iff hE hE' (by rw [Matrix.mul_assoc, hTE])
    (by rw [Matrix.mul_assoc, hTE]) hi'

/-- **Linear maps of tangent spaces have exactly one matrix.** -/
theorem IsManifold.existsUnique_isTangentMatrix (hW : W.IsManifold B) (hw : w ∈ W.space)
    {V : Matrix (Fin 3) (Fin W.dim) ℝ} (hν : ∀ v ∈ W.tangent w, ν v = V *ᵥ v) :
    ∃! M, W.IsTangentMatrix w ν M := by
  obtain ⟨E, T, -, -, h⟩ := hW.exists_isTangentMatrix_iff hw
  have h := (h.self_of_nhdsWithin hw).2.2 ν V hν
  exact ⟨_, (h _).2 rfl, fun M hM => (h M).1 hM⟩

/-- **The matrices of linear maps of tangent spaces depend continuously on the maps.** -/
theorem IsManifold.continuousOn_tangentMatrix (hW : W.IsManifold B) {S : Set (Q.Points W.dim)}
    (hS : S ⊆ W.space) {ν : Q.Points W.dim × (Fin W.dim → ℝ) → Fin 3 → ℝ}
    (hν : ContinuousOn ν {x | x.1 ∈ S ∧ x.2 ∈ W.tangent x.1})
    (hl : ∀ w ∈ S, ∃ V : Matrix (Fin 3) (Fin W.dim) ℝ, ∀ v ∈ W.tangent w, ν (w, v) = V *ᵥ v)
    {M : Q.Points W.dim → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ w ∈ S, W.IsTangentMatrix w (fun v => ν (w, v)) (M w)) : ContinuousOn M S := by
  intro w₀ hw₀
  obtain ⟨E, T, -, hT, h⟩ := hW.exists_isTangentMatrix_iff (hS hw₀)
  have h := h.filter_mono (nhdsWithin_mono w₀ hS)
  have h₀ := h.self_of_nhdsWithin hw₀
  choose! V hV using hl
  have hTS : ContinuousWithinAt T S w₀ := hT.continuousWithinAt
  have hmul {l m n : ℕ} : Continuous fun z : Matrix (Fin l) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ =>
      z.1 * z.2 := continuous_fst.matrix_mul continuous_snd
  have hA : ContinuousWithinAt (fun z => W.frame z * T z) S w₀ :=
    hmul.continuousAt.comp_continuousWithinAt
      (((hW.continuousOn.mono hS) w₀ hw₀).prodMk hTS)
  have hN : ContinuousWithinAt (fun z => V z * T z) S w₀ := by
    refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun k => ?_
    have hk : Tendsto (fun z => (z, T z *ᵥ Pi.single k 1)) (𝓝[S] w₀)
        (𝓝[{x | x.1 ∈ S ∧ x.2 ∈ W.tangent x.1}] (w₀, T w₀ *ᵥ Pi.single k 1)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨continuousWithinAt_id.prodMk ?_, ?_⟩
      · exact (continuous_id.matrix_mulVec
          continuous_const).continuousAt.comp_continuousWithinAt hTS
      · filter_upwards [h, eventually_mem_nhdsWithin] with z hz hzS
        exact ⟨hzS, hz.1 _⟩
    have h1 := ((continuous_apply i).tendsto _).comp ((hν _ ⟨hw₀, h₀.1 _⟩).tendsto.comp hk)
    have e : ∀ z ∈ S, (∀ v, T z *ᵥ v ∈ W.tangent z) →
        ν (z, T z *ᵥ Pi.single k 1) i = (V z * T z) i k := fun z hz ht => by
      rw [hV z hz _ (ht _), Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      rfl
    refine (ContinuousWithinAt.congr_of_eventuallyEq (f := fun z => ν (z, T z *ᵥ Pi.single k 1) i)
      h1 ?_ (e w₀ hw₀ h₀.1).symm)
    filter_upwards [h, eventually_mem_nhdsWithin] with z hz hzS
    exact (e z hzS hz.1).symm
  have hAt : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => Aᵀ := continuous_id.matrix_transpose
  have hG : ContinuousWithinAt (fun z => ((W.frame z * T z)ᵀ * (W.frame z * T z) + (1 - E))⁻¹)
      S w₀ := by
    have h1 : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => Aᵀ * A + (1 - E) :=
      (hAt.matrix_mul continuous_id).add continuous_const
    refine ContinuousAt.comp_continuousWithinAt (g := Inv.inv) (continuousAt_matrix_inv _ ?_)
      (h1.continuousAt.comp_continuousWithinAt hA)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h₀.2.1
  have hM' : ContinuousWithinAt (fun z => V z * T z *
      ((W.frame z * T z)ᵀ * (W.frame z * T z) + (1 - E))⁻¹ * (W.frame z * T z)ᵀ) S w₀ :=
    hmul.continuousAt.comp_continuousWithinAt ((hmul.continuousAt.comp_continuousWithinAt
      (hN.prodMk hG)).prodMk (hAt.continuousAt.comp_continuousWithinAt hA))
  refine hM'.congr_of_eventuallyEq ?_ ((h₀.2.2 _ _ (hV w₀ hw₀) _).1 (hM w₀ hw₀))
  filter_upwards [h, eventually_mem_nhdsWithin] with z hz hzS
  exact (hz.2.2 _ _ (hV z hzS) _).1 (hM z hzS)

/-- There is at most one matrix. -/
theorem IsManifold.isTangentMatrix_unique (hW : W.IsManifold B) (hw : w ∈ W.space)
    {M M' : Matrix (Fin 3) (Fin 3) ℝ} (hM : W.IsTangentMatrix w ν M)
    (hM' : W.IsTangentMatrix w ν M') : M = M' :=
  (hW.existsUnique_isTangentMatrix hw (V := M * W.frame w) fun v hv =>
    (hM.mulVec_frame v hv).symm.trans (Matrix.mulVec_mulVec ..)).unique hM hM'

variable (W w ν) in
/-- The matrix of the map `ν` of the tangent space at `w`. -/
def tangentMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Classical.epsilon (W.IsTangentMatrix w ν)

/-- The matrix of a linear map of a tangent space. -/
theorem IsManifold.isTangentMatrix (hW : W.IsManifold B) (hw : w ∈ W.space)
    {V : Matrix (Fin 3) (Fin W.dim) ℝ} (hν : ∀ v ∈ W.tangent w, ν v = V *ᵥ v) :
    W.IsTangentMatrix w ν (W.tangentMatrix w ν) :=
  Classical.epsilon_spec (hW.existsUnique_isTangentMatrix hw hν).exists

/-- Only the values on tangent vectors matter. -/
theorem IsTangentMatrix.congr {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : W.IsTangentMatrix w ν M)
    (e : ∀ v ∈ W.tangent w, ν v = ν' v) : W.IsTangentMatrix w ν' M :=
  ⟨fun v hv => (hM.mulVec_frame v hv).trans (e v hv), hM.mulVec_eq_zero⟩

/-- The matrices of composites. -/
theorem IsTangentMatrix.mul_left {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : W.IsTangentMatrix w ν M)
    (N : Matrix (Fin 3) (Fin 3) ℝ) : W.IsTangentMatrix w (fun v => N *ᵥ ν v) (N * M) where
  mulVec_frame v hv := by rw [← Matrix.mulVec_mulVec, hM.mulVec_frame v hv]
  mulVec_eq_zero u hu := by rw [← Matrix.mulVec_mulVec, hM.mulVec_eq_zero u hu, Matrix.mulVec_zero]

/-- The matrix of the solid framing itself is the orthogonal projection to the image of the tangent
space. -/
theorem IsManifold.transpose_eq_self (hW : W.IsManifold B) (hw : w ∈ W.space)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : W.IsTangentMatrix w (W.frame w *ᵥ ·) M) :
    Mᵀ = M ∧ ∀ u, ∃ v ∈ W.tangent w, M *ᵥ u = W.frame w *ᵥ v := by
  obtain ⟨E, T, hE, -, h⟩ := hW.exists_isTangentMatrix_iff hw
  obtain ⟨ht, -, h⟩ := h.self_of_nhdsWithin hw
  have hM := (h _ (W.frame w) (fun _ _ => rfl) M).1 hM
  refine ⟨?_, fun u => ⟨_, ht (((W.frame w * T w)ᵀ * (W.frame w * T w) + (1 - E))⁻¹ *ᵥ
    ((W.frame w * T w)ᵀ *ᵥ u)), ?_⟩⟩
  · rw [hM]
    generalize W.frame w * T w = A
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_one, hE, mul_assoc]
  · rw [hM]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

end FramedFamily

end HigherFusion

end
