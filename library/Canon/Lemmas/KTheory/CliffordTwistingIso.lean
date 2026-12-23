/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.CliffordTwisting
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Independence of the Clifford twisting of the Euclidean structure

Two Euclidean structures `q`, `q'` on one real vector bundle differ by a bundle isometry: in a
`q'`-orthonormal frame, the positive square root of the Gram matrix of `q`.  It is continuous in
the point, so the Clifford twistings of the two structures are isomorphic.

## Main results

* `KTheory.LinearAtlas.IsCompatible.nonempty_iso_cliffordTwisting`: compatible orthogonal atlases
  have isomorphic Clifford twistings.
-/

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace KTheory.LinearAtlas

variable {S : Type} [TopologicalSpace S] {P N : S → Type} [∀ s, AddCommGroup (P s)]
  [∀ s, Module ℝ (P s)] [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)]

/-- The matrix of a change of frames. -/
def changeMatrix (A A' : LinearAtlas P) (c : A.Chart) (c' : A'.Chart) (s : S) (hs : s ∈ A.dom c)
    (hs' : s ∈ A'.dom c') : Matrix (Fin (A'.rank c')) (Fin (A.rank c)) ℝ :=
  LinearMap.toMatrix' ((A'.frame c' s hs').symm.toLinearMap ∘ₗ (A.frame c s hs).toLinearMap)

theorem changeMatrix_mulVec {A A' : LinearAtlas P} {c : A.Chart} {c' : A'.Chart} {s : S}
    (hs : s ∈ A.dom c) (hs' : s ∈ A'.dom c') (v : Fin (A.rank c) → ℝ) :
    changeMatrix A A' c c' s hs hs' *ᵥ v = (A'.frame c' s hs').symm (A.frame c s hs v) := by
  rw [changeMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem changeMatrix_mul {A A' A'' : LinearAtlas P} {c : A.Chart} {c' : A'.Chart}
    {c'' : A''.Chart} {s : S} (hs : s ∈ A.dom c) (hs' : s ∈ A'.dom c') (hs'' : s ∈ A''.dom c'') :
    changeMatrix A' A'' c' c'' s hs' hs'' * changeMatrix A A' c c' s hs hs' =
      changeMatrix A A'' c c'' s hs hs'' := by
  rw [changeMatrix, changeMatrix, changeMatrix, ← LinearMap.toMatrix'_comp]
  refine congrArg _ (LinearMap.ext fun v => ?_)
  simp

theorem changeMatrix_self {A : LinearAtlas P} {c : A.Chart} {s : S} (hs : s ∈ A.dom c) :
    changeMatrix A A c c s hs hs = 1 := by
  rw [changeMatrix, ← LinearMap.toMatrix'_id]
  refine congrArg _ (LinearMap.ext fun v => ?_)
  simp

theorem dotProduct_self_eq_sum_sq {r : ℕ} (v : Fin r → ℝ) : v ⬝ᵥ v = ∑ i, v i ^ 2 := by
  simp [dotProduct, pow_two]

/-- The changes of frames of an orthogonal atlas are orthogonal matrices. -/
theorem IsOrthogonal.transpose_mul_changeMatrix {A : LinearAtlas P} (hA : A.IsOrthogonal)
    {c d : A.Chart} {s : S} (hs : s ∈ A.dom c) (hd : s ∈ A.dom d) :
    (changeMatrix A A c d s hs hd)ᵀ = changeMatrix A A d c s hd hs := by
  set O := changeMatrix A A c d s hs hd with hO
  have h1 : Oᵀ * O = 1 := by
    ext i j
    have key : ∀ v, (O *ᵥ v) ⬝ᵥ (O *ᵥ v) = v ⬝ᵥ v := fun v => by
      rw [dotProduct_self_eq_sum_sq, dotProduct_self_eq_sum_sq, hO, changeMatrix_mulVec]
      exact hA c d s hs hd v
    have h := key (Pi.single i 1 + Pi.single j 1)
    rw [Matrix.mulVec_add] at h
    simp only [add_dotProduct, dotProduct_add, key] at h
    have hij : (O *ᵥ Pi.single i 1) ⬝ᵥ (O *ᵥ Pi.single j 1) = if i = j then 1 else 0 := by
      rw [dotProduct_comm (O *ᵥ Pi.single j 1) (O *ᵥ Pi.single i 1)] at h
      rw [dotProduct_comm (Pi.single j (1 : ℝ)) (Pi.single i 1)] at h
      have : (Pi.single i (1 : ℝ) : Fin (A.rank c) → ℝ) ⬝ᵥ Pi.single j 1 =
          if i = j then 1 else 0 := by simp [Pi.single_apply, eq_comm]
      linarith
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using hij
  calc Oᵀ = Oᵀ * (O * changeMatrix A A d c s hd hs) := by
        rw [hO, changeMatrix_mul, changeMatrix_self, Matrix.mul_one]
    _ = changeMatrix A A d c s hd hs := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem IsCompatible.symm {A B : LinearAtlas P} (h : A.IsCompatible B) : B.IsCompatible A :=
  ⟨h.2, h.1⟩

theorem continuous_change_comp {A B C : LinearAtlas P}
    (h₁ : ∀ c c' v, Continuous fun s : ↥(A.dom c ∩ B.dom c') =>
      (B.frame c' s.1 s.2.2).symm (A.frame c s.1 s.2.1 v))
    (h₂ : ∀ c c' v, Continuous fun s : ↥(B.dom c ∩ C.dom c') =>
      (C.frame c' s.1 s.2.2).symm (B.frame c s.1 s.2.1 v))
    (c : A.Chart) (c' : C.Chart) (v : Fin (A.rank c) → ℝ) :
    Continuous fun s : ↥(A.dom c ∩ C.dom c') =>
      (C.frame c' s.1 s.2.2).symm (A.frame c s.1 s.2.1 v) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  set d := B.chartAt x.1
  set U : Set ↥(A.dom c ∩ C.dom c') := Subtype.val ⁻¹' B.dom d with hU
  have hUo : IsOpen U := (B.isOpen_dom d).preimage continuous_subtype_val
  refine ContinuousOn.continuousAt ?_ (hUo.mem_nhds (B.mem_dom_chartAt x.1))
  rw [continuousOn_iff_continuous_domRestrict]
  have hM : Continuous fun s : U =>
      changeMatrix B C d c' s.1.1 s.2 s.1.2.2 := by
    refine continuous_matrix fun i j => ?_
    have := (continuous_apply i).comp ((h₂ d c' (Pi.single j 1)).comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun s : U => ⟨s.2, s.1.2.2⟩))
    refine this.congr fun s => ?_
    simp [changeMatrix, LinearMap.toMatrix'_apply]
  refine (hM.matrix_mulVec ((h₁ c d v).comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      fun s : U => ⟨s.1.2.1, s.2⟩))).congr fun s => ?_
  simp [changeMatrix_mulVec]

theorem IsCompatible.trans {A B C : LinearAtlas P} (h : A.IsCompatible B)
    (h' : B.IsCompatible C) : A.IsCompatible C :=
  ⟨continuous_change_comp h.1 h'.1, continuous_change_comp h'.2 h.2⟩

variable {A A' : LinearAtlas P} (hA : A.IsOrthogonal) (hA' : A'.IsOrthogonal)

/-- The Gram matrix of the Euclidean structure of `A` in a frame of `A'`. -/
def gram (A A' : LinearAtlas P) (c' : A'.Chart) (s : S) (hs' : s ∈ A'.dom c') :
    Matrix (Fin (A'.rank c')) (Fin (A'.rank c')) ℝ :=
  (changeMatrix A' A c' (A.chartAt s) s hs' (A.mem_dom_chartAt s))ᵀ *
    changeMatrix A' A c' (A.chartAt s) s hs' (A.mem_dom_chartAt s)

include hA in
theorem gram_eq {c' : A'.Chart} {c : A.Chart} {s : S} (hs' : s ∈ A'.dom c') (hs : s ∈ A.dom c) :
    gram A A' c' s hs' =
      (changeMatrix A' A c' c s hs' hs)ᵀ * changeMatrix A' A c' c s hs' hs := by
  rw [gram, ← changeMatrix_mul hs' hs (A.mem_dom_chartAt s), Matrix.transpose_mul,
    hA.transpose_mul_changeMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc
    (changeMatrix A A (A.chartAt s) c s (A.mem_dom_chartAt s) hs),
    changeMatrix_mul, changeMatrix_self, Matrix.one_mul]

theorem gram_nonneg {c' : A'.Chart} {s : S} (hs' : s ∈ A'.dom c') : 0 ≤ gram A A' c' s hs' := by
  rw [gram, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).nonneg

/-- In a frame of `A'`, the operator that carries the structure of `A` to that of `A'`. -/
def rootGram (A A' : LinearAtlas P) (c' : A'.Chart) (s : S) (hs' : s ∈ A'.dom c') :
    Matrix (Fin (A'.rank c')) (Fin (A'.rank c')) ℝ :=
  CFC.sqrt (gram A A' c' s hs')

theorem transpose_rootGram {c' : A'.Chart} {s : S} (hs' : s ∈ A'.dom c') :
    (rootGram A A' c' s hs')ᵀ = rootGram A A' c' s hs' := by
  have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (gram A A' c' s hs'))).isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h

include hA' in
theorem rootGram_eq {c' d' : A'.Chart} {s : S} (hc : s ∈ A'.dom c') (hd : s ∈ A'.dom d') :
    rootGram A A' c' s hc = changeMatrix A' A' d' c' s hd hc * rootGram A A' d' s hd *
      changeMatrix A' A' c' d' s hc hd := by
  have hg : gram A A' c' s hc = changeMatrix A' A' d' c' s hd hc * gram A A' d' s hd *
      changeMatrix A' A' c' d' s hc hd := by
    rw [gram, gram, ← changeMatrix_mul hc hd (A.mem_dom_chartAt s), Matrix.transpose_mul,
      hA'.transpose_mul_changeMatrix hc hd]
    simp only [Matrix.mul_assoc]
  rw [rootGram]
  refine CFC.sqrt_unique ?_ ?_
  · rw [hg]
    calc _ = changeMatrix A' A' d' c' s hd hc * (rootGram A A' d' s hd *
          (changeMatrix A' A' c' d' s hc hd * changeMatrix A' A' d' c' s hd hc) *
            rootGram A A' d' s hd) * changeMatrix A' A' c' d' s hc hd := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [changeMatrix_mul, changeMatrix_self, Matrix.mul_one, rootGram,
            CFC.sqrt_mul_sqrt_self _ (gram_nonneg hd)]
  · rw [← hA'.transpose_mul_changeMatrix hc hd, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ((Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (gram A A' d' s hd))).conjTranspose_mul_mul_same _).nonneg

/-- The map of a fibre that carries the structure of `A` to that of `A'`. -/
def rescale (A A' : LinearAtlas P) (s : S) : P s →ₗ[ℝ] P s :=
  (A'.frame (A'.chartAt s) s (A'.mem_dom_chartAt s)).toLinearMap ∘ₗ
    (rootGram A A' (A'.chartAt s) s (A'.mem_dom_chartAt s)).mulVecLin ∘ₗ
      (A'.frame (A'.chartAt s) s (A'.mem_dom_chartAt s)).symm.toLinearMap

include hA' in
theorem rescale_frame {c' : A'.Chart} {s : S} (hs' : s ∈ A'.dom c') (v : Fin (A'.rank c') → ℝ) :
    rescale A A' s (A'.frame c' s hs' v) = A'.frame c' s hs' (rootGram A A' c' s hs' *ᵥ v) := by
  have h := rootGram_eq (A := A) hA' hs' (A'.mem_dom_chartAt s)
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, changeMatrix_mulVec, changeMatrix_mulVec,
    LinearEquiv.apply_symm_apply]
  simp [rescale]

include hA' in
theorem fiberForm_rescale (s : S) (y : P s) :
    A'.fiberForm s (rescale A A' s y) = A.fiberForm s y := by
  obtain ⟨v, rfl⟩ := (A'.frame (A'.chartAt s) s (A'.mem_dom_chartAt s)).surjective y
  rw [rescale_frame hA', hA'.fiberForm_frame, sumSquares_apply, ← dotProduct_self_eq_sum_sq]
  set R := rootGram A A' (A'.chartAt s) s (A'.mem_dom_chartAt s) with hR
  set T := changeMatrix A' A (A'.chartAt s) (A.chartAt s) s (A'.mem_dom_chartAt s)
    (A.mem_dom_chartAt s) with hT
  have h1 : A.fiberForm s (A'.frame (A'.chartAt s) s (A'.mem_dom_chartAt s) v) =
      (T *ᵥ v) ⬝ᵥ (T *ᵥ v) := by
    rw [hT, changeMatrix_mulVec, dotProduct_self_eq_sum_sq]
    simp [fiberForm, sumSquares_apply]
  have h2 : Rᵀ * R = Tᵀ * T := by
    rw [hR, transpose_rootGram, rootGram, CFC.sqrt_mul_sqrt_self _ (gram_nonneg _), gram]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h2, ← Matrix.vecMul_mulVec,
    ← Matrix.dotProduct_mulVec]

include hA' in
theorem rescale_bijective (s : S) : Function.Bijective (rescale A A' s) := by
  have : FiniteDimensional ℝ (P s) :=
    Module.Finite.equiv (A.frame (A.chartAt s) s (A.mem_dom_chartAt s))
  have hinj : Function.Injective (rescale A A' s) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h := fiberForm_rescale (A := A) hA' s y
    rw [hy, QuadraticMap.map_zero] at h
    simp only [fiberForm, QuadraticMap.comp_apply, sumSquares_apply, LinearEquiv.coe_coe] at h
    refine (A.frame (A.chartAt s) s (A.mem_dom_chartAt s)).symm.map_eq_zero_iff.1 (funext fun i => ?_)
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h.symm i
      (Finset.mem_univ i))
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- The isometry of the fibres from the structure of `A` to that of `A'`. -/
def rescaleEquiv (A : LinearAtlas P) (hA' : A'.IsOrthogonal) (s : S) :
    (A.fiberForm s).IsometryEquiv (A'.fiberForm s) where
  toLinearEquiv := LinearEquiv.ofBijective (rescale A A' s) (rescale_bijective hA' s)
  map_app' := fiberForm_rescale hA' s

include hA hA' in
theorem continuous_frame_rescale (h : A.IsCompatible A') (c : A.Chart) (c' : A'.Chart)
    (v : Fin (A.rank c) → ℝ) :
    Continuous fun s : ↥(A.dom c ∩ A'.dom c') =>
      (A'.frame c' s.1 s.2.2).symm (rescaleEquiv A hA' s.1 (A.frame c s.1 s.2.1 v)) := by
  have hT : Continuous fun s : ↥(A.dom c ∩ A'.dom c') =>
      changeMatrix A' A c' c s.1 s.2.2 s.2.1 := by
    refine continuous_matrix fun i j => ?_
    have := (h.2 c' c (Pi.single j 1)).comp
      (continuous_subtype_val.subtype_mk fun s : ↥(A.dom c ∩ A'.dom c') => ⟨s.2.2, s.2.1⟩)
    refine ((continuous_apply i).comp this).congr fun s => ?_
    simp only [changeMatrix, LinearMap.toMatrix'_apply, Function.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
  have hR : Continuous fun s : ↥(A.dom c ∩ A'.dom c') => rootGram A A' c' s.1 s.2.2 := by
    refine CFC.continuousOn_sqrt.comp_continuous ?_ fun s => gram_nonneg s.2.2
    exact (hT.matrix_transpose.matrix_mul hT).congr fun s => (gram_eq hA s.2.2 s.2.1).symm
  refine (hR.matrix_mulVec (h.1 c c' v)).congr fun s => ?_
  apply (A'.frame c' s.1 s.2.2).injective
  rw [LinearEquiv.apply_symm_apply, ← rescale_frame hA', LinearEquiv.apply_symm_apply]
  rfl

/-- The Clifford twisting does not depend on the Euclidean structures: compatible orthogonal
atlases have isomorphic twistings. -/
theorem IsCompatible.nonempty_iso_cliffordTwisting {A A' : LinearAtlas P} {B B' : LinearAtlas N}
    (hAA : A.IsCompatible A') (hBB : B.IsCompatible B') (hA : A.IsOrthogonal)
    (hA' : A'.IsOrthogonal) (hB : B.IsOrthogonal) (hB' : B'.IsOrthogonal) :
    Nonempty (GradedAlgebraBundle.Iso (cliffordTwisting hA hB) (cliffordTwisting hA' hB')) := by
  let w : ∀ s, (virtualForm A B s).IsometryEquiv (virtualForm A' B' s) := fun s =>
    { toLinearEquiv := (rescaleEquiv A hA' s).toLinearEquiv.prodCongr
        (rescaleEquiv B hB' s).toLinearEquiv
      map_app' := fun y => by
        simp only [virtualForm, QuadraticMap.prod_apply]
        exact congrArg₂ (· + ·) ((rescaleEquiv A hA' s).map_app y.1)
          (congrArg Neg.neg ((rescaleEquiv B hB' s).map_app y.2)) }
  refine ⟨{
    fiberIso := fun s => CliffordAlgebra.equivOfIsometry (complexIsometry (w s))
    map_grading := fun s i => map_evenOdd_equivOfIsometry _ i
    continuous_fiberIso := fun c c' a f => ?_ }⟩
  let g := fun s : ↥((cliffordTwisting hA hB).dom c ∩ (cliffordTwisting hA' hB').dom c') =>
    ((frameIsometry hA hB c.1 c.2 s.1 s.2.1).trans (w s.1)).trans
      (frameIsometry hA' hB' c'.1 c'.2 s.1 s.2.2).symm
  have hg : ∀ v, Continuous fun s => g s v := fun v =>
    ((continuous_frame_rescale hA hA' hAA c.1 c'.1 v.1).comp
        (continuous_subtype_val.subtype_mk fun s => ⟨s.2.1.1, s.2.2.1⟩)).prodMk
      ((continuous_frame_rescale hB hB' hBB c.2 c'.2 v.2).comp
        (continuous_subtype_val.subtype_mk fun s => ⟨s.2.1.2, s.2.2.2⟩))
  refine (continuous_cliffordTriv g hg a f).congr fun s => congrArg f ?_
  change _ = cliffordTriv hA' hB' c'.1 c'.2 s.1 s.2.2
    (CliffordAlgebra.equivOfIsometry (complexIsometry (w s.1))
      ((cliffordTriv hA hB c.1 c.2 s.1 s.2.1).symm a))
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι x =>
    simp only [cliffordTriv, CliffordAlgebra.equivOfIsometry_symm,
      CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
    congr 1
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul z v => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

end KTheory.LinearAtlas

end
