/-
The Moore–Penrose inverse by orthogonality: existence, uniqueness and the injective case.
-/
import Canon.Published2.LinearAlgebra.MoorePenrose
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Moore–Penrose inverses: lemmas

## Main results

* `Published2.LinearAlgebra.isMoorePenroseInverse_iff`: the map `B` is the Moore–Penrose inverse of
  `A` exactly when `B y` is orthogonal to the kernel of `A`, and `y - A (B y)` to its range.
* `Published2.LinearAlgebra.IsMoorePenroseInverse.unique`: there is at most one.
* `Published2.LinearAlgebra.exists_isMoorePenroseInverse_iff`: there is one exactly when the range
  of `A` is closed.
* `Published2.LinearAlgebra.isMoorePenroseInverse_of_injective`: the formula `(A* A)⁻¹ A*` for an
  injective map on a finite-dimensional space.
-/

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Published2.LinearAlgebra

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {A : E →L[𝕜] F} {B C : F →L[𝕜] E}

/-- The map `B` is the Moore–Penrose inverse of `A` exactly when, for every `y`, the vector `B y` is
orthogonal to the kernel of `A` and `y - A (B y)` is orthogonal to the range of `A`. -/
theorem isMoorePenroseInverse_iff :
    IsMoorePenroseInverse A B ↔
      ∀ y, (∀ x, A x = 0 → ⟪x, B y⟫_𝕜 = 0) ∧ ∀ x, ⟪A x, y - A (B y)⟫_𝕜 = 0 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ y
    constructor
    · intro x hx
      have e : B y = adjoint (B ∘L A) (B y) := by
        rw [h4]
        exact (congrArg (fun T : F →L[𝕜] E => T y) h2).symm
      rw [e, adjoint_inner_right, comp_apply, hx, map_zero, inner_zero_left]
    · intro x
      have e : ⟪A x, A (B y)⟫_𝕜 = ⟪A x, y⟫_𝕜 := by
        have e1 : A (B y) = adjoint (A ∘L B) y := by
          rw [h3]
          rfl
        rw [e1, adjoint_inner_right]
        exact congrArg (fun z => ⟪z, y⟫_𝕜) (congrArg (fun T : E →L[𝕜] F => T x) h1)
      rw [inner_sub_right, e, sub_self]
  · intro h
    have h1 (x : E) : A (B (A x)) = A x := by
      have h0 := (h (A x)).2 (x - B (A x))
      rw [map_sub, inner_self_eq_zero, sub_eq_zero] at h0
      exact h0.symm
    have h2 (y : F) : B (A (B y)) = B y := by
      have h0 : ⟪B y - B (A (B y)), B y - B (A (B y))⟫_𝕜 = 0 := by
        have h3 : A (B y - B (A (B y))) = 0 := by rw [map_sub, h1, sub_self]
        rw [inner_sub_right, (h y).1 _ h3, (h _).1 _ h3, sub_self]
      exact (sub_eq_zero.1 (inner_self_eq_zero.1 h0)).symm
    refine ⟨ContinuousLinearMap.ext h1, ContinuousLinearMap.ext h2, ?_, ?_⟩
    · refine ((eq_adjoint_iff _ _).2 fun y z => ?_).symm
      have e1 := (h z).2 (B y)
      have e2 := (h y).2 (B z)
      rw [inner_sub_right, sub_eq_zero] at e1 e2
      rw [comp_apply, comp_apply, e1, ← inner_conj_symm, ← e2, inner_conj_symm]
    · refine ((eq_adjoint_iff _ _).2 fun x x' => ?_).symm
      have k (x : E) : A (x - B (A x)) = 0 := by rw [map_sub, h1, sub_self]
      have e1 := (h (A x)).1 _ (k x')
      have e2 := (h (A x')).1 _ (k x)
      rw [inner_sub_left, sub_eq_zero] at e1 e2
      rw [comp_apply, comp_apply, ← inner_conj_symm, e1, inner_conj_symm, e2]

/-- A continuous linear map has at most one Moore–Penrose inverse. -/
theorem IsMoorePenroseInverse.unique (hB : IsMoorePenroseInverse A B)
    (hC : IsMoorePenroseInverse A C) : B = C := by
  rw [isMoorePenroseInverse_iff] at hB hC
  ext y
  have h1 : A (B y - C y) = 0 := by
    refine inner_self_eq_zero (𝕜 := 𝕜).1 ?_
    have e : A (B y - C y) = (y - A (C y)) - (y - A (B y)) := by rw [map_sub]; abel
    nth_rw 2 [e]
    rw [inner_sub_right, (hB y).2, (hC y).2, sub_zero]
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := 𝕜).1 ?_)
  rw [inner_sub_right, (hB y).1 _ h1, (hC y).1 _ h1, sub_zero]

/-- If `A* A` is invertible, then `(A* A)⁻¹ A*` is the Moore–Penrose inverse of `A`. -/
theorem isMoorePenroseInverse_of_isInvertible (hA : (adjoint A ∘L A).IsInvertible) :
    IsMoorePenroseInverse A ((adjoint A ∘L A).inverse ∘L adjoint A) := by
  rw [isMoorePenroseInverse_iff]
  intro y
  constructor
  · intro x hx
    have h : x = 0 := by
      rw [← hA.inverse_apply_self x, comp_apply, hx, map_zero, map_zero]
    rw [h, inner_zero_left]
  · intro x
    rw [← adjoint_inner_right, map_sub, sub_eq_zero.2, inner_zero_right]
    exact (hA.self_apply_inverse _).symm

/-- A continuous linear map between Hilbert spaces has a Moore–Penrose inverse exactly when its
range is closed. -/
theorem exists_isMoorePenroseInverse_iff :
    (∃ B, IsMoorePenroseInverse A B) ↔ IsClosed (A.range : Set F) := by
  constructor
  · rintro ⟨B, h1, -⟩
    have e : (A.range : Set F) = {y | A (B y) = y} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact congrArg (fun T : E →L[𝕜] F => T x) h1
      · exact fun h => ⟨B y, h⟩
    rw [e]
    exact isClosed_eq (A.continuous.comp B.continuous) continuous_id
  · intro hA
    have : CompleteSpace A.range := hA.completeSpace_coe
    let f : A.kerᗮ →L[𝕜] A.range :=
      (A ∘L A.kerᗮ.subtypeL).codRestrict A.range fun x => ⟨x, rfl⟩
    have hf (x : A.kerᗮ) : (f x : F) = A x := rfl
    have h1 : f.ker = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      have h0 : A x = 0 := congrArg Subtype.val hx
      exact Subtype.ext (inner_self_eq_zero.1 (x.2 x h0))
    have h2 : f.range = ⊤ := by
      refine (Submodule.eq_top_iff').2 fun y => ?_
      obtain ⟨y, x, rfl⟩ := y
      refine ⟨⟨x - A.ker.starProjection x, A.ker.sub_starProjection_mem_orthogonal x⟩, ?_⟩
      refine Subtype.ext ?_
      have h0 : A (A.ker.starProjection x) = 0 := A.ker.starProjection_apply_mem x
      change A (x - A.ker.starProjection x) = A x
      rw [map_sub, h0, sub_zero]
    let e := ContinuousLinearEquiv.ofBijective f h1 h2
    refine ⟨A.kerᗮ.subtypeL ∘L (e.symm : A.range →L[𝕜] A.kerᗮ) ∘L A.range.orthogonalProjectionOnto,
      isMoorePenroseInverse_iff.2 fun y => ⟨fun x hx => ?_, fun x => ?_⟩⟩
    · exact (e.symm (A.range.orthogonalProjectionOnto y)).2 x hx
    · have h3 : A (e.symm (A.range.orthogonalProjectionOnto y)) = A.range.starProjection y :=
        congrArg Subtype.val (e.apply_symm_apply (A.range.orthogonalProjectionOnto y))
      change ⟪A x, y - A (e.symm (A.range.orthogonalProjectionOnto y))⟫_𝕜 = 0
      rw [h3]
      exact A.range.sub_starProjection_mem_orthogonal y (A x) ⟨x, rfl⟩

/-- If `A` is injective and has a Moore–Penrose inverse, then `A* A` is invertible. -/
theorem IsMoorePenroseInverse.isInvertible (h : IsMoorePenroseInverse A B)
    (hA : Function.Injective A) : (adjoint A ∘L A).IsInvertible := by
  obtain ⟨h1, -, h3, -⟩ := h
  have e1 (x : E) : B (A x) = x := hA (congrArg (fun T : E →L[𝕜] F => T x) h1)
  have e3 (y : F) : adjoint B (adjoint A y) = A (B y) := by
    rw [← comp_apply, ← adjoint_comp, h3, comp_apply]
  have e4 (x : E) : adjoint A (adjoint B x) = x := by
    rw [← comp_apply, ← adjoint_comp, show B ∘L A = .id 𝕜 E from ContinuousLinearMap.ext e1,
      adjoint_id, id_apply]
  have e5 (y : F) : adjoint A (A (B y)) = adjoint A y := by rw [← e3, e4]
  refine IsInvertible.of_inverse (g := B ∘L adjoint B) (ContinuousLinearMap.ext fun x => ?_)
    (ContinuousLinearMap.ext fun x => ?_)
  · exact (e5 (adjoint B x)).trans (e4 x)
  · change B (adjoint B (adjoint A (A x))) = x
    rw [e3, e1, e1]

/-- The Moore–Penrose inverse of an injective map on a finite-dimensional space is its left inverse
`(A* A)⁻¹ A*`. -/
theorem isMoorePenroseInverse_of_injective [FiniteDimensional 𝕜 E] (hA : Function.Injective A) :
    IsMoorePenroseInverse A ((adjoint A ∘L A).inverse ∘L adjoint A) := by
  obtain ⟨B, hB⟩ :=
    exists_isMoorePenroseInverse_iff.2 (Submodule.closed_of_finiteDimensional A.range)
  exact isMoorePenroseInverse_of_isInvertible (hB.isInvertible hA)

section Matrix

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The linear map of a product of matrices is the composition. -/
theorem toContinuousLinearMap_comp (M : Matrix l m 𝕜) (N : Matrix m n 𝕜) :
    M.toEuclideanLin.toContinuousLinearMap ∘L N.toEuclideanLin.toContinuousLinearMap =
      (M * N).toEuclideanLin.toContinuousLinearMap := by
  rw [Matrix.toLpLin_mul 2 2 2]
  rfl

/-- The linear map of the conjugate transpose of a matrix is the adjoint. -/
theorem adjoint_toContinuousLinearMap (M : Matrix m n 𝕜) :
    adjoint M.toEuclideanLin.toContinuousLinearMap =
      M.conjTranspose.toEuclideanLin.toContinuousLinearMap := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

end Matrix

end Published2.LinearAlgebra
