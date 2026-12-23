/-
Lifting of matrices of images and composites of graphs.
-/
import Canon.Lemmas.LanglandsSatake.GraphComposition.Submodule
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Lifts of graphs with prescribed images and composites

Let `q : C → B` be a surjective map of rings reflecting units, as the quotient by a nilpotent
ideal. A matrix of a graph over `B` lifts to `C`, and every lift of the matrix of an image of a
subspace under a graph, or of a composite of two graphs, is one of an image or composite of lifts.
This is the infinitesimal form of the smoothness of the action and the composition of graphs.

## Main results

* `LanglandsSatake.GraphMatrix.exists_of_map`
* `LanglandsSatake.GraphMatrix.exists_image_eq`
* `LanglandsSatake.GraphMatrix.exists_comp_eq`
-/

open scoped Matrix

universe u v w

namespace LanglandsSatake

variable {C B : Type u} [CommRing C] [CommRing B] (q : C →+* B)

section Matrix

variable {m n p : Type*}

variable {q} in
/-- A matrix over the target of a surjection lifts. -/
theorem exists_matrix_map_eq (hq : Function.Surjective q) (M : Matrix m n B) :
    ∃ M₀ : Matrix m n C, M₀.map q = M :=
  ⟨M.map (Function.surjInv hq), Matrix.ext fun i j => Function.surjInv_eq hq (M i j)⟩

variable [Fintype n] [DecidableEq n] [IsLocalHom q]

/-- A square matrix lifting the identity is invertible. -/
theorem isUnit_det_of_map_eq_one {X : Matrix n n C} (h : X.map q = 1) : IsUnit X.det := by
  refine (isUnit_map_iff q X.det).1 ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h, Matrix.det_one]
  exact isUnit_one

variable [Fintype p] [DecidableEq p]

/-- Lifts of mutually inverse matrices differ from mutually inverse ones by nothing modulo the
kernel. -/
theorem exists_inverse_of_map {M : Matrix n p C} {N₀ : Matrix p n C}
    (h₁ : (N₀ * M).map q = 1) (h₂ : (M * N₀).map q = 1) :
    ∃ N : Matrix p n C, N.map q = N₀.map q ∧ N * M = 1 ∧ M * N = 1 := by
  have u₁ := isUnit_det_of_map_eq_one q h₁
  have u₂ := isUnit_det_of_map_eq_one q h₂
  have e₁ : (N₀ * M)⁻¹ * N₀ * M = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u₁]
  have e₂ : M * (N₀ * (M * N₀)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u₂]
  have e : (N₀ * M)⁻¹ * N₀ = N₀ * (M * N₀)⁻¹ := by
    calc (N₀ * M)⁻¹ * N₀ = (N₀ * M)⁻¹ * N₀ * (M * (N₀ * (M * N₀)⁻¹)) := by
          rw [e₂, Matrix.mul_one]
      _ = N₀ * (M * N₀)⁻¹ := by rw [← Matrix.mul_assoc, e₁, Matrix.one_mul]
  refine ⟨_, ?_, e₁, e ▸ e₂⟩
  have he := congrArg (·.map q) e₁
  rw [Matrix.map_mul, Matrix.map_one q (map_zero q) (map_one q)] at he
  have h₂' : M.map q * N₀.map q = 1 := by rwa [← Matrix.map_mul]
  calc ((N₀ * M)⁻¹ * N₀).map q = ((N₀ * M)⁻¹ * N₀).map q * (M.map q * N₀.map q) := by
        rw [h₂', Matrix.mul_one]
    _ = N₀.map q := by rw [← Matrix.mul_assoc, he, Matrix.one_mul]

end Matrix

section Kernel

omit [CommRing C] in
/-- A matrix whose kernel contains that of a matrix with a right inverse is a multiple of it. -/
theorem mul_mul_eq_of_ker_le {ι a b : Type*} [Fintype ι] [Fintype a] [DecidableEq a]
    {X : Matrix a ι B} {R : Matrix ι a B} (hR : X * R = 1) {Y : Matrix b ι B}
    (hle : LinearMap.ker X.mulVecLin ≤ LinearMap.ker Y.mulVecLin) : Y * R * X = Y := by
  classical
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have hmem : Pi.single i 1 - R *ᵥ (X *ᵥ Pi.single i 1) ∈ LinearMap.ker X.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      hR, Matrix.one_mulVec, sub_self]
  have := hle hmem
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] at this
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact this.symm

variable {ι : Type u} [Fintype ι] {m : Type v} [Fintype m] [DecidableEq m] {n : Type w}
  [Fintype n] [DecidableEq n] [IsLocalHom q]

variable {q} in
/-- A kernel reducing to that of a second matrix is the kernel of a lift of that matrix. -/
theorem exists_ker_eq_of_ker_map_eq (hq : Function.Surjective q) {W : Matrix m ι C}
    {S : Matrix ι m C} (hS : W * S = 1) {P : Matrix n ι B} {T : Matrix ι n B} (hT : P * T = 1)
    (h : LinearMap.ker P.mulVecLin = LinearMap.ker (W.map q).mulVecLin) :
    ∃ W' : Matrix n ι C, W'.map q = P ∧
      LinearMap.ker W'.mulVecLin = LinearMap.ker W.mulVecLin := by
  have hS' : W.map q * S.map q = 1 := by
    rw [← Matrix.map_mul, hS, Matrix.map_one q (map_zero q) (map_one q)]
  have hPW : P * S.map q * W.map q = P := mul_mul_eq_of_ker_le hS' h.ge
  have hWP : W.map q * T * P = W.map q := mul_mul_eq_of_ker_le hT h.le
  obtain ⟨a, ha⟩ := exists_matrix_map_eq hq (P * S.map q)
  obtain ⟨b, hb⟩ := exists_matrix_map_eq hq (W.map q * T)
  have hab : (a * b).map q = 1 := by
    rw [Matrix.map_mul, ha, hb, ← Matrix.mul_assoc, hPW, hT]
  have hba : (b * a).map q = 1 := by
    rw [Matrix.map_mul, ha, hb, ← Matrix.mul_assoc, hWP, hS']
  obtain ⟨c, -, hc, -⟩ := exists_inverse_of_map q (M := a) (N₀ := b) hba hab
  refine ⟨a * W, by rw [Matrix.map_mul, ha, hPW], le_antisymm (fun v hv => ?_) fun v hv => ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [← Matrix.one_mulVec (W *ᵥ v), ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v a W,
      hv, Matrix.mulVec_zero]
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

end Kernel

namespace GraphMatrix

variable [IsLocalHom q] {ι κ ν : Type u} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι]
  {n : Type v} [Fintype n] [DecidableEq n] {r : Type w} [Fintype r] [DecidableEq r]

variable {q} in
/-- A graph matrix over the target lifts with prescribed lifts of its two blocks. -/
theorem exists_of_map (hq : Function.Surjective q) (G : GraphMatrix B ι κ n r)
    {S : Matrix n ι C} {T : Matrix n κ C} (hS : S.map q = G.source) (hT : T.map q = G.target) :
    ∃ G₀ : GraphMatrix C ι κ n r, G₀.source = S ∧ G₀.target = T ∧
      G₀.leftInv.map q = G.leftInv ∧ G₀.rest.map q = G.rest := by
  classical
  obtain ⟨D, hD⟩ := exists_matrix_map_eq hq G.complement
  obtain ⟨R, hR⟩ := exists_matrix_map_eq hq G.leftInv
  obtain ⟨Q, hQ⟩ := exists_matrix_map_eq hq G.rest
  obtain ⟨X, hX⟩ := exists_matrix_map_eq hq G.rightInv
  have h₁ : (Matrix.fromRows R Q * Matrix.fromCols S D).map q = 1 := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_map, Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul, Matrix.map_mul, hS, hR, hQ, hD, G.leftInv_mul_source,
      G.leftInv_mul_complement, G.rest_mul_source, G.rest_mul_complement, Matrix.fromBlocks_one]
  have h₂ : (Matrix.fromCols S D * Matrix.fromRows R Q).map q = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.map_add _ (map_add q), Matrix.map_mul,
      Matrix.map_mul, hS, hR, hQ, hD, G.add_eq_one]
  obtain ⟨N, hN, hNM, hMN⟩ := exists_inverse_of_map q h₁ h₂
  rw [← Matrix.fromRows_toRows N] at hN hNM hMN
  rw [Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one] at hNM
  rw [Matrix.fromCols_mul_fromRows] at hMN
  obtain ⟨e11, e12, e21, e22⟩ := Matrix.fromBlocks_inj.1 hNM
  have hu : (T * X).map q = 1 := by rw [Matrix.map_mul, hT, hX, G.target_mul_rightInv]
  refine ⟨{ source := S
            target := T
            leftInv := N.toRows₁
            rest := N.toRows₂
            complement := D
            rightInv := X * (T * X)⁻¹
            leftInv_mul_source := e11
            rest_mul_source := e21
            leftInv_mul_complement := e12
            rest_mul_complement := e22
            add_eq_one := hMN
            target_mul_rightInv := by
              rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
                (isUnit_det_of_map_eq_one q hu)] }, rfl, rfl, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    rw [← hR]
    exact congrFun (congrFun hN (Sum.inl i)) j
  · refine Matrix.ext fun i j => ?_
    rw [← hQ]
    exact congrFun (congrFun hN (Sum.inr i)) j

omit [IsLocalHom q] in
/-- The matrices of two graphs with blocks of equal reductions have equal reductions. -/
theorem map_matrix_congr {G G₀ : GraphMatrix C ι κ n r} (h₁ : G₀.source.map q = G.source.map q)
    (h₂ : G₀.target.map q = G.target.map q) : G₀.matrix.map q = G.matrix.map q := by
  ext a (c | c)
  · exact congrFun (congrFun h₁ a) c
  · exact congrFun (congrFun h₂ a) c

/-- The second block may be moved so that its two parts move by given matrices of the kernel. -/
theorem exists_replaceTarget (G : GraphMatrix C ι κ n r) (D₁ : Matrix ι κ C) (D₂ : Matrix r κ C)
    (h₁ : D₁.map q = 0) (h₂ : D₂.map q = 0) :
    ∃ G₀ : GraphMatrix C ι κ n r, G₀.source = G.source ∧ G₀.target.map q = G.target.map q ∧
      G₀.leftInv = G.leftInv ∧ G₀.rest = G.rest ∧
      G₀.leftInv * G₀.target = G.leftInv * G.target + D₁ ∧
      G₀.rest * G₀.target = G.rest * G.target + D₂ := by
  let T := G.target + (G.source * D₁ + G.complement * D₂)
  have hT : T.map q = G.target.map q := by
    rw [Matrix.map_add _ (map_add q), Matrix.map_add _ (map_add q), Matrix.map_mul,
      Matrix.map_mul, h₁, h₂, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero]
  have hu : (T * G.rightInv).map q = 1 := by
    rw [Matrix.map_mul, hT, ← Matrix.map_mul, G.target_mul_rightInv,
      Matrix.map_one q (map_zero q) (map_one q)]
  refine ⟨{ G with
            target := T
            rightInv := G.rightInv * (T * G.rightInv)⁻¹
            target_mul_rightInv := by
              rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
                (isUnit_det_of_map_eq_one q hu)] }, rfl, hT, rfl, rfl, ?_, ?_⟩
  · show G.leftInv * T = _
    rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      G.leftInv_mul_source, G.leftInv_mul_complement, Matrix.one_mul, Matrix.zero_mul, add_zero]
  · show G.rest * T = _
    rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      G.rest_mul_source, G.rest_mul_complement, Matrix.one_mul, Matrix.zero_mul, zero_add]

/-- A lift of the matrix of an image is the matrix of the image under a lift of the graph. -/
theorem exists_image_eq {m : Type*} [Fintype m] [DecidableEq m] (G : GraphMatrix C ι κ n r)
    {L : Matrix m ι C} {L' : Matrix ι m C} (hL : L * L' = 1) (W : Matrix (m ⊕ r) κ C)
    (hW : W.map q = (G.image L).map q) :
    ∃ G₀ : GraphMatrix C ι κ n r, G₀.matrix.map q = G.matrix.map q ∧ G₀.image L = W := by
  have h : ∀ a c, q (W a c) = q (G.image L a c) := fun a c => congrFun (congrFun hW a) c
  have z₁ : (W.toRows₁ - L * (G.leftInv * G.target)).map q = 0 := Matrix.ext fun a c => by
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub]
    exact sub_eq_zero.2 (h (Sum.inl a) c)
  have z₂ : (W.toRows₂ - G.rest * G.target).map q = 0 := Matrix.ext fun a c => by
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub]
    exact sub_eq_zero.2 (h (Sum.inr a) c)
  obtain ⟨G₀, hs, ht, -, -, e₁, e₂⟩ := G.exists_replaceTarget q
    (L' * (W.toRows₁ - L * (G.leftInv * G.target))) (W.toRows₂ - G.rest * G.target)
    (by rw [Matrix.map_mul, z₁, Matrix.mul_zero]) z₂
  refine ⟨G₀, map_matrix_congr q (congrArg (·.map q) hs) ht, ?_⟩
  rw [image, e₁, e₂, Matrix.mul_add, ← Matrix.mul_assoc L L', hL, Matrix.one_mul,
    add_sub_cancel, add_sub_cancel, Matrix.fromRows_toRows]

variable [DecidableEq κ] {n' : Type*} [Fintype n'] [DecidableEq n'] {r' : Type*} [Fintype r']
  [DecidableEq r']

variable {q} in
/-- A lift of the matrix of a composite has the kernel of a composite of lifts of the graphs. -/
theorem exists_comp_eq (hq : Function.Surjective q) (G' : GraphMatrix C κ ν n' r')
    (G : GraphMatrix C ι κ n r) (W : Matrix (n ⊕ r') (ι ⊕ ν) C)
    (hW : W.map q = (G'.comp G).matrix.map q) :
    ∃ (G₁' : GraphMatrix C κ ν n' r') (G₁ : GraphMatrix C ι κ n r),
      G₁'.matrix.map q = G'.matrix.map q ∧ G₁.matrix.map q = G.matrix.map q ∧
      LinearMap.ker (G₁'.comp G₁).matrix.mulVecLin = LinearMap.ker W.mulVecLin := by
  have h : ∀ a c, q (W a c) = q ((G'.comp G).matrix a c) := fun a c =>
    congrFun (congrFun hW a) c
  let S := W.toRows₁.toCols₁
  let T := W.toRows₁.toCols₂
  let Sr := W.toRows₂.toCols₁
  let Tr := W.toRows₂.toCols₂
  have hS : S.map q = (G.map q).source := Matrix.ext fun a c => h (Sum.inl a) (Sum.inl c)
  have hT : T.map q = (G.target * G'.leftInv * G'.target).map q := by
    ext a c
    have := h (Sum.inl a) (Sum.inr c)
    simpa [matrix, comp, Matrix.fromRows_mul, T] using this
  have hSr : Sr.map q = 0 := by
    ext a c
    have := h (Sum.inr a) (Sum.inl c)
    simpa [matrix, comp, Sr] using this
  have hTr : Tr.map q = (G'.rest * G'.target).map q := by
    ext a c
    have := h (Sum.inr a) (Sum.inr c)
    simpa [matrix, comp, Matrix.fromRows_mul, Tr] using this
  obtain ⟨G₁, e₁, e₂, -, -⟩ := (G.map q).exists_of_map hq hS (T := G.target) rfl
  let E₁ := T - G.target * (G'.leftInv * G'.target)
  let Tr' := Tr - Sr * (G₁.leftInv * T)
  have z₁ : E₁.map q = 0 := by
    rw [Matrix.map_sub _ (map_sub q), hT, Matrix.mul_assoc, sub_self]
  have z₂ : (Tr' - G'.rest * G'.target).map q = 0 := by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_sub _ (map_sub q), Matrix.map_mul,
      hSr, Matrix.zero_mul, sub_zero, hTr, sub_self]
  obtain ⟨G₁', hs, ht, hl, hr, f₁, f₂⟩ :=
    G'.exists_replaceTarget q (G.rightInv * E₁) (Tr' - G'.rest * G'.target)
      (by rw [Matrix.map_mul, z₁, Matrix.mul_zero]) z₂
  refine ⟨G₁', G₁, map_matrix_congr q (congrArg (·.map q) hs) ht,
    map_matrix_congr q (by rw [e₁, hS]; rfl) (by rw [e₂]), ?_⟩
  have hcomp : (G₁'.comp G₁).matrix =
      Matrix.fromCols (Matrix.fromRows S 0) (Matrix.fromRows T Tr') := by
    show Matrix.fromCols (Matrix.fromRows G₁.source 0)
      (Matrix.fromRows (G₁.target * G₁'.leftInv) G₁'.rest * G₁'.target) = _
    rw [Matrix.fromRows_mul, Matrix.mul_assoc, f₁, f₂, e₁, e₂, Matrix.mul_add,
      ← Matrix.mul_assoc G.target G.rightInv, G.target_mul_rightInv, Matrix.one_mul,
      add_sub_cancel, add_sub_cancel]
  have hW' : W = Matrix.fromCols (Matrix.fromRows S Sr) (Matrix.fromRows T Tr) := by
    ext (a | a) (c | c) <;> rfl
  ext x
  rw [hcomp, hW']
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromCols_mulVec,
    Matrix.fromRows_mulVec, Matrix.zero_mulVec, ← Sum.elim_add_add]
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff, Sum.elim_eq_iff]
  refine and_congr_right fun hx => ?_
  have hα : x ∘ Sum.inl = -((G₁.leftInv * T) *ᵥ (x ∘ Sum.inr)) := by
    have := congrArg (G₁.leftInv *ᵥ ·) (eq_neg_of_add_eq_zero_left hx)
    rw [← e₁] at this
    simpa [Matrix.mulVec_mulVec, G₁.leftInv_mul_source, Matrix.mulVec_neg] using this
  rw [zero_add, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec _ Sr, hα, Matrix.mulVec_neg,
    neg_add_eq_sub]

end GraphMatrix

end LanglandsSatake
