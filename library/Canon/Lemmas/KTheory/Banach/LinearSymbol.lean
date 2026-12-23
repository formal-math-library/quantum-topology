/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SymbolTransfer
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Linear symbols on sums of lines

A real linear symbol on the sum of the lines of characters, with the sum of the squares of the
absolute values as its function, is a Clifford multiplication.  In bases of eigenvectors of the
product of the two multiplications by the first line it is the extension by that line of a
linear symbol on the sum of the other lines.

## Main results

* `KTheory.linesNorm`: the sum of the squares.
* `KTheory.IsLinearSymbol`: linear symbols on sums of lines.
* `KTheory.IsLinearSymbol.exists_splitting`: the splitting of the first line.
-/

open Filter Matrix Topology
open scoped OnePoint ComplexConjugate

namespace KTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The sum of lines of characters. -/
abbrev LinesSpace {n : ℕ} (χ : Fin n → (G →ₜ* Circle)) : Type _ :=
  ∀ i, WeightLine (χ i)

/-- The coordinates on a sum of lines. -/
noncomputable def linesCoord {n : ℕ} {χ : Fin n → (G →ₜ* Circle)} (x : LinesSpace χ) :
    Fin n → ℂ :=
  fun i => WeightLine.toComplex (χ i) (x i)

/-- The coordinates depend continuously on the point. -/
theorem continuous_linesCoord {n : ℕ} {χ : Fin n → (G →ₜ* Circle)} :
    Continuous (linesCoord (χ := χ)) :=
  continuous_pi fun i => (WeightLine.toComplex (χ i)).continuous.comp (continuous_apply i)

/-- The sum of the squares of the absolute values. -/
noncomputable def linesNorm {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- The sum of the squares of a vector extended by a first entry. -/
theorem linesNorm_cons {n : ℕ} (z : ℂ) (v : Fin n → ℂ) :
    linesNorm (Fin.cons z v : Fin (n + 1) → ℂ) = ‖z‖ ^ 2 + linesNorm v := by
  simp [linesNorm, Fin.sum_univ_succ]

/-- A unitary matrix keeps the sum of the squares. -/
theorem linesNorm_mulVec {n : ℕ} {u : Matrix (Fin n) (Fin n) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (Fin n) ℂ) (v : Fin n → ℂ) :
    linesNorm (u *ᵥ v) = linesNorm v := by
  have h : ∀ w : Fin n → ℂ, ((linesNorm w : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by
    rw [linesNorm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  refine Complex.ofReal_injective ?_
  rw [h, h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 hu, one_mulVec]

/-- A linear symbol on a sum of lines: a real linear map to matrices whose values are multiples
of unitary matrices by the norm, intertwining two representations along the lines. -/
structure IsLinearSymbol {n : ℕ} (χ : Fin n → (G →ₜ* Circle)) {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (ρ : G →* Matrix ι ι ℂ)
    (π : G →* Matrix κ κ ℂ) (L : (Fin n → ℂ) →ₗ[ℝ] Matrix κ ι ℂ) : Prop where
  /-- The square on the source. -/
  conjTranspose_mul : ∀ v, (L v)ᴴ * L v = (linesNorm v : ℂ) • 1
  /-- The square on the target. -/
  mul_conjTranspose : ∀ v, L v * (L v)ᴴ = (linesNorm v : ℂ) • 1
  /-- The map intertwines the representations. -/
  equivariant : ∀ g v, π g * L v = L (fun i => (χ i g : ℂ) * v i) * ρ g
  /-- The source representation is continuous. -/
  continuous_source : Continuous ρ
  /-- The target representation is continuous. -/
  continuous_target : Continuous π

namespace IsLinearSymbol

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}

/-- The symbol of a linear symbol. -/
theorem isProperSymbol {χ : Fin n → (G →ₜ* Circle)} {L : (Fin n → ℂ) →ₗ[ℝ] Matrix κ ι ℂ}
    (h : IsLinearSymbol χ ρ π L) :
    IsProperSymbol ρ π (fun x : LinesSpace χ => L (linesCoord x))
      (fun x => linesNorm (linesCoord x)) where
  continuous_symbol := L.continuous_of_finiteDimensional.comp continuous_linesCoord
  continuous_norm := continuous_finsetSum _ fun i _ =>
    (((WeightLine.toComplex (χ i)).continuous.comp (continuous_apply i)).norm).pow 2
  nonneg _ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  tendsto := by
    let e : LinesSpace χ ≃ₜ (Fin n → ℂ) :=
      Homeomorph.piCongrRight fun i => WeightLine.toComplex (χ i)
    have h₁ : Tendsto linesNorm (cocompact (Fin n → ℂ)) atTop := by
      refine tendsto_atTop_mono (fun v => ?_)
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
      rcases isEmpty_or_nonempty (Fin n) with hn | hn
      · simp [linesNorm, Subsingleton.elim v 0]
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          fun i => ‖v i‖₊
        have hv : ‖v‖ = ‖v i‖ := by
          rw [Pi.norm_def, hi, coe_nnnorm]
        simp only [Function.comp_apply, hv, linesNorm]
        exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
    rw [coclosedCompact_eq_cocompact]
    exact h₁.comp e.toCocompactMap.cocompact_tendsto'
  conjTranspose_mul _ := h.conjTranspose_mul _
  mul_conjTranspose _ := h.mul_conjTranspose _
  equivariant g x := by
    rw [h.equivariant, show linesCoord (g • x) = fun i => (χ i g : ℂ) * linesCoord x i from
      funext fun i => WeightLine.toComplex_smul (χ i) g (x i)]
  invariant g x := by
    simp [linesNorm, linesCoord, WeightLine.toComplex_smul, Circle.norm_coe]

/-- The source and the target of a linear symbol on at least one line have one dimension. -/
theorem card_eq {χ : Fin (n + 1) → (G →ₜ* Circle)} {L : (Fin (n + 1) → ℂ) →ₗ[ℝ] Matrix κ ι ℂ}
    (h : IsLinearSymbol χ ρ π L) : Fintype.card ι = Fintype.card κ := by
  set e₁ : Fin (n + 1) → ℂ := Fin.cons 1 0
  have hn : linesNorm e₁ = 1 := by rw [linesNorm_cons]; simp [linesNorm]
  have h₁ := congrArg Matrix.trace (h.conjTranspose_mul e₁)
  have h₂ := congrArg Matrix.trace (h.mul_conjTranspose e₁)
  rw [Matrix.trace_mul_comm] at h₂
  rw [h₂, hn] at h₁
  simpa using h₁.symm

/-- The polarised square of a linear symbol on orthogonal vectors. -/
theorem polarization {χ : Fin n → (G →ₜ* Circle)} {L : (Fin n → ℂ) →ₗ[ℝ] Matrix κ ι ℂ}
    (h : IsLinearSymbol χ ρ π L) {v w : Fin n → ℂ}
    (hvw : linesNorm (v + w) = linesNorm v + linesNorm w) :
    (L v)ᴴ * L w + (L w)ᴴ * L v = 0 := by
  have := h.conjTranspose_mul (v + w)
  rw [map_add, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    h.conjTranspose_mul, h.conjTranspose_mul, hvw, Complex.ofReal_add, add_smul] at this
  linear_combination (norm := abel) this

omit [Fintype κ] [DecidableEq κ] in
/-- A skew-adjoint square root of minus one is diagonal in a suitable orthonormal basis. -/
theorem exists_unitary_diagonal {K : Matrix ι ι ℂ} (hK₁ : Kᴴ = -K) (hK₂ : K * K = -1) :
    ∃ (p : ι → Prop) (_ : DecidablePred p) (U : Matrix ι ({i // p i} ⊕ {i // ¬p i}) ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        Uᴴ * K * U = fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) := by
  set H : Matrix ι ι ℂ := (-Complex.I) • K with hH
  have hherm : H.IsHermitian := by
    rw [Matrix.IsHermitian, hH, conjTranspose_smul, hK₁]
    simp
  have hKH : K = Complex.I • H := by simp [hH, smul_smul]
  set B : Matrix ι ι ℂ := (hherm.eigenvectorUnitary : Matrix ι ι ℂ)
  set d : ι → ℝ := hherm.eigenvalues
  have hB₁ : Bᴴ * B = 1 := Unitary.coe_star_mul_self _
  have hB₂ : B * Bᴴ = 1 := Unitary.coe_mul_star_self _
  have hHB : Bᴴ * H * B = diagonal fun i => (d i : ℂ) :=
    hherm.conjStarAlgAut_star_eigenvectorUnitary ▸ by
      simp [Unitary.conjStarAlgAut_apply, B, star_eq_conjTranspose, Matrix.mul_assoc]
  have hd₁ : ∀ i, d i = 1 ∨ d i = -1 := fun i => by
    have hHH : H * H = 1 := by simp [hH, smul_smul, hK₂]
    have h₂ : (Bᴴ * H * B) * (Bᴴ * H * B) = 1 := by
      rw [Matrix.mul_assoc (Bᴴ * H) B, ← Matrix.mul_assoc B, ← Matrix.mul_assoc B, hB₂,
        Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ H H, hHH, Matrix.mul_one, hB₁]
    rw [hHB, diagonal_mul_diagonal] at h₂
    have := congrFun (congrFun h₂ i) i
    rw [diagonal_apply_eq, one_apply_eq] at this
    exact mul_self_eq_one_iff.1 (by exact_mod_cast this)
  let p : ι → Prop := fun i => d i = 1
  let : DecidablePred p := fun i => Classical.propDecidable _
  set E : {i // p i} ⊕ {i // ¬p i} ≃ ι := Equiv.sumCompl p
  refine ⟨p, inferInstance, B.submatrix id E, ?_, ?_, ?_⟩
  · rw [conjTranspose_submatrix, Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id |>.symm,
      hB₁, submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hB₂, submatrix_id_id]
  · have hsub : (B.submatrix id E)ᴴ * K * B.submatrix id E =
        (Complex.I • (Bᴴ * H * B)).submatrix E E := by
      rw [conjTranspose_submatrix, hKH, ← Matrix.smul_mul, ← Matrix.mul_smul]
      ext a b
      simp [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hsub, hHB, ← diagonal_smul, submatrix_diagonal_equiv, ← diagonal_one, ← diagonal_one,
      ← diagonal_smul, ← diagonal_smul, fromBlocks_diagonal]
    congr 1
    funext a
    rcases a with a | a
    · simp [E, show d a.1 = 1 from a.2]
    · simp [E, (hd₁ a.1).resolve_left a.2]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
/-- A skew-adjoint matrix anticommuting with the diagonal of `i` and `-i` is off the diagonal. -/
theorem eq_fromBlocks_of_skew {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {N : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hN : Nᴴ = -N)
    (hS : fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) * N +
      N * fromBlocks (Complex.I • 1) 0 0 (-Complex.I • 1) = 0) :
    N = fromBlocks 0 (-(N.toBlocks₂₁)ᴴ) N.toBlocks₂₁ 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, N = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks N).symm⟩
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero,
    fromBlocks_inj] at hS
  rw [fromBlocks_conjTranspose, fromBlocks_neg, fromBlocks_inj] at hN
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_smul,
    Matrix.mul_one, add_zero, zero_add, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
    neg_eq_zero, ← two_smul ℂ, smul_eq_zero, two_ne_zero, Complex.I_ne_zero, false_or] at hS
  rw [toBlocks_fromBlocks₂₁, hS.1, hS.2.2.2, hN.2.1, neg_neg]

/-- In suitable bases a linear symbol is the diagonal of the first coordinate and its conjugate
plus a skew part linear in the others. -/
theorem exists_frame {χ : Fin (n + 1) → (G →ₜ* Circle)}
    {L : (Fin (n + 1) → ℂ) →ₗ[ℝ] Matrix κ ι ℂ} (h : IsLinearSymbol χ ρ π L) :
    ∃ (p : ι → Prop) (_ : DecidablePred p)
      (M : (Fin n → ℂ) →ₗ[ℝ] Matrix {i // ¬p i} {i // p i} ℂ)
      (U : Matrix ι ({i // p i} ⊕ {i // ¬p i}) ℂ) (W : Matrix κ ({i // p i} ⊕ {i // ¬p i}) ℂ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      ∀ z v, L (Fin.cons z v) * U =
        W * fromBlocks (z • 1) (-(M v)ᴴ) (M v) (conj z • 1) := by
  set e₁ : Fin (n + 1) → ℂ := Fin.cons 1 0 with he₁
  set eI : Fin (n + 1) → ℂ := Fin.cons Complex.I 0 with heI
  set A := L e₁ with hA
  have hzero : linesNorm (0 : Fin n → ℂ) = 0 := by simp [linesNorm]
  have hadd : ∀ (z w : ℂ) (v v' : Fin n → ℂ),
      (Fin.cons z v + Fin.cons w v' : Fin (n + 1) → ℂ) = Fin.cons (z + w) (v + v') :=
    fun z w v v' => funext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hA₁ : Aᴴ * A = 1 := by
    rw [hA, h.conjTranspose_mul, he₁, linesNorm_cons, hzero]; simp
  have hA₂ : A * Aᴴ = 1 := by
    rw [hA, h.mul_conjTranspose, he₁, linesNorm_cons, hzero]; simp
  have hskew : ∀ w, linesNorm (e₁ + w) = linesNorm e₁ + linesNorm w →
      (Aᴴ * L w)ᴴ = -(Aᴴ * L w) := fun w hw => by
    rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose]
    exact eq_neg_of_add_eq_zero_right (h.polarization hw)
  set K := Aᴴ * L eI with hK
  have hAK : A * K = L eI := by rw [hK, ← Matrix.mul_assoc, hA₂, Matrix.one_mul]
  have hK₁ : Kᴴ = -K := hskew eI (by
    rw [he₁, heI, hadd, linesNorm_cons, linesNorm_cons, linesNorm_cons]
    simp [hzero, Complex.sq_norm, Complex.normSq_apply])
  have hK₂ : K * K = -1 := by
    have h₂ : Kᴴ * K = 1 := by
      rw [hK, Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc A, hA₂, Matrix.one_mul, h.conjTranspose_mul, heI, linesNorm_cons, hzero]
      simp
    rw [hK₁, Matrix.neg_mul] at h₂
    rw [← h₂, neg_neg]
  obtain ⟨p, _, U, hU₁, hU₂, hKU⟩ := exists_unitary_diagonal hK₁ hK₂
  have hiso : ∀ P Q : Matrix ι ι ℂ, (A * P)ᴴ * (A * Q) = Pᴴ * Q := fun P Q => by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA₁, Matrix.one_mul]
  set X : (Fin n → ℂ) → Matrix ι ι ℂ := fun v => Aᴴ * L (Fin.cons 0 v) with hX
  have hblock : ∀ v, Uᴴ * X v * U =
      fromBlocks 0 (-((Uᴴ * X v * U).toBlocks₂₁)ᴴ) (Uᴴ * X v * U).toBlocks₂₁ 0 := fun v => by
    have h₁ : (X v)ᴴ = -X v := hskew _ (by
      rw [he₁, hadd, linesNorm_cons, linesNorm_cons, linesNorm_cons]
      simp [hzero])
    have h₂ : K * X v + X v * K = 0 := by
      have := h.polarization (v := eI) (w := Fin.cons 0 v) (by
        rw [heI, hadd, linesNorm_cons, linesNorm_cons, linesNorm_cons]
        simp [hzero])
      rw [← hAK, show L (Fin.cons 0 v) = A * X v by
          rw [hX, ← Matrix.mul_assoc, hA₂, Matrix.one_mul],
        hiso, hiso, hK₁, h₁, Matrix.neg_mul, Matrix.neg_mul, ← neg_add, neg_eq_zero] at this
      exact this
    refine eq_fromBlocks_of_skew ?_ ?_
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_conjTranspose, h₁]
      simp [Matrix.mul_assoc]
    · rw [← hKU]
      calc Uᴴ * K * U * (Uᴴ * X v * U) + Uᴴ * X v * U * (Uᴴ * K * U)
          = Uᴴ * (K * X v + X v * K) * U := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU₂, Matrix.one_mul,
              Matrix.mul_add, Matrix.add_mul]
        _ = 0 := by rw [h₂, Matrix.mul_zero, Matrix.zero_mul]
  let M : (Fin n → ℂ) →ₗ[ℝ] Matrix {i // ¬p i} {i // p i} ℂ :=
    { toFun := fun v => (Uᴴ * X v * U).toBlocks₂₁
      map_add' := fun v w => by
        have : (Fin.cons 0 (v + w) : Fin (n + 1) → ℂ) = Fin.cons 0 v + Fin.cons 0 w := by
          rw [hadd, add_zero]
        simp only [hX, this, map_add, Matrix.mul_add, Matrix.add_mul]
        rfl
      map_smul' := fun r v => by
        have : (Fin.cons 0 (r • v) : Fin (n + 1) → ℂ) = r • Fin.cons 0 v :=
          funext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
        simp only [hX, this, map_smul, Matrix.mul_smul, Matrix.smul_mul]
        rfl }
  refine ⟨p, inferInstance, M, U, A * U, hU₁, hU₂, ?_, ?_, fun z v => ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA₁, Matrix.one_mul,
      hU₁]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU₂, Matrix.one_mul,
      hA₂]
  have hcons : (Fin.cons z v : Fin (n + 1) → ℂ) = z.re • e₁ + z.im • eI + Fin.cons 0 v :=
    funext fun i => by
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [e₁, eI, Complex.real_smul, Complex.re_add_im]
  have hY : Uᴴ * (z.re • (1 : Matrix ι ι ℂ) + z.im • K + X v) * U =
      fromBlocks (z • 1) (-(M v)ᴴ) (M v) (conj z • 1) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU₁, hKU, hblock v,
      ← fromBlocks_one, fromBlocks_smul, fromBlocks_smul, fromBlocks_add, fromBlocks_add]
    congr 1
    · ext a b
      simp [Matrix.one_apply]
      split_ifs <;> simp
    · simp [M]
    · simp [M]
    · ext a b
      simp [Matrix.one_apply]
      split_ifs <;> simp [Complex.ext_iff]
  rw [← hY, Matrix.mul_assoc A U, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U Uᴴ, hU₂,
    Matrix.one_mul, ← Matrix.mul_assoc, hcons, map_add, map_add, map_smul, map_smul,
    Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hAK, hX,
    ← Matrix.mul_assoc, hA₂, Matrix.one_mul, ← hA]

/-- In such bases the representations are extended by the first character. -/
theorem exists_representations {χ : Fin (n + 1) → (G →ₜ* Circle)}
    {L : (Fin (n + 1) → ℂ) →ₗ[ℝ] Matrix κ ι ℂ} (h : IsLinearSymbol χ ρ π L)
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {M : (Fin n → ℂ) →ₗ[ℝ] Matrix β α ℂ} {U : Matrix ι (α ⊕ β) ℂ} {W : Matrix κ (α ⊕ β) ℂ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (hW₁ : Wᴴ * W = 1) (hW₂ : W * Wᴴ = 1)
    (hL : ∀ z v, L (Fin.cons z v) * U =
      W * fromBlocks (z • 1) (-(M v)ᴴ) (M v) (conj z • 1)) :
    ∃ (ρ' : G →* Matrix α α ℂ) (π' : G →* Matrix β β ℂ),
      IsLinearSymbol (fun i => χ i.succ) ρ' π' M ∧
      (∀ g, ρ g * U = U * blockRep ρ' (charTwist (χ 0) π') g) ∧
      ∀ g, π g * W = W * blockRep (charTwist (χ 0) ρ') π' g := by
  set R₁ : G → Matrix (α ⊕ β) (α ⊕ β) ℂ := fun g => Uᴴ * ρ g * U with hR₁
  set R₂ : G → Matrix (α ⊕ β) (α ⊕ β) ℂ := fun g => Wᴴ * π g * W with hR₂
  have hmove : ∀ g (z : ℂ) v,
      R₂ g * fromBlocks (z • 1) (-(M v)ᴴ) (M v) (conj z • 1) =
        fromBlocks (((χ 0 g : ℂ) * z) • 1) (-(M fun i => (χ i.succ g : ℂ) * v i)ᴴ)
          (M fun i => (χ i.succ g : ℂ) * v i) (conj ((χ 0 g : ℂ) * z) • 1) * R₁ g := fun g z v => by
    have hv : (fun i => (χ i g : ℂ) * (Fin.cons z v : Fin (n + 1) → ℂ) i) =
        Fin.cons ((χ 0 g : ℂ) * z) fun i => (χ i.succ g : ℂ) * v i :=
      funext fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp
    calc R₂ g * fromBlocks (z • 1) (-(M v)ᴴ) (M v) (conj z • 1)
        = Wᴴ * (π g * L (Fin.cons z v)) * U := by
          rw [hR₂, Matrix.mul_assoc (Wᴴ * π g), ← hL]
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * (L (Fin.cons ((χ 0 g : ℂ) * z) fun i => (χ i.succ g : ℂ) * v i) * U) * R₁ g := by
          rw [h.equivariant, hv, hR₁]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU₂, Matrix.one_mul]
      _ = _ := by simp only [hL, hR₁, ← Matrix.mul_assoc, hW₁, Matrix.one_mul]
  have hc : ∀ g, (χ 0 g : ℂ) * conj (χ 0 g : ℂ) = 1 := fun g => by
    rw [Complex.mul_conj', Circle.norm_coe]; simp
  have hdiag : ∀ g, R₂ g = fromBlocks ((χ 0 g : ℂ) • 1) 0 0 (conj (χ 0 g : ℂ) • 1) * R₁ g ∧
      (R₁ g).toBlocks₁₂ = 0 ∧ (R₁ g).toBlocks₂₁ = 0 := fun g => by
    have hz0 : (fun i => (χ (Fin.succ i) g : ℂ) * (0 : Fin n → ℂ) i) = 0 := by funext i; simp
    have h₁ := hmove g 1 0
    have h₂ := hmove g Complex.I 0
    simp only [hz0, map_zero, conjTranspose_zero, neg_zero, one_smul, map_one, fromBlocks_one,
      mul_one] at h₁
    simp only [hz0, map_zero, conjTranspose_zero, neg_zero] at h₂
    rw [h₁, ← fromBlocks_toBlocks (R₁ g), fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_inj] at h₂
    refine ⟨h₁, ?_, ?_⟩
    · ext a b
      have := congrFun (congrFun h₂.2.1 a) b
      simp at this ⊢
      linear_combination this * (conj (χ 0 g : ℂ)) * Complex.I / 2 +
        (R₁ g).toBlocks₁₂ a b * Complex.I ^ 2 * hc g + (R₁ g).toBlocks₁₂ a b * Complex.I_sq
    · ext a b
      have := congrFun (congrFun h₂.2.2.1 a) b
      simp at this ⊢
      linear_combination -this * ((χ 0 g : ℂ)) * Complex.I / 2 +
        (R₁ g).toBlocks₂₁ a b * Complex.I ^ 2 * hc g + (R₁ g).toBlocks₂₁ a b * Complex.I_sq
  have hR₁block : ∀ g, R₁ g = fromBlocks (R₁ g).toBlocks₁₁ 0 0 (R₁ g).toBlocks₂₂ := fun g => by
    conv_lhs => rw [← fromBlocks_toBlocks (R₁ g), (hdiag g).2.1, (hdiag g).2.2]
  have hmul : ∀ g g', (R₁ (g * g')).toBlocks₁₁ = (R₁ g).toBlocks₁₁ * (R₁ g').toBlocks₁₁ ∧
      (R₁ (g * g')).toBlocks₂₂ = (R₁ g).toBlocks₂₂ * (R₁ g').toBlocks₂₂ := fun g g' => by
    have : R₁ (g * g') = R₁ g * R₁ g' := by
      simp only [hR₁, map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU₂, Matrix.one_mul]
    rw [this, hR₁block g, hR₁block g', fromBlocks_multiply]
    simp
  have hone : R₁ 1 = fromBlocks 1 0 0 1 := by simp [hR₁, hU₁, fromBlocks_one]
  let ρ' : G →* Matrix α α ℂ :=
    { toFun := fun g => (R₁ g).toBlocks₁₁
      map_one' := by rw [hone, toBlocks_fromBlocks₁₁]
      map_mul' := fun g g' => (hmul g g').1 }
  let π' : G →* Matrix β β ℂ :=
    { toFun := fun g => conj (χ 0 g : ℂ) • (R₁ g).toBlocks₂₂
      map_one' := by rw [hone, toBlocks_fromBlocks₂₂]; simp
      map_mul' := fun g g' => by simp [(hmul g g').2, smul_smul, mul_comm] }
  have hR₁eq : ∀ g, R₁ g = blockRep ρ' (charTwist (χ 0) π') g := fun g => by
    conv_lhs => rw [hR₁block g]
    simp [π', ρ', smul_smul, hc]
  have hR₂eq : ∀ g, R₂ g = blockRep (charTwist (χ 0) ρ') π' g := fun g => by
    rw [(hdiag g).1, hR₁block g, fromBlocks_multiply]
    simp [π', ρ']
  have hcR : Continuous R₁ := (continuous_const.matrix_mul h.continuous_source).matrix_mul
    continuous_const
  have hsq : ∀ v, (M v)ᴴ * M v = (linesNorm v : ℂ) • 1 ∧
      M v * (M v)ᴴ = (linesNorm v : ℂ) • 1 := fun v => by
    have h₀ := hL 0 v
    simp only [map_zero, zero_smul] at h₀
    have : (L (Fin.cons 0 v) * U)ᴴ * (L (Fin.cons 0 v) * U) = (linesNorm v : ℂ) • 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (L _)ᴴ,
        h.conjTranspose_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hU₁,
        linesNorm_cons]
      simp
    rw [h₀, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW₁,
      Matrix.one_mul, fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one,
      fromBlocks_smul, fromBlocks_inj] at this
    exact ⟨by simpa using this.1, by simpa using this.2.2.2⟩
  refine ⟨ρ', π', ⟨fun v => (hsq v).1, fun v => (hsq v).2, fun g v => ?_,
      continuous_matrix fun i j => hcR.matrix_elem (Sum.inl i) (Sum.inl j),
      (Complex.continuous_conj.comp (continuous_subtype_val.comp (χ 0).continuous)).smul
        (continuous_matrix fun i j => hcR.matrix_elem (Sum.inr i) (Sum.inr j))⟩,
    fun g => ?_, fun g => ?_⟩
  · have := hmove g 0 v
    rw [hR₂eq, hR₁eq, blockRep_apply, blockRep_apply, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_inj] at this
    simpa using this.2.2.1
  · rw [← hR₁eq]
    simp only [hR₁, ← Matrix.mul_assoc, hU₂, Matrix.one_mul]
  · rw [← hR₂eq]
    simp only [hR₂, ← Matrix.mul_assoc, hW₂, Matrix.one_mul]

/-- In suitable bases a linear symbol is the extension of a linear symbol on the lines after the
first by the first line. -/
theorem exists_splitting {χ : Fin (n + 1) → (G →ₜ* Circle)}
    {L : (Fin (n + 1) → ℂ) →ₗ[ℝ] Matrix κ ι ℂ} (h : IsLinearSymbol χ ρ π L) :
    ∃ (p : ι → Prop) (_ : DecidablePred p) (ρ' : G →* Matrix {i // p i} {i // p i} ℂ)
      (π' : G →* Matrix {i // ¬p i} {i // ¬p i} ℂ)
      (M : (Fin n → ℂ) →ₗ[ℝ] Matrix {i // ¬p i} {i // p i} ℂ)
      (U : Matrix ι ({i // p i} ⊕ {i // ¬p i}) ℂ) (W : Matrix κ ({i // p i} ⊕ {i // ¬p i}) ℂ),
      IsLinearSymbol (fun i => χ i.succ) ρ' π' M ∧
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ g, ρ g * U = U * blockRep ρ' (charTwist (χ 0) π') g) ∧
      (∀ g, π g * W = W * blockRep (charTwist (χ 0) ρ') π' g) ∧
      ∀ z v, L (Fin.cons z v) * U =
        W * fromBlocks (z • 1) (-(M v)ᴴ) (M v) (conj z • 1) := by
  obtain ⟨p, hp, M, U, W, hU₁, hU₂, hW₁, hW₂, hL⟩ := h.exists_frame
  obtain ⟨ρ', π', hM, hρ, hπ⟩ := h.exists_representations hU₁ hU₂ hW₁ hW₂ hL
  exact ⟨p, hp, ρ', π', M, U, W, hM, hU₁, hU₂, hW₁, hW₂, hρ, hπ, hL⟩

end IsLinearSymbol

end KTheory
