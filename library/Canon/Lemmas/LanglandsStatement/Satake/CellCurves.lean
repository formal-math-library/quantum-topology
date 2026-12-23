/-
One-parameter subgroups of jets through the root vectors of the cell.
-/
import Canon.LanglandsStatement.Satake.AmbientMaps
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ArcDensity
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootCurve
import Canon.Lemmas.LanglandsStatement.Satake.CellFields
import Mathlib.Algebra.Polynomial.Derivation

/-!
# One-parameter subgroups of the cell

For a root vector `ξ` the curve `T ↦ exp (T t^s ξ)` is a point of the jets with values in `k[T]`.
Its matrix `G` on the slots of the weight bases has `G' = G A`, `A` the block matrix of `t^s ξ`,
and `G(0) = 1`; so `G` keeps the slots outside the lattice and is invertible on the others, as
`GrassmannianChart.derivation_apply_algHom` asks.

## Main definitions

* `LanglandsStatement.MatrixRealisation.blockJetMatrix`: the matrix of a jet in blocks.

## Main results

* `Polynomial.matrix_eq_zero_of_derivative_eq_mul`: uniqueness for `Y' = Y A`.
* `LanglandsStatement.MatrixRealisation.exists_cellCurve`: the curves.
-/

universe u

noncomputable section

open WithConv
open scoped Matrix

namespace Polynomial

variable {k : Type*} [Field k] [CharZero k] {m n : Type*} [Fintype n]

/-- A solution of `Y' = Y A` that starts at zero is zero. -/
theorem matrix_eq_zero_of_derivative_eq_mul {Y : Matrix m n k[X]} {A : Matrix n n k}
    (h : Y.map derivative = Y * A.map C) (h0 : Y.map (eval 0) = 0) : Y = 0 := by
  have key : ∀ (i : ℕ) p q, (Y p q).coeff i = 0 := by
    intro i
    induction i with
    | zero =>
      intro p q
      rw [coeff_zero_eq_eval_zero]
      exact congrFun (congrFun h0 p) q
    | succ i ih =>
      intro p q
      have e := congrArg (fun y : k[X] => y.coeff i) (congrFun (congrFun h p) q)
      simp only [Matrix.map_apply, coeff_derivative, Matrix.mul_apply, finsetSum_coeff,
        coeff_mul_C, ih, zero_mul, Finset.sum_const_zero] at e
      exact (mul_eq_zero.1 e).resolve_right (Nat.cast_add_one_ne_zero i)
  exact Matrix.ext fun p q => Polynomial.ext fun i => (key i p q).trans (coeff_zero i).symm

/-- A solution of `G' = G A` that starts at one has a left inverse. -/
theorem exists_leftInverse_of_derivative_eq_mul [DecidableEq n] {G : Matrix n n k[X]}
    {A : Matrix n n k} (h : G.map derivative = G * A.map C) (h0 : G.map (eval 0) = 1) :
    ∃ G' : Matrix n n k[X], G' * G = 1 := by
  have hC : (A.map C).map derivative = 0 := Matrix.ext fun p q => derivative_C
  have hd : ∀ M N : Matrix n n k[X],
      (M * N).map derivative = M.map derivative * N + M * N.map derivative :=
    fun M N => GrassmannianChart.map_derivation_mul derivative' M N
  have he : ∀ M N : Matrix n n k[X],
      (M * N).map (eval 0) = M.map (eval 0) * N.map (eval 0) := fun M N =>
    Matrix.map_mul (f := evalRingHom (0 : k))
  have hcomm : A.map C * G = G * A.map C := sub_eq_zero.1 <|
    matrix_eq_zero_of_derivative_eq_mul (A := A)
      (by simp only [Matrix.map_sub _ (map_sub derivative), hd, hC, h, Matrix.zero_mul,
            Matrix.mul_zero, zero_add, add_zero, Matrix.sub_mul, Matrix.mul_assoc])
      (by
        rw [Matrix.map_sub (eval 0) (map_sub (evalRingHom (0 : k))), he, he, h0, mul_one, one_mul, sub_self])
  let G' : Matrix n n k[X] := G.map fun p => p.comp (-X)
  have hG' : G'.map derivative = -(G' * A.map C) := by
    ext p q
    have e := congrArg (fun y : k[X] => y.comp (-X)) (congrFun (congrFun h p) q)
    simp only [Matrix.map_apply, Matrix.mul_apply, sum_comp, mul_comp, C_comp] at e
    simp [G', derivative_comp, e, Matrix.mul_apply]
  refine ⟨G', sub_eq_zero.1 (matrix_eq_zero_of_derivative_eq_mul (A := (0 : Matrix n n k)) ?_ ?_)⟩
  · have h1 : (1 : Matrix n n k[X]).map derivative = 0 :=
      Matrix.ext fun p q => by by_cases e : p = q <;> simp [e]
    simp only [Matrix.map_sub _ (map_sub derivative), hd, hG', h, h1, sub_zero, Matrix.neg_mul,
      Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
    rw [Matrix.mul_assoc, hcomm, neg_add_cancel]
  · have h2 : G'.map (eval 0) = 1 := by
      rw [← h0]
      exact Matrix.ext fun p q => by simp [G']
    rw [Matrix.map_sub (eval 0) (map_sub (evalRingHom (0 : k))), he, h2, h0, mul_one,
      Matrix.map_one _ eval_zero eval_one, sub_self]

/-- Substituting `T t^s` for the variable, then differentiating in `T`. -/
theorem derivative_coeff_aeval {R : Type*} [CommRing R] (s : ℕ) (f : R[X]) (i : ℕ) :
    derivative (PowerSeries.coeff i
        (aeval (R := R) (PowerSeries.C (X : R[X]) * PowerSeries.X ^ s) f)) =
      if s ≤ i then PowerSeries.coeff (i - s)
        (aeval (R := R) (PowerSeries.C (X : R[X]) * PowerSeries.X ^ s) (derivative f)) else 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => split_ifs with h <;> simp_all
  | monomial e c =>
    have hcoeff : ∀ (e : ℕ) (c : R) (i : ℕ), PowerSeries.coeff i
        (aeval (R := R) (PowerSeries.C (X : R[X]) * PowerSeries.X ^ s) (monomial e c)) =
          if i = s * e then C c * X ^ e else 0 := fun e c i => by
      rw [aeval_monomial, mul_pow, ← map_pow, ← pow_mul, ← mul_assoc]
      rw [PowerSeries.algebraMap_apply, Polynomial.algebraMap_eq, ← map_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [hcoeff, derivative_monomial, hcoeff]
    rcases e with _ | e
    · split_ifs <;> simp
    · have hiff : (i = s * (e + 1)) ↔ (s ≤ i ∧ i - s = s * e) := by
        rw [mul_add, mul_one]; omega
      by_cases hi : i = s * (e + 1)
      · obtain ⟨h1, h2⟩ := hiff.1 hi
        rw [if_pos hi, if_pos h1, if_pos (by simpa using h2)]
        simp [derivative_mul, mul_assoc]
      · rw [if_neg hi, derivative_zero]
        split_ifs with h1 h2
        · exact absurd (hiff.2 ⟨h1, by simpa using h2⟩) hi
        · rfl
        · rfl

end Polynomial

namespace LanglandsStatement.MatrixRealisation

open Polynomial AlgebraicGeometry HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (ν : X →+ ℤ) (N : ℕ)

/-- The matrix of a jet on the slots of the weight bases, in blocks. -/
def blockJetMatrix {R : Type u} [CommRing R] [Algebra k R]
    (γ : JetAlgebra k H (2 * N) →ₐ[k] R) (j : Fin ρ.count) :
    Matrix (LatticeSlot F ν N j ⊕ OtherSlot F ν N j) (LatticeSlot F ν N j ⊕ OtherSlot F ν N j) R :=
  ((slotShift N (F j).basis 0).map (algebraMap k R) * (ρ.jetMatrix j N).map γ *
    (slotShift N (F j).inv 0).map (algebraMap k R)).submatrix (Equiv.sumCompl _) (Equiv.sumCompl _)

variable [CharZero k]

omit [IsAlgClosed k] in
/-- The curve of a point derivation differentiates by left multiplication with its matrix. -/
theorem derivative_expCurve_coeff (ξ : PointDerivation k H)
    (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0) (j : Fin ρ.count)
    (a b : Fin (ρ.size j)) :
    derivative (expCurve ξ hξ (ρ.coeff j a b)) =
      ∑ l, C (FDComod.formMatrix (ρ.coeff j) (toConv (PointDerivation.toForm k H ξ)) a l) *
        expCurve ξ hξ (ρ.coeff j l b) := by
  refine Polynomial.ext fun i => ?_
  simp only [coeff_derivative, finsetSum_coeff, coeff_C_mul, coeff_expCurve]
  rw [pow_succ', ← FDComod.formMatrix_apply (ρ.coeff j) _ a b,
    FDComod.formMatrix_mul (ρ.isComatrix j), Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [FDComod.formMatrix_apply, FDComod.formMatrix_apply, Nat.factorial_succ, Nat.cast_mul,
    mul_inv]
  have : ((i : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero i
  push_cast
  field_simp

/-- A vector of non-zero weight has a locally nilpotent invariant derivation. -/
theorem exists_iterate_eq_zero_of_mem_weightSpace [Algebra.FiniteType k H] {α : X} (hα : α ≠ 0) {ξ : PointDerivation k H}
    (hξ : ξ ∈ P.weightSpace α) (f : H) :
    ∃ n, (invariantDerivation k H ξ)^[n] f = 0 := by
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hα
  refine exists_iterate_invariantDerivation_eq_zero (h := torusLie P.torus l) (c := l α) ?_
    (P.mem_weightSpace_iff_forall_lie.1 hξ l) f
  simpa using hl

/-- **The one-parameter subgroup of jets of a root vector times `t^s`.** -/
theorem exists_cellCurve [Algebra.FiniteType k H] {α : X} (hα : α ≠ 0) {ξ : PointDerivation k H}
    (hξ : ξ ∈ P.weightSpace α) {s : ℕ} (hs : (s : ℤ) ≤ ν α) :
    ∃ γ : JetAlgebra k H (2 * N) →ₐ[k] k[X],
      (∀ D : Derivation k H H, (∀ f, D f = TensorProduct.lid k H
          ((PointDerivation.toForm k H ξ).rTensor H (Coalgebra.comul f))) → ∀ h, ∀ n < 2 * N,
        derivative (γ (JetAlgebra.coordinate h n)) =
          if s ≤ n then γ (JetAlgebra.coordinate (D h) (n - s)) else 0) ∧ ∀ j,
      (blockJetMatrix F ν N γ j).map derivative =
          blockJetMatrix F ν N γ j * (cellBlock F ν N ξ s j).map C ∧
      (blockJetMatrix F ν N γ j).map (eval 0) = 1 ∧
      (blockJetMatrix F ν N γ j).toBlocks₂₁ = 0 ∧
      ∃ G' : Matrix (LatticeSlot F ν N j) (LatticeSlot F ν N j) k[X],
        G' * (blockJetMatrix F ν N γ j).toBlocks₁₁ = 1 := by
  classical
  have hnil := exists_iterate_eq_zero_of_mem_weightSpace hα hξ
  let τ : k[X] →ₐ[k] PowerSeries k[X] :=
    aeval (PowerSeries.C (Polynomial.X : k[X]) * PowerSeries.X ^ s)
  let Ψ : H →ₐ[k] PowerSeries k[X] := τ.comp (expCurve ξ hnil)
  obtain ⟨γ, hγ⟩ := JetAlgebra.exists_of_truncated (k := k) (m := 2 * N) (fun h => Ψ h)
    (fun a b i _ => by rw [map_add, map_add])
    (fun c a i _ => by rw [map_smul]; exact LinearMap.map_smul_of_tower _ _ _)
    (fun i _ => by rw [map_one]) (fun a b i _ => by rw [map_mul])
  have hexp : ∀ D : Derivation k H H, (∀ f, D f = TensorProduct.lid k H
      ((PointDerivation.toForm k H ξ).rTensor H (Coalgebra.comul f))) →
        ∀ f, derivative (expCurve ξ hnil f) = expCurve ξ hnil (D f) := fun D hD f => by
    refine Polynomial.ext fun i => ?_
    rw [coeff_derivative, coeff_expCurve, coeff_expCurve, pow_succ', LinearMap.convMul_apply, hD,
      show (toConv (PointDerivation.toForm k H ξ) ^ i).ofConv (TensorProduct.lid k H
          ((PointDerivation.toForm k H ξ).rTensor H (Coalgebra.comul f))) =
        LinearMap.mul' k k (TensorProduct.map (PointDerivation.toForm k H ξ)
          (toConv (PointDerivation.toForm k H ξ) ^ i).ofConv (Coalgebra.comul f)) from by
        induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add a b ha hb => simp only [map_add, ha, hb],
      Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have : ((i : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero i
    push_cast
    field_simp
  refine ⟨γ, fun D hD h n hn => ?_, fun j => ?_⟩
  · rw [hγ h n hn]
    change derivative (PowerSeries.coeff n (τ (expCurve ξ hnil h))) = _
    rw [derivative_coeff_aeval, hexp D hD]
    split_ifs with hsn
    · exact (hγ (D h) (n - s) (by omega)).symm
    · rfl
  set J := (ρ.jetMatrix j N).map γ
  set M : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) k := FDComod.formMatrix (ρ.coeff j) (toConv (PointDerivation.toForm k H ξ))
  have hJapply : ∀ p q, J p q = if p.down.2 ≤ q.down.2 then
      PowerSeries.coeff (q.down.2.1 - p.down.2.1) (Ψ (ρ.coeff j q.down.1 p.down.1)) else 0 := by
    intro p q
    simp only [J, Matrix.map_apply, jetMatrix, Matrix.of_apply]
    split_ifs with h
    · exact hγ _ _ (by omega)
    · exact map_zero γ
  have hJ : J.map derivative = J * (slotShift N M s).map C := by
    ext ⟨b, m⟩ ⟨a, m'⟩ : 1
    rw [Matrix.map_apply, Matrix.mul_apply, ← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.ulift_symm_apply, hJapply, Matrix.map_apply, slotShift, Matrix.of_apply]
    by_cases h : m.1 + s ≤ m'.1
    · rw [if_pos (Fin.le_def.2 (by omega))]
      change derivative (PowerSeries.coeff _ (τ (expCurve ξ hnil _))) = _
      rw [derivative_coeff_aeval, if_pos (by omega), derivative_expCurve_coeff, map_sum,
        map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single ⟨m' - s, by omega⟩
        (fun q _ hq => by
          have e : ¬(m'.1 = q.1 + s) := fun e => hq (Fin.ext (by simp only; omega))
          rw [if_neg e, map_zero, mul_zero])
        (fun hq => absurd (Finset.mem_univ _) hq)]
      have e1 : m ≤ (⟨m' - s, by omega⟩ : Fin (2 * N)) := Fin.le_def.2 (by simp only; omega)
      have e2 : m'.1 = (⟨m' - s, by omega⟩ : Fin (2 * N)).1 + s := by simp only; omega
      rw [if_pos e1, if_pos e2, map_mul, aeval_C, PowerSeries.algebraMap_apply,
        Polynomial.algebraMap_eq, PowerSeries.coeff_C_mul, mul_comm]
      simp only [Ψ, τ, AlgHom.comp_apply]
      rw [show m'.1 - m.1 - s = m'.1 - s - m.1 by omega]
    · have hl : derivative (if m ≤ m' then
          PowerSeries.coeff (m'.1 - m.1) (Ψ (ρ.coeff j a b)) else 0) = 0 := by
        split_ifs with h'
        · change derivative (PowerSeries.coeff _ (τ (expCurve ξ hnil _))) = _
          rw [derivative_coeff_aeval, if_neg]
          have := Fin.le_def.1 h'
          omega
        · exact derivative_zero
      rw [hl]
      refine (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun q _ => ?_).symm
      by_cases hq : m'.1 = q.1 + s
      · rw [if_neg fun e => h (by have := Fin.le_def.1 e; omega), zero_mul]
      · rw [if_neg hq, map_zero, mul_zero]
  have hJ0 : J.map (eval 0) = 1 := by
    ext ⟨b, m⟩ ⟨a, m'⟩ : 1
    have hΨ : ∀ i : ℕ, eval 0 (PowerSeries.coeff i (Ψ (ρ.coeff j a b))) =
        if i = 0 then (if a = b then (1 : k) else 0) else 0 := by
      intro i
      have e : ∀ f : k[X], eval 0 (PowerSeries.coeff i (τ f)) =
          if i = 0 then f.coeff 0 else 0 := by
        intro f
        induction f using Polynomial.induction_on' with
        | add f g hf hg => split_ifs with h <;> simp_all
        | monomial e c =>
          simp only [τ, aeval_monomial, mul_pow, ← map_pow, ← pow_mul]
          rw [PowerSeries.algebraMap_apply, Polynomial.algebraMap_eq, ← mul_assoc,
            ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          rcases e with _ | e <;> simp <;> split_ifs <;> simp [*]
      rw [show Ψ (ρ.coeff j a b) = τ (expCurve ξ hnil (ρ.coeff j a b)) from rfl, e, coeff_expCurve,
        pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, LinearMap.convOne_apply,
        (ρ.isComatrix j).2]
      simp
    rw [Matrix.map_apply, hJapply, Matrix.one_apply]
    simp only [ULift.up_inj, Prod.mk.injEq]
    by_cases h : m ≤ m'
    · rw [if_pos h, hΨ]
      have := Fin.le_def.1 h
      by_cases hm : m' = m
      · subst hm
        simp [eq_comm]
      · rw [if_neg (fun e => hm (Fin.ext (by omega))), if_neg (fun e => hm e.2.symm)]
    · rw [if_neg h, eval_zero, if_neg fun e => h e.2.le]
  set G := blockJetMatrix F ν N γ j
  have hinv : (slotShift N (F j).inv 0).map C * (slotShift N (F j).basis 0).map C = 1 := by
    rw [← Matrix.map_mul, slotShift_mul_slotShift, (F j).mul_inv, zero_add, slotShift_one,
      Matrix.map_one _ (map_zero C) (map_one C)]
  have hG : G.map derivative = G * (cellBlock F ν N ξ s j).map C := by
    change (Matrix.map _ derivative) = _ * (Matrix.submatrix _ _ _).map C
    simp only [blockJetMatrix, G, ← Matrix.submatrix_map, Matrix.submatrix_mul_equiv]
    refine congrArg (fun Z => Matrix.submatrix Z _ _) ?_
    have hC : ∀ Z : Matrix (ρ.Slots j N) (ρ.Slots j N) k, (Z.map C).map derivative = 0 :=
      fun Z => Matrix.ext fun p q => derivative_C
    have hd : ∀ U V : Matrix (ρ.Slots j N) (ρ.Slots j N) k[X],
        (U * V).map derivative = U.map derivative * V + U * V.map derivative :=
      fun U V => GrassmannianChart.map_derivation_mul derivative' U V
    simp only [Polynomial.algebraMap_eq, hd, hC, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      add_zero]
    rw [hJ, slotShift_lieMatrix, Matrix.map_mul, Matrix.map_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ ((slotShift N (F j).inv 0).map C) ((slotShift N (F j).basis 0).map C),
      hinv, Matrix.mul_one]
  have hG0 : G.map (eval 0) = 1 := by
    simp only [G, blockJetMatrix, ← Matrix.submatrix_map]
    rw [show (((slotShift N (F j).basis 0).map (algebraMap k k[X]) * J *
        (slotShift N (F j).inv 0).map (algebraMap k k[X])).map (eval 0)) =
      slotShift N (F j).basis 0 * J.map (eval 0) * slotShift N (F j).inv 0 from ?_, hJ0,
      Matrix.mul_one, slotShift_mul_slotShift, (F j).inv_mul, zero_add, slotShift_one,
      Matrix.submatrix_one_equiv]
    rw [← coe_evalRingHom, Matrix.map_mul, Matrix.map_mul]
    simp [Matrix.map_map, Function.comp_def]
  refine ⟨hG, hG0, ?_⟩
  have h21 := cellBlock_toBlocks₂₁ F ν N hξ hs j
  set A := cellBlock F ν N ξ s j
  have hblocks : Matrix.fromBlocks (G.toBlocks₁₁.map derivative) (G.toBlocks₁₂.map derivative)
        (G.toBlocks₂₁.map derivative) (G.toBlocks₂₂.map derivative) =
      Matrix.fromBlocks (G.toBlocks₁₁ * A.toBlocks₁₁.map C)
        (G.toBlocks₁₁ * A.toBlocks₁₂.map C + G.toBlocks₁₂ * A.toBlocks₂₂.map C)
        (G.toBlocks₂₁ * A.toBlocks₁₁.map C)
        (G.toBlocks₂₁ * A.toBlocks₁₂.map C + G.toBlocks₂₂ * A.toBlocks₂₂.map C) := by
    have h := hG
    rw [← Matrix.fromBlocks_toBlocks G, ← Matrix.fromBlocks_toBlocks A, h21] at h
    simpa [Matrix.fromBlocks_map, Matrix.fromBlocks_multiply] using h
  have e0 := hG0
  rw [← Matrix.fromBlocks_toBlocks G, Matrix.fromBlocks_map, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj] at e0
  obtain ⟨h11, -, h21', -⟩ := Matrix.fromBlocks_inj.1 hblocks
  have hz : G.toBlocks₂₁ = 0 := matrix_eq_zero_of_derivative_eq_mul h21' e0.2.2.1
  exact ⟨hz, exists_leftInverse_of_derivative_eq_mul h11 e0.1⟩

end LanglandsStatement.MatrixRealisation
