import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# A presentation of `SL(2, ℤ)` on two transvections

The matrices `!![1, 1; 0, 1]` and `!![1, 0; -1, 1]` generate `SL(2, ℤ)` subject only to the
braid relation and the vanishing of the sixth power of their product.

With `x = aba` and `y = ab` every word is `x ^ 2` to some power, times a power of `y`, times a
product of blocks `xy` and `xy²`, times a power of `x`; such a product of blocks is, up to sign, a
matrix with positive diagonal and non-positive, not both vanishing, other entries.

## Main results

* `Matrix.SpecialLinearGroup.surjective_of_transvections`
* `Matrix.SpecialLinearGroup.ker_eq_normalClosure_of_transvections`
-/

open Matrix MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- The two relators. -/
def transvectionRelators : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ 6}

section Words

variable {P : Type*} [Group P] (x y : P)

/-- The product of the blocks `x * y` and `x * y * y` named by a list. -/
def blockProd : List Bool → P
  | [] => 1
  | b :: L => (if b then x * y else x * y * y) * blockProd L

/-- The elements that have a normal form. -/
def HasNormalForm (g : P) : Prop :=
  ∃ (e : ℕ) (i : Fin 3) (L : List Bool) (f : Fin 2),
    g = (x * x) ^ e * y ^ (i : ℕ) * blockProd x y L * x ^ (f : ℕ)

variable {x y} (h : y * y * y = x * x)

include h

/-- Multiplying by `y` keeps normal forms. -/
theorem HasNormalForm.mul_y {g : P} (hg : HasNormalForm x y g) : HasNormalForm x y (y * g) := by
  obtain ⟨e, i, L, f, rfl⟩ := hg
  have hc : y * (x * x) ^ e = (x * x) ^ e * y :=
    (Commute.pow_right (show Commute y (x * x) by rw [← h]; simp [Commute, SemiconjBy, mul_assoc])
      e).eq
  fin_cases i
  · exact ⟨e, 1, L, f, by simp [← mul_assoc, hc]⟩
  · exact ⟨e, 2, L, f, by simp [← mul_assoc, hc, pow_two]⟩
  · refine ⟨e + 1, 0, L, f, ?_⟩
    simp only [← mul_assoc, hc, pow_succ, pow_zero, one_mul, mul_one, Fin.val_zero]
    simp only [mul_assoc, ← h]

omit h in
/-- Multiplying by `x` keeps normal forms. -/
theorem HasNormalForm.mul_x {g : P} (hg : HasNormalForm x y g) : HasNormalForm x y (x * g) := by
  obtain ⟨e, i, L, f, rfl⟩ := hg
  have hc : x * (x * x) ^ e = (x * x) ^ e * x :=
    (Commute.pow_right (show Commute x (x * x) by simp [Commute, SemiconjBy, mul_assoc]) e).eq
  fin_cases i
  · rcases L with - | ⟨b, L⟩
    · fin_cases f
      · exact ⟨e, 0, [], 1, by simp [hc, blockProd]⟩
      · exact ⟨e + 1, 0, [], 0, by simp [← mul_assoc, hc, blockProd, pow_succ]⟩
    · cases b
      · exact ⟨e + 1, 2, L, f, by simp [← mul_assoc, hc, blockProd, pow_succ]⟩
      · exact ⟨e + 1, 1, L, f, by simp [← mul_assoc, hc, blockProd, pow_succ]⟩
  · exact ⟨e, 0, true :: L, f, by simp [← mul_assoc, hc, blockProd]⟩
  · exact ⟨e, 0, false :: L, f, by simp [← mul_assoc, hc, blockProd, pow_two]⟩

/-- If `x` and `y` have finite order and generate, every element has a normal form. -/
theorem hasNormalForm (hx : x ^ 4 = 1) (hy : y ^ 6 = 1)
    (htop : Subgroup.closure {x, y} = ⊤) (g : P) : HasNormalForm x y g := by
  suffices ∀ g' ∈ Subgroup.closure ({x, y} : Set P),
      ∀ w, HasNormalForm x y w → HasNormalForm x y (g' * w) by
    simpa using this g (htop ▸ Subgroup.mem_top g) 1 ⟨0, 0, [], 0, by simp [blockProd]⟩
  intro g' hg'
  have hpow : ∀ (n : ℕ) w, HasNormalForm x y w →
      HasNormalForm x y (x ^ n * w) ∧ HasNormalForm x y (y ^ n * w) := by
    intro n
    induction n with
    | zero => intro w hw; simp [hw]
    | succ n ih =>
      intro w hw
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact ⟨(ih w hw).1.mul_x, (ih w hw).2.mul_y h⟩
  induction hg' using Subgroup.closure_induction'' with
  | one => simp
  | mul a b _ _ ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb w hw)
  | mem a ha =>
    intro w hw
    rcases ha with rfl | rfl
    · exact hw.mul_x
    · exact hw.mul_y h
  | inv_mem a ha =>
    intro w hw
    rcases ha with rfl | rfl
    · rw [inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hx] : a * a ^ 3 = 1)]
      exact (hpow 3 w hw).1
    · rw [inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hy] : a * a ^ 5 = 1)]
      exact (hpow 5 w hw).2

end Words

/-- The matrix of `x = aba`. -/
def orderFour : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The matrix of `y = ab`. -/
def orderSix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 1]

/-- A product of blocks has the signs of a non-trivial element. -/
theorem blockProd_shape {x y : SL(2, ℤ)} (hx : (x : Matrix (Fin 2) (Fin 2) ℤ) = orderFour)
    (hy : (y : Matrix (Fin 2) (Fin 2) ℤ) = orderSix) : ∀ L : List Bool, L ≠ [] →
      ∃ a b c d : ℤ, 1 ≤ a ∧ b ≤ 0 ∧ c ≤ 0 ∧ 1 ≤ d ∧ b + c < 0 ∧
        ((blockProd x y L : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          (-1 : ℤ) ^ L.length • !![a, b; c, d]
  | [], h => absurd rfl h
  | e :: L, _ => by
    have hhead : ((if e then x * y else x * y * y : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        (-1 : ℤ) • (if e then !![1, -1; 0, 1] else !![1, 0; -1, 1]) := by
      cases e <;> simp [hx, hy, orderFour, orderSix]
    rcases eq_or_ne L [] with rfl | hL
    · cases e
      · refine ⟨1, 0, -1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        simpa [blockProd] using hhead
      · refine ⟨1, -1, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        simpa [blockProd] using hhead
    · obtain ⟨a, b, c, d, ha, hb, hc, hd, hbc, hM⟩ := blockProd_shape hx hy L hL
      cases e
      · refine ⟨a, b, c - a, d - b, ha, hb, by omega, by omega, by omega, ?_⟩
        rw [blockProd, coe_mul, hhead, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          List.length_cons, pow_succ']
        congr 1
        simp
        omega
      · refine ⟨a - c, b - d, c, d, by omega, by omega, hc, hd, by omega, ?_⟩
        rw [blockProd, coe_mul, hhead, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          List.length_cons, pow_succ']
        congr 1
        simp
        omega

variable {φ : FreeGroup (Fin 2) →* SL(2, ℤ)}
  (h₀ : ((φ (FreeGroup.of 0) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1])
  (h₁ : ((φ (FreeGroup.of 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1])

include h₀ h₁

/-- The two transvections generate `SL(2, ℤ)`. -/
theorem surjective_of_transvections : Function.Surjective φ := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SpecialLinearGroup.SL2Z_generators,
    Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  constructor
  · refine ⟨(FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0)⁻¹, ?_⟩
    rw [map_inv, inv_eq_iff_eq_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h₀, h₁, coe_inv, Matrix.adjugate_fin_two, ModularGroup.coe_S]
  · refine ⟨FreeGroup.of 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h₀, ModularGroup.coe_T]

/-- The braid relation and the sixth power of the product present `SL(2, ℤ)`. -/
theorem ker_eq_normalClosure_of_transvections :
    φ.ker = Subgroup.normalClosure transvectionRelators := by
  have hle : Subgroup.normalClosure transvectionRelators ≤ φ.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ (rfl | rfl)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      apply Subtype.ext
      simp [h₀, h₁]
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      apply Subtype.ext
      simp [h₀, h₁, pow_succ, Matrix.one_fin_two]
  refine le_antisymm (fun g hg => ?_) hle
  let μ := QuotientGroup.mk' (Subgroup.normalClosure transvectionRelators)
  let ψ := QuotientGroup.lift (Subgroup.normalClosure transvectionRelators) φ hle
  set a := μ (FreeGroup.of 0) with ha
  set b := μ (FreeGroup.of 1) with hb
  have hbraid : a * b * a = b * a * b := by
    rw [ha, hb, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    refine (QuotientGroup.eq_iff_div_mem).2 (Subgroup.subset_normalClosure (Or.inl ?_))
    rw [div_eq_mul_inv]
  have hsix : (a * b) ^ 6 = 1 := by
    rw [ha, hb, ← map_mul, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inr rfl))
  set x := a * b * a with hx
  set y := a * b with hy
  have h : y * y * y = x * x := by
    calc y * y * y = a * b * a * (b * a * b) := by simp only [hy, mul_assoc]
      _ = x * x := by rw [← hbraid]
  have htop : Subgroup.closure {x, y} = ⊤ := by
    have hxm : x ∈ Subgroup.closure {x, y} := Subgroup.subset_closure (Or.inl rfl)
    have hym : y ∈ Subgroup.closure {x, y} := Subgroup.subset_closure (Or.inr rfl)
    have ha' : a ∈ Subgroup.closure {x, y} := by
      have : a = y⁻¹ * x := by rw [hx, inv_mul_cancel_left]
      rw [this]; exact mul_mem (inv_mem hym) hxm
    have hb' : b ∈ Subgroup.closure {x, y} := by
      have : b = a⁻¹ * y := by rw [hy, inv_mul_cancel_left]
      rw [this]; exact mul_mem (inv_mem ha') hym
    rw [eq_top_iff, ← MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective _),
      MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i
    exacts [ha', hb']
  have hx4 : x ^ 4 = 1 := by
    rw [show x ^ 4 = (x * x) ^ 2 by rw [← pow_two, ← pow_mul], ← h,
      show y * y * y = y ^ 3 by rw [pow_succ, pow_two], ← pow_mul]
    exact hsix
  obtain ⟨e, i, L, f, hnf⟩ := hasNormalForm h hx4 hsix htop (μ g)
  have hX : ((ψ x : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = orderFour := by
    simp [ψ, μ, hx, hy, ha, hb, h₀, h₁, orderFour]
  have hY : ((ψ y : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = orderSix := by
    simp [ψ, μ, hy, ha, hb, h₀, h₁, orderSix]
  have hblocks : ψ (blockProd x y L) = blockProd (ψ x) (ψ y) L := by
    clear hnf
    induction L with
    | nil => simp [blockProd]
    | cons c L ih => cases c <;> simp [blockProd, ih]
  have hone : ψ (μ g) = 1 := hg
  rw [hnf] at hone
  have hmat := congrArg (fun M : SL(2, ℤ) => (M : Matrix (Fin 2) (Fin 2) ℤ)) hone
  simp only [map_mul, map_pow, hblocks, coe_mul, coe_pow, hX, hY, coe_one] at hmat
  have hXX : orderFour * orderFour = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [orderFour]
  rw [hXX] at hmat
  have hL : L = [] := by
    by_contra hL
    obtain ⟨p, q, r, s, hp, hq, hr, hs, hqr, hM⟩ := blockProd_shape hX hY L hL
    rw [hM] at hmat
    rcases neg_one_pow_eq_or ℤ L.length with hsn | hsn <;>
    rcases neg_one_pow_eq_or (Matrix (Fin 2) (Fin 2) ℤ) e with hen | hen <;>
    rw [hsn, hen] at hmat <;> fin_cases i <;> fin_cases f <;>
    · simp [orderFour, orderSix, pow_two, ← Matrix.ext_iff, Fin.forall_fin_two] at hmat
      omega
  subst hL
  have hif : (i : ℕ) = 0 ∧ (f : ℕ) = 0 := by
    rcases neg_one_pow_eq_or (Matrix (Fin 2) (Fin 2) ℤ) e with hen | hen <;>
    rw [hen] at hmat <;> fin_cases i <;> fin_cases f <;>
    first
      | exact ⟨rfl, rfl⟩
      | (exfalso
         simp [orderFour, orderSix, blockProd, pow_two, ← Matrix.ext_iff, Fin.forall_fin_two]
           at hmat)
  rw [hif.1, hif.2] at hmat hnf
  simp only [blockProd, coe_one, pow_zero, mul_one] at hmat hnf
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | hodd
  · rw [← two_mul, pow_mul, show (x * x) ^ 2 = x ^ 4 by rw [← pow_two, ← pow_mul], hx4,
      one_pow] at hnf
    exact (QuotientGroup.eq_one_iff g).1 hnf
  · rw [hodd.neg_one_pow] at hmat
    exact absurd (congrFun (congrFun hmat 0) 0) (by simp)

end Matrix.SpecialLinearGroup
