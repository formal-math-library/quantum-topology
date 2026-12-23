/-
The transition matrices of frames as polynomials in the coordinates.
-/
import Canon.Lemmas.FockGoncharov.Crossing
import Canon.Lemmas.FockGoncharov.PositiveFrame
import Canon.Lemmas.FockGoncharov.Transition.PositiveMinors

/-!
# Universal transition matrices

Over any field the frame of the next side of a generic triangle of flags is, up to a scalar, a
fixed polynomial matrix in the vertex ratios times the frame of the side, and the two frames of
a side of two triangles differ by a fixed polynomial matrix in the edge ratios.  The matrices are
defined over every commutative ring and commute with homomorphisms of rings.

## Main statements

* `FockGoncharov.frameMatrix_rotateFrames`: the turn.
* `FockGoncharov.frameMatrix_crossing_of_edgeFraction`: the crossing.
* `FockGoncharov.map_turnMatrix`, `map_crossMatrix`: naturality.
-/

open Matrix

namespace FockGoncharov

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- The ratio of two factors of the three-term relation, as a product of vertex ratios. -/
def factorProd (X : ℕ → ℕ → ℕ → R) (a b c : ℕ) : R :=
  ∏ j ∈ Finset.range b, X (a + j + 1) (b - j) (c + 1)

/-- The coefficients of the form `(a, b, c)` in the basis of forms of the side, up to a factor
depending on `c`. -/
def formExpansion (X : ℕ → ℕ → ℕ → R) : ℕ → ℕ → ℕ → Fin m → R
  | 0, a, _ => fun j => if (j : ℕ) = a then 1 else 0
  | c + 1, a, b => fun j =>
      factorProd X a b c * (formExpansion X c a (b + 1) j + formExpansion X c (a + 1) b j)

/-- The matrix of the turn to the next side. -/
def turnMatrix (X : ℕ → ℕ → ℕ → R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => (-1) ^ (i : ℕ) *
    (∏ k ∈ Finset.univ.erase i, formExpansion X (m - 1 - (k : ℕ)) 0 k
      (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩ : Fin m)) *
    formExpansion X (m - 1 - (i : ℕ)) 0 i j

theorem map_formExpansion (φ : R →+* S) (X : ℕ → ℕ → ℕ → R) :
    ∀ (c a b : ℕ) (j : Fin m), φ (formExpansion X c a b j) =
      formExpansion (fun a b c => φ (X a b c)) c a b j
  | 0, a, b, j => by simp [formExpansion, apply_ite φ]
  | c + 1, a, b, j => by
    simp [formExpansion, factorProd, map_formExpansion φ X c, map_prod]

theorem map_turnMatrix (φ : R →+* S) (X : ℕ → ℕ → ℕ → R) :
    (turnMatrix X : Matrix (Fin m) (Fin m) R).map φ = turnMatrix fun a b c => φ (X a b c) := by
  ext i j
  simp [turnMatrix, map_formExpansion, map_prod]

theorem map_crossMatrix (φ : R →+* S) (x : ℕ → R) :
    (crossMatrix x : Matrix (Fin m) (Fin m) R).map φ = crossMatrix fun n => φ (x n) := by
  ext i j
  simp [crossMatrix, apply_ite φ, map_prod]

theorem formExpansion_eq_zero (X : ℕ → ℕ → ℕ → R) :
    ∀ (c a b : ℕ) (j : Fin m), ¬(a ≤ j ∧ (j : ℕ) ≤ a + c) → formExpansion X c a b j = 0
  | 0, a, b, j, h => by
    simp only [formExpansion]
    rw [if_neg (by omega)]
  | c + 1, a, b, j, h => by
    simp [formExpansion, formExpansion_eq_zero X c a (b + 1) j (by omega),
      formExpansion_eq_zero X c (a + 1) b j (by omega)]

variable {K : Type*} [Field K] {g : Fin 3 → Matrix (Fin m) (Fin m) K} {X : ℕ → ℕ → ℕ → K}

theorem factorProd_ne_zero
    (hX : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m → X a b c ≠ 0) {a b c : ℕ}
    (h : a + b + c + 2 = m) : factorProd X a b c ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j hj => by
    rw [Finset.mem_range] at hj
    exact hX _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem formExpansion_left_ne_zero
    (hX : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m → X a b c ≠ 0) :
    ∀ (c a b : ℕ) (j : Fin m), a + b + c + 1 = m → (j : ℕ) = a → formExpansion X c a b j ≠ 0
  | 0, a, b, j, _, hj => by simp [formExpansion, hj]
  | c + 1, a, b, j, h, hj => by
    simp only [formExpansion, formExpansion_eq_zero X c (a + 1) b j (by omega), add_zero]
    exact mul_ne_zero (factorProd_ne_zero hX (by omega))
      (formExpansion_left_ne_zero hX c a (b + 1) j (by omega) hj)

/-- The factor of the three-term relation in terms of the vertex ratios. -/
theorem rowFactor_eq_factorProd (hg : IsGenericFrames g)
    (hX : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m → frameVertexRatio g a b c = X a b c) :
    ∀ (b a c : ℕ), a + b + c + 2 = m →
      rowFactor g a b c = rowFactor g (a + b) 0 c * factorProd X a b c
  | 0, a, c, _ => by simp [factorProd]
  | b + 1, a, c, h => by
    have h1 := rowFactor_succ hg (show a + b + c + 3 = m by omega)
    rw [hX _ _ _ (by omega) (by omega) (by omega) (by omega),
      rowFactor_eq_factorProd hg hX b (a + 1) c (by omega)] at h1
    rw [← h1, show a + 1 + b = a + (b + 1) by omega, factorProd, factorProd,
      Finset.prod_range_succ', mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show a + 1 + j + 1 = a + (j + 1) + 1 by omega, show b + 1 - (j + 1) = b - j by omega]

/-- The forms in the basis of forms of the side, over any field. -/
theorem exists_frameRow_eq_formExpansion (hg : IsGenericFrames g)
    (hX : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m → frameVertexRatio g a b c = X a b c)
    {c : ℕ} (hc : c < m) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ a b, a + b + c + 1 = m →
      frameRow g a b c = κ • (formExpansion X c a b ᵥ* frameMatrix g) := by
  induction c with
  | zero =>
    refine ⟨1, one_ne_zero, fun a b h => ?_⟩
    have e : formExpansion X 0 a b = Pi.single (⟨a, by omega⟩ : Fin m) (1 : K) := by
      funext j
      simp [formExpansion, Pi.single_apply, Fin.ext_iff]
    rw [e, one_smul, Matrix.single_one_vecMul]
    show frameRow g a b 0 = frameRow g a (m - 1 - a) 0
    rw [show m - 1 - a = b by omega]
  | succ c ih =>
    obtain ⟨κ, hκ, hκ'⟩ := ih (by omega)
    refine ⟨rowFactor g (m - 2 - c) 0 c * κ, mul_ne_zero ?_ hκ, fun a b h => ?_⟩
    · exact div_ne_zero (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
        (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
    have e : formExpansion X (c + 1) a b = factorProd X a b c •
        ((formExpansion X c a (b + 1) : Fin m → K) + formExpansion X c (a + 1) b) := rfl
    rw [frameRow_succ hg (by omega), hκ' a (b + 1) (by omega), hκ' (a + 1) b (by omega),
      rowFactor_eq_factorProd hg hX b a c (by omega), e, show a + b = m - 2 - c by omega,
      Matrix.smul_vecMul, Matrix.add_vecMul]
    module

/-- **The turn to the next side, over any field.** -/
theorem frameMatrix_rotateFrames (hg : IsGenericFrames g) (hm : 0 < m)
    (hX : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m → frameVertexRatio g a b c = X a b c) :
    ∃ κ : K, κ ≠ 0 ∧ frameMatrix (rotateFrames g) = κ • (turnMatrix X * frameMatrix g) := by
  have hX0 : ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = m → X a b c ≠ 0 :=
    fun a b c ha hb hc h => by
      rw [← hX a b c ha hb hc h, frameVertexRatio]
      have := fun a b c (h : a + b + c = m) => hg a b c h
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
          (hg _ _ _ (by omega)))
        (mul_ne_zero (mul_ne_zero (hg _ _ _ (by omega)) (hg _ _ _ (by omega)))
          (hg _ _ _ (by omega)))
  obtain ⟨κ₀, hκ₀, hv⟩ := frameMatrix_mulVec_first hg hm
  let p : Fin m → K := fun k => formExpansion X (m - 1 - (k : ℕ)) 0 k (⟨0, hm⟩ : Fin m)
  have hp : ∀ k, p k ≠ 0 := fun k =>
    formExpansion_left_ne_zero hX0 _ 0 _ _ (by have := k.2; omega) rfl
  have key : ∀ i : Fin m, frameMatrix (rotateFrames g) i = (κ₀ * p i)⁻¹ •
      (((-1 : K) ^ (i : ℕ)) • (formExpansion X (m - 1 - (i : ℕ)) 0 i ᵥ* frameMatrix g)) := by
    intro i
    obtain ⟨κ, hκ, hκ'⟩ := exists_frameRow_eq_formExpansion hg hX (c := m - 1 - i) (by omega)
    set k := frameMinor g 0 i (m - 1 - i + 1) * κ
    have hk : k ≠ 0 := mul_ne_zero (hg _ _ _ (by omega)) hκ
    have hu : frameCovector g 0 i (m - 1 - i) =
        k • (formExpansion X (m - 1 - (i : ℕ)) 0 i ᵥ* frameMatrix g) := by
      rw [mul_smul, ← hκ' 0 i (by omega), frameRow, smul_smul, pow_zero,
        mul_one_div_cancel (hg _ _ _ (by omega)), one_smul]
    have h1 : frameCovector g 0 i (m - 1 - i) ⬝ᵥ colVec (g 0) 0 = k * (p i * κ₀) := by
      rw [hu, smul_dotProduct, ← Matrix.dotProduct_mulVec, hv, dotProduct_single, smul_eq_mul]
    have e : ((-1 : K) ^ (i : ℕ) / (k * (p i * κ₀))) • frameCovector g 0 i (m - 1 - i) =
        (κ₀ * p i)⁻¹ •
          (((-1 : K) ^ (i : ℕ)) • (formExpansion X (m - 1 - (i : ℕ)) 0 i ᵥ* frameMatrix g)) := by
      rw [hu, smul_smul, smul_smul]
      congr 1
      field_simp [hp i]
    refine Eq.trans ?_ e
    rw [← h1, frameCovector_dotProduct g (by omega)]
    show frameRow (rotateFrames g) i (m - 1 - i) 0 = _
    simp only [frameRow, frameMinor, rotateFrames_zero, rotateFrames_one,
      rotateFrames_two, prefixCols_succ, prefixCols_zero, List.nil_append]
    rfl
  refine ⟨(κ₀ * ∏ k, p k)⁻¹,
    inv_ne_zero (mul_ne_zero hκ₀ (Finset.prod_ne_zero_iff.2 fun k _ => hp k)), ?_⟩
  ext i j
  rw [key i, ← Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)]
  simp only [Matrix.smul_apply, Pi.smul_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    smul_eq_mul, turnMatrix, Matrix.of_apply, Finset.mul_sum, p]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := hp i
  have : (∏ x ∈ Finset.univ.erase i, p x) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => hp k
  simp only [p] at *
  field_simp

/-- **The crossing of a side in the edge ratios read from four frames.** -/
theorem frameMatrix_crossing_of_edgeFraction {t : Matrix (Fin m) (Fin m) K} {x : ℕ → K}
    (hg : IsGenericFrames g) (hg' : IsGenericFrames ![g 1, g 0, t]) (hm : 0 < m)
    (hx : ∀ a b, 1 ≤ a → 1 ≤ b → a + b = m →
      frameEdgeFraction (g 0) t (g 1) (g 2) a b = x a) :
    ∃ κ : K, κ ≠ 0 ∧
      frameMatrix ![g 1, g 0, t] = κ • (crossMatrix x * frameMatrix g) := by
  obtain ⟨κ, hκ, h⟩ := frameMatrix_crossing hg hg' hm
  refine ⟨κ, hκ, h.trans ?_⟩
  congr 2
  ext i j
  simp only [crossMatrix, Matrix.of_apply]
  split_ifs
  · congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have hi := i.rev.2
    rw [← hx (k + 1) (m - (k + 1)) (by omega) (by omega) (by omega)]
    simp [frameEdgeRatio, frameEdgeFraction, frameMinor, prefixCols_succ]
  · rfl

end FockGoncharov
