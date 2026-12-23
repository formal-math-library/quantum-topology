/-
The two descriptions of the projective transformation across an edge.
-/
import Canon.Lemmas.Links2.FlagTriangle.Gluing
import Canon.Lemmas.Links2.Proofs.FlagTriangle.StandardFrames

/-!
# Crossing elements

`FockGoncharov.crossingElement S S' x` is the projective transformation that carries the edge of the
triple of flags `S` to that of `S'`, where the edge functions are `x`.  The crossing element
`Published2.FlagTriangle.crossingElement x` is given by a matrix, and carries the second of two
standard triples to the first one.  Each generic triple is a translate of a standard triple, by
`Published2.Links.FlagTriangle.exists_smul_standardFrames`, and the two elements are inverse to each
other up to these translations.

## Main statements

* `Published2.Links.FlagTriangle.crossingElement_smul_standardFrames`: the crossing elements agree.
-/

open FockGoncharov hiding standardFrames crossingElement
open HigherTeichmuller Matrix Published2.FlagTriangle
open scoped MatrixGroups

namespace Published2.Links.FlagTriangle

variable {K : Type*} [Field K] {n : ℕ}

/-- Two matrices whose columns are proportional give the same flag. -/
theorem flag_eq_of_mulVec {g h : GL (Fin (n + 1)) K} (c : ℕ → K)
    (e : ∀ k ≤ n, h.1 *ᵥ unitVec K n k = c k • g.1 *ᵥ unitVec K n k) :
    (h : Flag K (n + 1)) = g := by
  refine (QuotientGroup.eq.2 ?_).symm
  intro i j hij
  change j < i at hij
  have h1 : (g⁻¹ * h).1 *ᵥ unitVec K n j = c j • unitVec K n j := by
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, e j (by omega), Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  rw [← colVec_eq, colVec, dif_pos j.2] at h1
  refine (congrFun h1 i).trans ?_
  rw [Pi.smul_apply, unitVec, if_neg (Fin.val_ne_of_ne hij.ne'), smul_zero]

private theorem edgeDiagonal_mulVec_unitVec (x : Fin n → Kˣ) (k : ℕ) :
    ∃ c : K, (edgeDiagonal x : GL (Fin (n + 1)) K).1 *ᵥ unitVec K n k = c • unitVec K n k := by
  by_cases hk : k < n + 1
  · refine ⟨∏ a ∈ Finset.univ.filter fun a : Fin n => (⟨k, hk⟩ : Fin (n + 1)) ≤ a.castSucc,
      (x a : K), ?_⟩
    ext j
    rw [edgeDiagonal_mulVec, Pi.smul_apply, smul_eq_mul, unitVec]
    split_ifs with h
    · subst h
      rfl
    · rw [mul_zero, mul_zero]
  · exact ⟨0, by rw [unitVec_eq_zero (by omega), Matrix.mulVec_zero, smul_zero]⟩

/-- The crossing element exchanges the flags at the ends of the edge. -/
theorem crossingElement_smul (X X' : ℕ → ℕ → ℕ → Kˣ) (x : Fin n → Kˣ) :
    crossingElement x • (standardFrames (n := n) X' 0 : Flag K (n + 1)) =
        (standardFrames (n := n) X 1 : Flag K (n + 1)) ∧
      crossingElement x • (standardFrames (n := n) X' 1 : Flag K (n + 1)) =
        (standardFrames (n := n) X 0 : Flag K (n + 1)) := by
  choose c hc using edgeDiagonal_mulVec_unitVec x
  constructor
  · refine (mk_smul_flag _ _).trans (flag_eq_of_mulVec (fun k => c (n - k)) fun k hk => ?_)
    simp only [standardFrames, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Units.val_mul,
      ← Matrix.mulVec_mulVec, antidiagonalSign_mulVec hk, Matrix.mulVec_smul, hc]
    rw [smul_comm]
  · refine (mk_smul_flag _ _).trans
      (flag_eq_of_mulVec (fun k => (-1) ^ k * (-1) ^ (n - k) * c k) fun k hk => ?_)
    simp only [standardFrames, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul,
      ← Matrix.mulVec_mulVec, antidiagonalSign_mulVec hk, Matrix.mulVec_smul, hc,
      antidiagonalSign_mulVec (Nat.sub_le n k), Nat.sub_sub_self hk, smul_smul, Units.val_one,
      Matrix.one_mulVec, mul_assoc]

/-- **Crossing elements.** For two translates of standard triples, and so for all generic triples,
the element that carries the edge of the first triple to that of the second one, with given edge
functions, is the inverse of the crossing element up to the two translations. -/
theorem crossingElement_smul_standardFrames (g g' : ProjGenLinGroup (Fin (n + 1)) K)
    (X X' : ℕ → ℕ → ℕ → Kˣ) (x : Fin n → Kˣ) {y : ℕ → K} (hy : ∀ a : Fin n, y (a + 1) = x a) :
    FockGoncharov.crossingElement
        (fun i => g • (standardFrames (n := n) X i : Flag K (n + 1)))
        (fun i => g' • (standardFrames (n := n) X' i : Flag K (n + 1))) y =
      g' * (crossingElement x)⁻¹ * g⁻¹ := by
  obtain ⟨h0, h1⟩ := crossingElement_smul X X' x
  have h := eq_crossingElement (isGenericTriple_smul (isGenericTriple_standardFrames X) g)
    (isGenericTriple_smul (isGenericTriple_standardFrames X') g') n.succ_pos
    (A := g' * (crossingElement x)⁻¹ * g⁻¹)
    (by rw [mul_smul, mul_smul, inv_smul_smul, ← h1, inv_smul_smul])
    (by rw [mul_smul, mul_smul, inv_smul_smul, ← h0, inv_smul_smul])
  rw [h, FockGoncharov.crossingElement, FockGoncharov.crossingElement]
  congr 2
  refine crossClass_congr fun a ha ham => ?_
  obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [hy ⟨a, by omega⟩, ← edgeCoordinate_crossingElement X X' x ⟨a, by omega⟩,
    ← edgeCoordinate_smul g]
  congr 1
  funext i
  fin_cases i
  · rfl
  · simp [mul_smul]
  · rfl
  · rfl

end Published2.Links.FlagTriangle
