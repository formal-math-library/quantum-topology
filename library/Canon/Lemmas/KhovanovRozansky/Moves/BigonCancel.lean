import Canon.Lemmas.KhovanovRozansky.Moves.BigonModel
import Canon.Lemmas.MatrixFactorization.QuotientBasesInverse
import Canon.Lemmas.MatrixFactorization.QuotientBasesMul
import Canon.Lemmas.MatrixFactorization.RankOneKoszul
import Canon.Lemmas.MatrixFactorization.RankOneUnit
import Canon.Lemmas.MatrixFactorization.CancellationSingle
import Canon.Lemmas.MatrixFactorization.SplittingRefine

/-!
# The model of the second Reidemeister move: cancellation

The model `BigonData` of the second Reidemeister move for antiparallel strands is a square of
four graded factorizations `B.L false`, `B.N false`, `B.L true`, `B.N true`, built on the
quotients `S[y]/(G')` and `S[y]/(G'')`, `G'' = (y - δ) G'`, with the horizontal maps `B.q` and the
vertical map `B.pL`.  This file cancels the square down to one Koszul factorization.

In the basis `1, y, …, y^(r-2), v` of `S[y]/(P)`, where `P = y v + P(0)`, the vertex `B.L` is a
direct sum of copies of `{σ, A}`; with the basis `y, …, y^(r-1), 1` in the other parity, the
vertex `B.N` is a direct sum of copies of `{-σ, -A}` and of one last summand `{θ, A P(0)}`.  In
these bases the horizontal maps are diagonal and invertible away from the last summands, and the
vertical map is invertible between the last summands of `B.L false` and `B.L true`.  The last
summand of `B.N true` is contractible, since `θ'' = -l` is a nonzero constant.  Gaussian
elimination leaves the last summand of `B.N false`, which is the Koszul factorization
`{l δ, A G'(0)}`.

## Main definitions and results

* `MatrixFactorization.adaptedScalar`, `MatrixFactorization.adaptedCompanion`: the two kinds of
  adapted bases.
* `KhovanovRozansky.BigonData.splitting`: a complex split into the images of the four vertices is
  split into the images of their rank-one summands.
* `KhovanovRozansky.BigonData.nonempty_iso_single`: the cancellation.
-/

open Polynomial CategoryTheory

namespace MatrixFactorization

variable {κ : Type} {r : ℕ} {n : ℕ} {w : MvPolynomial κ ℚ}

/-- Adapted bases of `{σ, A} ⊗ S[y]/(P)`: the basis `1, y, …, y^(r-2), v` of the quotient, in
both parities. -/
noncomputable def adaptedScalar {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic)
    (hr : P.natDegree = r) (hh : IsHomPoly P (2 * P.natDegree)) {σ A : MvPolynomial κ ℚ}
    (deg₀ deg₁ : Fin r → ℤ) (s₀ s₁ : ℤ) (h₀ : ∀ i, deg₀ i = s₀ + 2 * ((i : ℕ) : ℤ))
    (h₁ : ∀ i, deg₁ i = s₁ + 2 * ((i : ℕ) : ℤ))
    (hσ : ∀ j, HasDegree σ (deg₀ j + (n + 1) - deg₁ j))
    (hA : ∀ j, HasDegree A (deg₁ j + (n + 1) - deg₀ j)) (hw : σ * A = w) :
    GradedFactorization.Adapted n w deg₀ deg₁
      (σ • (1 : Matrix (Fin r) (Fin r) (MvPolynomial κ ℚ)))
      (A • (1 : Matrix (Fin r) (Fin r) (MvPolynomial κ ℚ))) (Fin r) where
  e₀ := deg₀
  e₁ := deg₁
  a _ := σ
  b _ := A
  T := srcMat P r
  T' := srcInv P r
  U := srcMat P r
  U' := srcInv P r
  ha := hσ
  hb := hA
  hab _ := hw
  hT := hasDegree_srcMat hP hr hh h₀
  hT' := hasDegree_srcInv hP hr hh h₀
  hU := hasDegree_srcMat hP hr hh h₁
  hU' := hasDegree_srcInv hP hr hh h₁
  T_mul_T' := srcMat_mul_srcInv hP hr
  T'_mul_T := srcInv_mul_srcMat hP hr
  U_mul_U' := srcMat_mul_srcInv hP hr
  U'_mul_U := srcInv_mul_srcMat hP hr
  D₀_mul_T := by
    rw [Matrix.smul_mul, Matrix.one_mul, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one]
  D₁_mul_U := by
    rw [Matrix.smul_mul, Matrix.one_mul, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one]

/-- Adapted bases of `{θ v, -A y} ⊗ S[y]/(P)`, where `P = y v + P(0)`: the basis
`y, …, y^(r-1), 1` in parity `0` and the basis `1, y, …, y^(r-2), v` in parity `1`.  The
summands are `{-σ, -A}`, with `σ = θ P(0)`, except for the last one, which is `{θ, A P(0)}`. -/
noncomputable def adaptedCompanion {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic)
    (hr : P.natDegree = r) (hh : IsHomPoly P (2 * P.natDegree)) {θ A σ : MvPolynomial κ ℚ}
    (deg₀ deg₁ : Fin r → ℤ) (s₀ s₁ : ℤ) (h₀ : ∀ i, deg₀ i = s₀ + 2 * ((i : ℕ) : ℤ))
    (h₁ : ∀ i, deg₁ i = s₁ + 2 * ((i : ℕ) : ℤ)) (hθ : θ * P.coeff 0 = σ)
    (ha : ∀ j : Fin r, HasDegree (if (j : ℕ) + 1 = r then θ else -σ)
      (tgtDeg s₀ r j + (n + 1) - deg₁ j))
    (hb : ∀ j : Fin r, HasDegree (if (j : ℕ) + 1 = r then A * P.coeff 0 else -A)
      (deg₁ j + (n + 1) - tgtDeg s₀ r j))
    (hw : A * σ = w) :
    GradedFactorization.Adapted n w deg₀ deg₁ (quotMat P r r (C θ * P.divX))
      (quotMat P r r (-(C A * X))) (Fin r) where
  e₀ := tgtDeg s₀ r
  e₁ := deg₁
  a j := if (j : ℕ) + 1 = r then θ else -σ
  b j := if (j : ℕ) + 1 = r then A * P.coeff 0 else -A
  T := tgtMat κ r
  T' := (tgtMat κ r).transpose
  U := srcMat P r
  U' := srcInv P r
  ha := ha
  hb := hb
  hab j := by
    split_ifs
    · rw [← hw, ← hθ]
      ring
    · rw [← hw]
      ring
  hT := hasDegree_tgtMat h₀
  hT' := hasDegree_transpose_tgtMat h₀
  hU := hasDegree_srcMat hP hr hh h₁
  hU' := hasDegree_srcInv hP hr hh h₁
  T_mul_T' := tgtMat_mul_transpose r
  T'_mul_T := transpose_tgtMat_mul r
  U_mul_U' := srcMat_mul_srcInv hP hr
  U'_mul_U := srcInv_mul_srcMat hP hr
  D₀_mul_T := by
    rw [quotMat_divX_mul_tgtMat hP hr θ, hθ]
  D₁_mul_U := by
    have e : (-(C A * X) : (MvPolynomial κ ℚ)[X]) = C (-A) * X := by
      rw [map_neg]
      ring
    rw [e, quotMat_C_mul, Matrix.smul_mul, quotMat_X_mul_srcMat hP hr, ← Matrix.mul_smul]
    congr 1
    refine Matrix.ext fun i j => ?_
    rw [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs <;> simp

/-- In the bases `1, …, v` and `y, …, 1`, the multiplication by `c y` on `S[y]/(P)` is
diagonal. -/
theorem transpose_tgtMat_mul_quotMat_mul_srcMat {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic)
    (hr : P.natDegree = r) (c : MvPolynomial κ ℚ) :
    (tgtMat κ r).transpose * quotMat P r r (C c * X) * srcMat P r
      = c • Matrix.diagonal fun j : Fin r => if (j : ℕ) + 1 = r then -P.coeff 0 else 1 := by
  rw [quotMat_C_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    quotMat_X_mul_srcMat hP hr, ← Matrix.mul_assoc, transpose_tgtMat_mul, Matrix.one_mul]

/-- A scalar matrix in the basis `1, …, v`. -/
theorem srcInv_mul_smul_one_mul_srcMat {P : (MvPolynomial κ ℚ)[X]} (hP : P.Monic)
    (hr : P.natDegree = r) (c : MvPolynomial κ ℚ) :
    srcInv P r * (c • (1 : Matrix (Fin r) (Fin r) (MvPolynomial κ ℚ))) * srcMat P r
      = c • (1 : Matrix (Fin r) (Fin r) (MvPolynomial κ ℚ)) := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, srcInv_mul_srcMat hP hr]

namespace GradedFactorization

/-- A homomorphism between rank-one factorizations of the same degrees whose two multipliers are
nonzero constants is invertible. -/
theorem exists_inv_of_val {x₀ x₁ x₀' x₁' : ℤ} {a b a' b' : MvPolynomial κ ℚ}
    {ha : HasDegree a (x₀ + (n + 1) - x₁)} {hb : HasDegree b (x₁ + (n + 1) - x₀)}
    {hab : a * b = w} {ha' : HasDegree a' (x₀' + (n + 1) - x₁')}
    {hb' : HasDegree b' (x₁' + (n + 1) - x₀')} {hab' : a' * b' = w}
    (f : rankOne (n := n) x₀ x₁ a b ha hb hab ⟶ rankOne x₀' x₁' a' b' ha' hb' hab')
    (u₀ u₁ : ℚ) (hu₀ : u₀ ≠ 0) (hu₁ : u₁ ≠ 0) (hx₀ : x₀ = x₀') (hx₁ : x₁ = x₁')
    (c₀ : MvPolynomial.C u₁ * a = a' * MvPolynomial.C u₀)
    (c₁ : MvPolynomial.C u₀ * b = b' * MvPolynomial.C u₁)
    (hf : f.1 = Matrix.toLin' (Matrix.fromBlocks (scalarUnit (MvPolynomial.C u₀)) 0 0
      (scalarUnit (MvPolynomial.C u₁)))) :
    ∃ g : rankOne (n := n) x₀' x₁' a' b' ha' hb' hab' ⟶ rankOne x₀ x₁ a b ha hb hab,
      f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  have e₀ : (MvPolynomial.C u₀ : MvPolynomial κ ℚ) * MvPolynomial.C u₀⁻¹ = 1 := by
    rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hu₀, MvPolynomial.C_1]
  have e₁ : (MvPolynomial.C u₁ : MvPolynomial κ ℚ) * MvPolynomial.C u₁⁻¹ = 1 := by
    rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hu₁, MvPolynomial.C_1]
  have hp₀ : HasDegree (MvPolynomial.C u₀ : MvPolynomial κ ℚ) (x₀ - x₀') :=
    (HasDegree.C u₀).congr (by rw [hx₀, sub_self])
  have hp₁ : HasDegree (MvPolynomial.C u₁ : MvPolynomial κ ℚ) (x₁ - x₁') :=
    (HasDegree.C u₁).congr (by rw [hx₁, sub_self])
  have hr₀ : HasDegree (MvPolynomial.C u₀⁻¹ : MvPolynomial κ ℚ) (x₀' - x₀) :=
    (HasDegree.C u₀⁻¹).congr (by rw [hx₀, sub_self])
  have hr₁ : HasDegree (MvPolynomial.C u₁⁻¹ : MvPolynomial κ ℚ) (x₁' - x₁) :=
    (HasDegree.C u₁⁻¹).congr (by rw [hx₁, sub_self])
  have c₀' : MvPolynomial.C u₁⁻¹ * a' = a * MvPolynomial.C u₀⁻¹ := by
    linear_combination (-(MvPolynomial.C u₁⁻¹ * MvPolynomial.C u₀⁻¹)) * c₀
      + (-(MvPolynomial.C u₁⁻¹ * a')) * e₀ + (a * MvPolynomial.C u₀⁻¹) * e₁
  have c₁' : MvPolynomial.C u₀⁻¹ * b' = b * MvPolynomial.C u₁⁻¹ := by
    linear_combination (-(MvPolynomial.C u₀⁻¹ * MvPolynomial.C u₁⁻¹)) * c₁
      + (-(MvPolynomial.C u₀⁻¹ * b')) * e₁ + (b * MvPolynomial.C u₁⁻¹) * e₀
  rw [eq_rankOneHom_of_val hp₀ hp₁ c₀ c₁ f hf]
  exact ⟨rankOneHom _ _ hr₀ hr₁ c₀' c₁',
    rankOneHom_comp_eq_id hp₀ hp₁ c₀ c₁ hr₀ hr₁ c₀' c₁' (by rw [mul_comm, e₀])
      (by rw [mul_comm, e₁]),
    rankOneHom_comp_eq_id hr₀ hr₁ c₀' c₁' hp₀ hp₁ c₀ c₁ e₀ e₁⟩

end GradedFactorization

end MatrixFactorization

namespace KhovanovRozansky

open MatrixFactorization

variable {κ : Type} {n : ℕ} (B : BigonData κ n)

namespace BigonData

/-- The adapted bases of the vertex `B.L b`. -/
noncomputable def adL (b : Bool) :
    GradedFactorization.Adapted n B.w
      (fun i : Fin (B.rank b) => 2 * ((i : ℕ) : ℤ) + B.shift b)
      (fun i : Fin (B.rank b) => 2 * ((i : ℕ) : ℤ) + B.shift b + 1 - n)
      (B.σ • (1 : Matrix (Fin (B.rank b)) (Fin (B.rank b)) (MvPolynomial κ ℚ)))
      (B.A • (1 : Matrix (Fin (B.rank b)) (Fin (B.rank b)) (MvPolynomial κ ℚ)))
      (Fin (B.rank b)) :=
  adaptedScalar (B.monic_poly b) (B.natDegree_poly b) (B.isHomPoly_poly b) _ _ (B.shift b)
    (B.shift b + 1 - n) (fun i => by ring) (fun i => by ring)
    (fun j => B.hasDegree_σ.congr (by ring)) (fun j => B.hasDegree_A.congr (by ring))
    (mul_comm _ _)

/-- The adapted bases of the vertex `B.N b`. -/
noncomputable def adN (b : Bool) :
    GradedFactorization.Adapted n B.w
      (fun i : Fin (B.rank b) => 2 * ((i : ℕ) : ℤ) + B.shift b - 2)
      (fun i : Fin (B.rank b) => 2 * ((i : ℕ) : ℤ) + B.shift b + 1 - n)
      (quotMat (B.poly b) (B.rank b) (B.rank b) (C (B.θ b) * (B.poly b).divX))
      (quotMat (B.poly b) (B.rank b) (B.rank b) (-(C B.A * X))) (Fin (B.rank b)) :=
  adaptedCompanion (B.monic_poly b) (B.natDegree_poly b) (B.isHomPoly_poly b) _ _
    (B.shift b - 2) (B.shift b + 1 - n) (fun i => by ring) (fun i => by ring)
    (B.θ_mul_coeff_zero b)
    (fun j => by
      unfold tgtDeg
      split_ifs with h
      · refine (B.hasDegree_θ b).congr ?_
        have h' : ((B.rank b : ℕ) : ℤ) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast h.symm
        rw [h']
        ring
      · exact B.hasDegree_σ.neg.congr (by ring))
    (fun j => by
      unfold tgtDeg
      split_ifs with h
      · refine (B.hasDegree_A.mul ((B.isHomPoly_poly b) 0)).congr ?_
        have h' : ((B.rank b : ℕ) : ℤ) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast h.symm
        rw [B.natDegree_poly b, h']
        push_cast
        ring
      · exact B.hasDegree_A.neg.congr (by ring))
    rfl

/-- The entries of the horizontal map `B.q b μ` at the summands of `B.L b` and `B.N b`. -/
theorem incl_comp_q_comp_proj_val (b : Bool) (μ : ℚ) (j j' : Fin (B.rank b)) :
    ((B.adL b).incl j ≫ B.q b μ ≫ (B.adN b).proj j').1
      = Matrix.toLin' (Matrix.fromBlocks
          (GradedFactorization.scalarUnit (((MvPolynomial.C μ : MvPolynomial κ ℚ) •
            Matrix.diagonal fun j : Fin (B.rank b) =>
              if (j : ℕ) + 1 = B.rank b then -(B.poly b).coeff 0 else 1) j' j)) 0 0
          (GradedFactorization.scalarUnit (((-MvPolynomial.C μ : MvPolynomial κ ℚ) •
            (1 : Matrix (Fin (B.rank b)) (Fin (B.rank b)) (MvPolynomial κ ℚ))) j' j))) := by
  rw [← transpose_tgtMat_mul_quotMat_mul_srcMat (B.monic_poly b) (B.natDegree_poly b)
      (MvPolynomial.C μ),
    ← srcInv_mul_smul_one_mul_srcMat (B.monic_poly b) (B.natDegree_poly b) (-MvPolynomial.C μ)]
  exact GradedFactorization.Adapted.incl_comp_homOfMatrix_comp_proj_val _ _ _ _ _ _ _ _ _ _

/-- The horizontal map `B.q b μ` does not mix different summands. -/
theorem incl_comp_q_comp_proj_of_ne (b : Bool) (μ : ℚ) {j j' : Fin (B.rank b)} (h : j ≠ j') :
    (B.adL b).incl j ≫ B.q b μ ≫ (B.adN b).proj j' = 0 := by
  refine GradedFactorization.eq_zero_of_val _ ?_
  rw [B.incl_comp_q_comp_proj_val, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.diagonal_apply_ne _ (Ne.symm h), Matrix.one_apply_ne (Ne.symm h), smul_zero, smul_zero]

/-- The horizontal map `B.q b μ` is invertible between the summands that are not the last
ones. -/
theorem exists_inv_incl_comp_q_comp_proj (b : Bool) {μ : ℚ} (hμ : μ ≠ 0) (j : Fin (B.rank b))
    (h : (j : ℕ) + 1 ≠ B.rank b) :
    ∃ g : (B.adN b).piece j ⟶ (B.adL b).piece j,
      ((B.adL b).incl j ≫ B.q b μ ≫ (B.adN b).proj j) ≫ g = 𝟙 _ ∧
        g ≫ ((B.adL b).incl j ≫ B.q b μ ≫ (B.adN b).proj j) = 𝟙 _ := by
  refine GradedFactorization.exists_inv_of_val _ μ (-μ) hμ (neg_ne_zero.2 hμ) ?_ rfl ?_ ?_ ?_
  · show 2 * ((j : ℕ) : ℤ) + B.shift b = tgtDeg (B.shift b - 2) (B.rank b) j
    unfold tgtDeg
    rw [if_neg h]
    ring
  · show MvPolynomial.C (-μ) * B.σ
      = (if (j : ℕ) + 1 = B.rank b then B.θ b else -B.σ) * MvPolynomial.C μ
    rw [if_neg h, map_neg]
    ring
  · show MvPolynomial.C μ * B.A
      = (if (j : ℕ) + 1 = B.rank b then B.A * (B.poly b).coeff 0 else -B.A) * MvPolynomial.C (-μ)
    rw [if_neg h, map_neg]
    ring
  · rw [B.incl_comp_q_comp_proj_val, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, if_neg h, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, map_neg]

/-- The last index of the larger quotient. -/
def last : Fin (B.rank true) := Fin.last B.d

/-- The entries of the vertical map `B.pL ν` at the summands of `B.L false` and the last summand
of `B.L true`. -/
theorem incl_comp_pL_comp_proj_val (ν : ℚ) (j : Fin (B.rank false)) :
    ((B.adL false).incl j ≫ B.pL ν ≫ (B.adL true).proj B.last).1
      = Matrix.toLin' (Matrix.fromBlocks
          (GradedFactorization.scalarUnit
            (if (j : ℕ) + 1 = B.rank false then MvPolynomial.C ν else 0)) 0 0
          (GradedFactorization.scalarUnit
            (if (j : ℕ) + 1 = B.rank false then MvPolynomial.C ν else 0))) := by
  rw [← srcInv_mul_quotMat_mul_srcMat_last (B.monic_poly false) (B.natDegree_poly false)
    (B.monic_poly true) (B.natDegree_poly true) (MvPolynomial.C ν) B.δ j]
  exact GradedFactorization.Adapted.incl_comp_homOfMatrix_comp_proj_val _ _ _ _ _ _ _ _ _ _

/-- The vertical map `B.pL ν` vanishes from the summands of `B.L false` other than the last to
the last summand of `B.L true`. -/
theorem incl_comp_pL_comp_proj_of_ne (ν : ℚ) (j : Fin (B.rank false))
    (h : (j : ℕ) + 1 ≠ B.rank false) :
    (B.adL false).incl j ≫ B.pL ν ≫ (B.adL true).proj B.last = 0 := by
  refine GradedFactorization.eq_zero_of_val _ ?_
  rw [B.incl_comp_pL_comp_proj_val, if_neg h]

/-- The vertical map `B.pL ν` is invertible from the last summand of `B.L false` to the last
summand of `B.L true`. -/
theorem exists_inv_incl_comp_pL_comp_proj {ν : ℚ} (hν : ν ≠ 0) (j : Fin (B.rank false))
    (h : (j : ℕ) + 1 = B.rank false) :
    ∃ g : (B.adL true).piece B.last ⟶ (B.adL false).piece j,
      ((B.adL false).incl j ≫ B.pL ν ≫ (B.adL true).proj B.last) ≫ g = 𝟙 _ ∧
        g ≫ ((B.adL false).incl j ≫ B.pL ν ≫ (B.adL true).proj B.last) = 𝟙 _ := by
  have h' : ((B.d : ℕ) : ℤ) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast h.symm
  refine GradedFactorization.exists_inv_of_val _ ν ν hν hν ?_ ?_ (mul_comm _ _) (mul_comm _ _) ?_
  · show 2 * ((j : ℕ) : ℤ) + (B.c + 2) = 2 * ((B.d : ℕ) : ℤ) + B.c
    rw [h']
    ring
  · show 2 * ((j : ℕ) : ℤ) + (B.c + 2) + 1 - n = 2 * ((B.d : ℕ) : ℤ) + B.c + 1 - n
    rw [h']
    ring
  · rw [B.incl_comp_pL_comp_proj_val, if_pos h]

/-- The rank-one summands of the four vertices of the model. -/
noncomputable def piece : (t : Bool × Bool) → Fin (B.rank t.1) → GradedFactorization κ n B.w
  | (b, false), j => (B.adL b).piece j
  | (b, true), j => (B.adN b).piece j

/-- The inclusions of the summands of the vertices. -/
noncomputable def incl : (t : Bool × Bool) → (j : Fin (B.rank t.1)) → (B.piece t j ⟶ B.vertex t)
  | (b, false), j => ((B.adL b).incl j : (B.adL b).piece j ⟶ B.L b)
  | (b, true), j => ((B.adN b).incl j : (B.adN b).piece j ⟶ B.N b)

/-- The projections onto the summands of the vertices. -/
noncomputable def proj : (t : Bool × Bool) → (j : Fin (B.rank t.1)) → (B.vertex t ⟶ B.piece t j)
  | (b, false), j => ((B.adL b).proj j : B.L b ⟶ (B.adL b).piece j)
  | (b, true), j => ((B.adN b).proj j : B.N b ⟶ (B.adN b).piece j)

theorem incl_comp_proj_self :
    ∀ (t : Bool × Bool) (j : Fin (B.rank t.1)), B.incl t j ≫ B.proj t j = 𝟙 (B.piece t j)
  | (b, false), j => (B.adL b).incl_comp_proj_self j
  | (b, true), j => (B.adN b).incl_comp_proj_self j

theorem incl_comp_proj_of_ne :
    ∀ (t : Bool × Bool) (j j' : Fin (B.rank t.1)), j ≠ j' → B.incl t j ≫ B.proj t j' = 0
  | (b, false), _, _, h => (B.adL b).incl_comp_proj_of_ne h
  | (b, true), _, _, h => (B.adN b).incl_comp_proj_of_ne h

theorem sum_proj_comp_incl :
    ∀ t : Bool × Bool, ∑ j, B.proj t j ≫ B.incl t j = 𝟙 (B.vertex t)
  | (b, false) => (B.adL b).sum_proj_comp_incl
  | (b, true) => (B.adN b).sum_proj_comp_incl

section Splitting

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (Φ : GradedFactorization κ n B.w ⥤ C) [Φ.Additive] {X : CochainComplex C ℤ}
  (S : Splitting X (Bool × Bool)) (α : ∀ t : Bool × Bool, S.obj t ≅ Φ.obj (B.vertex t))

/-- A complex that is split into the images of the four vertices of the model is split into the
images of their rank-one summands. -/
noncomputable def splitting : Splitting X (Σ t : Bool × Bool, Fin (B.rank t.1)) :=
  (S.ofIso (fun t => Φ.obj (B.vertex t)) α).refine (fun t j => Φ.obj (B.piece t j))
    (fun t j => Φ.map (B.incl t j)) (fun t j => Φ.map (B.proj t j))
    (fun t j => by
      show Φ.map (B.incl t j) ≫ Φ.map (B.proj t j) = 𝟙 (Φ.obj (B.piece t j))
      rw [← Φ.map_comp, B.incl_comp_proj_self, Φ.map_id])
    (fun t j j' h => by
      show Φ.map (B.incl t j) ≫ Φ.map (B.proj t j') = 0
      rw [← Φ.map_comp, B.incl_comp_proj_of_ne t j j' h, Φ.map_zero])
    (fun t => by
      show ∑ j, Φ.map (B.proj t j) ≫ Φ.map (B.incl t j) = 𝟙 (Φ.obj (B.vertex t))
      simp only [← Φ.map_comp]
      rw [← Φ.map_sum, B.sum_proj_comp_incl, Φ.map_id])

theorem splitting_mat (t t' : Bool × Bool) (j : Fin (B.rank t.1)) (j' : Fin (B.rank t'.1)) :
    (B.splitting Φ S α).mat ⟨t, j⟩ ⟨t', j'⟩
      = Φ.map (B.incl t j) ≫ ((α t).inv ≫ S.mat t t' ≫ (α t').hom) ≫ Φ.map (B.proj t' j') := by
  unfold splitting
  refine (Splitting.refine_mat (P := fun t : Bool × Bool => Fin (B.rank t.1)) _ _ _ _ _ _ _
    ⟨t, j⟩ ⟨t', j'⟩).trans ?_
  exact congrArg (fun m => Φ.map (B.incl t j) ≫ m ≫ Φ.map (B.proj t' j'))
    (Splitting.ofIso_mat S _ α t t')

omit [Preadditive C] [Φ.Additive] in
/-- An entry of the differential that is the image of a homomorphism of the model, between the
images of two summands. -/
theorem map_comp_inv_comp_hom_comp_map {P V V' P' : GradedFactorization κ n B.w} {W W' : C}
    (i : P ⟶ V) (a : W ≅ Φ.obj V) (f : V ⟶ V') (a' : W' ≅ Φ.obj V') (p : V' ⟶ P') (m : W ⟶ W')
    (hm : m = a.hom ≫ Φ.map f ≫ a'.inv) :
    Φ.map i ≫ (a.inv ≫ m ≫ a'.hom) ≫ Φ.map p = Φ.map (i ≫ f ≫ p) := by
  subst hm
  simp

/-- The entries of the refined splitting along a horizontal edge of the model. -/
theorem splitting_mat_q (b : Bool) (μ : ℚ)
    (hq : S.mat (b, false) (b, true) = (α (b, false)).hom ≫ Φ.map (B.q b μ) ≫ (α (b, true)).inv)
    (j j' : Fin (B.rank b)) :
    (B.splitting Φ S α).mat ⟨(b, false), j⟩ ⟨(b, true), j'⟩
      = Φ.map ((B.adL b).incl j ≫ B.q b μ ≫ (B.adN b).proj j') :=
  (B.splitting_mat Φ S α (b, false) (b, true) j j').trans
    (B.map_comp_inv_comp_hom_comp_map Φ _ (α (b, false)) _ (α (b, true)) _ _ hq)

/-- The entries of the refined splitting along the vertical edge `B.L false → B.L true`. -/
theorem splitting_mat_p (ν : ℚ)
    (hp : S.mat (false, false) (true, false)
      = (α (false, false)).hom ≫ Φ.map (B.pL ν) ≫ (α (true, false)).inv)
    (j : Fin (B.rank false)) (j' : Fin (B.rank true)) :
    (B.splitting Φ S α).mat ⟨(false, false), j⟩ ⟨(true, false), j'⟩
      = Φ.map ((B.adL false).incl j ≫ B.pL ν ≫ (B.adL true).proj j') :=
  (B.splitting_mat Φ S α (false, false) (true, false) j j').trans
    (B.map_comp_inv_comp_hom_comp_map Φ _ (α (false, false)) _ (α (true, false)) _ _ hp)

omit [Preadditive C] [Φ.Additive] in
/-- The image of an invertible homomorphism of the model is invertible. -/
theorem comp_map_eq_id_and_map_comp_eq_id {P Q : GradedFactorization κ n B.w} (f : P ⟶ Q)
    (g : Q ⟶ P) (h₁ : f ≫ g = 𝟙 P) (h₂ : g ≫ f = 𝟙 Q) {m : Φ.obj P ⟶ Φ.obj Q}
    (hm : m = Φ.map f) : m ≫ Φ.map g = 𝟙 _ ∧ Φ.map g ≫ m = 𝟙 _ := by
  subst hm
  exact ⟨by rw [← Φ.map_comp, h₁, Φ.map_id], by rw [← Φ.map_comp, h₂, Φ.map_id]⟩

/-- The vertex and the number of a rank-one summand. -/
def key (x : Σ t : Bool × Bool, Fin (B.rank t.1)) : (Bool × Bool) × ℕ := (x.1, x.2)

/-- The inclusion of the indices of the smaller quotient into those of the larger one. -/
def up (j : Fin (B.rank false)) : Fin (B.rank true) := Fin.castSucc j

theorem eq_last_or_eq_up (i : Fin (B.rank true)) : i = B.last ∨ ∃ j, i = B.up j := by
  rcases Fin.eq_castSucc_or_eq_last (n := B.d) i with ⟨j, hj⟩ | h
  · exact Or.inr ⟨j, hj⟩
  · exact Or.inl h

/-- The sources of the pairs of summands that cancel: the summands of `B.L false` and all but
the last summand of `B.L true`. -/
def src : Fin (B.rank false) ⊕ Fin (B.rank false) → Σ t : Bool × Bool, Fin (B.rank t.1)
  | Sum.inl j => ⟨(false, false), j⟩
  | Sum.inr j => ⟨(true, false), B.up j⟩

/-- The targets of the pairs of summands that cancel: a summand of `B.L false` cancels the same
summand of `B.N false`, except for the last one, which cancels the last summand of `B.L true`;
the other summands of `B.L true` cancel the same summands of `B.N true`. -/
def tgt : Fin (B.rank false) ⊕ Fin (B.rank false) → Σ t : Bool × Bool, Fin (B.rank t.1)
  | Sum.inl j => if (j : ℕ) + 1 = B.rank false then ⟨(true, false), B.last⟩ else ⟨(false, true), j⟩
  | Sum.inr j => ⟨(true, true), B.up j⟩

theorem key_src_inl (j : Fin (B.rank false)) :
    B.key (B.src (Sum.inl j)) = ((false, false), (j : ℕ)) :=
  rfl

theorem key_src_inr (j : Fin (B.rank false)) :
    B.key (B.src (Sum.inr j)) = ((true, false), (j : ℕ)) :=
  rfl

theorem tgt_inl_of_eq {j : Fin (B.rank false)} (h : (j : ℕ) + 1 = B.rank false) :
    B.tgt (Sum.inl j) = ⟨(true, false), B.last⟩ :=
  if_pos h

theorem tgt_inl_of_ne {j : Fin (B.rank false)} (h : (j : ℕ) + 1 ≠ B.rank false) :
    B.tgt (Sum.inl j) = ⟨(false, true), j⟩ :=
  if_neg h

theorem key_tgt_inl (j : Fin (B.rank false)) :
    B.key (B.tgt (Sum.inl j))
      = if (j : ℕ) + 1 = B.rank false then ((true, false), B.d) else ((false, true), (j : ℕ)) := by
  by_cases h : (j : ℕ) + 1 = B.rank false
  · rw [B.tgt_inl_of_eq h, if_pos h]
    rfl
  · rw [B.tgt_inl_of_ne h, if_neg h]
    rfl

theorem key_tgt_inr (j : Fin (B.rank false)) :
    B.key (B.tgt (Sum.inr j)) = ((true, true), (j : ℕ)) :=
  rfl

theorem src_injective : Function.Injective B.src := by
  intro x y h
  have h' := congrArg B.key h
  rcases x with j | j <;> rcases y with j' | j'
  · rw [key_src_inl, key_src_inl] at h'
    exact congrArg Sum.inl (Fin.ext (Prod.mk.inj h').2)
  · rw [key_src_inl, key_src_inr] at h'
    simp at h'
  · rw [key_src_inr, key_src_inl] at h'
    simp at h'
  · rw [key_src_inr, key_src_inr] at h'
    exact congrArg Sum.inr (Fin.ext (Prod.mk.inj h').2)

theorem tgt_injective : Function.Injective B.tgt := by
  intro x y h
  have h' := congrArg B.key h
  rcases x with j | j <;> rcases y with j' | j'
  · rw [key_tgt_inl, key_tgt_inl] at h'
    refine congrArg Sum.inl (Fin.ext ?_)
    split_ifs at h' with h₁ h₂ h₂
    · omega
    · simp at h'
    · simp at h'
    · exact (Prod.mk.inj h').2
  · rw [key_tgt_inl, key_tgt_inr] at h'
    split_ifs at h' <;> simp at h'
  · rw [key_tgt_inr, key_tgt_inl] at h'
    split_ifs at h' <;> simp at h'
  · rw [key_tgt_inr, key_tgt_inr] at h'
    exact congrArg Sum.inr (Fin.ext (Prod.mk.inj h').2)

theorem src_ne_tgt (x y : Fin (B.rank false) ⊕ Fin (B.rank false)) : B.src x ≠ B.tgt y := by
  intro h
  have h' := congrArg B.key h
  rcases x with j | j <;> rcases y with j' | j'
  · rw [key_src_inl, key_tgt_inl] at h'
    split_ifs at h' <;> simp at h'
  · rw [key_src_inl, key_tgt_inr] at h'
    simp at h'
  · rw [key_src_inr, key_tgt_inl] at h'
    split_ifs at h' with h₁
    · have h₂ : (j : ℕ) = B.d := (Prod.mk.inj h').2
      have h₃ : (j : ℕ) < B.d := j.2
      omega
    · simp at h'
  · rw [key_src_inr, key_tgt_inr] at h'
    simp at h'

theorem src_ne_mk_false_true (x : Fin (B.rank false) ⊕ Fin (B.rank false))
    (j₀ : Fin (B.rank false)) : B.src x ≠ ⟨(false, true), j₀⟩ := by
  intro h
  have h' := congrArg B.key h
  rcases x with j | j
  · rw [key_src_inl] at h'
    simp [key] at h'
  · rw [key_src_inr] at h'
    simp [key] at h'

theorem tgt_ne_mk_false_true (x : Fin (B.rank false) ⊕ Fin (B.rank false))
    {j₀ : Fin (B.rank false)} (hj₀ : (j₀ : ℕ) + 1 = B.rank false) :
    B.tgt x ≠ ⟨(false, true), j₀⟩ := by
  intro h
  have h' := congrArg B.key h
  rcases x with j | j
  · rw [key_tgt_inl] at h'
    split_ifs at h' with h₁
    · simp [key] at h'
    · have h₂ : (j : ℕ) = (j₀ : ℕ) := (Prod.mk.inj h').2
      omega
  · rw [key_tgt_inr] at h'
    simp [key] at h'

/-- The image of the last summand of `B.N true` is a zero object: its first map is the nonzero
constant `-l`. -/
theorem isZero_map_piece_last
    (hΦ : ∀ {M N : GradedFactorization κ n B.w} (f g : M ⟶ N),
      GradedFactorization.Homotopic f g → Φ.map f = Φ.map g) :
    Limits.IsZero (Φ.obj ((B.adN true).piece B.last)) :=
  GradedFactorization.isZero_map_rankOne Φ hΦ _ _ _ _ _ _ _ (-B.l) (neg_ne_zero.2 B.l_ne)
    ((if_pos rfl).trans (map_neg _ _).symm)

/-- Along a horizontal edge of the model the entries of the differential between the summands
that are not the last ones are invertible. -/
theorem exists_inv_splitting_mat_q (b : Bool) {μ : ℚ} (hμ : μ ≠ 0)
    (hq : S.mat (b, false) (b, true) = (α (b, false)).hom ≫ Φ.map (B.q b μ) ≫ (α (b, true)).inv)
    (j : Fin (B.rank b)) (h : (j : ℕ) + 1 ≠ B.rank b) :
    ∃ Ψ : (B.splitting Φ S α).obj ⟨(b, true), j⟩ ⟶ (B.splitting Φ S α).obj ⟨(b, false), j⟩,
      (B.splitting Φ S α).mat ⟨(b, false), j⟩ ⟨(b, true), j⟩ ≫ Ψ = 𝟙 _ ∧
        Ψ ≫ (B.splitting Φ S α).mat ⟨(b, false), j⟩ ⟨(b, true), j⟩ = 𝟙 _ := by
  obtain ⟨g, hg₁, hg₂⟩ := B.exists_inv_incl_comp_q_comp_proj b hμ j h
  exact ⟨Φ.map g, B.comp_map_eq_id_and_map_comp_eq_id Φ _ g hg₁ hg₂
    (B.splitting_mat_q Φ S α b μ hq j j)⟩

/-- Along the vertical edge `B.L false → B.L true` the entry of the differential between the last
summands is invertible. -/
theorem exists_inv_splitting_mat_p {ν : ℚ} (hν : ν ≠ 0)
    (hp : S.mat (false, false) (true, false)
      = (α (false, false)).hom ≫ Φ.map (B.pL ν) ≫ (α (true, false)).inv)
    (j : Fin (B.rank false)) (h : (j : ℕ) + 1 = B.rank false) :
    ∃ Ψ : (B.splitting Φ S α).obj ⟨(true, false), B.last⟩ ⟶
        (B.splitting Φ S α).obj ⟨(false, false), j⟩,
      (B.splitting Φ S α).mat ⟨(false, false), j⟩ ⟨(true, false), B.last⟩ ≫ Ψ = 𝟙 _ ∧
        Ψ ≫ (B.splitting Φ S α).mat ⟨(false, false), j⟩ ⟨(true, false), B.last⟩ = 𝟙 _ := by
  obtain ⟨g, hg₁, hg₂⟩ := B.exists_inv_incl_comp_pL_comp_proj hν j h
  exact ⟨Φ.map g, B.comp_map_eq_id_and_map_comp_eq_id Φ _ g hg₁ hg₂
    (B.splitting_mat_p Φ S α ν hp j B.last)⟩

variable [Limits.HasZeroObject C]

/-- The cancellation in the model when the smaller quotient is not zero: what is left is the
last summand of `B.N false`. -/
theorem nonempty_iso_single_of_pos
    (hΦ : ∀ {M N : GradedFactorization κ n B.w} (f g : M ⟶ N),
      GradedFactorization.Homotopic f g → Φ.map f = Φ.map g)
    (hd : 0 < B.d)
    (hdeg : ∀ t, S.deg t = (if t.1 then 0 else -1) + (if t.2 then 1 else 0))
    (μ : Bool → ℚ) (hμ : ∀ b, μ b ≠ 0) (ν : ℚ) (hν : ν ≠ 0)
    (hq : ∀ b, S.mat (b, false) (b, true)
      = (α (b, false)).hom ≫ Φ.map (B.q b (μ b)) ≫ (α (b, true)).inv)
    (hp : S.mat (false, false) (true, false)
      = (α (false, false)).hom ≫ Φ.map (B.pL ν) ≫ (α (true, false)).inv) :
    Nonempty ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj X ≅
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (Φ.obj B.survivor))) := by
  classical
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (B.rank false), (j₀ : ℕ) + 1 = B.rank false :=
    ⟨⟨B.d - 1, by show B.d - 1 < B.d; omega⟩, by show B.d - 1 + 1 = B.d; omega⟩
  have d_ff : S.deg (false, false) = -1 := by rw [hdeg]; rfl
  have d_ft : S.deg (false, true) = 0 := by rw [hdeg]; rfl
  have d_tf : S.deg (true, false) = 0 := by rw [hdeg]; rfl
  have d_tt : S.deg (true, true) = 1 := by rw [hdeg]; rfl
  have hinv : ∀ x, ∃ Ψ : (B.splitting Φ S α).obj (B.tgt x) ⟶ (B.splitting Φ S α).obj (B.src x),
      (B.splitting Φ S α).mat (B.src x) (B.tgt x) ≫ Ψ = 𝟙 _ ∧
        Ψ ≫ (B.splitting Φ S α).mat (B.src x) (B.tgt x) = 𝟙 _ := by
    rintro (j | j)
    · by_cases h : (j : ℕ) + 1 = B.rank false
      · rw [B.tgt_inl_of_eq h]
        exact B.exists_inv_splitting_mat_p Φ S α hν hp j h
      · rw [B.tgt_inl_of_ne h]
        exact B.exists_inv_splitting_mat_q Φ S α false (hμ false) (hq false) j h
    · refine B.exists_inv_splitting_mat_q Φ S α true (hμ true) (hq true) (B.up j) ?_
      have h : (j : ℕ) < B.d := j.2
      show (j : ℕ) + 1 ≠ B.d + 1
      omega
  choose Ψ h₁ h₂ using hinv
  have hzero : ∀ t, t ≠ ⟨(false, true), j₀⟩ → (∀ x, B.src x ≠ t) → (∀ x, B.tgt x ≠ t) →
      Limits.IsZero ((B.splitting Φ S α).obj t) := by
    rintro ⟨⟨b₁, b₂⟩, i⟩ h₁ h₂ h₃
    cases b₁ <;> cases b₂
    · exact absurd rfl (h₂ (Sum.inl i))
    · by_cases h : (i : ℕ) + 1 = B.rank false
      · refine absurd ?_ h₁
        have e : i = j₀ := Fin.ext (by omega)
        rw [e]
      · exact absurd (B.tgt_inl_of_ne h) (h₃ (Sum.inl i))
    · rcases B.eq_last_or_eq_up i with rfl | ⟨j, rfl⟩
      · exact absurd (B.tgt_inl_of_eq hj₀) (h₃ (Sum.inl j₀))
      · exact absurd rfl (h₂ (Sum.inr j))
    · rcases B.eq_last_or_eq_up i with rfl | ⟨j, rfl⟩
      · exact B.isZero_map_piece_last Φ hΦ
      · exact absurd rfl (h₃ (Sum.inr j))
  have hdeg' : ∀ x, (B.splitting Φ S α).deg (B.tgt x) = (B.splitting Φ S α).deg (B.src x) + 1 := by
    rintro (j | j)
    · by_cases h : (j : ℕ) + 1 = B.rank false
      · rw [B.tgt_inl_of_eq h]
        show S.deg (true, false) = S.deg (false, false) + 1
        rw [d_tf, d_ff]
        norm_num
      · rw [B.tgt_inl_of_ne h]
        show S.deg (false, true) = S.deg (false, false) + 1
        rw [d_ft, d_ff]
        norm_num
    · show S.deg (true, true) = S.deg (true, false) + 1
      rw [d_tt, d_tf]
      norm_num
  have hoff : ∀ x x', x ≠ x' → (B.splitting Φ S α).mat (B.src x) (B.tgt x') = 0 := by
    rintro (j | j) (j' | j') hne
    · have hjj : j ≠ j' := fun e => hne (by rw [e])
      by_cases h : (j' : ℕ) + 1 = B.rank false
      · rw [B.tgt_inl_of_eq h]
        have hj : (j : ℕ) + 1 ≠ B.rank false := fun h' => hjj (Fin.ext (by omega))
        refine (B.splitting_mat_p Φ S α ν hp j B.last).trans ?_
        exact (congrArg Φ.map (B.incl_comp_pL_comp_proj_of_ne ν j hj)).trans
          (Φ.map_zero _ _)
      · rw [B.tgt_inl_of_ne h]
        refine (B.splitting_mat_q Φ S α false (μ false) (hq false) j j').trans ?_
        exact (congrArg Φ.map (B.incl_comp_q_comp_proj_of_ne false (μ false) hjj)).trans
          (Φ.map_zero _ _)
    · refine Splitting.mat_eq_zero _ ?_
      show S.deg (true, true) ≠ S.deg (false, false) + 1
      rw [d_tt, d_ff]
      norm_num
    · by_cases h : (j' : ℕ) + 1 = B.rank false
      · rw [B.tgt_inl_of_eq h]
        refine Splitting.mat_eq_zero _ ?_
        show S.deg (true, false) ≠ S.deg (true, false) + 1
        rw [d_tf]
        norm_num
      · rw [B.tgt_inl_of_ne h]
        refine Splitting.mat_eq_zero _ ?_
        show S.deg (false, true) ≠ S.deg (true, false) + 1
        rw [d_ft, d_tf]
        norm_num
    · have hjj : B.up j ≠ B.up j' := fun e => hne (by rw [Fin.castSucc_injective _ e])
      refine (B.splitting_mat_q Φ S α true (μ true) (hq true) (B.up j) (B.up j')).trans ?_
      exact (congrArg Φ.map (B.incl_comp_q_comp_proj_of_ne true (μ true) hjj)).trans
        (Φ.map_zero _ _)
  obtain ⟨e⟩ := (B.splitting Φ S α).nonempty_iso_single_of_cancel ⟨(false, true), j₀⟩ B.src B.tgt
    B.src_injective B.tgt_injective B.src_ne_tgt (fun x => B.src_ne_mk_false_true x j₀)
    (fun x => B.tgt_ne_mk_false_true x hj₀) hzero hdeg' Ψ h₁ h₂ hoff
  have hk : (B.splitting Φ S α).deg ⟨(false, true), j₀⟩ = 0 := d_ft
  rw [hk] at e
  have hx₀ : tgtDeg (B.shift false - 2) (B.rank false) j₀ = B.c := by
    unfold tgtDeg
    rw [if_pos hj₀]
    show B.c + 2 - 2 = B.c
    ring
  have hx₁ : 2 * ((j₀ : ℕ) : ℤ) + B.shift false + 1 - n = n + 1 - 2 + B.c := by
    have h1 : ((j₀ : ℕ) : ℤ) + 1 = B.d := by exact_mod_cast hj₀
    have h2 : (n : ℤ) = B.d + 1 := by exact_mod_cast B.n_eq
    show 2 * ((j₀ : ℕ) : ℤ) + (B.c + 2) + 1 - n = n + 1 - 2 + B.c
    linarith
  have e₁ : (if (j₀ : ℕ) + 1 = B.rank false then B.θ false else -B.σ)
      = MvPolynomial.C B.l * B.δ := if_pos hj₀
  have e₂ : (if (j₀ : ℕ) + 1 = B.rank false then B.A * (B.poly false).coeff 0 else -B.A)
      = B.A * B.G.coeff 0 := if_pos hj₀
  have e₀ : (B.adN false).piece j₀ ≅ B.survivor :=
    GradedFactorization.rankOneIsoKoszul _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx₀ hx₁ e₁ e₂
  exact ⟨e ≪≫ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapIso
    ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).mapIso (Φ.mapIso e₀))⟩

include α in
/-- The cancellation in the model when the smaller quotient is zero: what is left is the only
summand of `B.L true`. -/
theorem nonempty_iso_single_of_eq_zero
    (hΦ : ∀ {M N : GradedFactorization κ n B.w} (f g : M ⟶ N),
      GradedFactorization.Homotopic f g → Φ.map f = Φ.map g)
    (hd : B.d = 0)
    (hdeg : ∀ t, S.deg t = (if t.1 then 0 else -1) + (if t.2 then 1 else 0)) :
    Nonempty ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj X ≅
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (Φ.obj B.survivor))) := by
  classical
  have d_tf : S.deg (true, false) = 0 := by rw [hdeg]; rfl
  have hempty : Fin (B.rank false) → False := fun j => by
    have h : (j : ℕ) < B.d := j.2
    omega
  have hzero : ∀ t, t ≠ ⟨(true, false), B.last⟩ → (∀ x : PEmpty, PEmpty.elim x ≠ t) →
      (∀ x : PEmpty, PEmpty.elim x ≠ t) → Limits.IsZero ((B.splitting Φ S α).obj t) := by
    rintro ⟨⟨b₁, b₂⟩, i⟩ h₁ - -
    cases b₁
    · exact (hempty i).elim
    · cases b₂
      · rcases B.eq_last_or_eq_up i with rfl | ⟨j, rfl⟩
        · exact absurd rfl h₁
        · exact (hempty j).elim
      · rcases B.eq_last_or_eq_up i with rfl | ⟨j, rfl⟩
        · exact B.isZero_map_piece_last Φ hΦ
        · exact (hempty j).elim
  obtain ⟨e⟩ := (B.splitting Φ S α).nonempty_iso_single_of_cancel (J := PEmpty)
    ⟨(true, false), B.last⟩ PEmpty.elim PEmpty.elim (fun x => x.elim) (fun x => x.elim)
    (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) hzero (fun x => x.elim)
    (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)
  have hk : (B.splitting Φ S α).deg ⟨(true, false), B.last⟩ = 0 := d_tf
  rw [hk] at e
  have hG : B.G.coeff 0 = 1 := by
    have h := B.monic.coeff_natDegree
    rwa [B.natDegree_eq, hd] at h
  have hx₀ : 2 * ((B.last : ℕ) : ℤ) + B.shift true = B.c := by
    show 2 * ((B.d : ℕ) : ℤ) + B.c = B.c
    rw [hd]
    simp
  have hx₁ : 2 * ((B.last : ℕ) : ℤ) + B.shift true + 1 - n = n + 1 - 2 + B.c := by
    have h2 : (n : ℤ) = B.d + 1 := by exact_mod_cast B.n_eq
    show 2 * ((B.d : ℕ) : ℤ) + B.c + 1 - n = n + 1 - 2 + B.c
    rw [h2, hd]
    simp
  have e₁ : B.σ = MvPolynomial.C B.l * B.δ := by
    unfold σ
    rw [hG, mul_one]
  have e₂ : B.A = B.A * B.G.coeff 0 := by rw [hG, mul_one]
  have e₀ : (B.adL true).piece B.last ≅ B.survivor :=
    GradedFactorization.rankOneIsoKoszul _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx₀ hx₁ e₁ e₂
  exact ⟨e ≪≫ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapIso
    ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).mapIso (Φ.mapIso e₀))⟩

end Splitting

universe u v

/-- **The cancellation in the model of the second Reidemeister move.**  Let a complex be split
into the images of the four vertices of the model under an additive functor `Φ` that identifies
homotopic homomorphisms, the two horizontal edges being the images of `B.q b (μ b)` and the
vertical edge `B.L false → B.L true` the image of `B.pL ν`, with nonzero constants.  Then the
complex is isomorphic in the homotopy category to the image of the Koszul factorization
`B.survivor`, in degree `0`. -/
theorem nonempty_iso_single {C : Type u} [Category.{v} C] [Preadditive C]
    [Limits.HasZeroObject C] (Φ : GradedFactorization κ n B.w ⥤ C) [Φ.Additive]
    (hΦ : ∀ {M N : GradedFactorization κ n B.w} (f g : M ⟶ N),
      GradedFactorization.Homotopic f g → Φ.map f = Φ.map g)
    {X : CochainComplex C ℤ} (S : Splitting X (Bool × Bool))
    (hdeg : ∀ t, S.deg t = (if t.1 then 0 else -1) + (if t.2 then 1 else 0))
    (α : ∀ t : Bool × Bool, S.obj t ≅ Φ.obj (B.vertex t))
    (μ : Bool → ℚ) (hμ : ∀ b, μ b ≠ 0) (ν : ℚ) (hν : ν ≠ 0)
    (hq : ∀ b, S.mat (b, false) (b, true)
      = (α (b, false)).hom ≫ Φ.map (B.q b (μ b)) ≫ (α (b, true)).inv)
    (hp : S.mat (false, false) (true, false)
      = (α (false, false)).hom ≫ Φ.map (B.pL ν) ≫ (α (true, false)).inv) :
    Nonempty ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj X ≅
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (Φ.obj B.survivor))) := by
  rcases Nat.eq_zero_or_pos B.d with hd | hd
  · exact B.nonempty_iso_single_of_eq_zero Φ S α hΦ hd hdeg
  · exact B.nonempty_iso_single_of_pos Φ S α hΦ hd hdeg μ hμ ν hν hq hp

end BigonData

end KhovanovRozansky
