/-
The new arrows out of a vertex and its moment matrix form an edge pair.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Columns
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentEquation
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameQuiver

/-!
# An edge pair from the new arrows out of a vertex

The new arrows out of a vertex of the framed quiver are the columns of a square matrix `X`, which
satisfies the exchange relation of one arrow.  If `X` is invertible then a multiple of the inverse
of the moment matrix of the vertex is `1 + (q - q⁻¹) X D` for a matrix `D`, and `X`, `D` satisfy the
relations of one arrow between vertices of equal dimensions.

* `FurtherProofs.QuiverAzumaya.isEdgePair_of_momentFactor`: the relations of an arrow follow from
  those of its first matrix and of its moment factor.
* `FurtherProofs.QuiverAzumaya.exch_of_columns`, `cross_of_columns`: relations of a matrix from
  those of its columns.
* `FurtherProofs.QuiverAzumaya.isEdgePair_frameMatrix`: the edge pair of a vertex.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

namespace FurtherProofs.QuiverAzumaya

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

/-- A matrix with a left inverse can be cancelled together with the scalar. -/
theorem cancel_leg {c : k} (hc : IsUnit c) {m n : Type*} [Fintype m] [DecidableEq m]
    {U U' : Matrix m m B} (hU : U' * U = 1) {Z W : Matrix m n B}
    (h : c • (U * Z) = c • (U * W)) : Z = W := by
  obtain ⟨u, rfl⟩ := hc
  have h1 : U * Z = U * W := by
    have := congrArg (fun T => (↑u⁻¹ : k) • T) h
    simpa only [smul_smul, Units.inv_mul, one_smul] using this
  have h2 := congrArg (fun T => U' * T) h1
  simpa only [← Matrix.mul_assoc, hU, Matrix.one_mul] using h2

/-- **An edge pair from its moment factor.** -/
theorem isEdgePair_of_momentFactor (hc : IsUnit ((q : k) - ↑q⁻¹))
    {X X' D Y : Matrix (Fin N) (Fin N) B} (hX : X' * X = 1)
    (hY : Y = 1 + ((q : k) - (↑q⁻¹ : k)) • (X * D))
    (hxx : rMat q N * legTwo N X * legOne X N = legOne X N * legTwo N X * rMat21 q N)
    (hx : legOne Y N * rMat21 q⁻¹ N * legTwo N X = rMat q N * legTwo N X * legOne Y N)
    (hr : rMat q⁻¹ N * legOne Y N * rMat21 q⁻¹ N * legTwo N Y =
      legTwo N Y * rMat q⁻¹ N * legOne Y N * rMat21 q⁻¹ N) :
    IsEdgePair q X D := by
  set c : k := (q : k) - (↑q⁻¹ : k) with hcdef
  have hX₁ : legOne X' N * legOne X N = 1 := by rw [← legOne_mul, hX, legOne_one]
  have hX₂ : legTwo N X' * legTwo N X = 1 := by rw [one_kronecker_mul, hX, one_kronecker_one]
  have hY₁ : legOne Y N = 1 + c • (legOne X N * legOne D N) := by
    rw [hY, legOne_one_add_smul, legOne_mul]
  have hY₂ : legTwo N Y = 1 + c • (legTwo N X * legTwo N D) := by
    rw [hY, legTwo_one_add_smul, one_kronecker_mul]
  set R : Matrix (Fin N × Fin N) (Fin N × Fin N) B := rMat q N with hR
  set R' : Matrix (Fin N × Fin N) (Fin N × Fin N) B := rMat q⁻¹ N with hR'
  set S : Matrix (Fin N × Fin N) (Fin N × Fin N) B := rMat21 q N with hS
  set S' : Matrix (Fin N × Fin N) (Fin N × Fin N) B := rMat21 q⁻¹ N with hS'
  set P : Matrix (Fin N × Fin N) (Fin N × Fin N) B := flipMat B N N with hP
  have hRS : R = S' + c • P := rMat_eq_inv_add_flip q N
  have hSR : S = R' + c • P := rMat21_eq_inv_add_flip q N
  have hRR : R' * R = 1 := rMat_inv_mul q N
  have hSS : S * S' = 1 := rMat21_mul_inv q N
  have hSS' : S' * S = 1 := rMat21_inv_mul q N
  set X₁ := legOne X N
  set X₂ := legTwo N X
  set D₁ := legOne D N
  set D₂ := legTwo N D
  have hPX : P * X₂ = X₁ * P := (legOne_mul_flipMat X).symm
  have hdx : D₁ * S' * X₂ = X₂ * S * D₁ + P := by
    refine cancel_leg hc hX₁ ?_
    rw [hY₁] at hx
    have e1 : (1 + c • (X₁ * D₁)) * S' * X₂ = S' * X₂ + c • (X₁ * (D₁ * S' * X₂)) := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    have e2 : R * X₂ * (1 + c • (X₁ * D₁)) = S' * X₂ + c • (X₁ * (X₂ * S * D₁ + P)) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc (R * X₂), hxx,
        Matrix.mul_add, ← hPX, smul_add]
      nth_rewrite 1 [hRS]
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
      abel
    rw [e1, e2] at hx
    exact add_left_cancel hx
  have hd : legOne Y N * D₂ = D₂ * R' * legOne Y N * S' := by
    refine cancel_leg hc hX₂ ?_
    have e1 : R' * legOne Y N * S' * legTwo N Y =
        R' * legOne Y N * S' + c • (X₂ * (legOne Y N * D₂)) := by
      rw [hY₂, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
      congr 2
      calc R' * legOne Y N * S' * (X₂ * D₂) = R' * (legOne Y N * S' * X₂) * D₂ := by
            simp only [Matrix.mul_assoc]
        _ = (R' * R) * X₂ * legOne Y N * D₂ := by
            rw [hx]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [hRR, Matrix.one_mul, Matrix.mul_assoc]
    have e2 : legTwo N Y * R' * legOne Y N * S' =
        R' * legOne Y N * S' + c • (X₂ * (D₂ * R' * legOne Y N * S')) := by
      rw [hY₂]
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [e1, e2] at hr
    exact add_left_cancel hr
  have hdx' : D₂ * R' * X₁ = X₁ * R * D₂ + P := by
    have e := congrArg (fun T => P * T * P) hdx
    simpa only [D₁, X₂, S, S', R, R', D₂, X₁, legTwo_eq_flip, rMat21_eq_flip_conj, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc, hP, flipMat_cancel, flipMat_mul_flipMat, Matrix.mul_one,
      Matrix.one_mul] using e
  have hDP : P * D₁ = D₂ * P := by
    rw [show D₂ = P * D₁ * P from legTwo_eq_flip D, Matrix.mul_assoc, hP, flipMat_mul_flipMat,
      Matrix.mul_one]
  have hdd : D₁ * D₂ = R * D₂ * D₁ * S' := by
    refine cancel_leg hc hX₁ ?_
    rw [hY₁] at hd
    have e1 : (1 + c • (X₁ * D₁)) * D₂ = D₂ + c • (X₁ * (D₁ * D₂)) := by
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
    have e2 : D₂ * R' * (1 + c • (X₁ * D₁)) * S' = D₂ + c • (X₁ * (R * D₂ * D₁ * S')) := by
      calc D₂ * R' * (1 + c • (X₁ * D₁)) * S'
          = D₂ * R' * S' + c • ((D₂ * R' * X₁) * D₁ * S') := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc]
        _ = D₂ * (R' + c • P) * S' + c • (X₁ * (R * D₂ * D₁ * S')) := by
            rw [hdx', Matrix.add_mul, hDP]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
              smul_add, Matrix.mul_assoc]
            abel
        _ = _ := by rw [← hSR, Matrix.mul_assoc D₂, hSS, Matrix.mul_one]
    rw [e1, e2] at hd
    exact add_left_cancel hd
  refine ⟨hxx, ?_, hdx'⟩
  show R * D₂ * D₁ = D₁ * D₂ * S
  rw [hdd, Matrix.mul_assoc _ S' S, hSS', Matrix.mul_one]

/-- The exchange relation of a matrix from those of its columns. -/
theorem exch_of_columns {M : ℕ} {X : Matrix (Fin N) (Fin M) B}
    {C : Fin M → Matrix (Fin N) (Fin 1) B} (hC : ∀ i a, C i a 0 = X a i)
    (h₁ : ∀ i, rMat q N * legTwo N (C i) * legOne (C i) 1 =
      legOne (C i) N * legTwo 1 (C i) * rMat21 q 1)
    (h₂ : ∀ i j, i < j → rMat q N * legTwo N (C j) * legOne (C i) 1 =
      legOne (C i) N * legTwo 1 (C j)) :
    rMat q N * legTwo N X * legOne X M = legOne X N * legTwo M X * rMat21 q M := by
  ext ⟨a, b⟩ ⟨i, j⟩
  have e₁ : ∀ i a b, _ := fun i a b => congrFun (congrFun (h₁ i) (a, b)) ((0 : Fin 1), (0 : Fin 1))
  have e₂ : ∀ i j (h : i < j) a b, _ := fun i j h a b =>
    congrFun (congrFun (h₂ i j h) (a, b)) ((0 : Fin 1), (0 : Fin 1))
  simp only [Matrix.mul_assoc, rMat_mul_apply, mul_rMat21_apply, legTwo_mul_legOne_apply,
    legOne_mul_legTwo_apply, hC] at e₁ e₂
  rw [Matrix.mul_assoc, rMat_mul_apply, mul_rMat21_apply]
  simp only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · simpa [glRDiag, glROff, hij.ne, hij.ne', not_lt.2 hij.le] using e₂ i j hij a b
  · simpa [glRDiag, glROff] using e₁ i a b
  · have h1 := e₂ j i hij a b
    have h2 := e₂ j i hij b a
    simp only [glRDiag, if_neg hij.ne, glROff, if_pos hij, one_smul] at h1 h2 ⊢
    rcases lt_trichotomy a b with hl | rfl | hl
    · simp only [if_neg hl.ne, if_neg hl.ne', if_pos hl, if_neg (not_lt.2 hl.le), one_smul,
        zero_smul, add_zero] at h1 h2 ⊢
      rw [← h2, h1]
    · simp only [lt_irrefl, if_true, if_false, zero_smul, add_zero] at h1 ⊢
      rw [← h1, smul_smul, smul_smul, sub_mul, Units.inv_mul, sub_smul, one_smul, add_sub_cancel]
    · simp only [if_neg hl.ne, if_neg hl.ne', if_pos hl, if_neg (not_lt.2 hl.le), one_smul,
        zero_smul, add_zero] at h1 h2 ⊢
      rw [h2]

/-- A matrix at the first leg passes a matrix at the second one if it passes its columns. -/
theorem cross_of_columns {M : ℕ} {X : Matrix (Fin N) (Fin M) B} {Y : Matrix (Fin N) (Fin N) B}
    {C : Fin M → Matrix (Fin N) (Fin 1) B} (hC : ∀ i a, C i a 0 = X a i)
    (h : ∀ i, legOne Y N * rMat21 q⁻¹ N * legTwo N (C i) = rMat q N * legTwo N (C i) * legOne Y 1) :
    legOne Y N * rMat21 q⁻¹ N * legTwo N X = rMat q N * legTwo N X * legOne Y M := by
  ext ⟨a, b⟩ ⟨c, i⟩
  have e := congrFun (congrFun (h i) (a, b)) (c, (0 : Fin 1))
  rw [Matrix.mul_assoc (rMat q N), rMat_mul_apply, Matrix.mul_apply, Fintype.sum_prod_type] at e ⊢
  simpa only [legTwo_mul_legOne_apply, one_kronecker_apply, hC] using e

/-- A multiple of the inverse of a solution of the reflection equation solves the inverse one. -/
theorem inv_reflection {A K : Matrix (Fin N) (Fin N) B} (h : IsReflection q A) {ζ : kˣ}
    (hK : A * K = (ζ : k) • 1) (hK' : K * A = (ζ : k) • 1) :
    rMat q⁻¹ N * legOne K N * rMat21 q⁻¹ N * legTwo N K =
      legTwo N K * rMat q⁻¹ N * legOne K N * rMat21 q⁻¹ N := by
  set K' : Matrix (Fin N) (Fin N) B := ((ζ⁻¹ : kˣ) : k) • K with hKdef
  have e₁ : A * K' = 1 := by rw [hKdef, Matrix.mul_smul, hK, smul_smul, Units.inv_mul, one_smul]
  have e₂ : K' * A = 1 := by rw [hKdef, Matrix.smul_mul, hK', smul_smul, Units.inv_mul, one_smul]
  have e₃ : K = (ζ : k) • K' := by rw [hKdef, smul_smul, Units.mul_inv, one_smul]
  have e := reflection_inv h (rMat21_mul_inv q N) (rMat21_inv_mul q N) (rMat_mul_inv q N)
    (rMat_inv_mul q N) (a' := legOne K' N) (b' := legTwo N K')
    (by rw [kronecker_one_mul, e₁, one_kronecker_one])
    (by rw [kronecker_one_mul, e₂, one_kronecker_one])
    (by rw [one_kronecker_mul, e₁, one_kronecker_one])
    (by rw [one_kronecker_mul, e₂, one_kronecker_one])
  rw [e₃]
  simp only [legOne, legTwo, smul_kronecker, kronecker_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, e]

section Vertices

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {v c c' : V} (hc : v ≠ c)

include hc

/-- The exchange of two matrices out of one vertex. -/
theorem exch_column (hc' : v ≠ c') (hcc : c ≠ c') {P : Matrix (Fin (d v)) (Fin (d c)) B}
    {P' : Matrix (Fin (d v)) (Fin (d c')) B} (h : IsBraidPair q d P P') :
    rMat q (d v) * legTwo (d v) P' * legOne P (d c') = legOne P (d v) * legTwo (d c) P' := by
  simpa only [IsBraidPair, vertexRMatrix_self, vertexRMatrix_ne _ _ hc',
    vertexRMatrix_ne _ _ hc.symm, vertexRMatrix_ne _ _ hcc, Matrix.one_mul, Matrix.mul_one] using h

/-- A multiple of the inverse of a matrix that crosses `P` passes `P`. -/
theorem cross_column {φ K : Matrix (Fin (d v)) (Fin (d v)) B}
    {P : Matrix (Fin (d v)) (Fin (d c)) B} (h : Crosses q φ P) {ζ : kˣ}
    (hK : φ * K = (ζ : k) • 1) (hK' : K * φ = (ζ : k) • 1) :
    legOne K (d v) * rMat21 q⁻¹ (d v) * legTwo (d v) P =
      rMat q (d v) * legTwo (d v) P * legOne K (d c) := by
  have h₁ : ∀ n, legOne φ n * legOne K n = (ζ : k) • 1 := fun n => by
    rw [← legOne_mul, hK, legOne, smul_kronecker, one_kronecker_one]
  have h₂ : ∀ n, legOne K n * legOne φ n = (ζ : k) • 1 := fun n => by
    rw [← legOne_mul, hK', legOne, smul_kronecker, one_kronecker_one]
  have e : legOne φ (d v) * (rMat q (d v) : Matrix _ _ B) * legTwo (d v) P =
      (rMat21 q⁻¹ (d v) : Matrix _ _ B) * legTwo (d v) P * legOne φ (d c) := by
    unfold Crosses Braiding.conj at h
    simp only [Braiding.symm, stdBraiding_hom_self, stdBraiding_inv_self,
      stdBraiding_hom_ne q hc.symm, stdBraiding_inv_ne q hc.symm] at h
    rw [rMat21_eq_flip_conj, legTwo_eq_flip]
    simpa only [Matrix.mul_assoc, flipMat_cancel] using h
  have e' := congrArg (fun T => ((ζ⁻¹ : kˣ) : k) • (legOne K (d v) * T * legOne K (d c))) e
  simp only [← Matrix.mul_assoc, h₂, Matrix.smul_mul, Matrix.one_mul, smul_smul, Units.inv_mul,
    one_smul] at e'
  rw [e', Matrix.mul_assoc _ (legOne φ (d c)), h₁, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    Units.inv_mul, one_smul]

end Vertices

open SourceTargetQuiver

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀}

/-- The matrix whose columns are the new arrows out of a vertex. -/
def frameMatrix {B : Type*} (G : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) B) (v : Q.I₀) :
    Matrix (Fin (d v)) (Fin (d v)) B :=
  Matrix.of fun a i => G (.inl (frame d v₀ (some ⟨v, i⟩))) a (0 : Fin 1)

variable [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)]
  {G : (frameQuiver d v₀).MatrixFamily (frameDim d v₀) B}
  {Gs : ∀ e, Matrix (Fin (frameDim d v₀ ((frameQuiver d v₀).s e)))
    (Fin (frameDim d v₀ ((frameQuiver d v₀).s e))) B}
  {Gt : ∀ e, Matrix (Fin (frameDim d v₀ ((frameQuiver d v₀).t e)))
    (Fin (frameDim d v₀ ((frameQuiver d v₀).t e))) B}

omit [Fintype Q.I₁] in
/-- The exchange relation of the new arrows out of a vertex. -/
theorem exch_frameMatrix (h : IsQuiverFamily q G) {v : Q.I₀}
    (hmono : StrictMono fun i : Fin (d v) => (some ⟨v, i⟩ : Frame d)) :
    rMat q (d v) * legTwo (d v) (frameMatrix G v) * legOne (frameMatrix G v) (d v) =
      legOne (frameMatrix G v) (d v) * legTwo (d v) (frameMatrix G v) * rMat21 q (d v) := by
  refine exch_of_columns (C := fun i => G (.inl (frame d v₀ (some ⟨v, i⟩)))) (fun i a => rfl)
    (fun i => (h.edge (frame d v₀ (some ⟨v, i⟩)) Sum.inl_ne_inr).xx) fun i j hij => ?_
  exact exch_column Sum.inl_ne_inr Sum.inl_ne_inr (by simpa using hij.ne)
    (h.braid (.inl (frame d v₀ (some ⟨v, i⟩))) (.inl (frame d v₀ (some ⟨v, j⟩)))
      (Sum.Lex.inr (hmono hij)))

/-- **The new arrows out of a vertex and its moment matrix form an edge pair.** -/
theorem isEdgePair_frameMatrix [Fintype (Frame d)] (hc : IsUnit ((q : k) - ↑q⁻¹))
    (h : IsLocalizedFamily q G Gs Gt) {v : Q.I₀}
    (hmono : StrictMono fun i : Fin (d v) => (some ⟨v, i⟩ : Frame d))
    {μ X' D K : Matrix (Fin (d v)) (Fin (d v)) B} (hX : X' * frameMatrix G v = 1)
    (hD : K = 1 + ((q : k) - (↑q⁻¹ : k)) • (frameMatrix G v * D))
    (hμ : μ = momentProduct ((q : k) - ↑q⁻¹) G Gs Gt (Sum.inl v)) {ζ : kˣ}
    (hK : μ * K = (ζ : k) • 1) (hK' : K * μ = (ζ : k) • 1) :
    IsEdgePair q (frameMatrix G v) D := by
  have hcr := fun i : Fin (d v) =>
    crosses_momentProduct h (Sum.inl v) (.inl (frame d v₀ (some ⟨v, i⟩)))
  have hre : IsReflection q μ := hμ ▸ (isReflection_momentProduct h (Sum.inl v)).1
  refine isEdgePair_of_momentFactor hc hX hD (exch_frameMatrix h.toIsQuiverFamily hmono) ?_ ?_
  · refine cross_of_columns (C := fun i => G (.inl (frame d v₀ (some ⟨v, i⟩)))) (fun i a => rfl)
      fun i => ?_
    exact cross_column Sum.inl_ne_inr (hcr i) (hμ ▸ hK) (hμ ▸ hK')
  · exact inv_reflection hre hK hK'

end FurtherProofs.QuiverAzumaya

end
