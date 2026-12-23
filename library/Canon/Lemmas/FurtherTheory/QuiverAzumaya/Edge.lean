/-
Lower bounds for the dimensions of representations of one arrow.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.EdgeColumn
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.EdgeRankOne
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Large
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeColumnStep
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrientationChange

/-!
# Representations of one arrow are large

The bound for an arrow from dimension `N` to dimension `M + 1` follows from that for two arrows, to
dimensions `1` and `M`, and the bound does not depend on the orientation.  So all follow from the
bound in rank one and the one for two arrows.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
open scoped Kronecker

section Family

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}

/-- The matrices of two arrows out of one vertex, to vertices of dimensions `1` and `M`. -/
def twoArrowsFamily (x : Matrix (Fin N) (Fin 1) B) (d : Matrix (Fin 1) (Fin N) B)
    (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B) :
    twoArrows.MatrixFamily ![N, 1, M] B
  | .inl ⟨0, _⟩ => x
  | .inl ⟨1, _⟩ => X
  | .inr ⟨0, _⟩ => d
  | .inr ⟨1, _⟩ => D

variable {x : Matrix (Fin N) (Fin 1) B} {d : Matrix (Fin 1) (Fin N) B}
  {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}

/-- They satisfy the relations of the quiver. -/
theorem IsArrowPair.isQuiverFamily (h : IsArrowPair q x d X D) :
    IsQuiverFamily q (twoArrowsFamily x d X D) where
  loop e he := absurd he (Fin.succ_ne_zero e).symm
  edge e he := by
    match e with
    | ⟨0, _⟩ => exact h.first
    | ⟨1, _⟩ => exact h.second
  braid x y hxy := by
    have hne : ∀ e, twoArrows.s e ≠ twoArrows.t e := fun e => (Fin.succ_ne_zero e).symm
    have h01 : (Fin.succ (0 : Fin 2) : Fin 3) ≠ Fin.succ (1 : Fin 2) := by decide
    have hlt : ∀ e f : Fin 2, e < f → e = 0 ∧ f = 1 := by decide
    rcases x with e | e <;> rcases y with f | f <;> obtain ⟨rfl, rfl⟩ := hlt e f hxy <;>
      simp only [IsBraidPair, Sum.elim_inl, Sum.elim_inr, vertexRMatrix_self,
        vertexRMatrix_ne _ _ (hne _), vertexRMatrix_ne _ _ (hne _).symm, vertexRMatrix_ne _ _ h01,
        Matrix.one_mul, Matrix.mul_one]
    · exact h.xX
    · exact (Matrix.mul_assoc _ _ _).symm.trans h.xD
    · exact h.dX
    · exact h.dD.trans (Matrix.mul_assoc _ _ _)

end Family

/-- If `1 + P Q` is invertible, so is `1 + Q P`. -/
theorem isUnit_one_add_mul_swap {B m n : Type*} [Ring B] [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {P : Matrix m n B} {Q : Matrix n m B} (h : IsUnit (1 + P * Q)) :
    IsUnit (1 + Q * P) := by
  obtain ⟨⟨u, v, huv, hvu⟩, hu⟩ := h
  subst hu
  have e1 : P * Q * v = 1 - v := by
    rw [eq_sub_iff_add_eq', ← huv, Matrix.add_mul, Matrix.one_mul]
  have e2 : v * (P * Q) = 1 - v := by
    rw [eq_sub_iff_add_eq', ← hvu, Matrix.mul_add, Matrix.mul_one]
  refine ⟨⟨1 + Q * P, 1 - Q * (v * P), ?_, ?_⟩, rfl⟩
  · have e : Q * P * (Q * (v * P)) = Q * (P * Q * v * P) := by simp only [Matrix.mul_assoc]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, e, e1, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub]
    abel
  · have e : Q * (v * P) * (Q * P) = Q * (v * (P * Q) * P) := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, e, e2, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub]
    abel

variable {k : Type} [Field k] {ℓ : ℕ} {q : kˣ} {N M : ℕ}

/-- The bound for the reversed arrow. -/
theorem HasLargeEdges.symm (h : HasLargeEdges ℓ q N M) : HasLargeEdges ℓ q M N := by
  intro W _ _ _ _ X D F hXD hF hF' hs ht
  rw [mul_comm]
  set c : k := (q : k) - ↑q⁻¹ with hc
  have hu : IsUnit (1 + c • (D * X)) := by
    rw [← Matrix.mul_smul]
    refine isUnit_one_add_mul_swap ?_
    rw [Matrix.smul_mul]
    exact ⟨⟨_, _, hF, hF'⟩, rfl⟩
  obtain ⟨⟨_, U, hU, hU'⟩, rfl⟩ := hu
  have e1 : 1 + c • (-(U * D) * X) = U := by
    calc 1 + c • (-(U * D) * X) = U * (1 + c • (D * X)) - c • (U * (D * X)) := by
          rw [hU', Matrix.neg_mul, smul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
      _ = U := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, add_sub_cancel_right]
  have e2 : 1 + c • (X * -(U * D)) = F := by
    have hXT : (1 + c • (X * D)) * X = X * (1 + c • (D * X)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc]
    refine (left_inv_eq_right_inv hF' ?_).symm
    rw [Matrix.mul_neg, smul_neg, ← sub_eq_add_neg, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, ← Matrix.mul_assoc _ X, hXT, Matrix.mul_assoc X, ← Matrix.mul_assoc _ U, hU,
      Matrix.one_mul, add_sub_cancel_right]
  exact h W (-(U * D)) X (1 + c • (D * X)) (hXD.reverse' hU hU') (by rw [← hc, e1, hU'])
    (by rw [← hc, e1, hU]) ht (by rwa [← hc, e2])

/-- A matrix with invertible corner blocks is invertible. -/
theorem HasCorners.isUnit {B : Type*} [Ring B] {n : ℕ} {φ : Matrix (Fin n) (Fin n) B}
    (h : HasCorners φ) : IsUnit φ := by
  cases n with
  | zero => exact ⟨1, Subsingleton.elim _ _⟩
  | succ n => exact h.1

/-- The bound for an arrow with one more column. -/
theorem HasLargeModules.column (h : HasLargeModules ℓ q twoArrows ![N, 1, M]) :
    HasLargeEdges ℓ q N (M + 1) := by
  intro W _ _ _ _ X' D' F hXD hF hF' hs ht
  obtain ⟨x, X, rfl⟩ : ∃ x X, X' = colCons x X :=
    ⟨X'.submatrix id fun _ => 0, X'.submatrix id Fin.succ, Matrix.ext fun i a => by
      cases a using Fin.cases <;> rfl⟩
  obtain ⟨w, D, rfl⟩ : ∃ w D, D' = rowCons w D :=
    ⟨D'.submatrix (fun _ => 0) id, D'.submatrix Fin.succ id, Matrix.ext fun a i => by
      cases a using Fin.cases <;> rfl⟩
  have hcol := isColumnPair_of_isEdgePair hXD
  set c : k := (q : k) - ↑q⁻¹ with hc
  have hDX : HasCorners (1 + c • (D * X)) := by
    convert ht.2 using 1
    ext a b
    simp [Matrix.one_apply, Matrix.mul_apply]
  -- the factor of the second arrow
  have hY : IsUnit (1 + c • (X * D)) := by
    rw [← Matrix.smul_mul]
    refine isUnit_one_add_mul_swap ?_
    rw [Matrix.mul_smul]
    exact hDX.isUnit
  obtain ⟨⟨Y, Y', hYY', hY'Y⟩, hYdef⟩ := hY
  simp only at hYdef
  have hp := isArrowPair_of_isColumnPair hcol hYdef hYY' hY'Y
  obtain ⟨d, hd⟩ : ∃ d, d = w * Y' := ⟨_, rfl⟩
  rw [← hd] at hp
  -- the factors of the first arrow
  have hprod : 1 + c • (colCons x X * rowCons w D) = (1 + c • (x * d)) * Y := by
    have e : colCons x X * rowCons w D = x * w + X * D := by
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
    rw [e, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hd, Matrix.mul_assoc, Matrix.mul_assoc,
      hY'Y, Matrix.mul_one, smul_add, hYdef]
    abel
  have hxd : (1 + c • (x * d)) * (Y * F) = 1 := by rw [← Matrix.mul_assoc, ← hprod, hF]
  have hxd' : Y * F * (1 + c • (x * d)) = 1 := by
    have e : 1 + c • (x * d) = (1 + c • (colCons x X * rowCons w D)) * Y' := by
      rw [hprod, Matrix.mul_assoc, hYY', Matrix.mul_one]
    rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc F, hF', Matrix.one_mul, hYY']
  have hdx : IsUnit (1 + c • (d * x)) := by
    rw [← Matrix.mul_smul]
    refine isUnit_one_add_mul_swap ?_
    rw [Matrix.smul_mul]
    exact ⟨⟨_, _, hxd, hxd'⟩, rfl⟩
  have hdx1 : HasCorners (1 + c • (d * x)) := ⟨hdx, trivial⟩
  obtain ⟨V, hV, hV'⟩ := isUnit_iff_exists.1 hdx
  obtain ⟨U, hU, hU'⟩ := isUnit_iff_exists.1 hDX.isUnit
  let Gs : ∀ e, Matrix (Fin (![N, 1, M] (twoArrows.s e))) (Fin (![N, 1, M] (twoArrows.s e)))
      (Module.End k W) := ![Y * F, Y']
  let Gt : ∀ e, Matrix (Fin (![N, 1, M] (twoArrows.t e))) (Fin (![N, 1, M] (twoArrows.t e)))
      (Module.End k W) := fun
    | ⟨0, _⟩ => V
    | ⟨1, _⟩ => U
  have hYl : (1 + c • (X * D)) * Y' = 1 := by rw [← hYdef, hYY']
  have hYr : Y' * (1 + c • (X * D)) = 1 := by rw [← hYdef, hY'Y]
  have hG : IsLocalizedFamily q (twoArrowsFamily x d X D) Gs Gt := by
    refine ⟨hp.isQuiverFamily, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
      match e with
      | ⟨0, _⟩ => first | exact hxd | exact hxd' | exact hV | exact hV'
      | ⟨1, _⟩ => first | exact hYl | exact hYr | exact hU | exact hU'
  have := h W _ Gs Gt hG fun v => ?_
  · refine le_trans (le_of_eq ?_) this
    simp [Fin.sum_univ_two, mul_add, add_comm]
  · have e : momentProduct c (twoArrowsFamily x d X D) Gs Gt v =
        arrowMoment c (twoArrowsFamily x d X D) Gs Gt v (1 : Fin 2) *
          arrowMoment c (twoArrowsFamily x d X D) Gs Gt v (0 : Fin 2) := by
      unfold momentProduct
      erw [Fin.sort_univ]
      simp [List.finRange_succ]
    rw [e]
    match v with
    | ⟨0, _⟩ =>
      have e : Y' * (Y * F) = F := by rw [← Matrix.mul_assoc, hY'Y, Matrix.one_mul]
      exact e.symm ▸ hs
    | ⟨1, _⟩ =>
      have e : 1 * (1 + c • (d * x)) = 1 + c • (d * x) := Matrix.one_mul _
      exact e.symm ▸ hdx1
    | ⟨2, _⟩ =>
      have e : (1 + c • (D * X)) * 1 = 1 + c • (D * X) := Matrix.mul_one _
      exact e.symm ▸ hDX

/-- The bound for an arrow between vertices of dimension one. -/
theorem hasLargeEdges_one [IsAlgClosed k] (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) :
    HasLargeEdges ℓ q 1 1 := by
  intro W _ _ _ _ X D F hXD hF hF' _ _
  rw [mul_one, pow_one]
  refine le_finrank_of_rankOne hq hℓ (x := X 0 0) (d := D 0 0)
    (by simpa [show Finset.Iio (0 : Fin 1) = ∅ from rfl] using hXD.sameIndex_both 0 0)
    (isUnit_iff_exists.2 ⟨F 0 0, ?_, ?_⟩)
  · simpa [Matrix.mul_apply] using congrFun (congrFun hF 0) 0
  · simpa [Matrix.mul_apply] using congrFun (congrFun hF' 0) 0

/-- **The bound for one arrow**, from that for two arrows. -/
theorem hasLargeEdges [IsAlgClosed k] (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ)
    (step : ∀ N M, HasLargeEdges ℓ q N 1 → HasLargeEdges ℓ q N M →
      HasLargeModules ℓ q twoArrows ![N, 1, M]) (N M : ℕ) : HasLargeEdges ℓ q N M := by
  have hrow : ∀ N, HasLargeEdges ℓ q N 1 → ∀ M, HasLargeEdges ℓ q N M := fun N h M => by
    induction M with
    | zero => exact fun W _ _ _ _ _ _ _ _ _ _ _ _ => Module.finrank_pos (R := k) (M := W)
    | succ M ih => exact (step N M h ih).column
  exact hrow N (hrow 1 (hasLargeEdges_one hq hℓ) N).symm M

end FurtherTheory.QuiverAzumaya

end
