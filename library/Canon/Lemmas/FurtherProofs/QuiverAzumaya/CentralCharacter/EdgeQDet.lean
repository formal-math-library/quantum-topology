/-
The quantum determinants of the moment matrices of one arrow.
-/
import Canon.Lemmas.ChainFactorization.ReflectionQDet.MomentFactor
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Corner
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Edge
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.PointIdentity
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.SplitQDet
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.TriangularQDet

/-!
# The quantum determinants of one arrow

The quantum determinants of the two moment matrices of an arrow between vertices of dimensions `N`
and `M` have the product `q ^ (2 N M)`.  This is so for `N = M = 1`, it does not depend on the
orientation, and it goes from `M` to `M + 1`: an arrow to dimension `M + 1` gives two arrows, to
dimensions `1` and `M`, with the same product of quantum determinants.

* `FurtherProofs.QuiverAzumaya.hasEdgeQDet`: the product.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius QuantumGroup.BraidedCopies
  FurtherTheory.QuiverAzumaya SourceTargetQuiver

section Corner

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {n : ℕ}

omit [Algebra k B] in
/-- The factorisation of the lower right block. -/
theorem isUpperLower_submatrix_succ {φ U U' L L' : Matrix (Fin (n + 1)) (Fin (n + 1)) B}
    (h : IsUpperLower φ U U' L L') :
    IsUpperLower (φ.submatrix Fin.succ Fin.succ) (U.submatrix Fin.succ Fin.succ)
      (U'.submatrix Fin.succ Fin.succ) (L.submatrix Fin.succ Fin.succ)
      (L'.submatrix Fin.succ Fin.succ) where
  eq_mul := by rw [h.eq_mul, submatrix_mul_of_upper h.upper]
  upper i j hij := h.upper (Fin.succ_lt_succ_iff.2 hij)
  upper' i j hij := h.upper' (Fin.succ_lt_succ_iff.2 hij)
  lower i j hij := h.lower (Fin.succ_lt_succ_iff.2 hij)
  lower' i j hij := h.lower' (Fin.succ_lt_succ_iff.2 hij)
  apply_self i := h.apply_self i.succ
  mul_upper' := by
    rw [← submatrix_mul_of_upper h.upper, h.mul_upper',
      Matrix.submatrix_one _ (Fin.succ_injective n)]
  upper'_mul := by
    rw [← submatrix_mul_of_upper h.upper', h.upper'_mul,
      Matrix.submatrix_one _ (Fin.succ_injective n)]
  mul_lower' := by
    rw [← submatrix_mul_of_lower h.lower', h.mul_lower',
      Matrix.submatrix_one _ (Fin.succ_injective n)]
  lower'_mul := by
    rw [← submatrix_mul_of_lower h.lower, h.lower'_mul,
      Matrix.submatrix_one _ (Fin.succ_injective n)]

/-- The quantum determinant of a reflection matrix is the product of the inverse of the corner entry
of its inverse and the quantum determinant of the lower right block. -/
theorem reflectionQDet_succ {φ ψ : Matrix (Fin (n + 1)) (Fin (n + 1)) B} (hc : HasCorners φ)
    (hφ : IsReflection q φ) {s : ℕ} (hq : q ^ (2 * s + 1) = 1) (hψ : ψ * φ = 1) {a : B}
    (ha : ψ 0 0 * a = 1) :
    reflectionQDet q φ = a * reflectionQDet q (φ.submatrix Fin.succ Fin.succ) := by
  obtain ⟨U, U', L, L', h⟩ := hc.exists_isUpperLower
  have h1 : ψ 0 0 = U' 0 0 := by
    have e : ψ = L' * U' := left_inv_eq_right_inv hψ <| by
      rw [h.eq_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L, h.mul_lower', Matrix.one_mul,
        h.mul_upper']
    have h0 : ∀ j : Fin n, L' 0 j.succ = 0 := fun j =>
      h.lower' (OrderDual.toDual_lt_toDual.2 (Fin.succ_pos j))
    simp [e, Matrix.mul_apply, Fin.sum_univ_succ, h0, h.apply_self']
  have h2 : U 0 0 * U' 0 0 = 1 := by
    have h0 : ∀ j : Fin n, U' j.succ 0 = 0 := fun j => h.upper' (Fin.succ_pos j)
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, h0] using congrFun (congrFun h.mul_upper' 0) 0
  have h3 : U 0 0 = a := by rw [← mul_one (U 0 0), ← ha, h1, ← mul_assoc, h2, one_mul]
  rw [reflectionQDet_eq_prod h hq hφ, reflectionQDet_eq_prod (isUpperLower_submatrix_succ h) hq
      (isReflection_submatrix hφ), List.ofFn_succ, List.prod_cons, h3]
  rfl

/-- The inverse of `1 + Q P` from that of `1 + P Q`. -/
theorem one_sub_mul_one_add_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {P : Matrix m n B} {Q : Matrix n m B} {V : Matrix m m B}
    (h : V * (1 + P * Q) = 1) : (1 - Q * (V * P)) * (1 + Q * P) = 1 := by
  have e : Q * (V * P) * (Q * P) = Q * (V * (P * Q) * P) := by simp only [Matrix.mul_assoc]
  have e2 : V * (P * Q) = 1 - V := by
    rw [eq_sub_iff_add_eq', ← h, Matrix.mul_add, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, e, e2, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_sub]
  abel

/-- The quantum determinant of the target factor of an arrow with one more column. -/
theorem reflectionQDet_column {N M s : ℕ} (hq : q ^ (2 * s + 1) = 1) {x : Matrix (Fin N) (Fin 1) B}
    {w d : Matrix (Fin 1) (Fin N) B} {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}
    {F Y : Matrix (Fin N) (Fin N) B} (h : IsEdgePair q (colCons x X) (rowCons w D))
    (hF : F * (1 + ((q : k) - (↑q⁻¹ : k)) • (colCons x X * rowCons w D)) = 1)
    (hc : HasCorners (1 + ((q : k) - (↑q⁻¹ : k)) • (rowCons w D * colCons x X)))
    (hY : Y * F * (1 + ((q : k) - (↑q⁻¹ : k)) • (x * d)) = 1) (hd : d * Y = w) :
    reflectionQDet q (1 + ((q : k) - (↑q⁻¹ : k)) • (rowCons w D * colCons x X)) =
      (1 + ((q : k) - (↑q⁻¹ : k)) • (d * x) : Matrix (Fin 1) (Fin 1) B) 0 0 *
        reflectionQDet q ((1 + ((q : k) - (↑q⁻¹ : k)) • (rowCons w D * colCons x X)).submatrix
          Fin.succ Fin.succ) := by
  set c : k := (q : k) - (↑q⁻¹ : k)
  have e1 := one_sub_mul_one_add_mul (P := c • colCons x X) (Q := rowCons w D) (V := F)
    (by rw [Matrix.smul_mul, hF])
  have e2 := one_sub_mul_one_add_mul (P := c • x) (Q := d) (V := Y * F)
    (by rw [Matrix.smul_mul, hY])
  simp only [Matrix.mul_smul] at e1 e2
  have e3 := congrFun (congrFun e2 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, Matrix.mul_assoc Y,
    ← Matrix.mul_assoc d, hd] at e3
  exact reflectionQDet_succ hc (isReflection_targetFactor h) hq e1 e3

end Corner

section Edge

variable {q : ℂˣ} {N M : ℕ}

/-- The product for the reversed arrow. -/
theorem HasEdgeQDet.symm (h : HasEdgeQDet q N M) : HasEdgeQDet q M N := by
  intro B _ _ X D F hXD hF hF'
  rw [mul_comm M]
  set c : ℂ := (q : ℂ) - ↑q⁻¹ with hc
  have hu : IsUnit (1 + c • (D * X)) := by
    rw [← Matrix.mul_smul]
    refine isUnit_one_add_mul_swap ?_
    rw [Matrix.smul_mul]
    exact ⟨⟨_, _, hF, hF'⟩, rfl⟩
  obtain ⟨a, ha⟩ := (isUnit_targetFactor_iff_qDet hXD).1 hu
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
  have key := h B (-(U * D)) X (1 + c • (D * X)) (hXD.reverse' hU hU') (by rw [← hc, e1, hU'])
    (by rw [← hc, e1, hU])
  rw [← hc, e2, ← ha] at key
  rw [← ha, ← Units.mul_right_inj a, ← mul_assoc, key, Algebra.commutes]

/-- The product for dimensions one. -/
theorem hasEdgeQDet_one : HasEdgeQDet q 1 1 := by
  intro B _ _ X D F hXD hF hF'
  have h : (↑q⁻¹ : ℂ) • (D 0 0 * X 0 0) = (q : ℂ) • (X 0 0 * D 0 0) + 1 := by
    simpa [show Finset.Iio (0 : Fin 1) = ∅ from rfl] using hXD.sameIndex_both 0 0
  have h1 : 1 + ((q : ℂ) - ↑q⁻¹) • (D * X) =
      ((q : ℂ) ^ 2) • (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) := by
    ext i j
    fin_cases i
    fin_cases j
    have h2 : D 0 0 * X 0 0 = (q : ℂ) ^ 2 • (X 0 0 * D 0 0) + (q : ℂ) • 1 := by
      rw [pow_two, mul_smul, ← smul_add, ← h, smul_smul, Units.mul_inv, one_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue,
      Fin.zero_eta, Matrix.one_apply_eq, h2]
    match_scalars
    · linear_combination -mul_inv_cancel₀ q.ne_zero
    · ring
  have h3 := congrFun (congrFun hF' 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at h3
  rw [reflectionQDet_fin_one, reflectionQDet_fin_one, h1, Matrix.smul_apply, mul_smul_comm, h3,
    Algebra.algebraMap_eq_smul_one]

/-- The product for an arrow to a vertex of dimension zero. -/
theorem hasEdgeQDet_zero : HasEdgeQDet q N 0 := by
  intro B _ _ X D F _ hF _
  rw [show X * D = 0 from Matrix.ext fun i j => by simp [Matrix.mul_apply], smul_zero, add_zero,
    Matrix.one_mul] at hF
  rw [hF, reflectionQDet_one, one_mul, show 1 + ((q : ℂ) - ↑q⁻¹) • (D * X) = 1 from
    Subsingleton.elim _ _, reflectionQDet_one, mul_zero, mul_zero, pow_zero, map_one]

end Edge

section Column

variable {q : ℂˣ} {ℓ N M : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

include hℓ hℓ1 hq in
/-- The product for an arrow with one more column, from that for two arrows. -/
theorem HasMomentQDet.column (h : HasMomentQDet q twoArrows ![N, 1, M]) :
    HasEdgeQDet q N (M + 1) := by
  refine hasEdgeQDet_of_forall_hasCorners hℓ hℓ1 hq fun r _ X' D' F hXD hF hF' hs ht => ?_
  obtain ⟨x, X, rfl⟩ : ∃ x X, X' = colCons x X :=
    ⟨X'.submatrix id fun _ => 0, X'.submatrix id Fin.succ, Matrix.ext fun i a => by
      cases a using Fin.cases <;> rfl⟩
  obtain ⟨w, D, rfl⟩ : ∃ w D, D' = rowCons w D :=
    ⟨D'.submatrix (fun _ => 0) id, D'.submatrix Fin.succ id, Matrix.ext fun a i => by
      cases a using Fin.cases <;> rfl⟩
  have hcol := isColumnPair_of_isEdgePair hXD
  obtain ⟨s, hs'⟩ := hℓ
  have hqs : q ^ (2 * s + 1) = 1 := Units.ext (by push_cast; rw [← hs', hq.pow_eq_one])
  set c : ℂ := (q : ℂ) - ↑q⁻¹ with hc
  have hsub : (1 + c • (rowCons w D * colCons x X)).submatrix Fin.succ Fin.succ =
      1 + c • (D * X) := by
    ext a b
    simp [Matrix.one_apply, Matrix.mul_apply]
  have hDX : HasCorners (1 + c • (D * X)) := hsub ▸ ht.2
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
  obtain ⟨V, hV, hV'⟩ := isUnit_iff_exists.1 hdx
  obtain ⟨U, hU, hU'⟩ := isUnit_iff_exists.1 hDX.isUnit
  let Gs : ∀ e, Matrix (Fin (![N, 1, M] (twoArrows.s e))) (Fin (![N, 1, M] (twoArrows.s e)))
      (Matrix (Fin r) (Fin r) ℂ) := ![Y * F, Y']
  let Gt : ∀ e, Matrix (Fin (![N, 1, M] (twoArrows.t e))) (Fin (![N, 1, M] (twoArrows.t e)))
      (Matrix (Fin r) (Fin r) ℂ) := fun
    | ⟨0, _⟩ => V
    | ⟨1, _⟩ => U
  have hYl : (1 + c • (X * D)) * Y' = 1 := by rw [← hYdef, hYY']
  have hYr : Y' * (1 + c • (X * D)) = 1 := by rw [← hYdef, hY'Y]
  have hG : IsLocalizedFamily q (twoArrowsFamily x d X D) Gs Gt := by
    refine ⟨hp.isQuiverFamily, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
      match e with
      | ⟨0, _⟩ => first | exact hxd | exact hxd' | exact hV | exact hV'
      | ⟨1, _⟩ => first | exact hYl | exact hYr | exact hU | exact hU'
  have hm : ∀ v, momentProduct c (twoArrowsFamily x d X D) Gs Gt v =
      arrowMoment c (twoArrowsFamily x d X D) Gs Gt v (1 : Fin 2) *
        arrowMoment c (twoArrowsFamily x d X D) Gs Gt v (0 : Fin 2) := fun v => by
    unfold momentProduct
    erw [Fin.sort_univ]
    simp [List.finRange_succ]
  have e0 : Y' * (Y * F) = F := by rw [← Matrix.mul_assoc, hY'Y, Matrix.one_mul]
  have m0 : momentProduct c (twoArrowsFamily x d X D) Gs Gt (0 : Fin 3) = F := (hm _).trans e0
  have m1 : momentProduct c (twoArrowsFamily x d X D) Gs Gt (1 : Fin 3) = 1 + c • (d * x) :=
    (hm _).trans (Matrix.one_mul _)
  have m2 : momentProduct c (twoArrowsFamily x d X D) Gs Gt (2 : Fin 3) = 1 + c • (D * X) :=
    (hm _).trans (Matrix.mul_one _)
  have key := h _ _ Gs Gt hG [0, 1, 2] (by decide) (by decide)
  have k0 : reflectionQDet q (momentProduct c (twoArrowsFamily x d X D) Gs Gt (0 : Fin 3)) =
      reflectionQDet q F := congrArg (reflectionQDet q (N := N)) m0
  have k1 : reflectionQDet q (momentProduct c (twoArrowsFamily x d X D) Gs Gt (1 : Fin 3)) =
      (1 + c • (d * x) : Matrix (Fin 1) (Fin 1) (Matrix (Fin r) (Fin r) ℂ)) 0 0 :=
    (congrArg (reflectionQDet q (N := 1)) m1).trans (reflectionQDet_fin_one _)
  have k2 : reflectionQDet q (momentProduct c (twoArrowsFamily x d X D) Gs Gt (2 : Fin 3)) =
      reflectionQDet q (1 + c • (D * X)) := congrArg (reflectionQDet q (N := M)) m2
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_cons, List.prod_nil, mul_one, ← hc, k0, k1, k2] at key
  have hsum : ∑ e, ![N, 1, M] (twoArrows.s e) * ![N, 1, M] (twoArrows.t e) = N * (M + 1) := by
    simp [Fin.sum_univ_two, mul_add, add_comm]
  rw [hsum] at key
  have hT : reflectionQDet q (1 + c • (rowCons w D * colCons x X)) =
      (1 + c • (d * x) : Matrix (Fin 1) (Fin 1) (Matrix (Fin r) (Fin r) ℂ)) 0 0 *
        reflectionQDet q (1 + c • (D * X)) := by
    rw [← hsub]
    exact reflectionQDet_column hqs hXD hF' ht hxd'
      (by rw [hd, Matrix.mul_assoc, hY'Y, Matrix.mul_one])
  rw [hT, key]

include hℓ hℓ1 hq in
/-- **The product of the quantum determinants of the moment matrices of one arrow.** -/
theorem hasEdgeQDet (N M : ℕ) : HasEdgeQDet q N M := by
  have step : ∀ N M, HasEdgeQDet q N 1 → HasEdgeQDet q N M → HasEdgeQDet q N (M + 1) :=
    fun N M h₁ h₂ => by
      refine HasMomentQDet.column hℓ hℓ1 hq (hasMomentQDet_of_arrows (fun e _ => ?_) fun e he =>
        absurd (he : (0 : Fin 3) = e.succ) (Fin.succ_ne_zero e).symm)
      match e with
      | ⟨0, _⟩ => exact h₁
      | ⟨1, _⟩ => exact h₂
  have hrow : ∀ N, HasEdgeQDet q N 1 → ∀ M, HasEdgeQDet q N M := fun N h M => by
    induction M with
    | zero => exact hasEdgeQDet_zero
    | succ M ih => exact step N M h ih
  exact hrow N (hrow 1 hasEdgeQDet_one N).symm M

end Column

end FurtherProofs.QuiverAzumaya

end
