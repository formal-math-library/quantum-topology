/-
Rationality of the R-matrix on a tensor product and its value at infinity.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.ExtremalPair
import Canon.Lemmas.GarsideBaxter.Transfer.Intertwiner
import Canon.Lemmas.GarsideBaxter.Transfer.SeriesMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The R-matrix at infinity

If a common eigenvector `x` of the modes, of the exchanged modes and of the Cartan factor
generates `V ⊗ W` at one value of the spectral parameter, then the series of the modes is a
scalar series times a rational operator `N / D`.  The inverse of the exchanged series between two
inverse Cartan factors solves the same equations at infinity, so `deg N ≤ deg D` and the leading
coefficient of `N` is known.

## Main declarations

* `GarsideBaxter.Transfer.nodeStep`, `nodeAt`, `pencil`.
* `GarsideBaxter.Transfer.exists_rationalMode`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)
open Polynomial (reflect natDegree)
open scoped ModuleCat Matrix

namespace GarsideBaxter.Transfer

section pencil

variable {n : Type*}

/-- The linear pencil `A + z ^ s B`. -/
noncomputable def pencil (A B : Matrix n n ℂ) (s : ℕ) : Matrix n n (Polynomial ℂ) :=
  A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) ^ s • B.map Polynomial.C

/-- A pencil at a point. -/
theorem map_eval_pencil (A B : Matrix n n ℂ) (s : ℕ) (z : ℂ) :
    (pencil A B s).map (Polynomial.evalRingHom z) = A + z ^ s • B := by
  ext i j
  simp [pencil]
  ring

/-- A pencil as a matrix of series. -/
theorem map_coe_pencil (A B : Matrix n n ℂ) (s : ℕ) :
    (pencil A B s).map (fun p => (p : PowerSeries ℂ)) =
      A.map PowerSeries.C + (PowerSeries.X : PowerSeries ℂ) ^ s • B.map PowerSeries.C := by
  ext i j
  simp [pencil]

/-- The degree of a pencil. -/
theorem natDegree_pencil_le (A B : Matrix n n ℂ) (s : ℕ) (i j : n) :
    (pencil A B s i j).natDegree ≤ s := by
  simp only [pencil, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_pow_le s)

/-- A reflected pencil as a matrix of series. -/
theorem map_reflect_pencil (A B : Matrix n n ℂ) (s : ℕ) :
    (pencil A B s).map (fun p => ((p.reflect s : Polynomial ℂ) : PowerSeries ℂ)) =
      B.map PowerSeries.C + (PowerSeries.X : PowerSeries ℂ) ^ s • A.map PowerSeries.C := by
  ext i j
  simp only [pencil, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Polynomial.reflect_add, Polynomial.reflect_C, mul_comm _ (Polynomial.C (B i j)),
    Polynomial.reflect_C_mul, Polynomial.reflect_monomial, Polynomial.revAt_le le_rfl, Nat.sub_self,
    pow_zero, mul_one]
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_C]
  ring_nf

end pencil

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The power of the spectral parameter carried by a node. -/
def nodeStep : Option I → ℕ
  | none => 1
  | some _ => 0

variable (V W : TypeOneModule C q)

/-- The operator `1 ⊗ e_o + z^{s} e_o ⊗ k_o⁻¹` on `V ⊗ W`. -/
noncomputable def nodeAt (e₀ : borel C q) (z : ℂ) (o : Option I) :
    End ℂ (Borel.restrict C q V ⊗[ℂ] W) :=
  pairEnd (Borel.restrict C q V) W ((1 : borel C q) ⊗ₜ (nodeE C q e₀ o : QuantumLoop C q)) +
    z ^ nodeStep o • pairEnd (Borel.restrict C q V) W
      (nodeE C q e₀ o ⊗ₜ (nodeK C q (-1) o : QuantumLoop C q))

variable {V W} {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- The inverse Cartan factor past the four operators of a node. -/
theorem pairCartan_neg_mul_node (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {h : ℂ}
    (hh : Complex.exp h = q) (hp : IsNodeZeroPair C q e₀ f₀) (o : Option I) :
    let P := fun a b : borel C q =>
      pairEnd (Borel.restrict C q V) W (a ⊗ₜ (b : QuantumLoop C q))
    let K := pairCartan V W (-h)
    let e := nodeE C q e₀ o
    K * P 1 e = P (nodeK C q 1 o) e * K ∧
      K * P e (nodeK C q (-1) o) = P e 1 * K ∧
      K * P (nodeK C q (-1) o) e = P 1 e * K ∧
      K * P e 1 = P e (nodeK C q 1 o) * K := by
  intro P K e
  have hPP : ∀ a b a' b', P a b * P a' b' = P (a * a') (b * b') := fun a b a' b' => by
    simp only [P, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, Subalgebra.coe_mul]
  have hKK : pairCartan V W h * K = 1 := by
    simpa only [K, neg_neg] using pairCartan_neg_mul (V := V) (W := W) hq (-h)
  have hswap : ∀ {A B : End ℂ (Borel.restrict C q V ⊗[ℂ] W)},
      pairCartan V W h * A = B * pairCartan V W h → K * B = A * K := fun {A B} hAB => by
    calc K * B = K * (B * (pairCartan V W h * K)) := by rw [hKK, mul_one]
      _ = K * (pairCartan V W h * A * K) := by rw [← mul_assoc B, hAB]
      _ = A * K := by
        rw [← mul_assoc K, ← mul_assoc K, pairCartan_neg_mul hq, one_mul]
  have hroot : nodeK C q (-1) o = torus C q (-Loop.affineRoot C o) := by
    rw [nodeK_eq_torus, Units.val_neg, Units.val_one, neg_smul, one_smul]
  have hinv : nodeK C q 1 o * nodeK C q (-1) o = 1 := by
    rw [nodeK_eq_torus, nodeK_eq_torus, torus_mul_torus, Units.val_neg, Units.val_one, neg_smul,
      add_neg_cancel, torus_zero]
  have hwt := nodeE_mem_adWeight hp o
  have h₂ : K * P e (nodeK C q (-1) o) = P e 1 * K := hswap (by
    rw [hroot]
    exact pairCartan_mul_left hC hq hh hwt)
  have h₃ : K * P (nodeK C q (-1) o) e = P 1 e * K := hswap (by
    rw [hroot]
    simpa only [P, OneMemClass.coe_one] using pairCartan_mul_right (V := V) (W := W) hC hq hh hwt)
  have hcomm₁ : K * P (nodeK C q 1 o) 1 = P (nodeK C q 1 o) 1 * K := hswap (by
    have := pairCartan_mul_left (V := V) (W := W) (a := nodeK C q 1 o) hC hq hh
      (γ := 0) (by rw [nodeK_eq_torus]; exact torus_mem_adWeight _)
    simpa only [P, neg_zero, torus_zero, OneMemClass.coe_one] using this)
  have hcomm₂ : K * P 1 (nodeK C q 1 o) = P 1 (nodeK C q 1 o) * K := hswap (by
    have := pairCartan_mul_right (V := V) (W := W) (a := (nodeK C q 1 o : QuantumLoop C q)) hC hq hh
      (γ := 0) (by rw [nodeK_eq_torus]; exact torus_mem_adWeight _)
    simpa only [P, neg_zero, torus_zero, OneMemClass.coe_one] using this)
  refine ⟨?_, h₂, h₃, ?_⟩
  · calc K * P 1 e = K * P (nodeK C q 1 o) 1 * P (nodeK C q (-1) o) e := by
          rw [mul_assoc, hPP, hinv, one_mul]
      _ = P (nodeK C q 1 o) e * K := by
          rw [hcomm₁, mul_assoc, h₃, ← mul_assoc, hPP, mul_one, one_mul]
  · calc K * P e 1 = K * P 1 (nodeK C q 1 o) * P e (nodeK C q (-1) o) := by
          rw [mul_assoc, hPP, hinv, one_mul]
      _ = P e (nodeK C q 1 o) * K := by
          rw [hcomm₂, mul_assoc, h₂, ← mul_assoc, hPP, one_mul, mul_one]

/-- The modes intertwine the pencils of a node. -/
theorem seriesMatrix_thetaMode_intertwine (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {n : Type*} [Fintype n] [DecidableEq n]
    (b : Basis n ℂ (Borel.restrict C q V ⊗[ℂ] W)) (o : Option I) :
    let P := fun a c : borel C q => LinearMap.toMatrixAlgEquiv b
      (pairEnd (Borel.restrict C q V) W (a ⊗ₜ (c : QuantumLoop C q)))
    let S := seriesMatrix fun m =>
      LinearMap.toMatrixAlgEquiv b (thetaMode (Borel.restrict C q V) W Θ m)
    let e := nodeE C q e₀ o
    S * ((P 1 e).map PowerSeries.C +
        (PowerSeries.X : PowerSeries ℂ) ^ nodeStep o • (P e (nodeK C q (-1) o)).map PowerSeries.C) =
      ((P 1 e).map PowerSeries.C +
        (PowerSeries.X : PowerSeries ℂ) ^ nodeStep o • (P e (nodeK C q 1 o)).map PowerSeries.C) *
      S := by
  intro P S e
  cases o with
  | some i =>
    refine seriesMatrix_intertwine_zero fun m => ?_
    simp only [P, e, ← map_mul, ← map_add]
    exact congrArg _ (thetaMode_relation_some hC hq hΘ i m)
  | none =>
    refine seriesMatrix_intertwine_one ?_ fun m => ?_
    · simp only [P, e, ← map_mul]
      exact congrArg _ (thetaMode_zero_commute hC hq hΘ).eq
    · simp only [P, e, ← map_mul, ← map_add]
      exact congrArg _ (thetaMode_relation_none hC hq hΘ m)

/-- The exchanged modes intertwine the exchanged pencils of a node. -/
theorem seriesMatrix_reversedMode_intertwine (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {n : Type*} [Fintype n] [DecidableEq n]
    (b : Basis n ℂ (Borel.restrict C q V ⊗[ℂ] W)) (o : Option I) :
    let P := fun a c : borel C q => LinearMap.toMatrixAlgEquiv b
      (pairEnd (Borel.restrict C q V) W (a ⊗ₜ (c : QuantumLoop C q)))
    let S := seriesMatrix fun m => LinearMap.toMatrixAlgEquiv b (reversedMode V W Θ m)
    let e := nodeE C q e₀ o
    S * ((P e 1).map PowerSeries.C +
        (PowerSeries.X : PowerSeries ℂ) ^ nodeStep o • (P (nodeK C q (-1) o) e).map PowerSeries.C) =
      ((P e 1).map PowerSeries.C +
        (PowerSeries.X : PowerSeries ℂ) ^ nodeStep o • (P (nodeK C q 1 o) e).map PowerSeries.C) *
      S := by
  intro P S e
  cases o with
  | some i =>
    refine seriesMatrix_intertwine_zero fun m => ?_
    simp only [P, e, ← map_mul, ← map_add]
    exact congrArg _ (reversedMode_relation_some hC hq hΘ i m)
  | none =>
    refine seriesMatrix_intertwine_one ?_ fun m => ?_
    · simp only [P, e, ← map_mul]
      exact congrArg _ (reversedMode_zero_commute hC hq hΘ).eq
    · simp only [P, e, ← map_mul, ← map_add]
      exact congrArg _ (reversedMode_relation_none hC hq hΘ m)

/-- **The series of the modes is a scalar series times a rational operator, regular at infinity.**
-/
theorem exists_rationalMode (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {h : ℂ}
    (hh : Complex.exp h = q) (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {n : Type} [Fintype n]
    [DecidableEq n] (b : Basis n ℂ (Borel.restrict C q V ⊗[ℂ] W))
    {x : Borel.restrict C q V ⊗[ℂ] W} (hx : x ≠ 0) {z₀ : ℂ}
    (hspan : Submodule.span ℂ (Set.range fun l : List (Option I) =>
      (l.map (nodeAt V W e₀ z₀)).prod x) = ⊤)
    {F c : ℕ → ℂ} (hF : ∀ m, thetaMode (Borel.restrict C q V) W Θ m x = F m • x)
    (hc₀ : c 0 = 1) (hc : ∀ m, reversedMode V W Θ m x = c m • x)
    {κ : ℂ} (hκ : pairCartan V W h x = κ • x) :
    ∃ (D : Polynomial ℂ) (N : ℕ → End ℂ (Borel.restrict C q V ⊗[ℂ] W)), D ≠ 0 ∧
      (∀ k, D.natDegree < k → N k = 0) ∧
      (∀ m, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          D.coeff p.1 • thetaMode (Borel.restrict C q V) W Θ p.2 =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, F p.1 • N p.2) ∧
      N D.natDegree = (D.leadingCoeff * κ ^ 2) •
        (pairCartan V W (-h) * Ring.inverse (reversedMode V W Θ 0) * pairCartan V W (-h)) := by
  set Φ := LinearMap.toMatrixAlgEquiv b
  set P := fun a c : borel C q =>
    pairEnd (Borel.restrict C q V) W (a ⊗ₜ (c : QuantumLoop C q))
  have hΦv : ∀ f x, Φ f *ᵥ ⇑(b.repr x) = ⇑(b.repr (f x)) := fun f x =>
    LinearMap.toMatrix_mulVec_repr b b f x
  set v : n → ℂ := ⇑(b.repr x) with hvdef
  set A : Option I → Matrix n n (Polynomial ℂ) := fun o => pencil (Φ (P 1 (nodeE C q e₀ o)))
    (Φ (P (nodeE C q e₀ o) (nodeK C q (-1) o))) (nodeStep o)
  set B : Option I → Matrix n n (Polynomial ℂ) := fun o => pencil (Φ (P 1 (nodeE C q e₀ o)))
    (Φ (P (nodeE C q e₀ o) (nodeK C q 1 o))) (nodeStep o)
  have hA : ∀ o, (A o).map (Polynomial.evalRingHom z₀) = Φ (nodeAt V W e₀ z₀ o) := fun o => by
    rw [map_eval_pencil, nodeAt, map_add, map_smul]
  have hspan' : Submodule.span ℂ (Set.range fun l : List (Option I) =>
      ((l.map A).prod).map (Polynomial.evalRingHom z₀) *ᵥ v) = ⊤ := by
    have h1 : ∀ l : List (Option I), ((l.map A).prod).map (Polynomial.evalRingHom z₀) *ᵥ v =
        b.equivFun ((l.map (nodeAt V W e₀ z₀)).prod x) := fun l => by
      rw [Basis.equivFun_apply, ← hΦv, map_list_prod Φ, List.map_map, ← RingHom.mapMatrix_apply,
        map_list_prod, List.map_map]
      congr 2
      exact List.map_congr_left fun o _ => hA o
    simp only [h1]
    have h2 := congrArg (Submodule.map b.equivFun.toLinearMap) hspan
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at h2
    exact h2
  obtain ⟨D, N, hD, huniv⟩ := exists_rationalIntertwiner A B v hspan'
  -- the series of the modes
  set S := seriesMatrix fun m => Φ (thetaMode (Borel.restrict C q V) W Θ m)
  have hS := huniv Polynomial.coeToPowerSeries.ringHom S (PowerSeries.mk F) (fun o => ?_) ?_
  rotate_left
  · change S * (A o).map (fun p => (p : PowerSeries ℂ)) =
      (B o).map (fun p => (p : PowerSeries ℂ)) * S
    rw [map_coe_pencil, map_coe_pencil]
    exact seriesMatrix_thetaMode_intertwine hC hq hΘ b o
  · refine funext fun i => PowerSeries.ext fun m => ?_
    have := congrFun ((hΦv (thetaMode (Borel.restrict C q V) W Θ m) x).trans
      (by rw [hF m, map_smul]; rfl : _ = F m • v)) i
    simpa [S, seriesMatrix, Matrix.mulVec, dotProduct, PowerSeries.coeff_mul_C,
      Polynomial.coeToPowerSeries.ringHom] using this
  -- the exchanged series at infinity
  set M := seriesMatrix fun m => Φ (reversedMode V W Θ m)
  have hM₀ : IsUnit (reversedMode V W Θ 0) := by
    simpa using (isNilpotent_reversedMode_zero_sub_one (V := V) (W := W) hC hq hΘ).isUnit_add_one
  have hM : IsUnit M := isUnit_seriesMatrix (hM₀.map Φ)
  set K := (Φ (pairCartan V W (-h))).map (PowerSeries.C : ℂ →+* PowerSeries ℂ)
  set Y := K * M⁻¹ * K
  have hκ0 : pairCartan V W (-h) x = κ⁻¹ • x ∧ κ ≠ 0 := by
    have h1 := congrArg (fun f : End ℂ _ => f x) (pairCartan_neg_mul (V := V) (W := W) hq h)
    simp only [End.mul_apply, hκ, map_smul, End.one_apply] at h1
    have hne : κ ≠ 0 := fun h0 => hx (by rw [← h1, h0, zero_smul])
    exact ⟨by rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul, h1], hne⟩
  have hg0 : PowerSeries.constantCoeff (PowerSeries.mk c) ≠ 0 := by simp [hc₀]
  obtain ⟨u, hu⟩ : IsUnit (PowerSeries.mk c) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact isUnit_iff_ne_zero.2 hg0
  set g : PowerSeries ℂ := PowerSeries.C κ⁻¹ * (↑u⁻¹ * PowerSeries.C κ⁻¹)
  have hu0 : PowerSeries.constantCoeff (↑u⁻¹ : PowerSeries ℂ) = 1 := by
    have h1 := congrArg PowerSeries.constantCoeff u.mul_inv
    rw [map_mul, map_one, hu] at h1
    simpa [hc₀] using h1
  set vC : n → PowerSeries ℂ := fun a => PowerSeries.C (v a)
  have hKv : K *ᵥ vC = PowerSeries.C κ⁻¹ • vC := funext fun i => by
    have := congrFun ((hΦv (pairCartan V W (-h)) x).trans
      (by rw [hκ0.1, map_smul]; rfl : _ = κ⁻¹ • v)) i
    simp only [K, vC, Matrix.mulVec, dotProduct, Matrix.map_apply, ← map_mul, ← map_sum] at this ⊢
    rw [this]
    simp
  have hMv : M⁻¹ *ᵥ vC = (↑u⁻¹ : PowerSeries ℂ) • vC := inv_mulVec_of_eigen hM <| funext fun i =>
    PowerSeries.ext fun m => by
      have := congrFun ((hΦv (reversedMode V W Θ m) x).trans
        (by rw [hc m, map_smul]; rfl : _ = c m • v)) i
      simpa [M, vC, hu, seriesMatrix, Matrix.mulVec, dotProduct, PowerSeries.coeff_mul_C] using this
  have hinf := natDegree_le_and_coeff_eq (A := A) (B := B) (v := v) (D := D) (N := N)
    (fun X f => huniv atInfinity X f) nodeStep (fun o => natDegree_pencil_le _ _ _)
    (fun o => natDegree_pencil_le _ _ _) (Y := Y) (g := g)
    (by simp [g, hu0, hκ0.2]) (fun o => ?_) ?_
  rotate_left
  · rw [map_reflect_pencil, map_reflect_pencil]
    obtain ⟨h₁, h₂, h₃, h₄⟩ :=
      pairCartan_neg_mul_node (V := V) (W := W) hC hq hh (rMatrix_nodePair hΘ) o
    have hK : ∀ {f g : End ℂ (Borel.restrict C q V ⊗[ℂ] W)},
        pairCartan V W (-h) * f = g * pairCartan V W (-h) →
          K * (Φ f).map PowerSeries.C = (Φ g).map PowerSeries.C * K := fun hfg => by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_mul, ← map_mul, hfg]
    have hi := inv_intertwine hM (seriesMatrix_reversedMode_intertwine hC hq hΘ b o)
    calc Y * _ = K * M⁻¹ * (((Φ (P (nodeE C q e₀ o) 1)).map PowerSeries.C +
          (PowerSeries.X : PowerSeries ℂ) ^ nodeStep o •
            (Φ (P (nodeK C q 1 o) (nodeE C q e₀ o))).map PowerSeries.C) * K) := by
          simp only [Y, mul_assoc, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hK h₁, hK h₂]
      _ = K * (((Φ (P (nodeE C q e₀ o) 1)).map PowerSeries.C +
          (PowerSeries.X : PowerSeries ℂ) ^ nodeStep o •
            (Φ (P (nodeK C q (-1) o) (nodeE C q e₀ o))).map PowerSeries.C) * (M⁻¹ * K)) := by
          rw [mul_assoc K, ← mul_assoc M⁻¹, hi, mul_assoc]
      _ = _ := by
          simp only [Y, ← mul_assoc, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
          rw [hK h₃, hK h₄]
  · change Y *ᵥ vC = g • vC
    simp only [Y, g, ← Matrix.mulVec_mulVec, hKv, Matrix.mulVec_smul, hMv, smul_smul]
  refine ⟨D, fun k => Φ.symm (N.map fun p => p.coeff k), hD, fun k hk => ?_, fun m => ?_, ?_⟩
  · change Φ.symm _ = 0
    rw [map_eq_zero_iff _ Φ.symm.injective]
    exact Matrix.ext fun i j =>
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hinf i j).1.trans_lt hk)
  · refine Φ.injective (Matrix.ext fun i j => ?_)
    have h1 := congrArg (PowerSeries.coeff m) (congrFun (congrFun hS i) j)
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, PowerSeries.coeff_mul, S,
      seriesMatrix, Matrix.of_apply, PowerSeries.coeff_mk,
      Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe] at h1
    simpa [map_sum, map_smul, Matrix.sum_apply] using h1
  · refine Φ.injective (Matrix.ext fun i j => ?_)
    have h1 := (hinf i j).2
    have hg : PowerSeries.constantCoeff g = κ⁻¹ * κ⁻¹ := by simp [g, hu0]
    have hY : PowerSeries.constantCoeff (Y i j) = Φ (pairCartan V W (-h) *
        Ring.inverse (reversedMode V W Θ 0) * pairCartan V W (-h)) i j := by
      have hKc : K.map PowerSeries.constantCoeff = Φ (pairCartan V W (-h)) := by
        ext r s
        simp [K]
      have hMc : M⁻¹.map PowerSeries.constantCoeff =
          Φ (Ring.inverse (reversedMode V W Θ 0)) := by
        rw [map_constantCoeff_inv hM, map_constantCoeff_seriesMatrix]
        refine Matrix.inv_eq_right_inv ?_
        rw [← map_mul, Ring.mul_inverse_cancel _ hM₀, map_one]
      rw [show PowerSeries.constantCoeff (Y i j) = Y.map PowerSeries.constantCoeff i j from rfl]
      simp only [Y, Matrix.map_mul, hKc, hMc, map_mul]
    rw [hg, hY] at h1
    have hκ2 : κ ^ 2 * (κ⁻¹ * κ⁻¹) = 1 := by
      rw [pow_two, mul_mul_mul_comm, mul_inv_cancel₀ hκ0.2, one_mul]
    rw [AlgEquiv.apply_symm_apply, Matrix.map_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    calc (N i j).coeff D.natDegree
        = κ ^ 2 * (κ⁻¹ * κ⁻¹ * (N i j).coeff D.natDegree) := by rw [← mul_assoc, hκ2, one_mul]
      _ = _ := by rw [h1]; ring

end GarsideBaxter.Transfer
