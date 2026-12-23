/-
The quantum determinant of a product of triangular matrices.
-/
import Canon.Lemmas.ChainFactorization.ReflectionQDet.Alternating
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopGauss

/-!
# The quantum determinant of a product of triangular matrices

Let a reflection matrix be the product `U L` of an upper triangular matrix and a lower triangular
one with ones on the diagonal, over a root of unity of odd order.  Then its quantum determinant is
the product of the diagonal entries of `U`.  If a matrix of size `n` acts on a vector as a scalar
`c`, then its quantum determinant acts as `c ^ n`.

* `FurtherProofs.QuiverAzumaya.reflectionQDet_eq_prod`: the product of the diagonal.
* `FurtherProofs.QuiverAzumaya.reflectionQDet_smul`: the scalar on a vector.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius QuantumGroup.BraidedCopies
  FurtherTheory.QuiverAzumaya

namespace FurtherProofs.QuiverAzumaya

/-- The product over a list of products of two elements, the second of which commute with the first
ones of other entries. -/
theorem prod_map_mul_of_commute {M β : Type*} [Monoid M] {x y : β → M} {l : List β} (hl : l.Nodup)
    (h : ∀ e f, e ≠ f → Commute (y e) (x f)) :
    (l.map fun e => x e * y e).prod = (l.map x).prod * (l.map y).prod := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (y e) (l.map x).prod := Commute.list_prod_right _ _ fun z hz => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hz
      exact h e f fun e' => he (e' ▸ hf)
    simp only [List.map_cons, List.prod_cons, ih hl, mul_assoc, hc.left_comm]

section Legs

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {n m : ℕ}

omit [Algebra k B] in
/-- A matrix on two factors, read from the second one. -/
theorem onLegPair_swap (i j : Fin m) (M : Matrix (Fin n × Fin n) (Fin n × Fin n) B) :
    onLegPair i j M = onLegPair j i (M.submatrix Prod.swap Prod.swap) := by
  refine Matrix.ext fun r s => ?_
  simp only [onLegPair, Matrix.of_apply, Matrix.submatrix_apply, Prod.swap_prod_mk]
  exact if_congr (forall_congr' fun l => forall_comm) rfl rfl

omit [Algebra k B] in
/-- A matrix on the first of two factors. -/
theorem onLegPair_legOne {i j : Fin m} (hij : i ≠ j) (A : Matrix (Fin n) (Fin n) B) :
    onLegPair i j (legOne A n) = onLeg i A := by
  rw [← onLegPair_first hij A]
  congr 1
  ext x y
  simp [kroneckerMap_apply, Matrix.one_apply]

omit [Algebra k B] in
/-- A matrix on the second of two factors. -/
theorem onLegPair_legTwo {i j : Fin m} (hij : i ≠ j) (A : Matrix (Fin n) (Fin n) B) :
    onLegPair i j (legTwo n A) = onLeg j A := by
  rw [onLegPair_swap, ← onLegPair_legOne hij.symm A]
  congr 1
  ext x y
  simp [kroneckerMap_apply, Matrix.one_apply]

/-- The R-matrices carry a matrix on the second factor to the next braided copy. -/
theorem onLegPair_conj {i j : Fin m} (hij : i ≠ j) (A : Matrix (Fin n) (Fin n) B) :
    onLegPair i j (rMat q n * legTwo n A * rMat q⁻¹ n) =
      braiding q i j * onLeg i A * (braiding q i j - ((q : k) - ↑q⁻¹) • 1) := by
  set R : Matrix (Fin n × Fin n) (Fin n × Fin n) B := rMat q n
  have e : R * legTwo n A * rMat q⁻¹ n * R.submatrix id Prod.swap =
      R.submatrix id Prod.swap * legOne A n := by
    rw [Matrix.mul_assoc (R * legTwo n A), show rMat q⁻¹ n * R.submatrix id Prod.swap =
      (rMat q⁻¹ n * R).submatrix id Prod.swap from rfl, rMat_inv_mul]
    refine Matrix.ext fun x y => ?_
    refine (congrFun (congrFun (Matrix.mul_one (R * legTwo n A)) x) y.swap).trans ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun z => ?_
    simp [kroneckerMap_apply, Matrix.one_apply]
  have e' := congrArg (onLegPair i j) e
  rw [← onLegPair_mul hij _ (R.submatrix id Prod.swap), ← onLegPair_mul hij _ (legOne A n),
    onLegPair_legOne hij, show onLegPair i j (R.submatrix id Prod.swap) = braiding q i j from rfl]
    at e'
  rw [← e', Matrix.mul_assoc (onLegPair i j _), braiding_mul_inv q hij, Matrix.mul_one]

omit [Algebra k B] in
/-- An entry of a product of matrices on one factor each. -/
theorem prod_onLeg_apply (T : Matrix (Fin n) (Fin n) B) {p : ℕ} (hp : p ≤ m) (x y : Fin m → Fin n) :
    (List.ofFn fun l : Fin p => onLeg (l.castLE hp) T).prod x y =
      if ∀ l : Fin m, p ≤ l → x l = y l then
        (List.ofFn fun l : Fin p => T (x (l.castLE hp)) (y (l.castLE hp))).prod else 0 := by
  induction p generalizing y with
  | zero => simp [Matrix.one_apply, funext_iff]
  | succ p ih =>
    set P : Fin m := ⟨p, hp⟩
    set z := Function.update y P (x P) with hz
    have hzP : z P = x P := Function.update_self ..
    have hzl : ∀ l, l ≠ P → z l = y l := fun l hl => Function.update_of_ne hl _ _
    simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · have e : (∀ l : Fin m, p ≤ l → x l = z l) ↔ ∀ l : Fin m, p + 1 ≤ l → x l = y l := by
        refine ⟨fun h l hl => ?_, fun h l hl => ?_⟩
        · rw [h l (by omega), hzl l (by simp [P, Fin.ext_iff]; omega)]
        · rcases eq_or_ne l P with rfl | hlP
          · exact hzP.symm
          · rw [hzl l hlP, h l (by simp [P, Fin.ext_iff] at hlP; omega)]
      have e₁ : onLeg P T z y = T (x P) (y P) := (if_pos hzl).trans (by rw [hzP])
      refine (congrArg₂ (· * ·) (ih (by omega) z) e₁).trans ?_
      simp only [e, ite_mul, zero_mul]
      refine if_congr Iff.rfl ?_ rfl
      refine congrArg (fun L : List B => L.prod * T (x P) (y P)) (congrArg List.ofFn ?_)
      refine funext fun l => ?_
      rw [hzl _ (by simp [P, Fin.ext_iff]; omega)]
      rfl
    · intro w _ hw
      by_cases hw' : ∀ l, l ≠ P → w l = y l
      · have hP : w P ≠ x P := fun h => hw (funext fun l => by
          rcases eq_or_ne l P with rfl | hlP
          · rw [h, hzP]
          · rw [hw' l hlP, hzl l hlP])
        exact mul_eq_zero_of_left
          ((ih (by omega) w).trans (if_neg fun h => hP (h P le_rfl).symm)) _
      · exact mul_eq_zero_of_right _ (if_neg hw')
    · simp

end Legs

section Triangular

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {n : ℕ}
  {φ U U' L L' : Matrix (Fin n) (Fin n) B}

/-- The corrected lower factor carries a copy of the matrix to the next braided copy. -/
theorem onLeg_lowerFactor_mul (h : IsUpperLower φ U U' L L') {s : ℕ} (hq : q ^ (2 * s + 1) = 1)
    (hφ : IsReflection q φ) {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    onLeg i (lowerFactor U L' s) * onLeg j φ =
      braiding q i j * onLeg i φ * (braiding q i j - ((q : k) - ↑q⁻¹) • 1) *
        onLeg i (lowerFactor U L' s) := by
  rw [← onLegPair_conj hij, ← onLegPair_legOne hij, ← onLegPair_legTwo hij φ, onLegPair_mul hij,
    onLegPair_mul hij, lowerFactor_cross_self h hq hφ]

/-- The product of the copies of the corrected lower factor carries the copy of the matrix on a
factor to its braided copy. -/
theorem braidedCopy_mul_prod (h : IsUpperLower φ U U' L L') {s : ℕ} (hq : q ^ (2 * s + 1) = 1)
    (hφ : IsReflection q φ) {m : ℕ} (p : ℕ) (hp : p < m) :
    braidedCopy q φ p hp * (List.ofFn fun l : Fin p =>
        onLeg (l.castLE hp.le) (lowerFactor U L' s)).prod =
      (List.ofFn fun l : Fin p => onLeg (l.castLE hp.le) (lowerFactor U L' s)).prod *
        onLeg ⟨p, hp⟩ φ := by
  induction p with
  | zero => simp [braidedCopy]
  | succ p ih =>
    have hne : (⟨p, by omega⟩ : Fin m) ≠ ⟨p + 1, hp⟩ := by simp [Fin.ext_iff]
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    set b : Matrix (Fin m → Fin n) (Fin m → Fin n) B := braiding q ⟨p, by omega⟩ ⟨p + 1, hp⟩
    set G := (List.ofFn fun l : Fin p =>
      onLeg (l.castSucc.castLE hp.le) (lowerFactor U L' s)).prod
    have hb : Commute b G := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
      have := l.2
      exact braiding_onLeg_comm q hne (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega) _
    have hb' : Commute (b - ((q : k) - ↑q⁻¹) • 1) G :=
      hb.sub_left ((Commute.one_left G).smul_left _)
    set c := b - ((q : k) - ↑q⁻¹) • 1
    calc b * braidedCopy q φ p (by omega) * c * (G * onLeg ⟨p, by omega⟩ (lowerFactor U L' s))
        = b * (braidedCopy q φ p (by omega) * G) * c *
            onLeg ⟨p, by omega⟩ (lowerFactor U L' s) := by
          simp only [Matrix.mul_assoc, hb'.left_comm]
      _ = G * (b * onLeg ⟨p, by omega⟩ φ * c * onLeg ⟨p, by omega⟩ (lowerFactor U L' s)) := by
          rw [show braidedCopy q φ p (by omega) * G = G * onLeg ⟨p, by omega⟩ φ from ih (by omega)]
          simp only [Matrix.mul_assoc, hb.left_comm]
      _ = _ := by
          rw [← onLeg_lowerFactor_mul h hq hφ hne, Matrix.mul_assoc]
          rfl

/-- The product of the braided copies of the matrix, corrected by the lower factor, is a product of
matrices on one factor each. -/
theorem braidedProduct_mul_prod (h : IsUpperLower φ U U' L L') {s : ℕ} (hq : q ^ (2 * s + 1) = 1)
    (hφ : IsReflection q φ) :
    braidedProduct q φ * (List.ofFn fun p : Fin n => onLeg p (lowerFactor U L' s)).prod =
      (List.ofFn fun p : Fin n => onLeg p (φ * lowerFactor U L' s)).prod := by
  suffices H : ∀ m (hm : m ≤ n), partialProduct q φ m hm *
      (List.ofFn fun l : Fin m => onLeg (l.castLE hm) (lowerFactor U L' s)).prod =
        (List.ofFn fun l : Fin m => onLeg (l.castLE hm) (φ * lowerFactor U L' s)).prod by
    rw [braidedProduct_eq]
    exact H n le_rfl
  intro m hm
  induction m with
  | zero => simp [partialProduct]
  | succ m ih =>
    simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    set G := (List.ofFn fun l : Fin m => onLeg (l.castLE (Nat.le_of_succ_le hm))
      (lowerFactor U L' s)).prod with hG
    calc partialProduct q φ m (by omega) * braidedCopy q φ m hm *
          (G * onLeg ⟨m, hm⟩ (lowerFactor U L' s))
        = partialProduct q φ m (by omega) * (braidedCopy q φ m hm * G) *
            onLeg ⟨m, hm⟩ (lowerFactor U L' s) := by simp only [Matrix.mul_assoc]
      _ = partialProduct q φ m (by omega) * G *
            (onLeg ⟨m, hm⟩ φ * onLeg ⟨m, hm⟩ (lowerFactor U L' s)) := by
          rw [hG, braidedCopy_mul_prod h hq hφ m hm]
          simp only [Matrix.mul_assoc]
      _ = _ := congrArg₂ (· * ·) (ih (by omega)) (onLeg_mul _ φ (lowerFactor U L' s))

/-- The antisymmetric row meets a product of copies of a triangular matrix in the product of the
diagonal. -/
theorem signRow_mul_prod_onLeg {T : Matrix (Fin n) (Fin n) B}
    (hT : T.BlockTriangular id ∨ T.BlockTriangular OrderDual.toDual) :
    (signRow q B n * (List.ofFn fun p : Fin n => onLeg p T).prod) () id =
      (List.ofFn fun p => T p p).prod := by
  rw [Matrix.mul_apply, Finset.sum_eq_single id]
  · rw [signRow, Matrix.of_apply, qSign_id, map_one, one_mul]
    exact (prod_onLeg_apply T le_rfl id id).trans (if_pos fun _ _ => rfl)
  · intro x _ hx
    by_cases hi : Function.Injective x
    · have h0 : ∃ l, T (x l) l = 0 := by
        by_contra! hc
        refine hx (funext fun l => ?_)
        rcases hT with hT | hT
        · have hle : ∀ l, x l ≤ l := fun l => le_of_not_gt fun hl => hc l (hT hl)
          induction l using WellFoundedLT.induction with
          | ind l ih => exact by_contra fun hne => hne (hi (ih (x l) ((hle l).lt_of_ne hne)))
        · have hle : ∀ l, l ≤ x l := fun l => le_of_not_gt fun hl => hc l (hT hl)
          induction l using WellFoundedGT.induction with
          | ind l ih => exact by_contra fun hne => hne (hi (ih (x l) ((hle l).lt_of_ne' hne)))
      obtain ⟨l, hl⟩ := h0
      rw [show (List.ofFn fun p : Fin n => onLeg p T).prod x id = 0 from
        ((prod_onLeg_apply T le_rfl x id).trans (if_pos fun l hl => absurd l.2 hl.not_gt)).trans
          (List.prod_eq_zero (List.mem_ofFn.2 ⟨l, hl⟩)), mul_zero]
    · rw [signRow, Matrix.of_apply, qSign, if_neg hi, map_zero, zero_mul]
  · simp

/-- **The quantum determinant of a product of triangular matrices** is the product of the diagonal
entries of the upper factor. -/
theorem reflectionQDet_eq_prod (h : IsUpperLower φ U U' L L') {s : ℕ} (hq : q ^ (2 * s + 1) = 1)
    (hφ : IsReflection q φ) : reflectionQDet q φ = (List.ofFn fun i => U i i).prod := by
  set S := lowerFactor U L' s with hS
  have hSl : S.BlockTriangular OrderDual.toDual :=
    h.lower'.mul (Matrix.blockTriangular_diagonal _)
  have hφS : φ * S = U * Matrix.diagonal fun i => U i i ^ s := by
    rw [hS, lowerFactor, ← Matrix.mul_assoc, h.eq_mul, Matrix.mul_assoc U, h.mul_lower',
      Matrix.mul_one]
  have hφSu : (φ * S).BlockTriangular id := hφS ▸ h.upper.mul (Matrix.blockTriangular_diagonal _)
  have e : (signRow q B n * braidedProduct q φ *
      (List.ofFn fun p : Fin n => onLeg p S).prod) () id =
        reflectionQDet q φ * (List.ofFn fun p => S p p).prod := by
    rw [← signRow_mul_prod_onLeg (q := q) (Or.inr hSl), Matrix.mul_apply, Matrix.mul_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [signRow_mul_braidedProduct hφ, Algebra.smul_def, Algebra.commutes, mul_assoc]
    rfl
  have hU : ∀ p, IsUnit (U p p) := fun p => isUnit_iff_exists.2 ⟨U' p p,
    by rw [← mul_apply_self_of_upper h.upper h.upper', h.mul_upper', Matrix.one_apply_eq],
    by rw [← mul_apply_self_of_upper h.upper' h.upper, h.upper'_mul, Matrix.one_apply_eq]⟩
  have hSp : ∀ p, S p p = U p p ^ s := fun p => by
    rw [hS, lowerFactor, Matrix.mul_diagonal, h.apply_self', one_mul]
  rw [Matrix.mul_assoc, braidedProduct_mul_prod h hq hφ, signRow_mul_prod_onLeg (Or.inl hφSu)] at e
  simp only [hSp, hφS, Matrix.mul_diagonal, List.ofFn_eq_map] at e ⊢
  rw [prod_map_mul_of_commute (List.nodup_finRange n) fun i j _ =>
    (commute_diagonal_self h hφ i j).pow_left s] at e
  exact (List.prod_isUnit fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact (hU i).pow s).mul_left_injective e.symm

end Triangular

section Vector

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {M : Type*}
  [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] {n m : ℕ} {w : M}

/-- Matrices that act on a vector as scalar ones have a product that does. -/
theorem mul_apply_smul {ι : Type*} [Fintype ι] {S T : Matrix ι ι B} {S' T' : Matrix ι ι k}
    (hS : ∀ i j, S i j • w = S' i j • w) (hT : ∀ i j, T i j • w = T' i j • w) (i j : ι) :
    (S * T) i j • w = (S' * T') i j • w := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_smul, hT, ← algebraMap_smul B (T' l j) w, ← mul_smul, ← Algebra.commutes, mul_smul, hS,
    algebraMap_smul, ← mul_smul, mul_comm]

/-- A braided copy of a matrix that acts on a vector as a scalar does so. -/
theorem braidedCopy_apply_smul {φ : Matrix (Fin n) (Fin n) B} {c : k}
    (h : ∀ i j, φ i j • w = (c • (1 : Matrix (Fin n) (Fin n) k)) i j • w) (p : ℕ) (hp : p < m)
    (x y : Fin m → Fin n) :
    braidedCopy q φ p hp x y • w =
      (c • (1 : Matrix (Fin m → Fin n) (Fin m → Fin n) k)) x y • w := by
  induction p generalizing x y with
  | zero =>
    change (if _ then _ else _) • w = _
    rw [← onLeg_one (⟨0, hp⟩ : Fin m), onLeg, Matrix.smul_apply, Matrix.of_apply]
    split_ifs with hxy
    · exact h _ _
    · simp
  | succ p ih =>
    have hne : (⟨p, by omega⟩ : Fin m) ≠ ⟨p + 1, hp⟩ := by simp [Fin.ext_iff]
    have hb : ∀ x y, (braiding q ⟨p, by omega⟩ ⟨p + 1, hp⟩ : Matrix (Fin m → Fin n) _ B) x y • w =
        (braiding q ⟨p, by omega⟩ ⟨p + 1, hp⟩ : Matrix (Fin m → Fin n) _ k) x y • w := fun x y => by
      rw [braiding_apply q hne, braiding_apply q hne, algebraMap_smul]
      rfl
    have e := mul_apply_smul (mul_apply_smul hb (ih (by omega)))
      (T := braiding q ⟨p, by omega⟩ ⟨p + 1, hp⟩ - ((q : k) - ↑q⁻¹) • 1)
      (T' := braiding q ⟨p, by omega⟩ ⟨p + 1, hp⟩ - ((q : k) - ↑q⁻¹) • 1) (fun x y => by
        rw [Matrix.sub_apply, Matrix.sub_apply, sub_smul _ _ w, sub_smul _ _ w, hb,
          Matrix.smul_apply, Matrix.smul_apply, smul_assoc, smul_assoc]
        rcases eq_or_ne x y with rfl | hxy
        · simp only [Matrix.one_apply_eq, one_smul]
        · simp only [Matrix.one_apply_ne hxy, zero_smul]) x y
    rwa [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, braiding_mul_inv q hne] at e

/-- If a matrix acts on a vector as a scalar, then so does its quantum determinant. -/
theorem reflectionQDet_smul {φ : Matrix (Fin n) (Fin n) B} {c : k}
    (h : ∀ i j, φ i j • w = (1 : Matrix (Fin n) (Fin n) k) i j • c • w) :
    reflectionQDet q φ • w = c ^ n • w := by
  have hm : ∀ m (hm : m ≤ n) x y, partialProduct q φ m hm x y • w =
      (c ^ m • (1 : Matrix (Fin n → Fin n) (Fin n → Fin n) k)) x y • w := by
    intro m
    induction m with
    | zero =>
      intro hm x y
      rcases eq_or_ne x y with rfl | hxy
      · simp [partialProduct]
      · simp [partialProduct, Matrix.one_apply_ne hxy]
    | succ m ih =>
      intro hm x y
      have e := mul_apply_smul (ih (by omega)) (braidedCopy_apply_smul (q := q) (φ := φ) (c := c)
        (fun i j => by rw [h, Matrix.smul_apply, smul_smul, smul_eq_mul, mul_comm]) m hm) x y
      rwa [Matrix.smul_mul, Matrix.one_mul, smul_smul, ← pow_succ] at e
  have hp := hm n le_rfl
  rw [← braidedProduct_eq] at hp
  rw [reflectionQDet, ← sum_qSign_smul fun x => braidedProduct q φ x id, Finset.sum_smul,
    Finset.sum_eq_single id, qSign_id, one_smul, hp, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]
  · intro x _ hx
    rw [smul_assoc, hp, Matrix.smul_apply, Matrix.one_apply_ne hx, smul_zero, zero_smul, smul_zero]
  · simp

/-- The quantum determinant of the identity. -/
theorem reflectionQDet_one : reflectionQDet q (1 : Matrix (Fin n) (Fin n) B) = 1 := by
  have e := reflectionQDet_smul (q := q) (φ := (1 : Matrix (Fin n) (Fin n) B)) (c := (1 : k))
    (w := (1 : B)) fun i j => by simp [Matrix.one_apply]
  simpa using e

/-- For size one the quantum determinant is the entry. -/
theorem reflectionQDet_fin_one (φ : Matrix (Fin 1) (Fin 1) B) : reflectionQDet q φ = φ 0 0 := by
  rw [reflectionQDet, ← sum_qSign_smul fun x => braidedProduct q φ x id, Fintype.sum_unique,
    Subsingleton.elim default id, qSign_id, one_smul]
  simp [braidedProduct_eq, partialProduct, braidedCopy, onLeg]

end Vector

end FurtherProofs.QuiverAzumaya

end
