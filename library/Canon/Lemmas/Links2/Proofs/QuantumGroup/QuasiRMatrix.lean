/-
The product of truncated q-exponentials along a word, in two representations of a quantum group, is
a value of the root part of the universal R-matrix.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.HadicPBW.Family
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided
import Canon.Lemmas.QuantumGroup.RMatrix.Transfer
import Canon.Lemmas.QuantumGroup.UhTensorRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.QuantumGroup.UhRMatrix

/-!
# The quasi-R-matrix of two representations and the root part of the R-matrix

The quasi-R-matrix of the proofs, `Canon.QuantumGroup.quasiRMatrix π π' N w`, belongs to two
representations `π`, `π'` of a quantum group over a field in one algebra `A`, on which the `N`-th
powers of the root vectors of the word `w` vanish. It is the product along `w` of the finite sums
`∑_{n < N} c_n π(E_r ^ n) π'(F_r ^ n)`. The official root part `QuantumGroup.UhB.rMatrix.quasi` of
the universal R-matrix is the product along `w` of the `q`-exponentials of the
`(p_r - p_r⁻¹) • E_r ⊗̂ F_r`, where `p = e^{-t h}`, an element of the completed tensor square of the
`h`-adic quantum group.

An algebra map `Φ` from this completed tensor square to an algebra `A` over a field `K` restricts to
representations of both factors, which are representations of the quantum group over `K` at the
image of `p`. For all such `Φ`, every Cartan datum and every word, the value of the official element
under `Φ` is the quasi-R-matrix of these two representations.

## Main definitions

* `Published2.Links.QuasiRMatrix.representation`: a representation of the `h`-adic quantum group
  over a field as one of the quantum group of the proofs.

## Main statements

* `Published2.Links.QuasiRMatrix.map_qExp`: the value of a `q`-exponential at an element with
  nilpotent image.
* `Published2.Links.QuasiRMatrix.representation_rootVectorE`,
  `Published2.Links.QuasiRMatrix.representation_rootVectorF`: the root vectors of a word.
* `Published2.Links.QuasiRMatrix.map_quasi`: the quasi-R-matrix.
-/

noncomputable section

open PowerSeries

namespace Published2.Links.QuasiRMatrix

open _root_.QuantumGroup

section QExponential

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The `q`-exponential of a multiple `x` of `h` is the sum of its first `N` terms and a multiple of
`x ^ N`. -/
theorem exists_qExp_eq (p : k⟦X⟧) {x : A} (hx : ∃ y : A, x = (X : k⟦X⟧) • y) (N : ℕ) :
    ∃ y : A, Hadic.qExp k p x = ∑ n ∈ Finset.range N, Hadic.qExpTerm k p x n + y * x ^ N := by
  have hsum := Hadic.hasSum_qExp k p hx
  obtain ⟨z, rfl⟩ := hx
  set x := (X : k⟦X⟧) • z with hxz
  let c : ℕ → A := fun n => Ring.inverse
    (algebraMap k⟦X⟧ A (∏ j ∈ Finset.range n, ∑ l ∈ Finset.range (j + 1), p ^ l))
  obtain ⟨y, hy⟩ := Hadic.IsZeroConvergent.exists_hasSum k
    (x := fun n => if n < N then 0 else c n * x ^ (n - N)) <| by
      rw [Hadic.isZeroConvergent_iff]
      refine fun m => ⟨Finset.range (m + N), fun n hn => ⟨c n * (z ^ m * x ^ (n - N - m)), ?_⟩⟩
      have hn : m + N ≤ n := by simpa using hn
      rw [if_neg (by omega), ← mul_smul_comm, ← smul_mul_assoc, ← smul_pow, ← hxz, ← pow_add]
      congr 2
      omega
  refine ⟨y, hsum.unique k ?_⟩
  have h := (Hadic.hasSum_of_eq_zero k (Finset.range N)
    (x := fun n => if n < N then Hadic.qExpTerm k p x n else 0)
    fun n hn => if_neg (by simpa using hn)).add k (hy.map k (LinearMap.mulRight k⟦X⟧ (x ^ N)))
  convert h using 1
  · funext n
    by_cases hn : n < N
    · simp [hn]
    · simp [hn, Hadic.qExpTerm, c, mul_assoc, ← pow_add, not_lt.1 hn]
  · rw [LinearMap.mulRight_apply]
    exact congrArg (· + _) (Finset.sum_congr rfl fun n hn => (if_pos (Finset.mem_range.1 hn)).symm)

variable {k} {K : Type*} [Field K] [Algebra k⟦X⟧ K] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
  [Algebra K B] [IsScalarTower k⟦X⟧ K B]

omit [Algebra k⟦X⟧ K] in
/-- The coefficients of the quasi-R-matrix of the proofs are those of the `q`-exponential of a
multiple by `v - v⁻¹`. -/
theorem quasiRCoefficient_eq (v : Kˣ) (n : ℕ) :
    Canon.QuantumGroup.quasiRCoefficient v n =
      (∏ j ∈ Finset.range n, ∑ l ∈ Finset.range (j + 1), ((v ^ (-2 : ℤ) : Kˣ) : K) ^ l)⁻¹ *
        ((v : K) - ((v⁻¹ : Kˣ) : K)) ^ n := by
  have h : (v : K) * (1 - (((v ^ 2)⁻¹ : Kˣ) : K)) = (v : K) - ((v⁻¹ : Kˣ) : K) := by
    have := v.ne_zero
    push_cast
    field_simp
  have e : n * (n + 1) / 2 = n + n.choose 2 := by
    have h := Nat.choose_two_right (n + 1)
    rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_sub_cancel, mul_comm] at h
    exact h.symm
  rw [Canon.QuantumGroup.quasiRCoefficient, otherQFactorial_eq, qFactorial_eq_pow_choose_mul_prod,
    ← h, mul_pow, e, pow_add, mul_inv, ← Units.val_pow_eq_pow_val v (n.choose 2)]
  linear_combination (v ^ n * (1 - (((v ^ 2)⁻¹ : Kˣ) : K)) ^ n *
    (∏ j ∈ Finset.range n, ∑ l ∈ Finset.range (j + 1), ((v ^ (-2 : ℤ) : Kˣ) : K) ^ l)⁻¹) *
    mul_inv_cancel₀ (v ^ n.choose 2).ne_zero

/-- An algebra map to an algebra over a field takes the official `q`-exponential of
`(v - v⁻¹) • x`, for an element `x` with nilpotent image, to the finite sum of the proofs. No
continuity is needed. -/
theorem map_qExp (φ : A →ₐ[k⟦X⟧] B) (v : k⟦X⟧ˣ)
    (hu : ∀ n, IsUnit (∏ j ∈ Finset.range n, ∑ l ∈ Finset.range (j + 1),
      ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l))
    (hv : ∃ c : k⟦X⟧, (v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) = X * c) {x : A} {N : ℕ}
    (hN : φ x ^ N = 0) :
    φ (Hadic.qExp k ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
        (((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • x)) =
      ∑ n ∈ Finset.range N, Canon.QuantumGroup.quasiRCoefficient
        (Units.map (algebraMap k⟦X⟧ K).toMonoidHom v) n • φ x ^ n := by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨z, hz⟩ := exists_qExp_eq k ((v ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
    (x := ((v : k⟦X⟧) - ((v⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) • x) ⟨c • x, by rw [hc, mul_smul]⟩ N
  rw [hz, map_add, map_mul, smul_pow, map_smul, map_pow, hN, smul_zero, mul_zero, add_zero, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Hadic.qExpTerm_eq_smul k _ (hu n), map_smul, smul_pow, map_smul, map_pow, smul_smul,
    ← algebraMap_smul K, quasiRCoefficient_eq, map_mul, ← ringInverse_map_of_isUnit _ (hu n),
    Ring.inverse_eq_inv', map_prod, map_pow, map_sub, ← map_zpow, ← map_inv]
  simp only [map_sum, map_pow]
  rfl

end QExponential

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} (t : k⟦X⟧)
  (K : Type*) [Field K] [Algebra k⟦X⟧ K]

/-- The image of `e^{-t h}` in a field over the power series ring. -/
def parameter : Kˣ :=
  Units.map (algebraMap k⟦X⟧ K).toMonoidHom (UhB.q k (-t))

/-- The powers of the image of `e^{-t h}`. -/
theorem parameter_pow_zpow (d : ℕ) (n : ℤ) :
    (((parameter t K ^ d) ^ n : Kˣ) : K) =
      algebraMap k⟦X⟧ K (((UhB.q k t ^ d) ^ (-n) : k⟦X⟧ˣ) : k⟦X⟧) := by
  rw [parameter, ← map_pow, ← map_zpow, UhB.q_neg_eq, inv_pow, inv_zpow']
  rfl

variable {t K} {A : Type*} [Ring A] [Algebra k⟦X⟧ A] [Algebra K A] [IsScalarTower k⟦X⟧ K A]
  (hp : ∀ i, parameter t K ^ C.d i ≠ (parameter t K ^ C.d i)⁻¹) (φ : UhB k C t →ₐ[k⟦X⟧] A)

/-- A representation of the `h`-adic quantum group over a field `K` as a representation of the
official quantum group over `K` at the image of `e^{-t h}`: the `E i` and `F i` keep their action,
and `K i` acts by the inverse of the action of `K i`. -/
def officialRepresentation : Uq K (parameter t K) (RootDatum.rootLattice C) →ₐ[K] A :=
  Uq.liftRootLattice (q := parameter t K) (C := C) (fun i => φ (UhB.E k C t i))
    (fun i => φ (UhB.F k C t i))
    (fun i => Units.map φ.toMonoidHom (UhB.K k C t i)⁻¹)
    (fun i j => by
      have h : UhB.K k C t i * UhB.K k C t j = UhB.K k C t j * UhB.K k C t i :=
        Units.ext (UhB.K_commute_K k C t i j)
      rw [← map_mul, ← map_mul, ← mul_inv_rev, ← mul_inv_rev, h])
    (fun i j => by
      have h := congrArg φ (UhB.K_inv_mul_E k C t i j)
      rw [map_mul, map_smul, map_mul] at h
      rw [← map_inv, inv_inv, parameter_pow_zpow, algebraMap_smul]
      change φ _ * φ _ * φ _ = _
      rw [h, smul_mul_assoc, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one])
    (fun i j => by
      have h := congrArg φ (UhB.K_inv_mul_F k C t i j)
      rw [map_mul, map_smul, map_mul] at h
      rw [← map_inv, inv_inv, parameter_pow_zpow, algebraMap_smul, neg_neg]
      change φ _ * φ _ * φ _ = _
      rw [h, smul_mul_assoc, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one])
    (fun i => by
      have h := congrArg φ (UhB.smul_E_mul_F_sub k C t i)
      rw [map_smul, map_sub, map_mul, map_mul, map_sub, ← algebraMap_smul K] at h
      have h1 := parameter_pow_zpow t K (C.d i) 1
      have h2 := parameter_pow_zpow t K (C.d i) (-1)
      rw [zpow_one, zpow_neg_one] at h1
      rw [zpow_neg_one, neg_neg, zpow_one] at h2
      rw [← map_inv, inv_inv, eq_inv_smul_iff₀ (sub_ne_zero.2 fun e => hp i (Units.ext e)), h1, h2,
        ← map_sub, ← neg_sub, map_neg, neg_smul, h, neg_sub]
      rfl)
    (fun i j hij => by rw [← map_mul, ← map_mul, UhB.E_mul_F_of_ne k C t hij])
    (fun i j hij => by
      rw [parameter, ← map_pow]
      refine (qSerre_units_map _ _ _ _).trans ?_
      rw [UhB.q_neg_eq, inv_pow, UhB.qSerre_inv, ← map_qSerre, UhB.qSerre_E k C t hij, map_zero])
    (fun i j hij => by
      rw [parameter, ← map_pow]
      refine (qSerre_units_map _ _ _ _).trans ?_
      rw [UhB.q_neg_eq, inv_pow, UhB.qSerre_inv, ← map_qSerre, UhB.qSerre_F k C t hij, map_zero])

@[simp]
theorem officialRepresentation_E (i : I) :
    officialRepresentation hp φ (Uq.E K _ (RootDatum.rootLattice C) i) = φ (UhB.E k C t i) :=
  Uq.liftRootLattice_E ..

@[simp]
theorem officialRepresentation_F (i : I) :
    officialRepresentation hp φ (Uq.F K _ (RootDatum.rootLattice C) i) = φ (UhB.F k C t i) :=
  Uq.liftRootLattice_F ..

@[simp]
theorem officialRepresentation_K (i : I) :
    officialRepresentation hp φ (Uq.K K _ (RootDatum.rootLattice C) (Finsupp.single i 1)) =
      φ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) :=
  Uq.liftRootLattice_K_single ..

@[simp]
theorem officialRepresentation_K_neg (i : I) :
    officialRepresentation hp φ (Uq.K K _ (RootDatum.rootLattice C) (Finsupp.single i (-1))) =
      φ (UhB.K k C t i : UhB k C t) := by
  rw [officialRepresentation, Uq.liftRootLattice_K, Finsupp.single_neg, ofAdd_neg, map_inv,
    Uq.torusHom_single, ← map_inv, inv_inv]
  rfl

/-- A representation of the `h`-adic quantum group over a field `K` as a representation of the
quantum group of the proofs over `K` at the image of `e^{-t h}`. -/
def representation : Canon.QuantumGroup C.toOther.rootLattice (parameter t K) →ₐ[K] A :=
  (officialRepresentation hp φ).comp (Uq.otherEquiv C (parameter t K)).symm.toAlgHom

theorem representation_otherEquiv (x : Uq K (parameter t K) (RootDatum.rootLattice C)) :
    representation hp φ (Uq.otherEquiv C (parameter t K) x) = officialRepresentation hp φ x :=
  congrArg (officialRepresentation hp φ) ((Uq.otherEquiv C (parameter t K)).symm_apply_apply x)

/-- The action of `E i`. -/
@[simp]
theorem representation_E (i : I) :
    representation hp φ (Canon.QuantumGroup.E i) = φ (UhB.E k C t i) := by
  rw [← Uq.otherEquiv_E, representation_otherEquiv, officialRepresentation_E]

/-- The action of `F i`. -/
@[simp]
theorem representation_F (i : I) :
    representation hp φ (Canon.QuantumGroup.F i) = φ (UhB.F k C t i) := by
  rw [← Uq.otherEquiv_F, representation_otherEquiv, officialRepresentation_F]

/-- The action of `K i`. -/
@[simp]
theorem representation_K (i : I) :
    representation hp φ (Canon.QuantumGroup.K (Finsupp.single i 1)) =
      φ (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [← Uq.otherEquiv_K, representation_otherEquiv, officialRepresentation_K]

variable [DecidableEq I] (w : List I)

/-- The root vectors `E_r` of a word act as the official ones. -/
theorem representation_rootVectorE (r : Fin w.length) :
    representation hp φ
        (Canon.QuantumGroup.rootVectorE C.toOther.rootLattice (parameter t K) w r) =
      φ (UhB.posRootVectorInv k C t w r) := by
  rw [RootVector.rootVectorE_eq, RootVector.toRootDatum_rootLattice, representation_otherEquiv,
    Uq.posRootVector, map_rootVectorE, UhB.posRootVectorInv, map_rootVectorE φ]
  simp only [officialRepresentation_E, officialRepresentation_F, officialRepresentation_K,
    officialRepresentation_K_neg]
  exact rootVectorE_baseChange _ C (fun i => UhB.isUnit_qFactorial_q_pow k (-t) _) _ _ _ _ w r

/-- The root vectors `F_r` of a word act as the official ones. -/
theorem representation_rootVectorF (r : Fin w.length) :
    representation hp φ
        (Canon.QuantumGroup.rootVectorF C.toOther.rootLattice (parameter t K) w r) =
      φ (UhB.negRootVectorInv k C t w r) := by
  rw [RootVector.rootVectorF_eq, RootVector.toRootDatum_rootLattice, representation_otherEquiv,
    Uq.negRootVector, map_rootVectorF, UhB.negRootVectorInv, map_rootVectorF φ]
  simp only [officialRepresentation_E, officialRepresentation_F, officialRepresentation_K,
    officialRepresentation_K_neg]
  exact rootVectorF_baseChange _ C (fun i => UhB.isUnit_qFactorial_q_pow k (-t) _) _ _ _ _ w r

variable (Φ : Hadic.completedTensor k (UhB k C t) (UhB k C t) →ₐ[k⟦X⟧] A) {N : ℕ}

/-- **The quasi-R-matrix.** Let `Φ` be an algebra map from the completed tensor square of the
`h`-adic quantum group to an algebra over a field, and take the representations to which it
restricts on the two factors. If the `N`-th powers of the root vectors of a word `w` act by zero,
then the quasi-R-matrix of the proofs for these two representations is the value under `Φ` of the
root part of the official universal R-matrix. -/
theorem map_quasi
    (hN : Canon.QuantumGroup.IsRootNilpotent (representation hp (Φ.comp (Hadic.inl k _ _)))
      (representation hp (Φ.comp (Hadic.inr k _ _))) N w) :
    Φ (UhB.rMatrix.quasi k C t w) =
      Canon.QuantumGroup.quasiRMatrix (representation hp (Φ.comp (Hadic.inl k _ _)))
        (representation hp (Φ.comp (Hadic.inr k _ _))) N w := by
  rw [UhB.rMatrix.quasi, Canon.QuantumGroup.quasiRMatrix, map_list_prod, List.map_ofFn]
  congr 2
  funext r
  have hx : ∀ n, Φ (Hadic.tmul k (UhB.posRootVectorInv k C t w r)
      (UhB.negRootVectorInv k C t w r)) ^ n =
      representation hp (Φ.comp (Hadic.inl k _ _))
        (Canon.QuantumGroup.rootVectorE C.toOther.rootLattice (parameter t K) w r ^ n) *
      representation hp (Φ.comp (Hadic.inr k _ _))
        (Canon.QuantumGroup.rootVectorF C.toOther.rootLattice (parameter t K) w r ^ n) := by
    intro n
    rw [map_pow (representation hp _), map_pow (representation hp _), representation_rootVectorE,
      representation_rootVectorF, ← map_pow, ← map_pow, ← map_pow, AlgHom.comp_apply,
      AlgHom.comp_apply, ← map_mul, Hadic.inl_mul_inr]
    exact congrArg Φ (by simpa using Hadic.smul_tmul_pow k 1 _ _ n)
  refine (map_qExp (K := K) Φ _ (UhB.isUnit_prod_sum_range_q_pow k (-t) _)
    (UhB.exists_q_pow_sub_inv_eq k (-t) _) (N := N) ?_).trans ?_
  · rw [hx, (hN r).1, zero_mul]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [hx, map_pow]
    rfl

end Published2.Links.QuasiRMatrix
