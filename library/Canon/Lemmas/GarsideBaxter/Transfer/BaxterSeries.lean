/-
The series of a monomial that normalise the transfer matrices, and their ratios along the
monomials `A`.
-/
import Canon.Lemmas.GarsideBaxter.Prefundamental.SymmetryScaling
import Canon.Lemmas.GarsideBaxter.Transfer.EigenSeries
import Canon.Lemmas.GarsideBaxter.Transfer.QuantumCartan
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalVerma
import Canon.QuantumGroup.QuantumAffineAlgorithm

/-!
# The series `f_i` of a monomial

For a simple Cartan datum with coprime symmetrisers and `q` no root of unity the series
`f_i = baxterSeries C q top i` is multiplicative in the monomial, and a factor `A_{j,b}⁻¹`
multiplies it by `(1 - z/b)^{δ_ij}`.  For series `g_i` with constant term `1` the substitution
`Y_{j,c} ↦ g_j(z c q_j⁻¹) / g_j(z c q_j)` extends multiplicatively to monomials; for `g = f` it
sends `A_{l,a}` to `∏_b ((1 - z a q_l/b) / (1 - z a q_l⁻¹/b))^{u_{l,b}}`, and the values at the
`A_{l,a}` of a single `a` determine `g`.

## Main declarations

* `GarsideBaxter.Transfer.baxterSeries_add`, `baxterSeries_sub_aExponent`,
  `baxterSeries_sub_aProduct`.
* `GarsideBaxter.Transfer.monomialRatio`: the substitution, with values in units.
* `GarsideBaxter.Transfer.monomialRatio_baxterSeries_aExponent`.
* `GarsideBaxter.Transfer.eq_of_monomialRatio_aExponent`: uniqueness.
-/

open PowerSeries QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-! ### Exponentials -/

/-- The unit `exp (∑_{r>0} a_r z^r)` as an additive map. -/
noncomputable def expUnit : (ℕ → ℂ) →+ Additive (PowerSeries ℂ)ˣ :=
  AddMonoidHom.mk' (fun a => Additive.ofMul (oneUnit (PowerSeries.mk (expCoeff a))
    (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, expCoeff_zero])))
    fun a b => Additive.toMul.injective (Units.ext (mk_expCoeff_add a b))

/-- The value of `expUnit`. -/
theorem coe_expUnit (a : ℕ → ℂ) :
    ((Additive.toMul (expUnit a) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) =
      PowerSeries.mk (expCoeff a) := rfl

/-- The exponential of `∑ ρ^r (1 - c^r) z^r / r` is `(1 - c ρ z) / (1 - ρ z)`. -/
theorem mk_expCoeff_ratio_mul {a : ℕ → ℂ} (ρ c : ℂ)
    (ha : ∀ r : ℕ, r ≠ 0 → (r : ℂ) * a r = ρ ^ r * (1 - c ^ r)) :
    PowerSeries.mk (expCoeff a) * (1 - PowerSeries.C ρ * X) =
      1 - PowerSeries.C (c * ρ) * X := by
  ext n
  rw [mul_sub, mul_one, map_sub, map_sub, coeff_mk, expCoeff_ratio a ρ c ha, coeff_one,
    ← mul_assoc]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_mul_X, coeff_succ_mul_X, coeff_mul_C, coeff_mk, expCoeff_ratio a ρ c ha,
      coeff_C]
    rcases n with _ | n <;> simp <;> ring

/-- Rescaling an exponential multiplies the exponent. -/
theorem rescale_mk_expCoeff (c : ℂ) (a : ℕ → ℂ) :
    rescale c (PowerSeries.mk (expCoeff a)) =
      PowerSeries.mk (expCoeff fun r => c ^ r * a r) := by
  ext n
  rw [coeff_rescale, coeff_mk, coeff_mk]
  exact (Borel.expCoeff_scale c a n).symm

/-! ### Sums over the variables of `A_{l,a}` -/

omit [Fintype I] in
/-- For coprime symmetrisers the quantum Cartan matrix may be spelled with `q_i`. -/
theorem qInt_pow_d_cartan (hd : ∀ i j, C.cartan i j < -1 → C.d i = 1) (v : ℂˣ) (i j : I) :
    qInt (v ^ C.d i) (C.cartan i j) = quantumCartanMatrix C v i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [C.cartan_diag, quantumCartanMatrix, if_pos rfl]
  rw [quantumCartanMatrix_of_ne hij]
  by_cases h : C.cartan i j < -1
  · rw [hd i j h, pow_one]
  · have := C.cartan_nonpos i j hij
    rcases (show C.cartan i j = 0 ∨ C.cartan i j = -1 by omega) with h | h <;>
      simp [h, qInt_neg_one]

omit [Fintype I] in
/-- The symmetry `[d_j] C_{jl} = [d_l] C_{lj}` of the quantum Cartan matrix. -/
theorem sub_inv_mul_quantumCartanMatrix (hd : ∀ i j, C.cartan i j < -1 → C.d i = 1) (v : ℂˣ)
    (j l : I) :
    ((v : ℂ) ^ C.d j - ((v : ℂ) ^ C.d j)⁻¹) * quantumCartanMatrix C v j l =
      ((v : ℂ) ^ C.d l - ((v : ℂ) ^ C.d l)⁻¹) * quantumCartanMatrix C v l j := by
  have h : ∀ k m, ((v : ℂ) ^ C.d k - ((v : ℂ) ^ C.d k)⁻¹) * quantumCartanMatrix C v k m =
      ((v ^ ((C.d k : ℤ) * C.cartan k m) : ℂˣ) : ℂ) -
        ((v ^ (-((C.d k : ℤ) * C.cartan k m)) : ℂˣ) : ℂ) := fun k m => by
    have e := sub_inv_mul_qInt (v ^ C.d k) (C.cartan k m)
    rw [← qInt_pow_d_cartan hd, zpow_mul, zpow_natCast, zpow_neg, zpow_mul, zpow_natCast]
    simpa [zpow_neg] using e
  rw [h, h, C.symm j l]

/-- A sum over the variables of `A_{l,a}` of a function `c^r φ_j` of a variable `Y_{j,c}`. -/
theorem aExponent_sum {S : Type*} [CommRing S] [Algebra ℂ S] (l : I) (a : ℂˣ) (r : ℤ)
    (φ : I → S) :
    ((aExponent C q l a).sum fun x e =>
        (e : S) * (algebraMap ℂ S ((x.2 ^ r : ℂˣ) : ℂ) * φ x.1)) =
      algebraMap ℂ S ((a ^ r : ℂˣ) : ℂ) *
        ∑ j, algebraMap ℂ S (qInt ((q ^ r) ^ C.d j) (C.cartan j l)) * φ j := by
  set Φ : (I × ℂˣ →₀ ℤ) →+ S := Finsupp.liftAddHom fun x =>
    zmultiplesHom S (algebraMap ℂ S ((x.2 ^ r : ℂˣ) : ℂ) * φ x.1) with hΦ
  have happly : ∀ A : I × ℂˣ →₀ ℤ, Φ A =
      A.sum fun x e => (e : S) * (algebraMap ℂ S ((x.2 ^ r : ℂˣ) : ℂ) * φ x.1) := fun A => by
    rw [hΦ, Finsupp.liftAddHom_apply]
    exact Finsupp.sum_congr fun x _ => by rw [zmultiplesHom_apply, zsmul_eq_mul]
  have hsingle : ∀ x, Φ (Finsupp.single x 1) = algebraMap ℂ S ((x.2 ^ r : ℂˣ) : ℂ) * φ x.1 :=
    fun x => by rw [hΦ, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
  rw [← happly, aExponent, rootExponent, map_sub, map_add, map_sum]
  simp only [map_sum, hsingle]
  have hstring : ∀ j ∈ Finset.univ.erase l,
      ∑ k ∈ Finset.range (-C.cartan j l).toNat, algebraMap ℂ S
          ((((a * (q ^ C.d j) ^ (2 * (k : ℤ) + 1 - (-C.cartan j l).toNat)) ^ r : ℂˣ)) : ℂ) * φ j =
        -(algebraMap ℂ S ((a ^ r : ℂˣ) : ℂ) *
          (algebraMap ℂ S (qInt ((q ^ r) ^ C.d j) (C.cartan j l)) * φ j)) := by
    intro j hj
    have hle := C.cartan_nonpos j l (Finset.ne_of_mem_erase hj)
    obtain ⟨s, hs⟩ : ∃ s : ℕ, C.cartan j l = -(s : ℤ) := ⟨(-C.cartan j l).toNat, by omega⟩
    rw [hs, neg_neg, Int.toNat_natCast, qInt_neg, ← qInt_inv, qInt_natCast, map_neg, map_sum,
      neg_mul, mul_neg, neg_neg, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_zpow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_mul]
    congr 5
    ring
  rw [Finset.sum_congr rfl hstring, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_neg_eq_add,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ l), mul_add]
  congr 1
  rw [C.cartan_diag, qInt_two, map_add, add_mul, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul, ← Units.val_mul, ← Units.val_mul, add_comm, mul_zpow, mul_zpow, inv_zpow,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (C.d l : ℤ)]

/-! ### The series `f_i` -/

variable (C q) in
/-- The exponent `∑ u_{j,b} b^{-r} C̃_{ij}(q^r) / r` of the series `f_i`. -/
noncomputable def baxterLog (top : I × ℂˣ →₀ ℤ) (i : I) (r : ℕ) : ℂ :=
  (r : ℂ)⁻¹ * top.sum fun x e =>
    (e : ℂ) * ((x.2⁻¹ ^ r : ℂˣ) : ℂ) * (quantumCartanMatrix C (q ^ r))⁻¹ i x.1

variable (C q) in
/-- The series `f_i` is the exponential of its exponent. -/
theorem baxterSeries_eq_expUnit (top : I × ℂˣ →₀ ℤ) (i : I) :
    baxterSeries C q top i =
      ((Additive.toMul (expUnit (baxterLog C q top i)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) :=
  rfl

/-- The series of a product of monomials is the product. -/
theorem baxterSeries_add (top top' : I × ℂˣ →₀ ℤ) (i : I) :
    baxterSeries C q (top + top') i = baxterSeries C q top i * baxterSeries C q top' i := by
  rw [baxterSeries_eq_expUnit, baxterSeries_eq_expUnit, baxterSeries_eq_expUnit,
    ← Units.val_mul, ← toMul_add, ← map_add]
  congr 3
  funext r
  rw [Pi.add_apply, baxterLog, baxterLog, baxterLog, ← mul_add]
  congr 1
  exact Finsupp.sum_add_index (fun x _ => by simp) fun x _ e e' => by push_cast; ring

omit [DecidableEq I] [Fintype I] in
/-- A quotient of two linear units is an exponential. -/
theorem ofMul_linearUnit_div (l : I) (a b : ℂˣ) :
    Additive.ofMul (linearUnit (a * q ^ C.d l * b) / linearUnit (a * (q ^ C.d l)⁻¹ * b)) =
      expUnit fun r => (r : ℂ)⁻¹ * (((a * (q ^ C.d l)⁻¹ * b : ℂˣ) : ℂ) ^ r -
        ((a * q ^ C.d l * b : ℂˣ) : ℂ) ^ r) := by
  refine Additive.toMul.injective (Units.ext ?_)
  have h := mk_expCoeff_ratio_mul (a := fun r => (r : ℂ)⁻¹ *
    (((a * (q ^ C.d l)⁻¹ * b : ℂˣ) : ℂ) ^ r - ((a * q ^ C.d l * b : ℂˣ) : ℂ) ^ r))
    ((a * (q ^ C.d l)⁻¹ * b : ℂˣ) : ℂ) (((q ^ C.d l) ^ 2 : ℂˣ) : ℂ) (fun r hr => by
      rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hr), one_mul, mul_sub, mul_one,
        ← mul_pow, ← Units.val_mul]
      congr 3
      refine Units.ext ?_
      push_cast
      field_simp)
  rw [← Units.val_mul, show (q ^ C.d l) ^ 2 * (a * (q ^ C.d l)⁻¹ * b) = a * q ^ C.d l * b from
    Units.ext (by push_cast; field_simp)] at h
  rw [toMul_ofMul, coe_expUnit, div_eq_mul_inv, Units.val_mul, coe_linearUnit, ← h,
    ← coe_linearUnit (a * (q ^ C.d l)⁻¹ * b), mul_assoc, Units.mul_inv, mul_one]

/-- The ratio of `f_j` at the two points of a variable `Y_{j,c}` is an exponential. -/
theorem ofMul_ratioUnit_baxterSeries (top : I × ℂˣ →₀ ℤ) (p : I × ℂˣ) :
    Additive.ofMul
        (ratioUnit (1 : ℂˣ) (algebraMap ℂ ℂ ((p.2 : ℂ) * ((q : ℂ) ^ C.d p.1)⁻¹))
          (algebraMap ℂ ℂ ((p.2 : ℂ) * (q : ℂ) ^ C.d p.1)) (baxterSeries C q top p.1)
          (constantCoeff_baxterSeries C q top p.1)) =
      expUnit fun r => (((p.2 : ℂ) * ((q : ℂ) ^ C.d p.1)⁻¹) ^ r -
        ((p.2 : ℂ) * (q : ℂ) ^ C.d p.1) ^ r) * baxterLog C q top p.1 r := by
  have hre : ∀ (c : ℂ) (h : constantCoeff (rescale c (baxterSeries C q top p.1)) = 1),
      oneUnit (rescale c (baxterSeries C q top p.1)) h =
        Additive.toMul (expUnit fun r => c ^ r * baxterLog C q top p.1 r) := fun c h =>
    Units.ext (rescale_mk_expCoeff c _)
  rw [ratioUnit, hre, hre, map_one, one_mul, ← toMul_sub, ofMul_toMul, ← map_sub]
  congr 1
  funext r
  simp [sub_mul]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hgcd : Finset.univ.gcd C.d = 1)
  (hq : ¬ IsOfFinOrder q)
include hC hind hgcd hq

/-- The quantum Cartan matrix at a positive power of `q` has an inverse. -/
theorem isUnit_det_quantumCartanMatrix {r : ℕ} (hr : r ≠ 0) :
    IsUnit (quantumCartanMatrix C (q ^ r)).det :=
  isUnit_iff_ne_zero.2
    (det_quantumCartanMatrix_ne_zero hC hind hgcd fun h => hq (h.of_pow hr))

/-- The series of `A_{j,b}` is `1` away from `j` and `1 / (1 - z/b)` at `j`. -/
theorem baxterSeries_aExponent_mul (i j : I) (b : ℂˣ) :
    baxterSeries C q (aExponent C q j b) i *
      (if i = j then 1 - PowerSeries.C ((b⁻¹ : ℂˣ) : ℂ) * X else 1) = 1 := by
  have hd : ∀ i j, C.cartan i j < -1 → C.d i = 1 := fun _ _ =>
    d_eq_one_of_cartan_lt_neg_one hC hind hgcd
  have ha : ∀ r : ℕ, r ≠ 0 → (r : ℂ) * baxterLog C q (aExponent C q j b) i r =
      ((b⁻¹ : ℂˣ) : ℂ) ^ r * if i = j then 1 else 0 := by
    intro r hr
    have h := aExponent_sum (C := C) (q := q) j b (-(r : ℤ))
      (fun k => (quantumCartanMatrix C (q ^ r))⁻¹ i k)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, zpow_neg, zpow_natCast, inv_pow,
      qInt_inv, qInt_pow_d_cartan hd] at h
    rw [baxterLog, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hr), one_mul]
    simp only [inv_pow, mul_assoc]
    rw [h, ← Units.val_pow_eq_pow_val, inv_pow]
    congr 1
    rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul _
      (isUnit_det_quantumCartanMatrix hC hind hgcd hq hr), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [baxterSeries_eq_expUnit, coe_expUnit]
  split_ifs with hij
  · rw [mk_expCoeff_ratio_mul _ 0 fun r hr => by rw [ha r hr, if_pos hij, zero_pow hr]; ring]
    simp
  · rw [mul_one]
    ext n
    rw [coeff_mk, expCoeff_ratio _ 0 1 fun r hr => by rw [ha r hr, if_neg hij]; simp [hr],
      coeff_one]
    simp

/-- A factor `A_{j,b}⁻¹` multiplies `f_i` by `(1 - z/b)^{δ_ij}`. -/
theorem baxterSeries_sub_aExponent (top : I × ℂˣ →₀ ℤ) (i j : I) (b : ℂˣ) :
    baxterSeries C q (top - aExponent C q j b) i =
      baxterSeries C q top i *
        (if i = j then 1 - PowerSeries.C ((b⁻¹ : ℂˣ) : ℂ) * X else 1) := by
  have h := baxterSeries_add (C := C) (q := q) (top - aExponent C q j b) (aExponent C q j b) i
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, baxterSeries_aExponent_mul hC hind hgcd hq, mul_one]

/-- Several factors `A⁻¹` multiply `f_i` by the linear factors of those at the node `i`. -/
theorem baxterSeries_sub_aProduct (top : I × ℂˣ →₀ ℤ) (β : I × ℂˣ →₀ ℕ) (i : I) :
    baxterSeries C q (top - aProduct C q β) i = baxterSeries C q top i *
      β.prod fun x n =>
        (if i = x.1 then 1 - PowerSeries.C ((x.2⁻¹ : ℂˣ) : ℂ) * X else 1) ^ n := by
  rw [aProduct, Finsupp.sum, Finsupp.prod]
  induction β.support using Finset.induction_on generalizing top with
  | empty => simp
  | @insert x s hx ih =>
    have hn : ∀ (m : ℕ) (t : I × ℂˣ →₀ ℤ),
        baxterSeries C q (t - m • aExponent C q x.1 x.2) i = baxterSeries C q t i *
          (if i = x.1 then 1 - PowerSeries.C ((x.2⁻¹ : ℂˣ) : ℂ) * X else 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        intro t
        rw [succ_nsmul, ← sub_sub, baxterSeries_sub_aExponent hC hind hgcd hq, ihm, pow_succ,
          mul_assoc]
    rw [Finset.sum_insert hx, Finset.prod_insert hx, ← sub_sub, ih, hn, mul_assoc]

/-- The polynomial `∏ (1 - z / c)` of the points `c` with multiplicities `β` at the node `i`. -/
theorem exists_polynomial_baxterSeries_sub_aProduct (top : I × ℂˣ →₀ ℤ) (β : I × ℂˣ →₀ ℕ)
    (i : I) :
    ∃ P : Polynomial ℂ, P.coeff 0 = 1 ∧ P.natDegree = β.mapDomain Prod.fst i ∧
      baxterSeries C q (top - aProduct C q β) i = baxterSeries C q top i * (P : PowerSeries ℂ) := by
  classical
  set p : I × ℂˣ → Polynomial ℂ := fun x =>
    if i = x.1 then 1 - Polynomial.C ((x.2⁻¹ : ℂˣ) : ℂ) * Polynomial.X else 1
  have hp0 : ∀ x, (p x).coeff 0 = 1 := fun x => by
    by_cases hx : i = x.1 <;> simp [p, hx]
  have hpd : ∀ x, (p x).natDegree = if i = x.1 then 1 else 0 := fun x => by
    by_cases hx : i = x.1
    · simp only [p, if_pos hx]
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp)
          (Polynomial.natDegree_C_mul_le _ _ |>.trans Polynomial.natDegree_X_le))) ?_
      simp [Polynomial.coeff_one]
    · simp [p, hx]
  have hne : ∀ x, p x ≠ 0 := fun x h => by simpa [h] using hp0 x
  refine ⟨β.prod fun x n => p x ^ n, ?_, ?_, ?_⟩
  · rw [Finsupp.prod, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, hp0, one_pow]
  · rw [Finsupp.prod, Polynomial.natDegree_prod _ _ fun x _ => pow_ne_zero _ (hne x),
      Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Polynomial.natDegree_pow, hpd, Finsupp.single_apply]
    rcases eq_or_ne i x.1 with hx | hx
    · simp [hx]
    · simp [hx, hx.symm]
  · rw [baxterSeries_sub_aProduct hC hind hgcd hq, Finsupp.prod, Finsupp.prod,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply]
    by_cases hx : i = x.1 <;> simp [p, hx]

omit hC hind hgcd hq

/-! ### The substitution of ratios -/

section Ratio

variable {S : Type*} [CommRing S] [Algebra ℂ S]

variable (C q) in
/-- The substitution `Y_{j,c} ↦ g_j(z c q_j⁻¹) / g_j(z c q_j)` in a monomial, with values in the
units. -/
noncomputable def monomialRatio (g : I → PowerSeries S) (hg : ∀ i, constantCoeff (g i) = 1)
    (x : I × ℂˣ →₀ ℤ) : (PowerSeries S)ˣ :=
  x.prod fun p e => ratioUnit 1 (algebraMap ℂ S ((p.2 : ℂ) * ((q : ℂ) ^ C.d p.1)⁻¹))
    (algebraMap ℂ S ((p.2 : ℂ) * (q : ℂ) ^ C.d p.1)) (g p.1) (hg p.1) ^ e

omit [Fintype I] [DecidableEq I] in
/-- An inverse monomial goes to the inverse unit. -/
theorem monomialRatio_neg (g : I → PowerSeries S) (hg : ∀ i, constantCoeff (g i) = 1)
    (x : I × ℂˣ →₀ ℤ) : monomialRatio C q g hg (-x) = (monomialRatio C q g hg x)⁻¹ := by
  rw [monomialRatio, monomialRatio, Finsupp.prod, Finsupp.prod, Finsupp.support_neg,
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p _ => by rw [Finsupp.neg_apply, zpow_neg]

omit [Fintype I] [DecidableEq I] in
/-- The difference of the powers of the two points of a variable. -/
theorem point_pow_sub_point_pow (c : ℂˣ) (j : I) (n : ℕ) :
    ((c : ℂ) * ((q : ℂ) ^ C.d j)⁻¹) ^ n - ((c : ℂ) * (q : ℂ) ^ C.d j) ^ n =
      ((c ^ (n : ℤ) : ℂˣ) : ℂ) *
        -(((q ^ n : ℂˣ) : ℂ) ^ C.d j - (((q ^ n : ℂˣ) : ℂ) ^ C.d j)⁻¹) := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_pow, mul_pow,
    inv_pow, ← pow_mul, ← pow_mul, mul_comm n]
  ring

include hC hind hgcd hq in
/-- For `g = f` the monomial `A_{l,a}` goes to the product of
`((1 - z a q_l/b) / (1 - z a q_l⁻¹/b))^{u_{l,b}}`. -/
theorem monomialRatio_baxterSeries_aExponent (top : I × ℂˣ →₀ ℤ) (l : I) (a : ℂˣ) :
    monomialRatio C q (baxterSeries C q top) (constantCoeff_baxterSeries C q top)
        (aExponent C q l a) =
      top.prod fun x e => (if x.1 = l then linearUnit (a * q ^ C.d l * x.2⁻¹) /
        linearUnit (a * (q ^ C.d l)⁻¹ * x.2⁻¹) else 1) ^ e := by
  have hd : ∀ i j, C.cartan i j < -1 → C.d i = 1 := fun _ _ =>
    d_eq_one_of_cartan_lt_neg_one hC hind hgcd
  -- both sides are exponentials
  have hR : ∀ x : I × ℂˣ, Additive.ofMul
      (if x.1 = l then linearUnit (a * q ^ C.d l * x.2⁻¹) /
        linearUnit (a * (q ^ C.d l)⁻¹ * x.2⁻¹) else 1) =
      expUnit fun r => if x.1 = l then (r : ℂ)⁻¹ *
        (((a * (q ^ C.d l)⁻¹ * x.2⁻¹ : ℂˣ) : ℂ) ^ r -
          ((a * q ^ C.d l * x.2⁻¹ : ℂˣ) : ℂ) ^ r) else 0 := by
    intro x
    by_cases hx : x.1 = l
    · simp only [if_pos hx, ofMul_linearUnit_div]
    · simp only [if_neg hx, ofMul_one]
      exact (map_zero expUnit).symm
  refine Additive.ofMul.injective ?_
  rw [monomialRatio, Finsupp.prod, Finsupp.prod, ofMul_prod, ofMul_prod]
  simp only [ofMul_zpow, ofMul_ratioUnit_baxterSeries, hR, ← map_zsmul, ← map_sum]
  congr 1
  funext r
  rw [Finset.sum_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, zsmul_eq_mul, point_pow_sub_point_pow]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [baxterLog]
  simp only [mul_assoc]
  have h := aExponent_sum (C := C) (q := q) l a r fun j =>
    -(((q ^ r : ℂˣ) : ℂ) ^ C.d j - (((q ^ r : ℂˣ) : ℂ) ^ C.d j)⁻¹) * baxterLog C q top j r
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Finsupp.sum, zpow_natCast] at h
  simp only [zpow_natCast] at h ⊢
  rw [h]
  set δ : I → ℂ := fun j => ((q ^ r : ℂˣ) : ℂ) ^ C.d j - (((q ^ r : ℂˣ) : ℂ) ^ C.d j)⁻¹
    with hδ
  calc ((a ^ r : ℂˣ) : ℂ) * ∑ j, qInt ((q ^ r) ^ C.d j) (C.cartan j l) *
        (-δ j * baxterLog C q top j r)
      = -(((a ^ r : ℂˣ) : ℂ) * δ l *
          ∑ j, quantumCartanMatrix C (q ^ r) l j * baxterLog C q top j r) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [qInt_pow_d_cartan hd]
        linear_combination (-((a ^ r : ℂˣ) : ℂ) * baxterLog C q top j r) *
          sub_inv_mul_quantumCartanMatrix hd (q ^ r) j l
    _ = -(((a ^ r : ℂˣ) : ℂ) * δ l * ((r : ℂ)⁻¹ *
          ∑ x ∈ top.support, (top x : ℂ) * ((x.2⁻¹ ^ r : ℂˣ) : ℂ) *
            if x.1 = l then 1 else 0)) := by
        congr 2
        simp only [baxterLog, Finsupp.sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show (if x.1 = l then (1 : ℂ) else 0) = (1 : Matrix I I ℂ) l x.1 by
          simp [Matrix.one_apply, eq_comm], ← Matrix.mul_nonsing_inv _
          (isUnit_det_quantumCartanMatrix hC hind hgcd hq hr), Matrix.mul_apply, Finset.mul_sum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x.1 = l
        · simp only [if_pos hx, hδ, Units.val_mul, Units.val_inv_eq_inv_val,
            Units.val_pow_eq_pow_val, inv_pow, mul_pow, ← pow_mul, mul_comm r]
          ring
        · simp [if_neg hx]

/-! ### Uniqueness -/

omit [Fintype I] [DecidableEq I] [Algebra ℂ S] in
/-- A product keeps the shape `1 + z^n r`, the constant terms of the `r` adding up. -/
theorem exists_prod_zpow_eq_one_add {ι : Type*} {n : ℕ} (hn : n ≠ 0) (s : Finset ι)
    (p : ι → (PowerSeries S)ˣ) (e : ι → ℤ) (c : ι → S)
    (h : ∀ i ∈ s, ∃ r, (p i : PowerSeries S) = 1 + X ^ n * r ∧ constantCoeff r = c i) :
    ∃ r, ((∏ i ∈ s, p i ^ e i : (PowerSeries S)ˣ) : PowerSeries S) = 1 + X ^ n * r ∧
      constantCoeff r = ∑ i ∈ s, (e i : S) * c i := by
  classical
  have hmul : ∀ {P Q : (PowerSeries S)ˣ} {r r' : PowerSeries S},
      (P : PowerSeries S) = 1 + X ^ n * r → (Q : PowerSeries S) = 1 + X ^ n * r' →
      ∃ t, ((P * Q : (PowerSeries S)ˣ) : PowerSeries S) = 1 + X ^ n * t ∧
        constantCoeff t = constantCoeff r + constantCoeff r' := fun {P Q r r'} hP hQ =>
    ⟨r + r' + X ^ n * (r * r'), by rw [Units.val_mul, hP, hQ]; ring, by simp [hn]⟩
  have hinv : ∀ {P : (PowerSeries S)ˣ} {r : PowerSeries S},
      (P : PowerSeries S) = 1 + X ^ n * r →
      ∃ t, ((P⁻¹ : (PowerSeries S)ˣ) : PowerSeries S) = 1 + X ^ n * t ∧
        constantCoeff t = -constantCoeff r := fun {P r} hP => by
    refine ⟨-(r * (P⁻¹ : (PowerSeries S)ˣ)), ?_, ?_⟩
    · have := P.mul_inv
      linear_combination this - hP * ((P⁻¹ : (PowerSeries S)ˣ) : PowerSeries S)
    · have h1 : constantCoeff ((P⁻¹ : (PowerSeries S)ˣ) : PowerSeries S) = 1 := by
        have := congrArg constantCoeff P.mul_inv
        simpa [hP, hn] using this
      simp [h1]
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r, hr, hrc⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨r', hr', hr'c⟩ := h i (Finset.mem_insert_self i s)
    have hpow : ∀ m : ℤ, ∃ t, ((p i ^ m : (PowerSeries S)ˣ) : PowerSeries S) = 1 + X ^ n * t ∧
        constantCoeff t = (m : S) * c i := by
      intro m
      induction m using Int.induction_on with
      | zero => exact ⟨0, by simp, by simp⟩
      | succ m ihm =>
        obtain ⟨t, ht, htc⟩ := ihm
        obtain ⟨u, hu, huc⟩ := hmul ht hr'
        exact ⟨u, by rwa [zpow_add_one], by rw [huc, htc, hr'c]; push_cast; ring⟩
      | pred m ihm =>
        obtain ⟨t, ht, htc⟩ := ihm
        obtain ⟨t', ht', ht'c⟩ := hinv hr'
        obtain ⟨u, hu, huc⟩ := hmul ht ht'
        exact ⟨u, by rwa [zpow_sub_one], by rw [huc, htc, ht'c, hr'c]; push_cast; ring⟩
    obtain ⟨t, ht, htc⟩ := hpow (e i)
    obtain ⟨u, hu, huc⟩ := hmul ht hr
    exact ⟨u, by rw [Finset.prod_insert hi]; exact hu,
      by rw [Finset.sum_insert hi, huc, htc, hrc]⟩

include hC hind hgcd hq in
/-- Series with constant term `1` are determined by their substitution in the `A_{l,a}` at one
point `a`. -/
theorem eq_of_monomialRatio_aExponent {g g' : I → PowerSeries S}
    (hg : ∀ i, constantCoeff (g i) = 1) (hg' : ∀ i, constantCoeff (g' i) = 1) (a : ℂˣ)
    (h : ∀ l, monomialRatio C q g hg (aExponent C q l a) =
      monomialRatio C q g' hg' (aExponent C q l a)) :
    g = g' := by
  have hd : ∀ i j, C.cartan i j < -1 → C.d i = 1 := fun _ _ =>
    d_eq_one_of_cartan_lt_neg_one hC hind hgcd
  suffices ∀ n i, coeff n (g i) = coeff n (g' i) from
    funext fun i => PowerSeries.ext fun n => this n i
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · exact fun i => by simp [hg, hg']
    have hdvd : ∀ i, X ^ n ∣ g i - g' i := fun i =>
      X_pow_dvd_iff.2 fun m hm => by rw [map_sub, ih m hm i, sub_self]
    choose r hr using hdvd
    set c : I → S := fun i => coeff n (g i) - coeff n (g' i) with hc
    have hrc : ∀ i, constantCoeff (r i) = c i := fun i => by
      have := congrArg (coeff n) (hr i)
      rw [map_sub] at this
      change _ = coeff n (g i) - coeff n (g' i)
      rw [this, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply]
    -- the quotient of the two ratios of a variable
    have hvar : ∀ p : I × ℂˣ, ∃ t,
        ((ratioUnit 1 (algebraMap ℂ S ((p.2 : ℂ) * ((q : ℂ) ^ C.d p.1)⁻¹))
            (algebraMap ℂ S ((p.2 : ℂ) * (q : ℂ) ^ C.d p.1)) (g p.1) (hg p.1) /
          ratioUnit 1 (algebraMap ℂ S ((p.2 : ℂ) * ((q : ℂ) ^ C.d p.1)⁻¹))
            (algebraMap ℂ S ((p.2 : ℂ) * (q : ℂ) ^ C.d p.1)) (g' p.1) (hg' p.1) :
              (PowerSeries S)ˣ) : PowerSeries S) = 1 + X ^ n * t ∧
        constantCoeff t = algebraMap ℂ S ((p.2 ^ (n : ℤ) : ℂˣ) : ℂ) *
          (algebraMap ℂ S (-(((q ^ n : ℂˣ) : ℂ) ^ C.d p.1 -
            (((q ^ n : ℂˣ) : ℂ) ^ C.d p.1)⁻¹)) * c p.1) := by
      intro p
      set α := algebraMap ℂ S ((p.2 : ℂ) * ((q : ℂ) ^ C.d p.1)⁻¹) with hα
      set β := algebraMap ℂ S ((p.2 : ℂ) * (q : ℂ) ^ C.d p.1) with hβ
      set U := oneUnit (g p.1) (hg p.1) / oneUnit (g' p.1) (hg' p.1) with hU
      have hquot : ∀ x : S,
          oneUnit (rescale x (g p.1)) ((constantCoeff_rescale x _).trans (hg p.1)) /
              oneUnit (rescale x (g' p.1)) ((constantCoeff_rescale x _).trans (hg' p.1)) =
            Units.map (rescale x).toMonoidHom U := fun x => by
        rw [hU, map_div]
        exact congrArg₂ (· / ·) (Units.ext rfl) (Units.ext rfl)
      set v := ((oneUnit (g' p.1) (hg' p.1))⁻¹ : (PowerSeries S)ˣ) with hv
      have hUt : (U : PowerSeries S) = 1 + X ^ n * (r p.1 * (v : PowerSeries S)) := by
        have h1 : g' p.1 * (v : PowerSeries S) = 1 := (oneUnit (g' p.1) (hg' p.1)).mul_inv
        rw [hU, div_eq_mul_inv, Units.val_mul, ← hv]
        change g p.1 * (v : PowerSeries S) = _
        linear_combination (hr p.1) * (v : PowerSeries S) + h1
      have hv1 : constantCoeff (v : PowerSeries S) = 1 := by
        have := congrArg constantCoeff (oneUnit (g' p.1) (hg' p.1)).mul_inv
        rw [map_mul, map_one, ← hv] at this
        rwa [show constantCoeff ((oneUnit (g' p.1) (hg' p.1) : (PowerSeries S)ˣ) :
          PowerSeries S) = 1 from hg' p.1, one_mul] at this
      have hresc : ∀ x : S, ∃ t,
          ((Units.map (rescale x).toMonoidHom U : (PowerSeries S)ˣ) : PowerSeries S) =
            1 + X ^ n * t ∧ constantCoeff t = x ^ n * c p.1 := fun x => by
        refine ⟨PowerSeries.C (x ^ n) * rescale x (r p.1 * (v : PowerSeries S)), ?_, ?_⟩
        · change rescale x (U : PowerSeries S) = _
          rw [hUt, map_add, map_one, map_mul, map_pow, rescale_X, mul_pow, ← map_pow]
          ring
        · simp [constantCoeff_rescale, hrc, hv1]
      obtain ⟨s, hs, hsc⟩ := exists_prod_zpow_eq_one_add hn Finset.univ
        ![Units.map (rescale α).toMonoidHom U, Units.map (rescale β).toMonoidHom U] ![1, -1]
        ![α ^ n * c p.1, β ^ n * c p.1] (fun k _ => by fin_cases k <;> simpa using hresc _)
      refine ⟨s, ?_, ?_⟩
      · rw [← hs, ratioUnit, ratioUnit, map_one, one_mul, one_mul, div_div_div_comm, hquot,
          hquot]
        simp [Fin.prod_univ_two, div_eq_mul_inv]
      · rw [hsc, ← mul_assoc, ← map_mul, ← point_pow_sub_point_pow, map_sub, map_pow, map_pow,
          ← hα, ← hβ]
        simp [Fin.sum_univ_two]
        ring
    choose t ht htc using hvar
    -- hence `C(q^n)` kills the coefficients
    have hker : ∀ l, ∑ j, algebraMap ℂ S (quantumCartanMatrix C (q ^ n) l j) * c j = 0 := by
      intro l
      obtain ⟨s, hs, hsc⟩ := exists_prod_zpow_eq_one_add hn (aExponent C q l a).support _
        (aExponent C q l a) _ fun p _ => ⟨t p, ht p, htc p⟩
      have hone : ((∏ p ∈ (aExponent C q l a).support,
          (ratioUnit 1 (algebraMap ℂ S ((p.2 : ℂ) * ((q : ℂ) ^ C.d p.1)⁻¹))
            (algebraMap ℂ S ((p.2 : ℂ) * (q : ℂ) ^ C.d p.1)) (g p.1) (hg p.1) /
          ratioUnit 1 (algebraMap ℂ S ((p.2 : ℂ) * ((q : ℂ) ^ C.d p.1)⁻¹))
            (algebraMap ℂ S ((p.2 : ℂ) * (q : ℂ) ^ C.d p.1)) (g' p.1) (hg' p.1)) ^
              aExponent C q l a p : (PowerSeries S)ˣ)) = 1 := by
        simp only [div_zpow, Finset.prod_div_distrib]
        exact div_eq_one.2 (h l)
      rw [hone, Units.val_one, left_eq_add] at hs
      have hs0 : constantCoeff s = 0 := by
        have := congrArg (coeff n) hs
        rwa [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, map_zero,
          coeff_zero_eq_constantCoeff_apply] at this
      rw [hs0] at hsc
      have hsum := aExponent_sum (C := C) (q := q) l a (n : ℤ) fun j => algebraMap ℂ S
        (-(((q ^ n : ℂˣ) : ℂ) ^ C.d j - (((q ^ n : ℂˣ) : ℂ) ^ C.d j)⁻¹)) * c j
      rw [Finsupp.sum, ← hsc] at hsum
      have hne : ((a ^ (n : ℤ) : ℂˣ) : ℂ) *
          -(((q ^ n : ℂˣ) : ℂ) ^ C.d l - (((q ^ n : ℂˣ) : ℂ) ^ C.d l)⁻¹) ≠ 0 := by
        refine mul_ne_zero (Units.ne_zero _) (neg_ne_zero.2 (sub_ne_zero.2 fun e => hq ?_))
        rw [← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val] at e
        have h2 : (q ^ n) ^ C.d l * (q ^ n) ^ C.d l = 1 := by
          nth_rw 2 [Units.ext e]
          rw [mul_inv_cancel]
        rw [← pow_mul, ← pow_add] at h2
        exact isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by have := C.d_pos l; positivity, h2⟩
      refine (IsUnit.mk0 _ hne).map (algebraMap ℂ S) |>.mul_right_eq_zero.1 ?_
      rw [zpow_natCast q n] at hsum
      rw [hsum, map_mul, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, qInt_pow_d_cartan hd]
      congr 2
      linear_combination sub_inv_mul_quantumCartanMatrix hd (q ^ n) j l
    intro i
    have hmat := (quantumCartanMatrix C (q ^ n)).nonsing_inv_mul
      (isUnit_det_quantumCartanMatrix hC hind hgcd hq hn)
    have : c i = 0 := by
      calc c i = ∑ j, algebraMap ℂ S ((1 : Matrix I I ℂ) i j) * c j := by
            simp [Matrix.one_apply, apply_ite (algebraMap ℂ S)]
        _ = ∑ k, algebraMap ℂ S ((quantumCartanMatrix C (q ^ n))⁻¹ i k) *
              ∑ j, algebraMap ℂ S (quantumCartanMatrix C (q ^ n) k j) * c j := by
            simp only [← hmat, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
              mul_assoc]
            exact Finset.sum_comm
        _ = 0 := by simp [hker]
    exact sub_eq_zero.1 this

end Ratio

end GarsideBaxter.Transfer
