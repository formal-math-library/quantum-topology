import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.StringKernel

/-!
# The derivations that define a reflection

On the kernel `K` of the derivation at `i`: the map `lowerQ` of the relation of the new generator
with `K`, and the derivations `reflectD` that the reflected braiding gives.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.reflectD_mul`: they are skew derivations on `K`.
* `GarsideBaxter.FiniteGeneration.Pointed.reflectD_twistQ`, `reflectD_lowerQ`: their relations
  with the new generator.
* `GarsideBaxter.FiniteGeneration.Pointed.reflectD_string`: their values on the top strings.
-/

noncomputable section

open FreeAlgebra Finset

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] (q : ι → ι → k) (i : ι)

/-- The twist of the new generator on the kernel. -/
def twistQ : NullQuotient q →ₐ[k] NullQuotient q := scaleQ q fun l => (q l i)⁻¹

/-- The derivation of the new generator on the kernel. -/
def lowerQ : NullQuotient q →ₗ[k] NullQuotient q := leftQ q i ∘ₗ (twistQ q i).toLinearMap

/-- The scaling of the reflected generator `a` on the kernel. -/
def reflectScale [Fintype ι] (a l : ι) : k :=
  bichar q (reflectBasis q i a) (Pi.single l 1)

/-- The scalar of the reflected generator `a` on the new generator. -/
def reflectTwist [Fintype ι] (a : ι) : k :=
  bichar q (reflectBasis q i a) (-Pi.single i 1)

/-- The normalisation of a derivation of the reflection. -/
def reflectNorm (j : ι) : k :=
  stringCoeff q i j (stringLength q i j) *
    ∏ r ∈ range (stringLength q i j), ∑ s ∈ range (r + 1), q i i ^ s

/-- The derivation of the reflected generator `a` on the kernel. -/
def reflectD (a : ι) : NullQuotient q →ₗ[k] NullQuotient q :=
  if a = i then adQ q i ∘ₗ (scaleQ q fun l => (q i l)⁻¹).toLinearMap
  else (reflectNorm q i a)⁻¹ •
    (((rightQ q i) ^ stringLength q i a : Module.End k (NullQuotient q)) ∘ₗ rightQ q a)

variable {q i}

/-- The lowering derivation is the twist followed by the left derivation. -/
theorem lowerQ_apply (b : NullQuotient q) : lowerQ q i b = leftQ q i (twistQ q i b) := rfl

/-- The derivation of the new generator is a twisted adjoint. -/
theorem reflectD_self (b : NullQuotient q) :
    reflectD q i i b = adQ q i (scaleQ q (fun l => (q i l)⁻¹) b) := by
  simp [reflectD]

/-- The derivation of another reflected generator. -/
theorem reflectD_of_ne {a : ι} (ha : a ≠ i) (b : NullQuotient q) :
    reflectD q i a b =
      (reflectNorm q i a)⁻¹ • ((rightQ q i) ^ stringLength q i a) (rightQ q a b) := by
  simp [reflectD, ha]

/-- The twist preserves the kernel. -/
theorem twistQ_mem_derivKer {b : NullQuotient q} (hb : b ∈ derivKer q i) :
    twistQ q i b ∈ derivKer q i :=
  scaleQ_mem_derivKer _ hb

/-- The lowering operator preserves the kernel. -/
theorem lowerQ_mem_derivKer {b : NullQuotient q} (hb : b ∈ derivKer q i) :
    lowerQ q i b ∈ derivKer q i := by
  rw [mem_derivKer, lowerQ_apply, ← leftQ_rightQ, mem_derivKer.1 (twistQ_mem_derivKer hb),
    map_zero]

/-- Powers of the derivation on a product with a member of the kernel on the left. -/
theorem rightQ_pow_mul_left {a : NullQuotient q} (ha : a ∈ derivKer q i) (b : NullQuotient q)
    (n : ℕ) : ((rightQ q i) ^ n) (a * b) = a * ((rightQ q i) ^ n) b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, rightQ_mul, mem_derivKer.1 ha,
      zero_mul, zero_add, ih]

/-- Powers of the derivation on a product with a member of the kernel on the right. -/
theorem rightQ_pow_mul_right (a : NullQuotient q) {b : NullQuotient q} (hb : b ∈ derivKer q i)
    (n : ℕ) : ((rightQ q i) ^ n) (a * b) =
      ((rightQ q i) ^ n) a * scaleQ q (fun l => q i l ^ n) b := by
  induction n generalizing a b with
  | zero => simp [show (fun _ : ι => (1 : k)) = 1 from rfl, scaleQ_one]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, rightQ_mul, mem_derivKer.1 hb,
      mul_zero, add_zero, ih _ (scaleQ_mem_derivKer _ hb), scaleQ_scaleQ]
    congr 3
    ext l
    simp [pow_succ]

/-- The iterated derivation of a power of the generator. -/
theorem rightQ_pow_gen_pow (n : ℕ) :
    ((rightQ q i) ^ n) (gen q i ^ n) =
      (∏ r ∈ range n, ∑ s ∈ range (r + 1), q i i ^ s) • 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, gen, ← map_pow, rightQ_nullMk, rightD_ι_pow, if_pos rfl,
      map_smul, map_smul, map_pow, ← gen, ih, smul_smul, prod_range_succ, mul_comm]

/-- Iterated derivations commute with scalings up to a scalar. -/
theorem rightQ_pow_scaleQ (n : ℕ) (c : ι → k) (b : NullQuotient q) :
    ((rightQ q i) ^ n) (scaleQ q c b) = c i ^ n • scaleQ q c (((rightQ q i) ^ n) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, map_smul, rightQ_scaleQ,
      smul_smul, ← pow_succ]

/-- Iterated right derivations commute with left derivations. -/
theorem rightQ_pow_leftQ (n : ℕ) (b : NullQuotient q) :
    ((rightQ q i) ^ n) (leftQ q i b) = leftQ q i (((rightQ q i) ^ n) b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, leftQ_rightQ]

/-- The twist scales a string. -/
theorem twistQ_string (j : ι) (n : ℕ) :
    twistQ q i (string q i j n) = ((q i i)⁻¹ ^ n * (q j i)⁻¹) • string q i j n :=
  scaleQ_string q _ i j n

/-- A scaling by ones is the identity. -/
theorem scaleQ_eq_self {c : ι → k} (h : ∀ l, c l = 1) (b : NullQuotient q) :
    scaleQ q c b = b := by
  rw [show c = 1 from funext h, scaleQ_one]

/-- The lowering operator is a twisted derivation. -/
theorem lowerQ_mul (hq : IsLargeBraiding q) (a b : NullQuotient q) :
    lowerQ q i (a * b) = lowerQ q i a * twistQ q i b + a * lowerQ q i b := by
  rw [lowerQ_apply, lowerQ_apply, lowerQ_apply, map_mul, leftQ_mul]
  congr 2
  rw [twistQ, scaleQ_scaleQ]
  exact scaleQ_eq_self (fun l => by simp [mul_inv_cancel₀ (hq.ne_zero l i)]) a

variable [Fintype ι]

/-- The bicharacter at a reflected simple degree. -/
theorem bichar_reflectBasis_of_ne (hq : IsLargeBraiding q) {a : ι} (ha : a ≠ i) (w : ι → ℤ) :
    bichar q (reflectBasis q i a) w =
      bichar q (Pi.single i 1) w ^ stringLength q i a * bichar q (Pi.single a 1) w := by
  rw [reflectBasis_of_ne q ha, bichar_add_left hq.ne_zero, bichar_zsmul_left, zpow_natCast,
    mul_comm]

/-- The scaling of the new generator. -/
theorem reflectScale_self : reflectScale q i i = fun l => (q i l)⁻¹ := by
  ext l
  rw [reflectScale, reflectBasis_self, bichar_neg_left, bichar_single_single]

/-- The twist of the new generator with itself. -/
theorem reflectTwist_self : reflectTwist q i i = q i i := by
  rw [reflectTwist, reflectBasis_self, bichar_neg_left, bichar_neg_right, bichar_single_single,
    inv_inv]

/-- The scaling of another reflected generator. -/
theorem reflectScale_of_ne (hq : IsLargeBraiding q) {a : ι} (ha : a ≠ i) :
    reflectScale q i a = fun l => q i l ^ stringLength q i a * q a l := by
  ext l
  rw [reflectScale, bichar_reflectBasis_of_ne hq ha, bichar_single_single, bichar_single_single]

/-- The twist of another reflected generator. -/
theorem reflectTwist_of_ne (hq : IsLargeBraiding q) {a : ι} (ha : a ≠ i) :
    reflectTwist q i a = (q i i ^ stringLength q i a)⁻¹ * (q a i)⁻¹ := by
  rw [reflectTwist, bichar_reflectBasis_of_ne hq ha, bichar_neg_right, bichar_neg_right,
    bichar_single_single, bichar_single_single, inv_pow]

/-- The twist and the scaling at the reflected vertex are inverse. -/
theorem reflectTwist_mul_reflectScale (hq : IsLargeBraiding q) (a : ι) :
    reflectScale q i a i * reflectTwist q i a = 1 := by
  rw [reflectScale, reflectTwist, ← bichar_add_right hq.ne_zero, add_neg_cancel]
  simp [bichar]

/-- The rule of Leibniz of a derivation of the reflection. -/
theorem reflectD_mul (hq : IsLargeBraiding q) (a : ι) {b c : NullQuotient q}
    (hb : b ∈ derivKer q i) (hc : c ∈ derivKer q i) :
    reflectD q i a (b * c) = reflectD q i a b * scaleQ q (reflectScale q i a) c +
      b * reflectD q i a c := by
  by_cases ha : a = i
  · subst ha
    rw [reflectD_self, reflectD_self, reflectD_self, map_mul, adQ_mul, reflectScale_self]
    congr 2
    rw [scaleQ_scaleQ]
    exact scaleQ_eq_self (fun l => by simp [mul_inv_cancel₀ (hq.ne_zero a l)]) b
  · rw [reflectD_of_ne ha, reflectD_of_ne ha, reflectD_of_ne ha, rightQ_mul, map_add,
      rightQ_pow_mul_right _ (scaleQ_mem_derivKer _ hc), rightQ_pow_mul_left hb, scaleQ_scaleQ,
      reflectScale_of_ne hq ha, smul_add, smul_mul_assoc, mul_smul_comm]
    rfl

omit [Fintype ι] in
/-- The reflected derivations kill one. -/
theorem reflectD_one (a : ι) : reflectD q i a 1 = 0 := by
  by_cases ha : a = i
  · subst ha
    simp [reflectD_self, adQ_apply]
  · simp [reflectD_of_ne ha]

/-- The relation of a derivation of the reflection with the twist. -/
theorem reflectD_twistQ (hq : IsLargeBraiding q) (a : ι) (b : NullQuotient q) :
    reflectD q i a (twistQ q i b) = reflectTwist q i a • twistQ q i (reflectD q i a b) := by
  by_cases ha : a = i
  · subst ha
    rw [reflectD_self, reflectD_self, reflectTwist_self, twistQ,
      scaleQ_scaleQ, mul_comm, ← scaleQ_scaleQ, ← adQ_scaleQ (i := a) (fun l => (q l a)⁻¹),
      smul_smul, mul_inv_cancel₀ (hq.ne_zero a a), one_smul]
  · rw [reflectD_of_ne ha, reflectD_of_ne ha, twistQ, rightQ_scaleQ, map_smul, rightQ_pow_scaleQ,
      map_smul, reflectTwist_of_ne hq ha]
    simp only [smul_smul, inv_pow]
    congr 1
    ring

/-- The relation of a derivation of the reflection with the derivation of the new generator. -/
theorem reflectD_lowerQ (hq : IsLargeBraiding q) (a : ι) (b : NullQuotient q) :
    reflectD q i a (lowerQ q i b) +
        (if a = i then scaleQ q (reflectScale q i a) (twistQ q i b) else 0) =
      reflectTwist q i a • lowerQ q i (reflectD q i a b) + (if a = i then b else 0) := by
  by_cases ha : a = i
  · subst ha
    have hne := hq.ne_zero a a
    set c : ι → k := fun l => (q a l)⁻¹
    have hc : scaleQ q (q a) (scaleQ q c b) = b := by
      rw [scaleQ_scaleQ]
      exact scaleQ_eq_self (fun l => by simp [c, mul_inv_cancel₀ (hq.ne_zero a l)]) b
    have ht : scaleQ q (fun j => q j a) (twistQ q a b) = b := by
      rw [twistQ, scaleQ_scaleQ]
      exact scaleQ_eq_self (fun l => by simp [mul_inv_cancel₀ (hq.ne_zero l a)]) b
    have h1 : scaleQ q c (lowerQ q a b) = q a a • leftQ q a (twistQ q a (scaleQ q c b)) := by
      rw [twistQ, scaleQ_scaleQ, mul_comm, ← scaleQ_scaleQ, leftQ_scaleQ, smul_smul]
      simp [c, hne, lowerQ_apply, twistQ]
    have h2 : q a a • twistQ q a (adQ q a (scaleQ q c b)) =
        adQ q a (twistQ q a (scaleQ q c b)) := by
      rw [twistQ, ← adQ_scaleQ (i := a) (fun l => (q l a)⁻¹), smul_smul, mul_inv_cancel₀ hne,
        one_smul]
    have h3 : scaleQ q (fun j => q j a) (scaleQ q (q a) (twistQ q a (scaleQ q c b))) = b := by
      rw [twistQ, scaleQ_scaleQ, scaleQ_scaleQ, scaleQ_scaleQ]
      refine scaleQ_eq_self (fun l => ?_) b
      simp only [c, Pi.mul_apply]
      field_simp [hq.ne_zero l a, hq.ne_zero a l]
    rw [if_pos rfl, if_pos rfl, reflectTwist_self, reflectScale_self, reflectD_self, reflectD_self,
      h1, map_smul, lowerQ_apply (adQ q a (scaleQ q c b)), ← map_smul (leftQ q a), h2, leftQ_adQ,
      h3]
    rw [twistQ, scaleQ_scaleQ, scaleQ_scaleQ, mul_comm c]
    abel
  · rw [if_neg ha, if_neg ha, add_zero, add_zero, reflectD_of_ne ha, reflectD_of_ne ha,
      lowerQ_apply, lowerQ_apply, ← leftQ_rightQ, rightQ_pow_leftQ, twistQ, rightQ_scaleQ,
      map_smul, map_smul, rightQ_pow_scaleQ, reflectTwist_of_ne hq ha]
    simp only [map_smul, smul_smul, inv_pow]
    congr 1
    ring

variable [Module.Finite k (NullQuotient q)] [CharZero k]

omit [Fintype ι] [Module.Finite k (NullQuotient q)] [CharZero k] in
/-- A derivation of the reflection on a string, before normalisation. -/
theorem rightQ_pow_rightQ_string {a j : ι} (ha : a ≠ i) (n : ℕ) :
    ((rightQ q i) ^ stringLength q i a) (rightQ q a (string q i j n)) =
      if j = a then stringCoeff q i j n •
        ((rightQ q i) ^ stringLength q i a) (gen q i ^ n) else 0 := by
  rw [rightQ_string ha]
  split_ifs <;> simp

omit [Fintype ι] in
/-- The normalising factor of the reflected derivation is non-zero. -/
theorem reflectNorm_ne_zero (a : ι) : reflectNorm q i a ≠ 0 := by
  have h1 := diag_ne_one (q := q) i
  have hN := orderOf_diag_pos (q := q) i
  refine mul_ne_zero (stringCoeff_ne_zero h1 hN le_rfl) (prod_ne_zero_iff.2 fun r hr => ?_)
  have := mem_range.1 hr
  exact geom_sum_ne_zero (by have := (stringLength_spec h1 hN a).1; omega)

omit [Fintype ι] in
/-- The value of a derivation of the reflection on the top of a string. -/
theorem reflectD_string (a : ι) {j : ι} (hj : j ≠ i) :
    reflectD q i a (string q i j (stringLength q i j)) = if j = a then 1 else 0 := by
  by_cases ha : a = i
  · rw [ha, reflectD_self, scaleQ_string, map_smul, ← string_succ,
      string_eq_zero hj (diag_ne_one (q := q) i) (orderOf_diag_pos i) (Nat.lt_succ_self _),
      smul_zero, if_neg hj]
  · rw [reflectD_of_ne ha, rightQ_pow_rightQ_string ha]
    split_ifs with h
    · subst h
      rw [rightQ_pow_gen_pow, smul_smul, smul_smul, mul_assoc,
        show (reflectNorm q i j)⁻¹ * (stringCoeff q i j (stringLength q i j) *
          ∏ r ∈ range (stringLength q i j), ∑ s ∈ range (r + 1), q i i ^ s) =
          (reflectNorm q i j)⁻¹ * reflectNorm q i j from rfl,
        inv_mul_cancel₀ (reflectNorm_ne_zero j), one_smul]
    · rw [smul_zero]

end GarsideBaxter.FiniteGeneration.Pointed
