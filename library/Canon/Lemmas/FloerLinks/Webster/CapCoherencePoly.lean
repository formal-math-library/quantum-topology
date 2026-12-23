/-
The polynomials met by a strand that passes under a cap.
-/
import Canon.Lemmas.Soergel.Demazure
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div

/-!
# Polynomials of a strand that passes under a cap

When a black strand passes under the red cap of Webster's coevaluation bimodule (Lemma 7.16),
the dots it carries are changed, strand by strand, by a linear map `P` of polynomials in that
dot: multiplication by `Q_{im}` at a strand of another label, and division by the product
`∏ (u - x_b)` over a block of strands of its own label, before and after. This file keeps track of
the degree and of the leading coefficient of `P`, and relates division by `u - x_b` with the
divided differences of the nilHecke relations.

## Main results

* `FloerLinks.Webster.IsPassMap`: the properties kept along the passage.
* `FloerLinks.Webster.IsPassMap.mulRight`, `FloerLinks.Webster.IsPassMap.divBlock`: they
  are kept by the two steps.
* `FloerLinks.Webster.IsPassMap.divByMonic_map`: a divided difference after `P`.
* `FloerLinks.Webster.demazure_eval`, `FloerLinks.Webster.demazure_eval_divByMonic`: divided
  differences as divisions.
-/

namespace FloerLinks.Webster

open Polynomial

section Division

variable {R : Type*} [CommRing R] {p q : R[X]}

/-- Division by a monic polynomial, as a linear map. -/
noncomputable def divMonicHom (hp : p.Monic) : R[X] →ₗ[R] R[X] where
  toFun F := F /ₘ p
  map_add' F G := by
    nontriviality R
    refine (div_modByMonic_unique _ (F %ₘ p + G %ₘ p) hp ⟨?_, ?_⟩).1
    · linear_combination modByMonic_add_div F p + modByMonic_add_div G p
    · exact (degree_add_le _ _).trans_lt
        (max_lt (degree_modByMonic_lt F hp) (degree_modByMonic_lt G hp))
  map_smul' r F := by
    nontriviality R
    refine (div_modByMonic_unique _ (r • (F %ₘ p)) hp ⟨?_, ?_⟩).1
    · rw [RingHom.id_apply, mul_smul_comm, ← smul_add, modByMonic_add_div F p]
    · exact (degree_smul_le r _).trans_lt (degree_modByMonic_lt F hp)

@[simp]
theorem divMonicHom_apply (hp : p.Monic) (F : R[X]) : divMonicHom hp F = F /ₘ p :=
  rfl

/-- Division by two monic polynomials in turn is division by their product. -/
theorem divByMonic_divByMonic (hp : p.Monic) (hq : q.Monic) (F : R[X]) :
    F /ₘ p /ₘ q = F /ₘ (p * q) := by
  nontriviality R
  refine ((div_modByMonic_unique (F /ₘ p /ₘ q) (F %ₘ p + p * (F /ₘ p %ₘ q)) (hp.mul hq)
    ⟨?_, ?_⟩).1).symm
  · linear_combination p * modByMonic_add_div (F /ₘ p) q + modByMonic_add_div F p
  · rw [Monic.degree_mul hq]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_modByMonic_lt F hp).trans_le ?_
      rw [degree_eq_natDegree hp.ne_zero, degree_eq_natDegree hq.ne_zero]
      exact_mod_cast Nat.le_add_right _ _
    · refine (degree_mul_le _ _).trans_lt ?_
      exact WithBot.add_lt_add_left (by simp [degree_eq_bot, hp.ne_zero])
        (degree_modByMonic_lt _ hq)

/-- The coefficient of a quotient from the bound on the degree of the dividend. -/
theorem coeff_divByMonic_of_natDegree_le (hp : p.Monic) {F : R[X]} {m : ℕ}
    (hF : F.natDegree ≤ m + p.natDegree) :
    (F /ₘ p).coeff m = F.coeff (m + p.natDegree) := by
  nontriviality R
  have hm : (F /ₘ p).natDegree ≤ m := by
    rw [natDegree_divByMonic _ hp]; omega
  have h1 : (p * (F /ₘ p)).coeff (p.natDegree + m) = p.coeff p.natDegree * (F /ₘ p).coeff m :=
    coeff_mul_add_eq_of_natDegree_le le_rfl hm
  have h2 : (F %ₘ p).coeff (p.natDegree + m) = 0 := by
    refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt F hp).trans_le ?_)
    rw [degree_eq_natDegree hp.ne_zero]
    exact_mod_cast Nat.le_add_right _ _
  rw [hp.coeff_natDegree, one_mul] at h1
  conv_rhs => rw [← modByMonic_add_div F p, add_comm m, coeff_add, h1, h2, zero_add]

/-- The quotient of `u F` is `u` times the quotient of `F`, up to a constant. -/
theorem exists_X_mul_divByMonic (hp : p.Monic) (F : R[X]) :
    ∃ r, (X * F) /ₘ p = X * (F /ₘ p) + C r := by
  nontriviality R
  refine ⟨((X * (F %ₘ p)) /ₘ p).coeff 0, ?_⟩
  have h0 : ((X * (F %ₘ p)) /ₘ p).natDegree ≤ 0 := by
    rw [natDegree_divByMonic _ hp]
    have h1 : (X * (F %ₘ p)).natDegree ≤ p.natDegree := by
      rcases eq_or_ne p 1 with rfl | h1
      · simp [modByMonic_one]
      · have := natDegree_modByMonic_lt F hp h1
        have h2 := (natDegree_mul_le (p := (X : R[X])) (q := F %ₘ p))
        have h3 := natDegree_X (R := R)
        omega
    omega
  have h2 : X * F = X * (F %ₘ p) + p * (X * (F /ₘ p)) := by
    conv_lhs => rw [← modByMonic_add_div F p]
    ring
  rw [← divMonicHom_apply hp, h2, map_add, divMonicHom_apply, divMonicHom_apply,
    mul_divByMonic_cancel_left _ hp, add_comm]
  rw [← eq_C_of_natDegree_le_zero h0]

/-- A constant added before a division changes the quotient by a constant. -/
theorem exists_C_divByMonic (hp : p.Monic) (r : R) : ∃ r', (C r) /ₘ p = C r' := by
  nontriviality R
  refine ⟨_, eq_C_of_natDegree_le_zero ?_⟩
  rw [natDegree_divByMonic _ hp, natDegree_C, Nat.zero_sub]

end Division

section PassMap

variable {R : Type*} [CommRing R] {n : ℤ} {c : R} {P : R[X] →ₗ[R] R[X]}

/-- The properties kept by the map `P` of the dots of a strand that passes under a cap: `P u^j`
has degree at most `j + n`, with the coefficient `c` there, and `P` commutes with the
multiplication by `u` up to constants. -/
structure IsPassMap (n : ℤ) (c : R) (P : R[X] →ₗ[R] R[X]) : Prop where
  coeff_of_lt : ∀ j m : ℕ, (j : ℤ) + n < m → (P (X ^ j)).coeff m = 0
  coeff_of_eq : ∀ j m : ℕ, (j : ℤ) + n = m → (P (X ^ j)).coeff m = c
  map_X_mul : ∀ F, ∃ r, P (X * F) = X * P F + C r

namespace IsPassMap

/-- At the start `P` multiplies by `u ^ n`. -/
theorem mulLeft_X_pow (n : ℕ) : IsPassMap (n : ℤ) (1 : R) (LinearMap.mulLeft R (X ^ n)) where
  coeff_of_lt j m h := by
    rw [LinearMap.mulLeft_apply, ← pow_add, coeff_X_pow, if_neg (by omega)]
  coeff_of_eq j m h := by
    rw [LinearMap.mulLeft_apply, ← pow_add, coeff_X_pow, if_pos (by omega)]
  map_X_mul F := ⟨0, by simp only [LinearMap.mulLeft_apply, map_zero, add_zero]; ring⟩

/-- A coefficient of the image of a polynomial of bounded degree. -/
theorem coeff_map (h : IsPassMap n c P) {F : R[X]} {d m : ℕ} (hF : F.natDegree ≤ d)
    (hm : (d : ℤ) + n ≤ m) :
    (P F).coeff m = if (d : ℤ) + n = m then F.coeff d * c else 0 := by
  conv_lhs => rw [F.as_sum_range_C_mul_X_pow' (n := d + 1) (by omega)]
  simp only [← smul_eq_C_mul, map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem d (by simp) fun j hj hne => by
    rw [h.coeff_of_lt j m (by have := Finset.mem_range.1 hj; omega), mul_zero]]
  split_ifs with he
  · rw [h.coeff_of_eq d m he]
  · rw [h.coeff_of_lt d m (by omega), mul_zero]

/-- A polynomial of degree `d` goes to one of degree at most `d + n`. -/
theorem natDegree_map_le (h : IsPassMap n c P) {F : R[X]} {d e : ℕ} (hF : F.natDegree ≤ d)
    (he : (d : ℤ) + n ≤ e) : (P F).natDegree ≤ e :=
  natDegree_le_iff_coeff_eq_zero.2 fun m hm => by
    rw [h.coeff_map hF (by omega), if_neg (by omega)]

/-- The step at a strand with another label: multiplication by `Q` before `P`. -/
theorem mulRight (h : IsPassMap n c P) {Qp : R[X]} {d : ℕ} (hd : Qp.natDegree ≤ d) :
    IsPassMap (n + d) (Qp.coeff d * c) (P ∘ₗ LinearMap.mulRight R Qp) := by
  have key : ∀ j : ℕ, (X ^ j * Qp).natDegree ≤ j + d ∧ (X ^ j * Qp).coeff (j + d) = Qp.coeff d :=
    fun j => ⟨(natDegree_mul_le).trans (add_le_add (natDegree_X_pow_le j) hd),
      by rw [add_comm j, coeff_X_pow_mul]⟩
  refine ⟨fun j m hjm => ?_, fun j m hjm => ?_, fun F => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.mulRight_apply,
      h.coeff_map (key j).1 (by push_cast; omega), if_neg (by push_cast; omega)]
  · rw [LinearMap.comp_apply, LinearMap.mulRight_apply,
      h.coeff_map (key j).1 (by push_cast; omega), if_pos (by push_cast; omega), (key j).2]
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc]
    exact h.map_X_mul _

/-- The step at a block of the label of the strand: division by the product `p` of the block
before and after `P`, with a sign for each strand of the block. -/
theorem divBlock (h : IsPassMap n c P) {p : R[X]} (hp : p.Monic) (hn : n ≤ p.natDegree) (e : R) :
    IsPassMap (n - 2 * (p.natDegree : ℤ)) (e * c)
      (e • (divMonicHom hp ∘ₗ P ∘ₗ divMonicHom hp)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  have key : ∀ j m : ℕ, (j : ℤ) + (n - 2 * (p.natDegree : ℤ)) ≤ m →
      ((P (X ^ j /ₘ p)) /ₘ p).coeff m =
        if (j : ℤ) + (n - 2 * (p.natDegree : ℤ)) = m then c else 0 := by
    intro j m hjm
    rcases lt_or_ge j p.natDegree with hj | hj
    · have h0 : (X ^ j : R[X]) /ₘ p = 0 := by
        rw [divByMonic_eq_zero_iff hp, degree_X_pow, degree_eq_natDegree hp.ne_zero]
        exact_mod_cast hj
      rw [h0, map_zero, zero_divByMonic, coeff_zero, if_neg (by omega)]
    · have h1 : ((X ^ j : R[X]) /ₘ p).natDegree ≤ j - p.natDegree := by
        rw [natDegree_divByMonic _ hp, natDegree_X_pow]
      have h2 : ((X ^ j : R[X]) /ₘ p).coeff (j - p.natDegree) = 1 := by
        rw [coeff_divByMonic_of_natDegree_le hp (by rw [natDegree_X_pow]; omega),
          Nat.sub_add_cancel hj, coeff_X_pow, if_pos rfl]
      have h3 : ((j - p.natDegree : ℕ) : ℤ) + n ≤ ((m + p.natDegree : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hj]; omega
      rw [coeff_divByMonic_of_natDegree_le hp (h.natDegree_map_le h1 h3), h.coeff_map h1 h3,
        h2, one_mul]
      refine if_congr ?_ rfl rfl
      push_cast [Nat.cast_sub hj]
      omega
  refine ⟨fun j m hjm => ?_, fun j m hjm => ?_, fun F => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, divMonicHom_apply, coeff_smul]
    rw [key j m (by omega), if_neg (by omega), smul_zero]
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, divMonicHom_apply, coeff_smul]
    rw [key j m (by omega), if_pos hjm, smul_eq_mul]
  · obtain ⟨r, hr⟩ := exists_X_mul_divByMonic hp F
    obtain ⟨r', hr'⟩ := h.map_X_mul (F /ₘ p)
    obtain ⟨r'', hr''⟩ := exists_X_mul_divByMonic hp (P (F /ₘ p))
    have h1 : (P 1).natDegree ≤ p.natDegree :=
      h.natDegree_map_le (d := 0) natDegree_one.le (by simpa using hn)
    have h2 : ((P (C r)) /ₘ p).natDegree ≤ 0 := by
      rw [natDegree_divByMonic _ hp, show (C r : R[X]) = r • 1 by
        rw [smul_eq_C_mul, mul_one], map_smul]
      have := natDegree_smul_le r (P 1)
      omega
    obtain ⟨r₃, hr₃⟩ := exists_C_divByMonic hp r'
    refine ⟨e * (r'' + r₃ + ((P (C r)) /ₘ p).coeff 0), ?_⟩
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, divMonicHom_apply]
    rw [hr, map_add, hr', ← divMonicHom_apply hp (_ + _), map_add, map_add, divMonicHom_apply,
      divMonicHom_apply, divMonicHom_apply, hr'', hr₃, eq_C_of_natDegree_le_zero h2, coeff_C_zero,
      mul_smul_comm, C_mul, C_add, C_add, smul_eq_C_mul, smul_eq_C_mul]
    ring

/-- The divided difference in the dot after `P`. -/
theorem divByMonic_map (h : IsPassMap n c P) (z : R) (F : R[X]) :
    P F /ₘ (X - C z) = P (F /ₘ (X - C z)) + F.eval z • (P 1 /ₘ (X - C z)) := by
  nontriviality R
  have hm := monic_X_sub_C z
  obtain ⟨r, hr⟩ := h.map_X_mul (F /ₘ (X - C z))
  set G := F /ₘ (X - C z) with hG
  have hF : F = (X * G - z • G) + F.eval z • 1 := by
    conv_lhs => rw [← modByMonic_add_div F (X - C z), modByMonic_X_sub_C_eq_C_eval, ← hG]
    simp only [smul_eq_C_mul]
    ring
  have hP : P F = (X - C z) * P G + (C r + F.eval z • P 1) := by
    conv_lhs => rw [hF, map_add, map_sub, map_smul, map_smul, hr]
    simp only [smul_eq_C_mul]
    ring
  rw [hP, ← divMonicHom_apply hm, map_add, map_add, map_smul, divMonicHom_apply,
    divMonicHom_apply, divMonicHom_apply, mul_divByMonic_cancel_left _ hm,
    (divByMonic_eq_zero_iff hm).2 (degree_C_le.trans_lt (by simp [degree_X_sub_C])), zero_add]

/-- At the end `P u^j` is the constant `c`. -/
theorem map_X_pow_eq_C (h : IsPassMap n c P) {j : ℕ} (hj : (j : ℤ) + n = 0) :
    P (X ^ j) = C c := by
  refine Polynomial.ext fun m => ?_
  rcases m with _ | m
  · rw [coeff_C_zero, h.coeff_of_eq j 0 (by simpa using hj)]
  · rw [coeff_C_succ, h.coeff_of_lt j (m + 1) (by push_cast; omega)]

end IsPassMap

end PassMap

section Demazure

open Soergel

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

omit [DecidableEq σ] in
/-- Exchanging two variables in the coefficients and in the value substituted. -/
theorem rename_eval (g : σ → σ) (c : σ) (G : (MvPolynomial σ k)[X]) :
    MvPolynomial.rename g (G.eval (MvPolynomial.X c)) =
      (G.map (MvPolynomial.rename g).toRingHom).eval (MvPolynomial.X (g c)) := by
  have h : (MvPolynomial.rename (R := k) g).toRingHom (MvPolynomial.X c) =
      MvPolynomial.X (g c) := MvPolynomial.rename_X g c
  rw [← h, eval_map, eval₂_hom]
  rfl

/-- The divided difference in two variables of the value at the second one of a polynomial with
invariant coefficients: minus the value at the first one of the quotient by the second. -/
theorem demazure_eval {a b : σ} (hab : a ≠ b) {G : (MvPolynomial σ k)[X]}
    (hG : G.map (MvPolynomial.rename (Equiv.swap a b)).toRingHom = G) :
    demazure a b (G.eval (MvPolynomial.X b)) =
      -(G /ₘ (X - C (MvPolynomial.X b : MvPolynomial σ k))).eval (MvPolynomial.X a) := by
  refine demazure_eq_of_mul_eq hab ?_
  rw [rename_eval, hG, Equiv.swap_apply_right]
  have h := congrArg (eval (MvPolynomial.X a : MvPolynomial σ k))
    (modByMonic_add_div G (X - C (MvPolynomial.X b : MvPolynomial σ k)))
  rw [eval_add, modByMonic_X_sub_C_eq_C_eval, eval_C, eval_mul, eval_sub, eval_X, eval_C] at h
  linear_combination -h

/-- The divided difference in two variables of a quotient by the first one is the quotient by
both, for invariant coefficients and the value at a third variable. -/
theorem demazure_eval_divByMonic {a b c : σ} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    {G : (MvPolynomial σ k)[X]}
    (hG : G.map (MvPolynomial.rename (Equiv.swap a b)).toRingHom = G) :
    demazure a b ((G /ₘ (X - C (MvPolynomial.X a : MvPolynomial σ k))).eval (MvPolynomial.X c)) =
      (G /ₘ ((X - C (MvPolynomial.X a : MvPolynomial σ k)) *
        (X - C (MvPolynomial.X b : MvPolynomial σ k)))).eval
        (MvPolynomial.X c) := by
  nontriviality MvPolynomial σ k
  refine demazure_eq_of_mul_eq hab ?_
  rw [rename_eval, Equiv.swap_apply_of_ne_of_ne hca hcb,
    map_divByMonic _ (monic_X_sub_C _), hG, Polynomial.map_sub, map_X, map_C]
  have hs : (MvPolynomial.rename (Equiv.swap a b)).toRingHom (MvPolynomial.X a :
      MvPolynomial σ k) =
      MvPolynomial.X b := by
    show MvPolynomial.rename (Equiv.swap a b) (MvPolynomial.X a) = _
    rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
  rw [hs]
  set x : MvPolynomial σ k := MvPolynomial.X a
  set y : MvPolynomial σ k := MvPolynomial.X b
  set p : (MvPolynomial σ k)[X] := (X - C x) * (X - C y) with hp
  have hpm : p.Monic := (monic_X_sub_C x).mul (monic_X_sub_C y)
  have key : ∀ z : (MvPolynomial σ k)[X], z.Monic → z.natDegree = 1 →
      ∀ w : (MvPolynomial σ k)[X], p = z * w →
      G /ₘ z = w * (G /ₘ p) + C ((G %ₘ p).coeff 1) := by
    intro z hz hz1 w hw
    have h1 : G %ₘ p = C ((G %ₘ p).coeff 1) * X + C ((G %ₘ p).coeff 0) := by
      refine eq_X_add_C_of_natDegree_le_one ?_
      have := natDegree_modByMonic_le G hpm
      have hp2 : p.natDegree = 2 := by
        rw [hp, (monic_X_sub_C x).natDegree_mul (monic_X_sub_C y), natDegree_X_sub_C,
          natDegree_X_sub_C]
      have h2 := natDegree_modByMonic_lt G hpm (fun h => by simp [h] at hp2)
      omega
    obtain ⟨r, hr⟩ : ∃ r, z = X + C r := by
      refine ⟨z.coeff 0, ?_⟩
      have := eq_X_add_C_of_natDegree_le_one hz1.le
      rwa [show z.coeff 1 = 1 by rw [← hz1]; exact hz.coeff_natDegree, C_1, one_mul] at this
    refine (div_modByMonic_unique _
      (C ((G %ₘ p).coeff 0) - C ((G %ₘ p).coeff 1) * C r) hz ⟨?_, ?_⟩).1
    · have h2 := modByMonic_add_div G p
      rw [h1] at h2
      rw [hr] at hw ⊢
      linear_combination h2 - (G /ₘ p) * hw
    · rw [← C_mul, ← C_sub]
      exact degree_C_le.trans_lt (by rw [degree_eq_natDegree hz.ne_zero, hz1]; simp)
  rw [key _ (monic_X_sub_C x) (natDegree_X_sub_C x) _ hp,
    key _ (monic_X_sub_C y) (natDegree_X_sub_C y) (X - C x) (by rw [hp]; ring)]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C]
  ring

/-- The product of `u - x_b` over a set of variables. -/
noncomputable def blockPoly (s : Finset σ) : (MvPolynomial σ k)[X] :=
  ∏ b ∈ s, (X - C (MvPolynomial.X b))

omit [DecidableEq σ] in
/-- The product over a set of variables is monic. -/
theorem monic_blockPoly (s : Finset σ) : (blockPoly s : (MvPolynomial σ k)[X]).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

omit [DecidableEq σ] in
/-- The degree of the product is the number of variables. -/
theorem natDegree_blockPoly [Nontrivial k] (s : Finset σ) :
    (blockPoly s : (MvPolynomial σ k)[X]).natDegree = s.card := by
  rw [blockPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

/-- One more variable. -/
theorem blockPoly_insert {s : Finset σ} {b : σ} (hb : b ∉ s) :
    (blockPoly (insert b s) : (MvPolynomial σ k)[X]) = (X - C (MvPolynomial.X b)) * blockPoly s :=
  Finset.prod_insert hb

/-- Renaming the coefficients of the product renames the set of variables. -/
theorem map_blockPoly (e : Equiv.Perm σ) (s : Finset σ) :
    (blockPoly s : (MvPolynomial σ k)[X]).map (MvPolynomial.rename e).toRingHom =
      blockPoly (s.image e) := by
  rw [blockPoly, blockPoly, Polynomial.map_prod, Finset.prod_image e.injective.injOn]
  exact Finset.prod_congr rfl fun b _ => by
    rw [Polynomial.map_sub, map_X, map_C]
    exact congrArg (fun r => X - C r) (MvPolynomial.rename_X _ _)

end Demazure

end FloerLinks.Webster
