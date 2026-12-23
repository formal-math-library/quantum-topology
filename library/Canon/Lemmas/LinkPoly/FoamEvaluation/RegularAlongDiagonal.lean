import Canon.Lemmas.QuantumGroup.Positivity.Operators.Entries
import Canon.Lemmas.Soergel.Demazure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Rational functions regular along a diagonal

The algebra behind the polynomiality of state sums over colourings with denominators built from
the differences `X a - X b`.  A rational function is regular along the diagonal `X a = X b` when
it has a denominator that `X a - X b` does not divide.

* `LinkPoly.FoamEvaluation.regularAlong`: the subring of these functions.
* `LinkPoly.FoamEvaluation.zpow_neg_mul_add_swap_mem_regularAlong`: `(X a - X b) ^ (-e)` times
  `T + (-1) ^ e * swap T` is regular for `e ≤ 1`.
* `LinkPoly.FoamEvaluation.sum_swap_terms_mem_regularAlong`: the sum over all subsets of a finite
  family of such terms, each exchanged or not, is regular.
* `LinkPoly.FoamEvaluation.exists_algebraMap_eq_of_forall_regularAlong`: a function regular along
  all diagonals, with a denominator made of differences of variables, is a polynomial.
* `LinkPoly.FoamEvaluation.exists_isSymmetric_algebraMap_eq`: if it is also fixed by all
  permutations of the variables, the polynomial is symmetric.
-/

open MvPolynomial Finset

noncomputable section

namespace LinkPoly.FoamEvaluation

variable {σ R : Type*} [CommRing R] [IsDomain R]

/-- The field of rational functions in the variables `σ`. -/
abbrev RatFun (σ R : Type*) [CommRing R] : Type _ := FractionRing (MvPolynomial σ R)

/-- The difference of two variables in the field of rational functions. -/
def diagonal (R : Type*) [CommRing R] (a b : σ) : FractionRing (MvPolynomial σ R) :=
  algebraMap (MvPolynomial σ R) _ (X a - X b)

/-- A difference of two distinct variables is prime, without deciding equality of variables. -/
theorem prime_diagonal {a b : σ} (hab : a ≠ b) : Prime (X a - X b : MvPolynomial σ R) := by
  classical exact QuantumGroup.PositivityRoute.prime_X_sub_X hab.symm

/-- A difference of two distinct variables does not divide `1`. -/
theorem not_diagonal_dvd_one {a b : σ} (hab : a ≠ b) : ¬(X a - X b : MvPolynomial σ R) ∣ 1 :=
  fun h =>
  (prime_diagonal hab).not_isUnit (isUnit_of_dvd_one h)

/-- The difference of two distinct variables is a nonzero rational function. -/
theorem diagonal_ne_zero {a b : σ} (hab : a ≠ b) : diagonal R a b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial σ R) (RatFun σ R))).2
    (prime_diagonal hab).ne_zero

/-- The rational functions with a denominator that is not divisible by `X a - X b`. -/
def regularAlong (a b : σ) : Subring (RatFun σ R) where
  carrier := {x | ∀ _ : a ≠ b, ∃ A B : MvPolynomial σ R, ¬(X a - X b : MvPolynomial σ R) ∣ B ∧
    x * algebraMap _ (RatFun σ R) B = algebraMap _ (RatFun σ R) A}
  one_mem' := by
    intro hab
    refine ⟨1, 1, ?_, ?_⟩
    · exact not_diagonal_dvd_one hab
    · rw [one_mul]
  zero_mem' := by
    intro hab
    refine ⟨0, 1, ?_, ?_⟩
    · exact not_diagonal_dvd_one hab
    · rw [zero_mul, map_zero]
  mul_mem' {x y} hx hy hab := by
    obtain ⟨A, B, hB, h⟩ := hx hab
    obtain ⟨C, D, hD, h'⟩ := hy hab
    refine ⟨A * C, B * D, fun hd => ?_, ?_⟩
    · exact ((prime_diagonal hab).dvd_mul.1 hd).elim hB hD
    · rw [map_mul, map_mul, ← h, ← h']; ring
  add_mem' {x y} hx hy hab := by
    obtain ⟨A, B, hB, h⟩ := hx hab
    obtain ⟨C, D, hD, h'⟩ := hy hab
    refine ⟨A * D + C * B, B * D, fun hd => ?_, ?_⟩
    · exact ((prime_diagonal hab).dvd_mul.1 hd).elim hB hD
    · rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring
  neg_mem' {x} hx hab := by
    obtain ⟨A, B, hB, h⟩ := hx hab
    exact ⟨-A, B, hB, by rw [map_neg, ← h]; ring⟩

/-- A polynomial is regular along every diagonal. -/
theorem algebraMap_mem_regularAlong (a b : σ) (A : MvPolynomial σ R) :
    algebraMap _ (RatFun σ R) A ∈ regularAlong (R := R) a b := fun hab =>
  ⟨A, 1, not_diagonal_dvd_one hab, by rw [map_one, mul_one]⟩

/-- The inverse of a polynomial that `X a - X b` does not divide is regular along `X a = X b`. -/
theorem inv_algebraMap_mem_regularAlong {a b : σ} {B : MvPolynomial σ R}
    (hB : ¬(X a - X b : MvPolynomial σ R) ∣ B) :
    (algebraMap _ (RatFun σ R) B)⁻¹ ∈ regularAlong (R := R) a b := fun _ => by
  refine ⟨1, B, hB, ?_⟩
  have hB0 : B ≠ 0 := fun h => hB (h ▸ dvd_zero _)
  rw [map_one, inv_mul_cancel₀ (by simpa using hB0)]

/-- A difference of two variables does not divide the difference of another pair. -/
theorem not_X_sub_X_dvd_X_sub_X {a b h l : σ} (hhl : h ≠ l)
    (hne : (h, l) ≠ (a, b)) (hne' : (h, l) ≠ (b, a)) :
    ¬(X a - X b : MvPolynomial σ R) ∣ X h - X l := by
  classical
  intro hd
  obtain ⟨v, hv, hva, hvb⟩ : ∃ v, (v = h ∨ v = l) ∧ v ≠ a ∧ v ≠ b := by
    by_cases h1 : h = a
    · refine ⟨l, Or.inr rfl, fun e => hhl (h1.trans e.symm), fun e => hne (by rw [h1, e])⟩
    · by_cases h2 : h = b
      · exact ⟨l, Or.inr rfl, fun e => hne' (by rw [h2, e]), fun e => hhl (h2.trans e.symm)⟩
      · exact ⟨h, Or.inl rfl, h1, h2⟩
  have h' := map_dvd (MvPolynomial.eval fun u => if u = v then (1 : R) else 0) hd
  rw [map_sub, map_sub, eval_X, eval_X, eval_X, eval_X, if_neg hva.symm, if_neg hvb.symm,
    sub_zero, zero_dvd_iff] at h'
  rcases hv with rfl | rfl
  · simp [hhl.symm] at h'
  · simp [hhl] at h'

/-- An integral power of the difference of another pair is regular along `X a = X b`. -/
theorem zpow_diagonal_mem_regularAlong {a b h l : σ} (hhl : h ≠ l)
    (hne : (h, l) ≠ (a, b)) (hne' : (h, l) ≠ (b, a)) (n : ℤ) :
    diagonal R h l ^ n ∈ regularAlong (R := R) a b := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]
    exact pow_mem (algebraMap_mem_regularAlong a b _) m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem (inv_algebraMap_mem_regularAlong
      (not_X_sub_X_dvd_X_sub_X hhl hne hne')) m

/-- The automorphism of the rational functions which permutes the variables. -/
def permuteVars (π : Equiv.Perm σ) : RatFun σ R ≃+* RatFun σ R :=
  IsFractionRing.ringEquivOfRingEquiv (renameEquiv R π).toRingEquiv

omit [IsDomain R] in
/-- Permuting variables of a polynomial seen as a rational function is renaming them. -/
@[simp]
theorem permuteVars_algebraMap (π : Equiv.Perm σ) (A : MvPolynomial σ R) :
    permuteVars (R := R) π (algebraMap _ (RatFun σ R) A) =
      algebraMap _ (RatFun σ R) (rename π A) := by
  simp [permuteVars]

omit [IsDomain R] in
/-- A permutation of the variables carries a diagonal to a diagonal. -/
@[simp]
theorem permuteVars_diagonal (π : Equiv.Perm σ) (a b : σ) :
    permuteVars (R := R) π (diagonal R a b) = diagonal R (π a) (π b) := by
  simp [diagonal]

/-- Permuting variables twice is permuting by the product. -/
theorem permuteVars_mul (π ρ : Equiv.Perm σ) (x : RatFun σ R) :
    permuteVars (R := R) (π * ρ) x = permuteVars π (permuteVars ρ x) := by
  obtain ⟨A, B, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ R) x
  simp [map_div₀, rename_rename]

/-- The identical permutation fixes every rational function. -/
theorem permuteVars_one (x : RatFun σ R) : permuteVars (R := R) (1 : Equiv.Perm σ) x = x := by
  obtain ⟨A, B, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ R) x
  simp [map_div₀]

/-- Regularity is carried along by a permutation of the variables. -/
theorem permuteVars_mem_regularAlong (π : Equiv.Perm σ) {a b : σ} {x : RatFun σ R}
    (hx : x ∈ regularAlong (R := R) a b) :
    permuteVars π x ∈ regularAlong (R := R) (π a) (π b) := fun hab => by
  obtain ⟨A, B, hB, h⟩ := hx fun e => hab (congrArg π e)
  refine ⟨rename π A, rename π B, fun hd => hB ?_, ?_⟩
  · simpa [rename_rename] using map_dvd (rename (R := R) π.symm) hd
  · rw [← permuteVars_algebraMap, ← permuteVars_algebraMap, ← map_mul, h]

/-- Exchanging `X a` and `X b` preserves regularity along `X a = X b`. -/
theorem swap_mem_regularAlong [DecidableEq σ] {a b : σ} {x : RatFun σ R}
    (hx : x ∈ regularAlong (R := R) a b) :
    permuteVars (Equiv.swap a b) x ∈ regularAlong (R := R) a b := fun hab => by
  obtain ⟨A, B, hB, h⟩ := hx hab
  refine ⟨rename (Equiv.swap a b) A, rename (Equiv.swap a b) B, fun hd => hB ?_, ?_⟩
  · have h1 := map_dvd (rename (R := R) (Equiv.swap a b)) hd
    simp only [rename_rename, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ← Equiv.Perm.coe_mul, Equiv.swap_mul_self, Equiv.Perm.coe_one, rename_id_apply] at h1
    rwa [← neg_sub (X b : MvPolynomial σ R), neg_dvd]
  · rw [← permuteVars_algebraMap, ← permuteVars_algebraMap, ← map_mul, h]

/-- `T - swap T` is `X a - X b` times a regular function. -/
theorem inv_mul_sub_swap_mem_regularAlong [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    {x : RatFun σ R}
    (hx : x ∈ regularAlong (R := R) a b) :
    (diagonal R a b)⁻¹ * (x - permuteVars (Equiv.swap a b) x) ∈
      regularAlong (R := R) a b := by
  obtain ⟨A, B, hB, h⟩ := hx hab
  set τ := rename (R := R) (Equiv.swap a b) with hτ
  obtain ⟨C, hC⟩ := Soergel.exists_mul_eq_sub_rename_swap a b (A * τ B)
  have hB' : ¬(X a - X b : MvPolynomial σ R) ∣ τ B := fun hd => hB (by
    have h1 := map_dvd τ hd
    simp only [hτ, rename_rename, map_sub, rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_right, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self, Equiv.Perm.coe_one,
      rename_id_apply] at h1
    rwa [← neg_sub (X b : MvPolynomial σ R), neg_dvd])
  refine fun _ => ⟨C, B * τ B, fun hd => ?_, ?_⟩
  · exact ((prime_diagonal hab).dvd_mul.1 hd).elim hB hB'
  · have hd0 : algebraMap (MvPolynomial σ R) (RatFun σ R) (X a - X b) ≠ 0 := by
      exact diagonal_ne_zero (R := R) hab
    have hτx : permuteVars (Equiv.swap a b) x * algebraMap _ (RatFun σ R) (τ B) =
        algebraMap _ (RatFun σ R) (τ A) := by
      rw [← permuteVars_algebraMap, ← permuteVars_algebraMap, ← map_mul, h]
    have key : algebraMap _ (RatFun σ R) (X a - X b : MvPolynomial σ R) *
        algebraMap _ (RatFun σ R) C =
        algebraMap _ (RatFun σ R) A * algebraMap _ (RatFun σ R) (τ B) -
          algebraMap _ (RatFun σ R) (τ A) * algebraMap _ (RatFun σ R) B := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_sub, hC]
      simp [hτ, rename_rename, ← Equiv.Perm.coe_mul]
    rw [diagonal, map_mul]
    apply mul_left_cancel₀ hd0
    rw [key, ← h, ← hτx]
    simp only [mul_assoc, mul_inv_cancel_left₀ hd0]
    ring

/-- One factor of the Kempe sum is regular: only the case `e = 1` uses antisymmetry. -/
theorem zpow_neg_mul_add_swap_mem_regularAlong [DecidableEq σ] {a b : σ} (hab : a ≠ b) {e : ℤ}
    (he : e ≤ 1) {x : RatFun σ R} (hx : x ∈ regularAlong (R := R) a b) :
    diagonal R a b ^ (-e) * (x + (-1) ^ e * permuteVars (Equiv.swap a b) x) ∈
      regularAlong (R := R) a b := by
  rcases he.lt_or_eq with he | rfl
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e by omega)
    have hsign : (-1 : RatFun σ R) ^ e ∈ regularAlong (R := R) a b := by
      rcases Int.even_or_odd e with h | h
      · rw [h.neg_one_zpow]; exact one_mem _
      · rw [h.neg_one_zpow]; exact neg_mem (one_mem _)
    rw [hm, zpow_natCast]
    exact mul_mem (pow_mem (algebraMap_mem_regularAlong a b _) m)
      (add_mem hx (mul_mem hsign (swap_mem_regularAlong hx)))
  · simpa [← sub_eq_add_neg] using inv_mul_sub_swap_mem_regularAlong hab hx

/-- The Kempe sum: over all subsets of a family of terms, exchange `X a` and `X b` in the chosen
terms, with sign `(-1) ^ e` for each. -/
theorem sum_swap_terms_mem_regularAlong [DecidableEq σ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : σ} (hab : a ≠ b) (e : ι → ℤ) (he : ∀ s, e s ≤ 1) (T : ι → RatFun σ R)
    (hT : ∀ s, T s ∈ regularAlong (R := R) a b) :
    diagonal R a b ^ (-∑ s, e s) * ∑ S : Finset ι,
        ((-1) ^ (∑ s ∈ S, e s) * (∏ s ∈ S, permuteVars (Equiv.swap a b) (T s)) *
          ∏ s ∈ Sᶜ, T s) ∈ regularAlong (R := R) a b := by
  have hd : diagonal R a b ≠ 0 := diagonal_ne_zero (R := R) hab
  have hzp : ∀ (x : RatFun σ R), x ≠ 0 → ∀ (f : ι → ℤ) (S : Finset ι),
      x ^ (∑ s ∈ S, f s) = ∏ s ∈ S, x ^ f s := fun x hx f S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert s S hs ih => rw [sum_insert hs, prod_insert hs, zpow_add₀ hx, ih]
  have key : ∑ S : Finset ι, ((-1) ^ (∑ s ∈ S, e s) *
      (∏ s ∈ S, permuteVars (Equiv.swap a b) (T s)) * ∏ s ∈ Sᶜ, T s) =
        ∏ s, ((-1) ^ e s * permuteVars (Equiv.swap a b) (T s) + T s) := by
    rw [Fintype.prod_add]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, hzp _ (neg_ne_zero.2 one_ne_zero)]
  rw [key, ← sum_neg_distrib, hzp _ hd, ← prod_mul_distrib]
  refine prod_mem fun s _ => ?_
  rw [add_comm]
  exact zpow_neg_mul_add_swap_mem_regularAlong hab (he s) (hT s)

/-- A function regular along all diagonals whose product with some differences of variables is
a polynomial is itself a polynomial. -/
theorem exists_algebraMap_eq_of_forall_regularAlong {x : RatFun σ R}
    (hx : ∀ a b : σ, a ≠ b → x ∈ regularAlong (R := R) a b) (M : List (σ × σ))
    (hM : ∀ p ∈ M, p.1 ≠ p.2) {A : MvPolynomial σ R}
    (hA : x * algebraMap (MvPolynomial σ R) (RatFun σ R) ((M.map fun p => X p.1 - X p.2).prod) =
      algebraMap _ (RatFun σ R) A) :
    ∃ A' : MvPolynomial σ R, algebraMap _ (RatFun σ R) A' = x := by
  induction M generalizing A with
  | nil => exact ⟨A, by simpa using hA.symm⟩
  | cons p M ih =>
    have hp := hM p List.mem_cons_self
    set Q := (M.map fun q => (X q.1 - X q.2 : MvPolynomial σ R)).prod
    obtain ⟨U, V, hV, h⟩ := mul_mem (hx _ _ hp)
      (algebraMap_mem_regularAlong (R := R) p.1 p.2 Q) hp
    have hA' : x * algebraMap _ (RatFun σ R) Q *
        algebraMap _ (RatFun σ R) (X p.1 - X p.2 : MvPolynomial σ R) =
        algebraMap _ (RatFun σ R) A := by
      rw [← hA, List.map_cons, List.prod_cons, map_mul]; ring
    have hUA : U * (X p.1 - X p.2) = A * V := by
      apply IsFractionRing.injective (MvPolynomial σ R) (RatFun σ R)
      rw [map_mul, map_mul, ← h, ← hA']; ring
    obtain ⟨A₁, rfl⟩ := ((prime_diagonal hp).dvd_mul.1
      ⟨U, by rw [← hUA]; ring⟩).resolve_right hV
    refine ih (fun q hq => hM q (List.mem_cons_of_mem p hq)) (A := A₁) ?_
    have hd : algebraMap _ (RatFun σ R) (X p.1 - X p.2) ≠ 0 := diagonal_ne_zero (R := R) hp
    apply mul_right_cancel₀ hd
    rw [hA', map_mul]; ring

/-- A rational function fixed by all permutations, regular along all diagonals and with a
denominator made of differences of variables is a symmetric polynomial. -/
theorem exists_isSymmetric_algebraMap_eq {x : RatFun σ R}
    (hfix : ∀ π : Equiv.Perm σ, permuteVars π x = x)
    (hx : ∀ a b : σ, a ≠ b → x ∈ regularAlong (R := R) a b) (M : List (σ × σ))
    (hM : ∀ p ∈ M, p.1 ≠ p.2) {A : MvPolynomial σ R}
    (hA : x * algebraMap (MvPolynomial σ R) (RatFun σ R) ((M.map fun p => X p.1 - X p.2).prod) =
      algebraMap _ (RatFun σ R) A) :
    ∃ A' : MvPolynomial σ R, A'.IsSymmetric ∧ algebraMap _ (RatFun σ R) A' = x := by
  obtain ⟨A', hA'⟩ := exists_algebraMap_eq_of_forall_regularAlong hx M hM hA
  refine ⟨A', fun π => IsFractionRing.injective (MvPolynomial σ R) (RatFun σ R) ?_, hA'⟩
  rw [← permuteVars_algebraMap, hA', hfix]

/-- A rational function in `N` variables fixed by the exchanges of neighbours is fixed by all
permutations. -/
theorem permuteVars_eq_self_of_adjacent {N : ℕ} {x : FractionRing (MvPolynomial (Fin (N + 1)) R)}
    (h : ∀ i : Fin N, permuteVars (Equiv.swap i.castSucc i.succ) x = x)
    (π : Equiv.Perm (Fin (N + 1))) : permuteVars π x = x := by
  induction π using Submonoid.induction_of_closure_eq_top_left
    (Equiv.Perm.mclosure_swap_castSucc_succ N) with
  | one => exact permuteVars_one x
  | mul_left ρ hρ π ih =>
    obtain ⟨i, rfl⟩ := hρ
    rw [permuteVars_mul, ih, h]

/-- For a fixed point of all permutations, regularity along one diagonal gives all of them. -/
theorem mem_regularAlong_of_fixed [DecidableEq σ] {x : RatFun σ R}
    (hfix : ∀ π : Equiv.Perm σ, permuteVars π x = x) {a b : σ} (hab : a ≠ b)
    (hx : x ∈ regularAlong (R := R) a b) {h l : σ} (hhl : h ≠ l) :
    x ∈ regularAlong (R := R) h l := by
  set ρ := Equiv.swap a h with hρ
  have hρb : ρ b ≠ h := fun e =>
    hab (ρ.injective (show ρ a = ρ b by simp [hρ] at e ⊢; exact e.symm))
  have h1 := permuteVars_mem_regularAlong (Equiv.swap (ρ b) l * ρ) hx
  rwa [hfix, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hρ, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hρb) hhl, Equiv.swap_apply_left] at h1

end LinkPoly.FoamEvaluation
