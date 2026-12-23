/-
Values of elements of `ℚ(a, q)` at `a = u ^ g`, `q = u`.
-/
import Canon.Homfly.TwoVariableField
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Specialisations of rational functions in `a` and `q`

An element of `ℚ(a, q)` has the value `y` under a homomorphism of the polynomials into a field
when it is a fraction with a denominator that stays nonzero and these images.  An element with
the value `0` at `a = u ^ g`, `q = u`, `u` transcendental, for exponents `g` of arbitrarily large
absolute value is `0`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.Specialises`: the relation, with its closure properties;
* `Homfly.SymColour.eq_of_forall_exists_specialises`: the interpolation.
-/

noncomputable section

open MvPolynomial

namespace Homfly.SymColour

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- The element `x` is a fraction with the value `y` under `φ`. -/
def Specialises (φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L) (x : AQField) (y : L) : Prop :=
  ∃ p d : MvPolynomial (Fin 2) ℚ, φ d ≠ 0 ∧
    x * algebraMap (MvPolynomial (Fin 2) ℚ) AQField d =
      algebraMap (MvPolynomial (Fin 2) ℚ) AQField p ∧
    φ p = y * φ d

namespace Specialises

variable {φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L} {x x' : AQField} {y y' : L}

/-- A polynomial has its image as value. -/
protected theorem algebraMap (p : MvPolynomial (Fin 2) ℚ) :
    Specialises φ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField p) (φ p) :=
  ⟨p, 1, by simp, by simp, by simp⟩

/-- The value of zero. -/
theorem zero : Specialises φ (0 : AQField) (0 : L) := by
  simpa using Specialises.algebraMap (φ := φ) 0

/-- The value of one. -/
theorem one : Specialises φ (1 : AQField) (1 : L) := by
  simpa using Specialises.algebraMap (φ := φ) 1

/-- The value of a sum. -/
theorem add (h : Specialises φ x y) (h' : Specialises φ x' y') :
    Specialises φ (x + x') (y + y') := by
  obtain ⟨p, d, hd, e, f⟩ := h
  obtain ⟨p', d', hd', e', f'⟩ := h'
  refine ⟨p * d' + p' * d, d * d', by simp [hd, hd'], ?_, ?_⟩
  · simp only [map_add, map_mul, ← e, ← e']
    ring
  · simp only [map_add, map_mul, f, f']
    ring

/-- The value of a negative. -/
theorem neg (h : Specialises φ x y) : Specialises φ (-x) (-y) := by
  obtain ⟨p, d, hd, e, f⟩ := h
  exact ⟨-p, d, hd, by simp [e], by simp [f]⟩

/-- The value of a difference. -/
theorem sub (h : Specialises φ x y) (h' : Specialises φ x' y') :
    Specialises φ (x - x') (y - y') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- The value of a product. -/
theorem mul (h : Specialises φ x y) (h' : Specialises φ x' y') :
    Specialises φ (x * x') (y * y') := by
  obtain ⟨p, d, hd, e, f⟩ := h
  obtain ⟨p', d', hd', e', f'⟩ := h'
  refine ⟨p * p', d * d', by simp [hd, hd'], ?_, ?_⟩
  · simp only [map_mul, ← e, ← e']
    ring
  · simp only [map_mul, f, f']
    ring

/-- The value of a sum over a finite set. -/
theorem sum {α : Type*} (s : Finset α) {g : α → AQField} {g' : α → L}
    (h : ∀ i ∈ s, Specialises φ (g i) (g' i)) :
    Specialises φ (∑ i ∈ s, g i) (∑ i ∈ s, g' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The value of a product over a finite set. -/
theorem prod {α : Type*} (s : Finset α) {g : α → AQField} {g' : α → L}
    (h : ∀ i ∈ s, Specialises φ (g i) (g' i)) :
    Specialises φ (∏ i ∈ s, g i) (∏ i ∈ s, g' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The value of a natural power. -/
theorem pow (h : Specialises φ x y) (n : ℕ) : Specialises φ (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using ih.mul h

/-- An element with a nonzero value is not zero. -/
theorem ne_zero (h : Specialises φ x y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨p, d, hd, e, f⟩ := h
  rw [zero_mul, eq_comm, map_eq_zero_iff _
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField)] at e
  rw [e, map_zero, eq_comm, mul_eq_zero] at f
  exact f.elim hy hd

/-- The value is unique. -/
theorem unique (h : Specialises φ x y) (h' : Specialises φ x y') : y = y' := by
  by_contra hne
  exact (h.sub h').ne_zero (sub_ne_zero.2 hne) (sub_self x)

/-- The value of an inverse. -/
theorem inv (h : Specialises φ x y) (hy : y ≠ 0) : Specialises φ x⁻¹ y⁻¹ := by
  have hx := h.ne_zero hy
  obtain ⟨p, d, hd, e, f⟩ := h
  refine ⟨d, p, by rw [f]; exact mul_ne_zero hy hd, ?_, ?_⟩
  · rw [← e, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  · rw [f, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]

/-- The value of a quotient. -/
theorem div (h : Specialises φ x y) (h' : Specialises φ x' y') (hy' : y' ≠ 0) :
    Specialises φ (x / x') (y / y') := by
  simpa [div_eq_mul_inv] using h.mul (h'.inv hy')

/-- The value of an integer power. -/
theorem zpow (h : Specialises φ x y) (hy : y ≠ 0) (n : ℤ) : Specialises φ (x ^ n) (y ^ n) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa using (h.pow (n + 1)).inv (pow_ne_zero _ hy)

/-- A homomorphism of the values. -/
theorem map {L' : Type*} [Field L'] [Algebra ℚ L'] (f : L →ₐ[ℚ] L') (h : Specialises φ x y) :
    Specialises (f.comp φ) x (f y) := by
  obtain ⟨p, d, hd, e, hp⟩ := h
  refine ⟨p, d, ?_, e, ?_⟩
  · rw [AlgHom.comp_apply]
    exact (map_ne_zero_iff _ f.injective).2 hd
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, hp, map_mul]

/-- An endomorphism of the field composes with the specialisation through the images of the
variables. -/
theorem of_map {ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L} (σ : AQField →+* AQField)
    (hσ : ∀ i, Specialises φ (σ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField (X i))) (ψ (X i)))
    (h : Specialises ψ x y) :
    Specialises φ (σ x) y := by
  have hp : ∀ p : MvPolynomial (Fin 2) ℚ, 
      Specialises φ (σ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField p)) (ψ p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have e : σ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField (C c)) =
          algebraMap (MvPolynomial (Fin 2) ℚ) AQField (C c) :=
        DFunLike.congr_fun (RingHom.ext_rat
          ((σ.comp (algebraMap (MvPolynomial (Fin 2) ℚ) AQField)).comp C)
          (RingHom.comp (algebraMap (MvPolynomial (Fin 2) ℚ) AQField) C)) c
      have e' : ψ (C c) = φ (C c) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      rw [e, e']
      exact Specialises.algebraMap _
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hp => simpa only [map_mul] using hp.mul (hσ i)
  obtain ⟨p, d, hd, e, f⟩ := h
  have hx : σ x = σ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField p) /
      σ (algebraMap (MvPolynomial (Fin 2) ℚ) AQField d) := by
    rw [← e, map_mul, mul_div_cancel_right₀ _ ((hp d).ne_zero hd)]
  have := (hp p).div (hp d) hd
  rwa [← hx, f, mul_div_cancel_right₀ _ hd] at this

end Specialises

/-- The homomorphism `a ↦ u ^ g`, `q ↦ u`. -/
def powHom (u : Lˣ) (g : ℤ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L :=
  aeval ![((u ^ g : Lˣ) : L), (u : L)]

/-- The value of `a`. -/
theorem specialises_a (u : Lˣ) (g : ℤ) :
    Specialises (powHom u g) (AQField.a : AQField) ((u ^ g : Lˣ) : L) := by
  have h := Specialises.algebraMap (φ := powHom u g) (X 0)
  rwa [show powHom u g (X 0) = ((u ^ g : Lˣ) : L) from aeval_X _ _] at h

/-- The value of `q`. -/
theorem specialises_q (u : Lˣ) (g : ℤ) :
    Specialises (powHom u g) (AQField.q : AQField) (u : L) := by
  have h := Specialises.algebraMap (φ := powHom u g) (X 1)
  rwa [show powHom u g (X 1) = (u : L) from aeval_X _ _] at h

/-- The value of a power product of `a` and `q`. -/
theorem specialises_zpow_mul (u : Lˣ) (g i j : ℤ) :
    Specialises (powHom u g) ((AQField.a ^ i * AQField.q ^ j : AQFieldˣ) : AQField)
      ((u ^ (g * i + j) : Lˣ) : L) := by
  have h := ((specialises_a u g).zpow (Units.ne_zero _) i).mul
    ((specialises_q u g).zpow (Units.ne_zero _) j)
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, zpow_add₀ u.ne_zero, zpow_mul] at h ⊢
  exact h

/-- A nonzero polynomial does not vanish at `a = u ^ g`, `q = u` for large `|g|`. -/
theorem exists_bound_powHom_ne_zero {p : MvPolynomial (Fin 2) ℚ} (hp : p ≠ 0) :
    ∃ B : ℕ, ∀ (u : Lˣ) (g : ℤ), Transcendental ℚ (u : L) → B < g.natAbs →
      powHom u g p ≠ 0 := by
  classical
  refine ⟨p.totalDegree, fun u g hu hg h0 => ?_⟩
  let e : (Fin 2 →₀ ℕ) → ℤ := fun m => g * m 0 + m 1
  have hbound : ∀ m ∈ p.support, m 0 ≤ p.totalDegree ∧ m 1 ≤ p.totalDegree := by
    intro m hm
    have h := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    omega
  have hinj : Set.InjOn e p.support := by
    intro m hm m' hm' he
    obtain ⟨h1, h2⟩ := hbound m hm
    obtain ⟨h3, h4⟩ := hbound m' hm'
    have key : g * ((m 0 : ℤ) - m' 0) = (m' 1 : ℤ) - m 1 := by
      simp only [e] at he
      linear_combination he
    have h0 : m 0 = m' 0 := by
      by_contra hne
      have habs : g.natAbs * ((m 0 : ℤ) - m' 0).natAbs = ((m' 1 : ℤ) - m 1).natAbs := by
        rw [← Int.natAbs_mul, key]
      have h5 : 1 ≤ ((m 0 : ℤ) - m' 0).natAbs := Int.natAbs_pos.2 (by omega)
      have h6 : g.natAbs ≤ ((m' 1 : ℤ) - m 1).natAbs :=
        habs ▸ Nat.le_mul_of_pos_right _ h5
      omega
    have h1' : m 1 = m' 1 := by
      simp only [e, h0, add_right_inj, Nat.cast_inj] at he
      exact he
    ext i
    fin_cases i
    · exact h0
    · exact h1'
  let K : ℤ := ∑ m ∈ p.support, |e m|
  have hK : ∀ m ∈ p.support, 0 ≤ e m + K := fun m hm => by
    have := Finset.single_le_sum (f := fun m => |e m|) (fun m _ => abs_nonneg (e m)) hm
    have := neg_abs_le (e m)
    simp only [K] at *
    omega
  let Q : Polynomial ℚ := ∑ m ∈ p.support, Polynomial.monomial (e m + K).toNat (coeff m p)
  have hQ : Q ≠ 0 := by
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (support_eq_empty.not.2 hp)
    intro hQ
    have h := congrArg (Polynomial.coeff · (e m + K).toNat) hQ
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single m (fun m' hm' hne => if_neg fun h' => hne (hinj hm' hm
      (by have := hK m hm; have := hK m' hm'; omega))) (fun h' => absurd hm h'), if_pos rfl] at h
    exact mem_support_iff.1 hm h
  refine hu ⟨Q, hQ, ?_⟩
  calc Polynomial.aeval (u : L) Q = ((u ^ K : Lˣ) : L) * powHom u g p := by
        conv_rhs => rw [as_sum p, map_sum, Finset.mul_sum]
        simp only [Q, map_sum, Polynomial.aeval_monomial]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [powHom, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Units.val_zpow_eq_zpow_val]
        rw [← zpow_natCast (u : L) (e m + K).toNat, Int.toNat_of_nonneg (hK m hm),
          zpow_add₀ u.ne_zero, zpow_add₀ u.ne_zero, zpow_mul, zpow_natCast, zpow_natCast]
        ring
    _ = 0 := by rw [h0, mul_zero]

/-- Every element has a value at `a = u ^ g`, `q = u` for large `|g|`. -/
theorem exists_bound_specialises (x : AQField) :
    ∃ B : ℕ, ∀ (u : Lˣ) (g : ℤ), Transcendental ℚ (u : L) → B < g.natAbs →
      ∃ y, Specialises (powHom u g) x y := by
  obtain ⟨⟨p, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) x
  obtain ⟨B, hB⟩ := exists_bound_powHom_ne_zero (L := L) (nonZeroDivisors.ne_zero d.2)
  refine ⟨B, fun u g hu hg => ⟨powHom u g p / powHom u g d, p, d, hB u g hu hg, h, ?_⟩⟩
  rw [div_mul_cancel₀ _ (hB u g hu hg)]

/-- **Interpolation**: elements with the same values at `a = u ^ g`, `q = u` for arbitrarily large
`|g|` are equal. -/
theorem eq_of_forall_exists_specialises {x x' : AQField}
    (h : ∀ B : ℕ, ∃ (u : Lˣ) (g : ℤ) (y : L), Transcendental ℚ (u : L) ∧ B < g.natAbs ∧
      Specialises (powHom u g) x y ∧ Specialises (powHom u g) x' y) :
    x = x' := by
  by_contra hne
  obtain ⟨⟨p, d⟩, e⟩ :=
    IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) (x - x')
  have hp : p ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_eq_zero, map_eq_zero_iff _
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) AQField),
      sub_eq_zero] at e
    exact e.elim hne (nonZeroDivisors.ne_zero d.2)
  obtain ⟨B, hB⟩ := exists_bound_powHom_ne_zero (L := L) hp
  obtain ⟨u, g, y, hu, hg, h1, h2⟩ := h B
  have h3 := ((h1.sub h2).mul
    (Specialises.algebraMap (φ := powHom u g) (d : MvPolynomial (Fin 2) ℚ)))
  rw [e, sub_self, zero_mul] at h3
  exact hB u g hu hg ((Specialises.algebraMap p).unique h3)

end Homfly.SymColour
