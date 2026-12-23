import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

/-!
# Prime values of multiplicative diagonal forms

A prime number that divides a sum `a ^ 2 + b ^ 2` of coprime squares is itself a sum of two squares,
by descent. The same descent works for polynomials in two variables and the norm form
`a ^ 2 - X * b ^ 2 - Y * c ^ 2 + X * Y * d ^ 2` of the quaternion algebra with `x ^ 2 = X`,
`y ^ 2 = Y`, `x * y = - y * x`, if values are taken up to units and squares.
-/

open Polynomial

namespace HandleCalculus.Gompf

variable {ι A : Type*} [CommRing A] [Fintype ι]

/-- `IsDiagonalValue α f` means that `f` is, up to a unit and a square, a value of the diagonal form
with the coefficients `α i`. -/
def IsDiagonalValue (α : ι → A) (f : A) : Prop :=
  ∃ (u : Aˣ) (g : A) (w : ι → A), g ≠ 0 ∧ u * f * g ^ 2 = ∑ i, α i * w i ^ 2

namespace IsDiagonalValue

variable {α : ι → A}

theorem mul [IsDomain A] (hα : ∀ v w : ι → A, ∃ z : ι → A,
      ∑ i, α i * z i ^ 2 = (∑ i, α i * v i ^ 2) * ∑ i, α i * w i ^ 2)
    {f g : A} (hf : IsDiagonalValue α f) (hg : IsDiagonalValue α g) :
    IsDiagonalValue α (f * g) := by
  obtain ⟨u, a, v, ha, hv⟩ := hf
  obtain ⟨u', b, w, hb, hw⟩ := hg
  obtain ⟨z, hz⟩ := hα v w
  refine ⟨u * u', a * b, z, mul_ne_zero ha hb, ?_⟩
  rw [hz, ← hv, ← hw]
  push_cast
  ring

theorem of_mul [IsDomain A] (hα : ∀ v w : ι → A, ∃ z : ι → A,
      ∑ i, α i * z i ^ 2 = (∑ i, α i * v i ^ 2) * ∑ i, α i * w i ^ 2)
    {f g : A} (hfg : IsDiagonalValue α (f * g)) (hg : IsDiagonalValue α g) (hg0 : g ≠ 0) :
    IsDiagonalValue α f := by
  obtain ⟨u, a, w, ha, hw⟩ := hfg.mul hα hg
  exact ⟨u, g * a, w, mul_ne_zero hg0 ha, by rw [← hw]; ring⟩

theorem of_odd [IsDomain A] [UniqueFactorizationMonoid A] (hα : ∀ v w : ι → A, ∃ z : ι → A,
      ∑ i, α i * z i ^ 2 = (∑ i, α i * v i ^ 2) * ∑ i, α i * w i ^ 2)
    (h1 : ∃ w : ι → A, ∑ i, α i * w i ^ 2 = 1) (f : A)
    (hf : ∀ (r : A) (m : ℕ) (g : A), Prime r → Odd m → f = r ^ m * g → ¬ r ∣ g →
      IsDiagonalValue α r) : IsDiagonalValue α f := by
  obtain ⟨w, hw⟩ := h1
  have hsq : ∀ a : A, IsDiagonalValue α (a ^ 2) := fun a ↦ ⟨1, 1, fun i ↦ a * w i, one_ne_zero, by
    simp only [mul_pow, mul_left_comm (α _) (a ^ 2), ← Finset.mul_sum, hw]
    simp⟩
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => simpa using hsq 0
  | h1 hx => exact ⟨hx.unit⁻¹, 1, w, one_ne_zero, by rw [hw, IsUnit.val_inv_mul]; ring⟩
  | @hpr p i hp =>
    obtain ⟨j, rfl⟩ | hi := Nat.even_or_odd i
    · rw [← two_mul, mul_comm, pow_mul]
      exact hsq _
    · have h2 := hf p i 1 hp hi (mul_one _).symm fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
      obtain ⟨j, rfl⟩ := hi
      rw [pow_succ, mul_comm 2, pow_mul]
      exact (hsq _).mul hα h2
  | @hcp x y hxy hx hy =>
    refine (hx fun r m g hr hm hg hrg ↦ ?_).mul hα (hy fun r m g hr hm hg hrg ↦ ?_)
    · refine hf r m (g * y) hr hm (by rw [hg, mul_assoc]) fun h ↦ ?_
      refine hr.not_isUnit (hxy (hg ▸ Dvd.dvd.mul_right (dvd_pow_self r ?_) g)
        ((hr.dvd_or_dvd h).resolve_left hrg))
      rintro rfl
      simp at hm
    · refine hf r m (x * g) hr hm (by rw [hg]; ring) fun h ↦ ?_
      refine hr.not_isUnit (hxy ((hr.dvd_or_dvd h).resolve_right hrg)
        (hg ▸ Dvd.dvd.mul_right (dvd_pow_self r ?_) g))
      rintro rfl
      simp at hm

end IsDiagonalValue

/-- If a prime element occurs with odd exponent in a value of a diagonal form, then it divides a
value without dividing all arguments. -/
theorem exists_dvd_sum_of_odd [IsDomain A] (α : ι → A) {r : A} (hr : Prime r) {f : A}
    (hf : ¬ r ∣ f) (m : ℕ) (hm : Odd m) (w : ι → A) (h : ∑ i, α i * w i ^ 2 = r ^ m * f) :
    ∃ v : ι → A, r ∣ ∑ i, α i * v i ^ 2 ∧ ¬ ∀ i, r ∣ v i := by
  induction m using Nat.twoStepInduction generalizing w with
  | zero => simp at hm
  | one =>
    refine ⟨w, h ▸ ⟨f, by rw [pow_one]⟩, fun hw ↦ hf ?_⟩
    choose v hv using hw
    refine ⟨∑ i, α i * v i ^ 2, mul_left_cancel₀ hr.ne_zero ?_⟩
    rw [pow_one] at h
    rw [← h, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hv]; ring
  | more m ih _ =>
    by_cases hw : ∀ i, r ∣ w i
    · choose v hv using hw
      refine ih ((Nat.odd_add.1 hm).2 even_two) v
        (mul_left_cancel₀ (pow_ne_zero 2 hr.ne_zero) ?_)
      rw [← mul_assoc, ← pow_add, add_comm 2, ← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hv]; ring
    · exact ⟨w, h ▸ Dvd.dvd.mul_right (dvd_pow_self r (by omega)) f, hw⟩

/-- If a diagonal form over a domain has no zeros, then neither has the form `q v - X * q w` over
the polynomials. -/
theorem eq_zero_of_sum_eq_X_mul_sum [IsDomain A] {α : ι → A}
    (hα : ∀ w : ι → A, ∑ i, α i * w i ^ 2 = 0 → w = 0) {v w : ι → A[X]}
    (h : ∑ i, C (α i) * v i ^ 2 = X * ∑ i, C (α i) * w i ^ 2) : v = 0 ∧ w = 0 := by
  have h1 : ∀ v w : ι → A[X], ∑ i, C (α i) * v i ^ 2 = X * ∑ i, C (α i) * w i ^ 2 →
      ∃ v' : ι → A[X], (∀ i, v i = X * v' i) ∧
        ∑ i, C (α i) * w i ^ 2 = X * ∑ i, C (α i) * v' i ^ 2 := by
    intro v w h
    have h2 : ∀ i, X ∣ v i := fun i ↦ by
      have h3 := congrArg (coeff · 0) h
      simp only [coeff_zero_eq_eval_zero, eval_mul, eval_X, zero_mul, eval_finsetSum, eval_C,
        eval_pow] at h3
      rw [X_dvd_iff, coeff_zero_eq_eval_zero]
      exact congrFun (hα _ h3) i
    choose v' hv' using h2
    refine ⟨v', hv', mul_left_cancel₀ X_ne_zero ?_⟩
    rw [← h, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hv']; ring
  have h2 : ∀ (n : ℕ) (v w : ι → A[X]), ∑ i, C (α i) * v i ^ 2 = X * ∑ i, C (α i) * w i ^ 2 →
      ∀ i, X ^ n ∣ v i ∧ X ^ n ∣ w i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro v w h i
      obtain ⟨v', hv, h'⟩ := h1 v w h
      obtain ⟨w', hw, h''⟩ := h1 w v' h'
      rw [hv, hw, pow_succ']
      exact ⟨mul_dvd_mul_left X (ih _ _ h'' i).1, mul_dvd_mul_left X (ih _ _ h'' i).2⟩
  have h3 : ∀ p : A[X], (∀ n, X ^ n ∣ p) → p = 0 := fun p hp ↦ by
    ext n
    exact X_pow_dvd_iff.1 (hp (n + 1)) n n.lt_succ_self
  exact ⟨funext fun i ↦ h3 _ fun n ↦ (h2 n v w h i).1, funext fun i ↦ h3 _ fun n ↦ (h2 n v w h i).2⟩

/-- Division with remainder by a polynomial that need not be monic, after multiplication by a
constant. -/
theorem exists_C_mul_eq_mul_add [IsDomain A] {q : A[X]} (hq : 0 < q.natDegree) (p : A[X]) :
    ∃ (s : A) (a r : A[X]), s ≠ 0 ∧ C s * p = q * a + r ∧ r.natDegree < q.natDegree := by
  induction h : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  obtain hn | hn := lt_or_ge n q.natDegree
  · exact ⟨1, 0, p, one_ne_zero, by simp, h ▸ hn⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at h
    omega
  have hql := leadingCoeff_ne_zero.2 hq0
  have hpl := leadingCoeff_ne_zero.2 hp0
  let p' := C q.leadingCoeff * p - C p.leadingCoeff * X ^ (n - q.natDegree) * q
  have h1 : p'.natDegree < n := by
    obtain hp' | hp' := eq_or_ne p' 0
    · rw [hp', natDegree_zero]
      omega
    have h2 : C q.leadingCoeff * p ≠ 0 := mul_ne_zero (C_ne_zero.2 hql) hp0
    have h3 : C p.leadingCoeff * X ^ (n - q.natDegree) * q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.2 hpl) (pow_ne_zero _ X_ne_zero)) hq0
    refine (natDegree_lt_natDegree hp' (degree_sub_lt_left ?_ h2 ?_)).trans_eq
      ((natDegree_C_mul hql).trans h)
    · rw [degree_eq_natDegree h2, degree_eq_natDegree h3, natDegree_C_mul hql, mul_assoc,
        natDegree_C_mul hpl, natDegree_mul (pow_ne_zero _ X_ne_zero) hq0, natDegree_X_pow,
        Nat.sub_add_cancel hn, h]
    · rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_C,
        leadingCoeff_X_pow, mul_one, mul_comm]
  obtain ⟨s, a, r, hs, hr, hrq⟩ := ih _ h1 p' rfl
  refine ⟨s * q.leadingCoeff, a + C s * C p.leadingCoeff * X ^ (n - q.natDegree), r,
    mul_ne_zero hs hql, ?_, hrq⟩
  rw [map_mul, mul_add, add_right_comm, ← hr]
  ring

/-- **Theorem.** Let the diagonal form with coefficients `α i` over a factorial domain have no
zeros, and let its prime divisors be values up to units and squares. Then the same holds for the
form `q v - X * q w` over the polynomials, if its values are closed under products. -/
theorem isDiagonalValue_of_dvd [IsDomain A] [UniqueFactorizationMonoid A] {α : ι → A}
    (hα : ∀ w : ι → A, ∑ i, α i * w i ^ 2 = 0 → w = 0) (h1 : ∃ w : ι → A, ∑ i, α i * w i ^ 2 = 1)
    (h : ∀ (q : A) (w : ι → A), Prime q → q ∣ ∑ i, α i * w i ^ 2 → (¬ ∀ i, q ∣ w i) →
      IsDiagonalValue α q) {β : ι ⊕ ι → A[X]}
    (hβ : β = Sum.elim (fun i ↦ C (α i)) fun i ↦ -(X * C (α i)))
    (hmul : ∀ v w : ι ⊕ ι → A[X], ∃ z : ι ⊕ ι → A[X],
      ∑ i, β i * z i ^ 2 = (∑ i, β i * v i ^ 2) * ∑ i, β i * w i ^ 2)
    (q : A[X]) (w : ι ⊕ ι → A[X]) (hq : Prime q) (hw : q ∣ ∑ i, β i * w i ^ 2)
    (hqw : ¬ ∀ i, q ∣ w i) : IsDiagonalValue β q := by
  have hβw : ∀ w : ι ⊕ ι → A[X], ∑ i, β i * w i ^ 2 =
      ∑ i, C (α i) * w (.inl i) ^ 2 - X * ∑ i, C (α i) * w (.inr i) ^ 2 := fun w ↦ by
    rw [hβ, Fintype.sum_sum_type, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Sum.elim_inr]
    ring
  have hβ1 : ∃ w : ι ⊕ ι → A[X], ∑ i, β i * w i ^ 2 = 1 := by
    obtain ⟨w, hw⟩ := h1
    refine ⟨Sum.elim (fun i ↦ C (w i)) 0, ?_⟩
    rw [hβw]
    simpa using congrArg C hw
  induction hd : q.natDegree using Nat.strong_induction_on generalizing q w with
  | _ d ih =>
  obtain rfl | hd0 := Nat.eq_zero_or_pos d
  · obtain ⟨p, rfl⟩ : ∃ p, q = C p := ⟨_, eq_C_of_natDegree_eq_zero hd⟩
    have hp : Prime p := prime_C_iff.1 hq
    have := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    let φ := Ideal.Quotient.mk (Ideal.span {p})
    have hφ : ∀ a, φ a = 0 ↔ p ∣ a := fun a ↦ by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    by_cases hB : ∀ w : ι → A ⧸ Ideal.span {p}, ∑ i, φ (α i) * w i ^ 2 = 0 → w = 0
    · refine absurd (fun i ↦ (C_dvd_iff_dvd_coeff p (w i)).2 fun n ↦ (hφ _).1 ?_) hqw
      obtain ⟨g, hg⟩ := hw
      have h2 := congrArg (mapRingHom φ) (hg.symm.trans (hβw w))
      have h3 : mapRingHom φ (C p) = 0 := by simpa using (hφ p).2 dvd_rfl
      rw [map_mul, h3, zero_mul, map_sub, map_mul, map_sum, map_sum] at h2
      obtain ⟨h4, h5⟩ := eq_zero_of_sum_eq_X_mul_sum hB (v := fun i ↦ (w (.inl i)).map φ)
        (w := fun i ↦ (w (.inr i)).map φ) (by simpa using (sub_eq_zero.1 h2.symm))
      rw [← coeff_map]
      obtain i | i := i
      exacts [congrArg (coeff · n) (congrFun h4 i), congrArg (coeff · n) (congrFun h5 i)]
    · push Not at hB
      obtain ⟨v, hv, hv0⟩ := hB
      choose v' hv' using fun i ↦ Ideal.Quotient.mk_surjective (v i)
      obtain ⟨u, g, z, hg, hz⟩ := h p v' hp ((hφ _).1 (by simpa [hv', φ] using hv)) fun hpv ↦
        hv0 (funext fun i ↦ (hv' i).symm.trans ((hφ _).2 (hpv i)))
      refine ⟨Units.map C.toMonoidHom u, C g, Sum.elim (fun i ↦ C (z i)) 0, C_ne_zero.2 hg, ?_⟩
      rw [hβw]
      simpa using congrArg C hz
  choose s a r hs hr hrd using fun i ↦ exists_C_mul_eq_mul_add (hd ▸ hd0) (w i)
  classical
  let t := ∏ i, s i
  let v : ι ⊕ ι → A[X] := fun i ↦ C (∏ j ∈ Finset.univ.erase i, s j) * r i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hs i
  have hv : ∀ i, q ∣ C t * w i - v i := fun i ↦ by
    refine ⟨C (∏ j ∈ Finset.univ.erase i, s j) * a i, ?_⟩
    rw [show t = (∏ j ∈ Finset.univ.erase i, s j) * s i from
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm, C_mul, mul_assoc, hr]
    ring
  have hvd : ∀ i, (v i).natDegree < d := fun i ↦ (natDegree_C_mul_le _ _).trans_lt (hd ▸ hrd i)
  have hqv : ¬ ∀ i, q ∣ v i := fun h ↦ hqw fun i ↦ by
    refine (hq.dvd_or_dvd ((dvd_iff_dvd_of_dvd_sub (hv i)).2 (h i))).resolve_left fun h ↦ ?_
    have := natDegree_le_of_dvd h (C_ne_zero.2 ht)
    rw [natDegree_C] at this
    omega
  obtain ⟨δ, hδ⟩ : q ∣ ∑ i, β i * v i ^ 2 := by
    have h2 : q ∣ C t ^ 2 * ∑ i, β i * w i ^ 2 - ∑ i, β i * v i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ ↦ ?_
      rw [show C t ^ 2 * (β i * w i ^ 2) - β i * v i ^ 2 =
        (C t * w i - v i) * (β i * (C t * w i + v i)) by ring]
      exact (hv i).mul_right _
    exact (dvd_iff_dvd_of_dvd_sub h2).1 (hw.mul_left _)
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [mul_zero, hβw, sub_eq_zero] at hδ
    obtain ⟨h4, h5⟩ := eq_zero_of_sum_eq_X_mul_sum hα hδ
    refine hqv fun i ↦ ?_
    obtain i | i := i
    exacts [congrFun h4 i ▸ dvd_zero q, congrFun h5 i ▸ dvd_zero q]
  have hδd : δ.natDegree < d := by
    have h2 : (∑ i, β i * v i ^ 2).natDegree ≤ 1 + 2 * (d - 1) := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_mul_le_of_le ?_
        (natDegree_pow_le_of_le 2 (Nat.le_sub_one_of_lt (hvd i)))
      obtain i | i := i
      · simp [hβ]
      · rw [hβ, Sum.elim_inr, natDegree_neg]
        exact natDegree_mul_le_of_le natDegree_X_le (natDegree_C _).le
    rw [hδ, natDegree_mul hq.ne_zero hδ0, hd] at h2
    omega
  have h2 : IsDiagonalValue β δ := by
    refine .of_odd hmul hβ1 δ fun p m g hp hm hg hpg ↦ ?_
    have hpd : p.natDegree < d := (natDegree_le_of_dvd
      (hg ▸ Dvd.dvd.mul_right (dvd_pow_self p hm.pos.ne') g) hδ0).trans_lt hδd
    have hpq : ¬ p ∣ q * g := fun h ↦ by
      have h3 := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
        (hp.associated_of_dvd hq ((hp.dvd_or_dvd h).resolve_right hpg)))
      omega
    obtain ⟨z, hz, hpz⟩ := exists_dvd_sum_of_odd β hp hpq m hm v (by rw [hδ, hg]; ring)
    exact ih _ hpd p z hp hz hpz rfl
  exact .of_mul hmul ⟨1, 1, v, one_ne_zero, by rw [hδ]; simp⟩ h2 hδ0

end HandleCalculus.Gompf
