/-
The values of decorated cables have cyclotomic denominators and integral numerators.
-/
import Canon.Lemmas.Hecke.TracePolynomial
import Canon.Lemmas.Hecke.TraceWeights
import Canon.Lemmas.LMOV.Assembly.Criterion
import Canon.Lemmas.LMOV.Assembly.PrimeRing
import Canon.Lemmas.LMOV.Configuration.BaseChange
import Canon.Lemmas.LMOV.Configuration.General
import Canon.Lemmas.LMOV.Congruence.Characteristic

/-!
# The ring of the values

The quotients of integral polynomials by products of monomials and factors `q ^ m - 1` form a
ring, which lies in the valuation rings of the prime numbers.  The quantum integers of `q ^ 2` are
units of it, so matrix units are defined over it; and the circle `(a - a⁻¹) / z` belongs to it,
so a trace on `N` strands times the `N`-th power of the circle does, although the parameter
`q z / (1 - a⁻²)` of the trace does not.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.intDenomRing`: the ring; `LMOV.Assembly.intDenomRing_le_primeRing`.
* `LMOV.Assembly.integralHk`: the elements of the Hecke algebra with coefficients in it.
* `LMOV.Assembly.value_mem`: the values of decorated cables belong to it.
-/

noncomputable section

namespace LMOV.Assembly

open Homfly MvPolynomial Criterion Congruence Configuration HeckeAlgebraB Braid

/-- The integral polynomials among the rational ones. -/
def intPolys : Subring (MvPolynomial (Fin 2) ℚ) := (map (Int.castRingHom ℚ)).range

/-- The integral polynomials are those with integral coefficients. -/
theorem mem_intPolys_iff {p : MvPolynomial (Fin 2) ℚ} :
    p ∈ intPolys ↔ ∀ e, p.coeff e ∈ (Int.castRingHom ℚ).range := by
  constructor
  · rintro ⟨p, rfl⟩ e
    exact ⟨p.coeff e, (coeff_map _ p e).symm⟩
  · intro h
    rw [as_sum p]
    refine Subring.sum_mem _ fun e _ => ?_
    obtain ⟨z, hz⟩ := h e
    exact ⟨monomial e z, by rw [map_monomial, hz]⟩

/-- A product of factors `q ^ m - 1` is integral. -/
theorem denom_mem_intPolys (S : Multiset ℕ) : denom S ∈ intPolys :=
  multiset_prod_mem _ fun x hx => by
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨X 1 ^ m - 1, by simp⟩

/-- The predicate of the ring with its numerator among the integral polynomials. -/
theorem hasCyclotomicDenominators_iff {g : AQField} :
    HasCyclotomicDenominators (Int.castRingHom ℚ).range g ↔
      ∃ (S : Multiset ℕ) (p : MvPolynomial (Fin 2) ℚ) (x : ℤ × ℤ),
        (∀ m ∈ S, 0 < m) ∧ p ∈ intPolys ∧ g * toAQ (denom S) = mono x * toAQ p := by
  simp only [HasCyclotomicDenominators, mem_intPolys_iff]

/-- A monomial times another with smaller exponents. -/
theorem exists_mono_mul_toAQ {x y : ℤ × ℤ} (h : y ≤ x) :
    ∃ p ∈ intPolys, mono x = mono y * toAQ p := by
  refine ⟨monomial (Finsupp.equivFunOnFinite.symm ![(x.1 - y.1).toNat, (x.2 - y.2).toNat]) 1,
    ⟨monomial _ 1, by rw [map_monomial, map_one]⟩, ?_⟩
  rw [toAQ_monomial, map_one, one_mul, ← mono_add]
  congr 1
  obtain ⟨h1, h2⟩ := h
  ext <;> simp <;> omega

/-- The quotients of integral polynomials by products of monomials and factors `q ^ m - 1`. -/
def intDenomRing : Subring AQField where
  carrier := {g | HasCyclotomicDenominators (Int.castRingHom ℚ).range g}
  zero_mem' := hasCyclotomicDenominators_iff.2 ⟨0, 0, 0, by simp, zero_mem _, by simp⟩
  one_mem' := hasCyclotomicDenominators_iff.2
    ⟨0, 1, 0, by simp, one_mem _, by simp [denom, mono_zero]⟩
  add_mem' := by
    intro g g' hg hg'
    obtain ⟨S, p, x, hS, hp, h⟩ := hasCyclotomicDenominators_iff.1 hg
    obtain ⟨S', p', x', hS', hp', h'⟩ := hasCyclotomicDenominators_iff.1 hg'
    obtain ⟨r, hr, er⟩ := exists_mono_mul_toAQ (x := x) (y := x ⊓ x') inf_le_left
    obtain ⟨r', hr', er'⟩ := exists_mono_mul_toAQ (x := x') (y := x ⊓ x') inf_le_right
    refine hasCyclotomicDenominators_iff.2 ⟨S + S', r * p * denom S' + r' * p' * denom S, x ⊓ x',
      fun m hm => (Multiset.mem_add.1 hm).elim (hS m) (hS' m),
      add_mem (mul_mem (mul_mem hr hp) (denom_mem_intPolys _))
        (mul_mem (mul_mem hr' hp') (denom_mem_intPolys _)), ?_⟩
    rw [denom, Multiset.map_add, Multiset.prod_add, ← denom, ← denom]
    simp only [map_mul, map_add, add_mul, mul_add, ← mul_assoc, ← er, ← er', ← h, ← h']
    ring
  mul_mem' := by
    intro g g' hg hg'
    obtain ⟨S, p, x, hS, hp, h⟩ := hasCyclotomicDenominators_iff.1 hg
    obtain ⟨S', p', x', hS', hp', h'⟩ := hasCyclotomicDenominators_iff.1 hg'
    refine hasCyclotomicDenominators_iff.2 ⟨S + S', p * p', x + x',
      fun m hm => (Multiset.mem_add.1 hm).elim (hS m) (hS' m), mul_mem hp hp', ?_⟩
    rw [denom, Multiset.map_add, Multiset.prod_add, ← denom, ← denom, map_mul, map_mul, mono_add]
    linear_combination (g' * toAQ (denom S')) * h + (mono x * toAQ p) * h'
  neg_mem' := by
    intro g hg
    obtain ⟨S, p, x, hS, hp, h⟩ := hasCyclotomicDenominators_iff.1 hg
    exact hasCyclotomicDenominators_iff.2
      ⟨S, -p, x, hS, neg_mem hp, by rw [map_neg, mul_neg, neg_mul, h]⟩

/-- Membership in the ring. -/
theorem mem_intDenomRing_iff {g : AQField} :
    g ∈ intDenomRing ↔ HasCyclotomicDenominators (Int.castRingHom ℚ).range g :=
  Iff.rfl

/-- The monomials belong to the ring. -/
theorem mono_mem (x : ℤ × ℤ) : mono x ∈ intDenomRing :=
  hasCyclotomicDenominators_iff.2 ⟨0, 1, x, by simp, one_mem _, by simp [denom]⟩

/-- A power of `q` other than `1`. -/
theorem q_pow_sub_one_ne_zero {m : ℕ} (hm : 0 < m) : (AQField.q : AQField) ^ m - 1 ≠ 0 := by
  intro h
  have h' : Polynomial.aeval (AQField.q : AQField) ((Polynomial.X : Polynomial ℚ) ^ m - 1) =
      Polynomial.aeval (AQField.q : AQField) (0 : Polynomial ℚ) := by simpa using h
  simpa [sub_eq_zero, hm.ne'] using congrArg (Polynomial.eval 0) (AQField.aeval_q_injective h')

/-- The inverses of the differences `q ^ m - 1` belong to the ring. -/
theorem inv_q_pow_sub_one_mem {m : ℕ} (hm : 0 < m) :
    ((AQField.q : AQField) ^ m - 1)⁻¹ ∈ intDenomRing := by
  refine hasCyclotomicDenominators_iff.2 ⟨{m}, 1, 0, by simpa using hm, one_mem _, ?_⟩
  rw [mono_zero, map_one, one_mul, denom, Multiset.map_singleton, Multiset.prod_singleton,
    map_sub, map_pow, map_one]
  exact inv_mul_cancel₀ (q_pow_sub_one_ne_zero hm)

/-- The inverses of the differences `q ^ m - q ^ (-m)` belong to the ring. -/
theorem inv_skeinE_mem {m : ℕ} (hm : 0 < m) : (skeinE AQField.q m)⁻¹ ∈ intDenomRing := by
  have h : (skeinE AQField.q m)⁻¹ =
      mono (0, (m : ℤ)) * ((AQField.q : AQField) ^ (2 * m) - 1)⁻¹ := by
    have := pow_ne_zero m AQField.q.ne_zero
    simp only [skeinE, mono, zpow_zero, one_mul, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [h]
  exact mul_mem (mono_mem _) (inv_q_pow_sub_one_mem (by omega))

/-- The ring lies in the valuation rings of the prime numbers. -/
theorem intDenomRing_le_primeRing (l : ℕ) [Fact l.Prime] : intDenomRing ≤ primeRing l := by
  intro g hg
  obtain ⟨S, p, x, hS, ⟨p, rfl⟩, h⟩ := hasCyclotomicDenominators_iff.1 hg
  have hd : toAQ (denom S) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 <| Multiset.prod_ne_zero fun h0 => by
      obtain ⟨m, hm, hm0⟩ := Multiset.mem_map.1 h0
      exact q_pow_sub_one_ne_zero (hS m hm)
        (by simpa [AQField.q, AQField.var] using congrArg toAQ hm0)
  rw [eq_mul_inv_iff_mul_eq₀ hd |>.2 h, denom, map_multiset_prod, Multiset.map_map,
    ← Multiset.prod_map_inv]
  refine mul_mem (mul_mem ?_ (intMap_mem l p)) (multiset_prod_mem _ fun y hy => ?_)
  · rw [mono, Units.val_mul]
    exact mul_mem (zpow_var_mem l 0 _) (zpow_var_mem l 1 _)
  · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hy
    rw [Function.comp_apply, map_sub, map_pow, map_one]
    exact inv_pow_sub_one_mem l (hS m hm)

/-- The variable `a` as a unit of the ring. -/
def intA : intDenomRingˣ :=
  ⟨⟨AQField.a, by simpa [mono] using mono_mem (1, 0)⟩,
    ⟨(AQField.a⁻¹ : AQFieldˣ), by simpa [mono] using mono_mem (-1, 0)⟩,
    Subtype.ext AQField.a.mul_inv, Subtype.ext AQField.a.inv_mul⟩

/-- The variable `q` as a unit of the ring. -/
def intQ : intDenomRingˣ :=
  ⟨⟨AQField.q, by simpa [mono] using mono_mem (0, 1)⟩,
    ⟨(AQField.q⁻¹ : AQFieldˣ), by simpa [mono] using mono_mem (0, -1)⟩,
    Subtype.ext AQField.q.mul_inv, Subtype.ext AQField.q.inv_mul⟩

/-- The square of `q` is admissible in the ring. -/
theorem admissible_intQ : ContentRep.Admissible (intQ ^ 2) := fun k => by
  have h : IsUnit ((intQ : intDenomRing) ^ (2 * (k + 1)) - 1) :=
    IsUnit.of_mul_eq_one ⟨_, inv_q_pow_sub_one_mem (by omega : 0 < 2 * (k + 1))⟩
      (Subtype.ext (mul_inv_cancel₀ (q_pow_sub_one_ne_zero (by omega))))
  rw [pow_mul, ← geom_sum_mul] at h
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, ContentRep.qnum_natCast]
  simpa using isUnit_of_mul_isUnit_left h

/-- The elements of the Hecke algebra with coefficients in the ring. -/
def integralHk (N : ℕ) : Subring (Hk AQField.q N) := (mapHk intDenomRing.subtype intQ N).range

/-- Braids have coefficients in the ring. -/
theorem crossHom_mem_integralHk {N : ℕ} (β : BraidGroup N) :
    (crossHom AQField.q N β : Hk AQField.q N) ∈ integralHk N :=
  ⟨(crossHom intQ N β : Hk intQ N), mapHk_crossHom _ _ _ β⟩

/-- Elements on bundles. -/
theorem slot_mem_integralHk {l : ℕ} (N p : ℕ) {g : Hk AQField.q l} (hg : g ∈ integralHk l) :
    slot _ _ N p g ∈ integralHk N := by
  obtain ⟨x, rfl⟩ := hg
  exact ⟨slot _ _ N p x, mapHk_slot _ _ N p x⟩

/-- Matrix units have coefficients in the ring. -/
theorem matUnit_mem_integralHk (ht : ContentRep.Admissible (AQField.q ^ 2)) {m : ℕ}
    (U V : YoungDiagram.Std m) : ContentRep.matUnit ht U V ∈ integralHk m :=
  ⟨ContentRep.matUnit admissible_intQ U V,
    ContentRep.mapUnit_matUnit intDenomRing.subtype admissible_intQ U V⟩

/-- The idempotents of the shapes have coefficients in the ring. -/
theorem shapeIdem_mem_integralHk (ht : ContentRep.Admissible (AQField.q ^ 2)) (m : ℕ)
    (A : YoungDiagram) : shapeIdem ht m A ∈ integralHk m := by
  rw [shapeIdem]
  split_ifs
  · exact matUnit_mem_integralHk ht _ _
  · exact zero_mem _

/-- **A trace times a power of the circle.** -/
theorem circle_pow_mul_family_mem {circle param : AQField} (hc : circle ∈ intDenomRing)
    (hp : param * circle ∈ intDenomRing) {N : ℕ} {g : Hk AQField.q N} (hg : g ∈ integralHk N) :
    circle ^ N * Induced.family param N g ∈ intDenomRing := by
  obtain ⟨x, rfl⟩ := hg
  cases N with
  | zero =>
    rw [pow_zero, one_mul]
    exact Set.mem_of_eq_of_mem (map_family intDenomRing.subtype intQ 0 0 x).symm (SetLike.coe_mem _)
  | succ m =>
    obtain ⟨f, hf, hev⟩ := Induced.exists_tracePolynomial _ _ m x
    have h : Induced.family param (m + 1) (mapHk intDenomRing.subtype intQ (m + 1) x) =
        f.eval₂ intDenomRing.subtype param :=
      (Induced.trGen_congrParam rfl rfl param m _).trans (hev AQField intDenomRing.subtype param)
    refine Set.mem_of_eq_of_mem (congrArg (circle ^ (m + 1) * ·) h) ?_
    rw [SetLike.mem_coe, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf), Finset.mul_sum]
    refine Subring.sum_mem _ fun i hi => ?_
    have e : circle ^ (m + 1) * (intDenomRing.subtype (f.coeff i) * param ^ i) =
        intDenomRing.subtype (f.coeff i) * circle ^ (m + 1 - i) * (param * circle) ^ i := by
      rw [Finset.mem_range] at hi
      rw [mul_pow]
      rw [← pow_sub_mul_pow circle hi.le]
      ring
    rw [e]
    exact mul_mem (mul_mem (f.coeff i).2 (pow_mem hc _)) (pow_mem hp _)

/-- The circle `(v⁻¹ - v) / z` at the framing `v = a⁻¹` belongs to the ring. -/
theorem circle_mem :
    ((((AQField.a⁻¹)⁻¹ : AQFieldˣ) : AQField) - ((AQField.a⁻¹ : AQFieldˣ) : AQField)) /
      skeinZ AQField.q ∈ intDenomRing := by
  rw [div_eq_mul_inv, inv_inv, show skeinZ AQField.q = skeinE AQField.q 1 by simp [skeinZ, skeinE]]
  exact mul_mem (sub_mem intA.val.2 (intA⁻¹).val.2) (inv_skeinE_mem one_pos)

/-- The parameter `q z / (1 - v²)` times the circle belongs to the ring at `v = a⁻¹`. -/
theorem param_mul_circle_mem :
    (AQField.q : AQField) * skeinZ AQField.q / (1 - ((AQField.a⁻¹ : AQFieldˣ) : AQField) ^ 2) *
      (((((AQField.a⁻¹)⁻¹ : AQFieldˣ) : AQField) - ((AQField.a⁻¹ : AQFieldˣ) : AQField)) /
        skeinZ AQField.q) ∈ intDenomRing := by
  have hz : skeinZ AQField.q ≠ 0 := by
    intro h
    apply q_pow_sub_one_ne_zero (show 0 < 2 by omega)
    rw [skeinZ, sub_eq_zero] at h
    nth_rw 1 [sq, h]
    rw [Units.inv_mul, sub_self]
  have ha : (AQField.a : AQField) ^ 2 - 1 ≠ 0 := by
    intro h
    have h' : Criterion.toAQ (X 0 ^ 2 - 1) = Criterion.toAQ 0 := by
      simpa [AQField.a, AQField.var] using h
    simpa using congrArg (eval (fun _ => (0 : ℚ))) (IsFractionRing.injective _ AQField h')
  have e : (AQField.q : AQField) * skeinZ AQField.q /
      (1 - ((AQField.a⁻¹ : AQFieldˣ) : AQField) ^ 2) *
      (((((AQField.a⁻¹)⁻¹ : AQFieldˣ) : AQField) - ((AQField.a⁻¹ : AQFieldˣ) : AQField)) /
        skeinZ AQField.q) = mono (1, 1) := by
    have := AQField.a.ne_zero
    simp only [inv_inv, mono, Units.val_mul, Units.val_inv_eq_inv_val, zpow_one]
    field_simp
  rw [e]
  exact mono_mem _

/-- **The values of decorated cables belong to the ring.** -/
theorem value_mem (B : Bundled) {circle param : AQField} (hc : circle ∈ intDenomRing)
    (hp : param * circle ∈ intDenomRing) (S : Finset ℕ) {N : ℕ} (hN : B.strands S = N)
    (D : ∀ c, Hk AQField.q (B.size c)) (hD : ∀ c, D c ∈ integralHk (B.size c)) :
    B.value AQField.q circle param N D S ∈ intDenomRing := by
  rw [Bundled.value, hN]
  refine circle_pow_mul_family_mem hc hp
    (mul_mem (list_prod_mem fun y hy => ?_) (crossHom_mem_integralHk _))
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
  split_ifs
  · exact slot_mem_integralHk N _ (hD _)
  · exact one_mem _

end LMOV.Assembly
