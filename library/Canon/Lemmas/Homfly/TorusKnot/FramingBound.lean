/-
The connected parts of framed products as polynomials in the framing.
-/
import Canon.Lemmas.Homfly.TorusKnot.FramingOrder
import Canon.Lemmas.Homfly.TorusKnot.LogCumulant

/-!
# Connected parts at small framing

An evaluated cumulant of framed products at the framing `f` is `f ^ (-(n + 1))` times a polynomial
in `f`, for `n + 1` positive exponents.  As its order in the framing is at least `n`, each of its
coefficients is `f ^ n` times a polynomial: the connected parts are small at small framing.

## Main definitions

* `Homfly.TorusKnot.framedNumerator`: the framed product without the poles in the framing.

## Main results

* `Homfly.TorusKnot.cumulant_framedProduct_eq`: the poles pass through the cumulants.
* `Homfly.TorusKnot.exists_coeff_evalScaled_cumulant_eq`: the connected parts at small framing.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- The framed product with `f m ħ / ς(f m)` in the place of `1 / ς(f m)`. -/
def framedNumerator (f : R) : List ℕ+ → MvPolynomial ℕ (LaurentSeries R)
  | [] => 1
  | m :: L =>
    MvPolynomial.C (HahnSeries.ofPowerSeries ℤ R (invSinh (f * ((m : ℕ) : R)))) *
      vertexOp (f * ((m : ℕ) : R)) ((m : ℕ) : ℤ) (framedNumerator f L)

/-- A map of coefficients commutes with the numerators. -/
theorem mapCoeff_framedNumerator (φ : R →+* S) (f : R) (L : List ℕ+) :
    mapCoeff φ (framedNumerator f L) = framedNumerator (φ f) L := by
  induction L with
  | nil => exact map_one _
  | cons m L ih =>
    rw [framedNumerator, framedNumerator, map_mul, mapCoeff_vertexOp, ih, map_mul, map_natCast]
    congr 1
    simp [mapCoeff, laurentMap_ofPowerSeries_invSinh]

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The pole of one exponent. -/
def framingPole (f : F) (m : ℕ+) : MvPolynomial ℕ (LaurentSeries F) :=
  MvPolynomial.C (HahnSeries.single (-1) (f * ((m : ℕ) : F))⁻¹)

/-- The framed product is the numerator times the poles. -/
theorem framedProduct_toInts (f : F) (hf : f ≠ 0) (L : List ℕ+) :
    framedProduct f (toInts L) = (L.map (framingPole f)).prod * framedNumerator f L := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  induction L with
  | nil => simp [toInts, framedNumerator, framedProduct_nil]
  | cons m L ih =>
    have hm : f * ((m : ℕ) : F) ≠ 0 := mul_ne_zero hf (Nat.cast_ne_zero.2 m.ne_zero)
    obtain ⟨c, hc⟩ : ∃ c, (L.map (framingPole f)).prod = MvPolynomial.C c :=
      ⟨(L.map fun x : ℕ+ => HahnSeries.single (-1 : ℤ) (f * ((x : ℕ) : F))⁻¹).prod, by
        rw [map_list_prod, List.map_map]; rfl⟩
    rw [toInts, List.map_cons, ← toInts, framedProduct_cons, ih, hc, vertexOp_C_mul,
      List.map_cons, List.prod_cons, hc, framedNumerator, framingPole, Int.cast_natCast,
      inv_varsigma_eq hm, map_mul]
    ring

/-- **The poles pass through the cumulants.** -/
theorem cumulant_framedProduct_eq (f : F) (hf : f ≠ 0) (m : ℕ+) (L : List ℕ+) :
    cumulant (framedProduct f) ((m : ℕ) : ℤ) (toInts L) =
      ((m :: L).map (framingPole f)).prod * cumulant (framedNumerator f) m L := by
  rw [toInts, cumulant_map (fun k : ℕ+ => ((k : ℕ) : ℤ)) (framedProduct f) (framedProduct_nil f),
    ← cumulant_mul_prod (framingPole f) (framedNumerator f) rfl]
  congr 1
  exact funext fun U => framedProduct_toInts f hf U

omit [Algebra ℚ F] in
/-- The poles of a list evaluate to one monomial. -/
theorem eval_prod_framingPole (v : ℕ → LaurentSeries F) (f : F) (L : List ℕ+) :
    MvPolynomial.eval v (L.map (framingPole f)).prod =
      HahnSeries.single (-(L.length : ℤ)) (L.map fun x : ℕ+ => (f * ((x : ℕ) : F))⁻¹).prod := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, framingPole, MvPolynomial.eval_C,
      HahnSeries.single_mul_single, List.map_cons, List.prod_cons, List.length_cons]
    congr 2
    push_cast
    ring

/-- The coefficient of the evaluated numerator, a polynomial in the framing. -/
def framingPoly (m : ℕ+) (L : List ℕ+) (e : ℤ) : Polynomial ℂ :=
  (evalScaledMap 1 0 Polynomial.C
    (cumulant (framedNumerator Polynomial.X) m L)).coeff (e + (L.length + 1 : ℕ))

/-- The evaluated connected part at an element of a field receiving the polynomials. -/
theorem coeff_evalScaledMap_cumulant (ψ : Polynomial ℂ →+* F) (hψ : ψ Polynomial.X ≠ 0)
    (m : ℕ+) (L : List ℕ+) (e : ℤ) :
    (evalScaledMap 1 0 (ψ.comp Polynomial.C)
        (cumulant (framedProduct (ψ Polynomial.X)) ((m : ℕ) : ℤ) (toInts L))).coeff e =
      ((m :: L).map fun x : ℕ+ => (ψ Polynomial.X * ((x : ℕ) : F))⁻¹).prod *
        ψ (framingPoly m L e) := by
  rw [cumulant_framedProduct_eq _ hψ, map_mul, evalScaledMap, eval_prod_framingPole,
    HahnSeries.coeff_single_mul, sub_neg_eq_add, List.length_cons]
  congr 1
  show _ = (laurentMap ψ (evalScaledMap 1 0 Polynomial.C _)).coeff _
  rw [laurentMap_evalScaledMap, evalScaledMap,
    show mapCoeff ψ (cumulant (framedNumerator Polynomial.X) m L) =
      cumulant (framedNumerator (ψ Polynomial.X)) m L from
      (map_connectedPart (mapCoeff ψ) (fun U => framedNumerator Polynomial.X (m :: U))
        (framedNumerator Polynomial.X) rfl L).trans (by simp only [cumulant, mapCoeff_framedNumerator])]

/-- The polynomial vanishes to order `2 n + 1`. -/
theorem coeff_framingPoly_eq_zero (m : ℕ+) (L : List ℕ+) (e : ℤ) {i : ℕ}
    (hi : i < 2 * L.length + 1) : (framingPoly m L e).coeff i = 0 := by
  set ψ : Polynomial ℂ →+* LaurentSeries ℂ :=
    Polynomial.eval₂RingHom HahnSeries.C framingVar with hψ
  have hX : ψ Polynomial.X = (framingVar : LaurentSeries ℂ) := Polynomial.eval₂_X _ _
  have hC : ψ.comp Polynomial.C = (HahnSeries.C : ℂ →+* LaurentSeries ℂ) :=
    RingHom.ext fun x => Polynomial.eval₂_C _ _
  have hne : ψ Polynomial.X ≠ 0 := by
    rw [hX, framingVar]
    exact HahnSeries.single_ne_zero one_ne_zero
  have hord : OrderGE (L.length : ℤ) (evalScaledMap 1 0 (ψ.comp Polynomial.C)
      (cumulant (framedProduct (ψ Polynomial.X)) ((m : ℕ) : ℤ) (toInts L))) := by
    rw [hX, hC]
    refine orderGE_eval_cumulant m L fun j e' n hn => ?_
    show (HahnSeries.C ((evalScaled 1 0 (MvPolynomial.X j)).coeff e')).coeff n = 0
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]
  have hprod : ((m :: L).map fun x : ℕ+ => (ψ Polynomial.X * ((x : ℕ) : LaurentSeries ℂ))⁻¹).prod =
      HahnSeries.single (-((L.length + 1 : ℕ) : ℤ))
        ((m :: L).map fun x : ℕ+ => (((x : ℕ) : ℂ))⁻¹).prod := by
    rw [← List.length_cons (a := m)]
    induction m :: L with
    | nil => simp
    | cons x U ih =>
      rw [List.map_cons, List.prod_cons, ih, hX, framingVar, ← map_natCast (HahnSeries.C (Γ := ℤ)),
        HahnSeries.C_apply, HahnSeries.single_mul_single, HahnSeries.inv_single,
        HahnSeries.single_mul_single, List.map_cons, List.prod_cons, List.length_cons, one_mul]
      congr 2
      push_cast
      ring
  have key := hord e ((i : ℤ) - ((L.length + 1 : ℕ) : ℤ)) (by omega)
  rw [coeff_evalScaledMap_cumulant ψ hne, hprod, HahnSeries.coeff_single_mul] at key
  rcases mul_eq_zero.1 key with h | h
  · exfalso
    refine List.prod_ne_zero (fun h0 => ?_) h
    obtain ⟨x, -, hx⟩ := List.mem_map.1 h0
    exact inv_ne_zero (Nat.cast_ne_zero.2 x.ne_zero) hx
  · have hterm : ∀ j : ℕ, ((HahnSeries.C ((framingPoly m L e).coeff j) *
        (framingVar : LaurentSeries ℂ) ^ j).coeff (i : ℤ)) =
          if j = i then (framingPoly m L e).coeff j else 0 := fun j => by
      rw [framingVar, HahnSeries.single_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
        HahnSeries.coeff_single]
      simp [eq_comm]
    rw [sub_neg_eq_add, sub_add_cancel, hψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def, HahnSeries.coeff_sum, Finset.sum_congr rfl fun j _ => hterm j,
      Finset.sum_ite_eq'] at h
    by_contra hne'
    rw [if_pos (Polynomial.mem_support_iff.2 hne')] at h
    exact hne' h

/-- **The connected parts at small framing**: each coefficient is `f ^ n` times a polynomial. -/
theorem exists_coeff_evalScaled_cumulant_eq (m : ℕ+) (L : List ℕ+) (e : ℤ) :
    ∃ Q : Polynomial ℂ, ∀ f : ℂ, f ≠ 0 →
      (evalScaled 1 0 (cumulant (framedProduct f) ((m : ℕ) : ℤ) (toInts L))).coeff e =
        f ^ L.length * Q.eval f := by
  obtain ⟨P, hP⟩ : Polynomial.X ^ (2 * L.length + 1) ∣ framingPoly m L e :=
    Polynomial.X_pow_dvd_iff.2 fun i hi => coeff_framingPoly_eq_zero m L e hi
  refine ⟨Polynomial.C ((m :: L).map fun x : ℕ+ => (((x : ℕ) : ℂ))⁻¹).prod * P, fun f hf => ?_⟩
  have h := coeff_evalScaledMap_cumulant (Polynomial.evalRingHom f) (by simpa using hf) m L e
  rw [show (Polynomial.evalRingHom f).comp Polynomial.C = RingHom.id ℂ by ext; simp,
    evalScaledMap_id, Polynomial.coe_evalRingHom, Polynomial.eval_X, hP] at h
  have hp : ((m :: L).map fun x : ℕ+ => (f * ((x : ℕ) : ℂ))⁻¹).prod =
      (f ^ (L.length + 1))⁻¹ * ((m :: L).map fun x : ℕ+ => (((x : ℕ) : ℂ))⁻¹).prod := by
    rw [← List.length_cons (a := m)]
    induction m :: L with
    | nil => simp
    | cons x U ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
        mul_inv, pow_succ, mul_inv]
      ring
  rw [h, hp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, show 2 * L.length + 1 = L.length + 1 + L.length by omega, pow_add]
  field_simp
  ring

end Homfly.TorusKnot
