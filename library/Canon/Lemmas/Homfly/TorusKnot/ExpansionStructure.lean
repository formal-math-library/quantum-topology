/-
The one-variable structure of the expansion coefficients.
-/
import Canon.Lemmas.Homfly.TorusKnot.ExpansionData
import Canon.Lemmas.Homfly.TorusKnot.Junction
import Canon.Lemmas.Homfly.TorusKnot.Numerator
import Canon.Lemmas.Homfly.TorusKnot.Weight
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# The structure of the expansion coefficients

The connected part before the contraction is a polynomial in `z` whose coefficients are series
with polynomial coefficients in the argument `a` of the vertex.  With the structure of the vertex
series this writes a stable coefficient as a sum of residues of `u1^p u2^q s^(-j) V^a`, weighted by
polynomials in `a` that are divisible by `vertexFactor p q`.  Their part linear in `a` has only
negative powers of `s` if there are further exponents, and is `P (u1) - P (u2)` with
`P = u (1 + u) γ'` otherwise.

## Main definitions

* `Homfly.TorusKnot.partSeries`: the evaluated coefficient of `z^j` of a connected part.

## Main results

* `Homfly.TorusKnot.exists_expansion_data`: the data of a stable coefficient.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion SymmetricFunction
open scoped Topology

/-! ### The polynomial identity -/

/-- A coefficient of the product with a power series. -/
theorem coeff_mul_ofPowerSeries {R : Type*} [CommRing R] {x : LaurentSeries R}
    (V : PowerSeries R) {e : ℤ} {N : ℕ} (hx : ∀ n < e - N + 1, x.coeff n = 0) :
    (x * HahnSeries.ofPowerSeries ℤ R V).coeff e =
      ∑ r ∈ Finset.range N, x.coeff (e - r) * PowerSeries.coeff r V := by
  have hV : ∀ n : ℤ, (HahnSeries.ofPowerSeries ℤ R V).coeff n ≠ 0 → ∃ r : ℕ, n = r := by
    intro n hn
    rw [HahnSeries.ofPowerSeries_apply] at hn
    by_contra h
    refine hn (HahnSeries.embDomain_of_notMem_range ?_)
    rintro ⟨j, hj⟩
    exact h ⟨j, hj.symm⟩
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ij.2.toNat) (fun ij hij hne => ?_)
    (fun ij hij hne ij' hij' hne' he => ?_) (fun r hr hne => ?_) (fun ij hij hne => ?_)
  · obtain ⟨r, hr⟩ := hV _ (right_ne_zero_of_mul hne)
    have h1 : e - N + 1 ≤ ij.1 := by
      by_contra h
      exact left_ne_zero_of_mul hne (hx _ (by omega))
    have := (Finset.mem_antidiagonal.1 hij).2.2
    rw [Finset.mem_range]
    omega
  · obtain ⟨r, hr⟩ := hV _ (right_ne_zero_of_mul hne)
    obtain ⟨r', hr'⟩ := hV _ (right_ne_zero_of_mul hne')
    have := (Finset.mem_antidiagonal.1 hij).2.2
    have := (Finset.mem_antidiagonal.1 hij').2.2
    exact Prod.ext (by omega) (by omega)
  · have h2 : (HahnSeries.ofPowerSeries ℤ R V).coeff (r : ℤ) = PowerSeries.coeff r V :=
      HahnSeries.ofPowerSeries_apply_coeff V r
    refine ⟨(e - r, (r : ℤ)), Finset.mem_antidiagonal.2 ⟨?_, ?_, sub_add_cancel e (r : ℤ)⟩,
      by rwa [h2], by simp⟩
    · exact left_ne_zero_of_mul hne
    · show (HahnSeries.ofPowerSeries ℤ R V).coeff (r : ℤ) ≠ 0
      rw [h2]
      exact right_ne_zero_of_mul hne
  · obtain ⟨r, hr⟩ := hV _ (right_ne_zero_of_mul hne)
    have := (Finset.mem_antidiagonal.1 hij).2.2
    rw [hr, Int.toNat_natCast, ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ),
      show ij.1 = e - r by omega]

variable (f : ℂ) (l : ℂˣ) (lam : ℂ)

/-- The evaluated coefficient of `z^j` of a connected part times `a ħ / ς(a)`. -/
def partSeries (K : List ℕ+) (j : ℕ) : LaurentSeries (Polynomial ℂ) :=
  evalScaledMap l lam Polynomial.C ((polyPart f K).coeff j) *
    HahnSeries.ofPowerSeries ℤ (Polynomial ℂ) (invSinh Polynomial.X)

/-- That coefficient at a number. -/
theorem eval_partSeries (K : List ℕ+) (j : ℕ) (a : ℂ) :
    laurentMap (Polynomial.evalRingHom a) (partSeries f l lam K j) =
      evalScaled l lam ((shiftPart a (framedProduct f) (toInts K)).coeff j) *
        HahnSeries.ofPowerSeries ℤ ℂ (invSinh a) := by
  have h : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℂ := by
    ext
    simp
  rw [partSeries, map_mul, laurentMap_evalScaledMap, laurentMap_ofPowerSeries_invSinh,
    ← Polynomial.coeff_map, map_polyPart, h, evalScaledMap_id, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, RingHom.id_apply]

/-- The connected part at a number has no higher degree. -/
theorem natDegree_shiftPart_le (K : List ℕ+) (a : ℂ) :
    (shiftPart a (framedProduct f) (toInts K)).natDegree ≤ (polyPart f K).natDegree := by
  have h : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℂ := by
    ext
    simp
  have e := map_polyPart f (Polynomial.evalRingHom a) K
  rw [h, Polynomial.coe_evalRingHom, Polynomial.eval_X, RingHom.id_apply] at e
  rw [← e]
  exact Polynomial.natDegree_map_le

/-- The numerator at a number as a sum over the powers of `z` and of the coupling. -/
theorem eval_coeff_numerator (e : ℕ) {N : ℕ} (K : List ℕ+)
    (hN : ∀ j ≤ (polyPart f K).natDegree, ∀ n < (e : ℤ) - N + 1,
      (partSeries f l lam K j).coeff n = 0) (m : ℤ) (a : ℂ) :
    (l : ℂ) ^ (m + exponentSum K) * ((numerator f l lam m K).coeff e).eval a =
      ∑ j ∈ Finset.range ((polyPart f K).natDegree + 1), ∑ r ∈ Finset.range N,
        (l : ℂ) ^ (exponentSum K - j) * ((partSeries f l lam K j).coeff ((e : ℤ) - r)).eval a *
          if 0 ≤ m + j then PowerSeries.coeff r (vertexSeries lam a (m + j).toNat)
          else 0 := by
  have e1 : ((numerator f l lam m K).coeff e).eval a = (evalScaled l lam (contract a m
      (shiftPart a (framedProduct f) (toInts K))) *
        HahnSeries.ofPowerSeries ℤ ℂ (invSinh a)).coeff e := by
    rw [← eval_numerator]
    rfl
  have e2 : contract a m (shiftPart a (framedProduct f) (toInts K)) =
      ∑ j ∈ Finset.range ((polyPart f K).natDegree + 1),
        vertexCoeffInt a (m + j) * (shiftPart a (framedProduct f) (toInts K)).coeff j :=
    Polynomial.sum_over_range' _ (fun j => mul_zero _) _
      (Nat.lt_succ_of_le (natDegree_shiftPart_le f K a))
  rw [e1, e2, map_sum, Finset.sum_mul, HahnSeries.coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_mul, mul_assoc, ← eval_partSeries, vertexCoeffInt]
  split_ifs with h
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, m + j = n := ⟨(m + j).toNat, by omega⟩
    have hv : evalScaled l lam (vertexCoeff a n) = HahnSeries.C (((l : ℂ) ^ n)⁻¹) *
        HahnSeries.ofPowerSeries ℤ ℂ (vertexSeries lam a n) := by
      rw [← evalScaled_vertexCoeff, mul_left_comm, ← map_mul,
        inv_mul_cancel₀ (pow_ne_zero _ l.ne_zero), map_one, mul_one]
    rw [hn, Int.toNat_natCast, hv, mul_assoc, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
      mul_comm (HahnSeries.ofPowerSeries ℤ ℂ _), coeff_mul_ofPowerSeries _ fun k hk => ?_,
      ← mul_assoc, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [show exponentSum K - (j : ℤ) = m + exponentSum K - n by omega,
        zpow_sub₀ l.ne_zero, zpow_natCast, div_eq_mul_inv, ← mul_assoc]
      rfl
    · show (Polynomial.evalRingHom a) ((partSeries f l lam K j).coeff k) = 0
      rw [hN j (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) k hk, map_zero]
  · simp

/-! ### The coefficient of `z^0` and the value at `0` -/

/-- The connected parts have no constant term in `z` beyond the empty one. -/
theorem coeff_zero_shiftPart {R : Type*} [CommRing R] [Algebra ℚ R] (a : R)
    {G : List ℤ → MvPolynomial ℕ (LaurentSeries R)} (hG : G [] = 1) (K : List ℤ) :
    (shiftPart a G K).coeff 0 = if K = [] then 1 else 0 := by
  have h1 := eq_connectedPart (A := MvPolynomial ℕ (LaurentSeries R)) (D := G) (M := G)
    (X := fun U => (shiftPart a G U).coeff 0) hG (fun L => ?_) K
  · have h2 := eq_connectedPart (A := MvPolynomial ℕ (LaurentSeries R)) (D := G) (M := G)
      (X := fun U : List ℤ => if U = [] then 1 else 0) hG (fun L => ?_) K
    · exact h1.trans h2.symm
    · rw [splitSum_left_nil L _ fun U T hU => by rw [if_neg hU, zero_mul], if_pos rfl, one_mul]
  · conv_rhs => rw [← coeff_zero_shift a (G L), ← sum_splits_shiftPart G hG a L]
    have := map_splitSum (Polynomial.constantCoeff (R := MvPolynomial ℕ (LaurentSeries R))
      ).toAddMonoidHom L fun U T => shiftPart a G U * Polynomial.C (G T)
    simpa using this.symm

/-- At `a = 0` the series vanishes if there are further exponents. -/
theorem eval_zero_coeff_partSeries {K : List ℕ+} (hK : K ≠ []) (j : ℕ) (n : ℤ) :
    ((partSeries f l lam K j).coeff n).eval 0 = 0 := by
  show (laurentMap (Polynomial.evalRingHom (0 : ℂ)) (partSeries f l lam K j)).coeff n = 0
  rw [eval_partSeries, shiftPart_zero _ (framedProduct_nil f),
    if_neg (by simpa [toInts] using hK), Polynomial.coeff_zero, map_zero, zero_mul,
    HahnSeries.coeff_zero]

/-- Without further exponents the connected part is `1`. -/
theorem polyPart_nil : polyPart f [] = 1 :=
  shiftPart_nil _ (by rw [framedProduct_nil, map_one]) _

/-- Without further exponents the series is `a ħ / ς(a)`. -/
theorem partSeries_nil :
    partSeries f l lam [] 0 = HahnSeries.ofPowerSeries ℤ (Polynomial ℂ) (invSinh Polynomial.X) := by
  rw [partSeries, polyPart_nil, Polynomial.coeff_one_zero, map_one, one_mul]

/-- Its coefficient of `ħ^n` is a multiple of `a^n`. -/
theorem coeff_partSeries_nil (n : ℕ) :
    (partSeries f l lam [] 0).coeff (n : ℤ) = Polynomial.X ^ n *
      Polynomial.C (algebraMap ℚ ℂ (PowerSeries.coeff n (sinhSeries (1 : ℚ))⁻¹)) := by
  rw [partSeries_nil, HahnSeries.ofPowerSeries_apply_coeff, invSinh, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-! ### The weights -/

/-- The number of linear factors of `vertexFactor p q` that vanish at `0`. -/
def rootOrder (p q : ℕ) : ℕ :=
  min p 1 + min q 1

/-- The vertex factor is a power of `a` times the polynomial of the structure. -/
theorem vertexFactor_eq (p q : ℕ) :
    vertexFactor p q = Polynomial.X ^ rootOrder p q * structurePoly 1 p q := by
  have h : ∀ (p : ℕ) (g : ℕ → Polynomial ℂ), g 0 = Polynomial.X →
      ∏ i ∈ Finset.range p, g i = Polynomial.X ^ min p 1 * ∏ t ∈ Finset.Ico 1 p, g t := by
    intro p g hg
    rcases p with _ | p
    · simp
    · rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (Nat.succ_pos p), hg,
        min_eq_right (by omega), pow_one]
  rw [vertexFactor, structurePoly, h p _ (by simp), h q _ (by simp), rootOrder, pow_add]
  ring

/-- The polynomial of a term of the structure. -/
def termPoly (α : Polynomial ℂ) (p q : ℕ) : Polynomial ℂ :=
  (α * Polynomial.X ^ rootOrder p q).divX

/-- A weight that vanishes with the vertex factor gives a polynomial of the structure. -/
theorem X_mul_structurePoly_termPoly {α : Polynomial ℂ} {p q : ℕ}
    (h : (vertexFactor p q * α).eval 0 = 0) :
    Polynomial.X * structurePoly (termPoly α p q) p q = vertexFactor p q * α := by
  have h0 : (α * Polynomial.X ^ rootOrder p q).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    rcases Nat.eq_zero_or_pos (rootOrder p q) with hk | hk
    · have : p = 0 ∧ q = 0 := by simp only [rootOrder] at hk; omega
      obtain ⟨rfl, rfl⟩ := this
      simpa [vertexFactor, hk] using h
    · simp [zero_pow hk.ne']
  have h1 := Polynomial.X_mul_divX_add (α * Polynomial.X ^ rootOrder p q)
  rw [h0, map_zero, add_zero] at h1
  rw [vertexFactor_eq, structurePoly, structurePoly, termPoly]
  linear_combination ((∏ t ∈ Finset.Ico 1 p, (Polynomial.X + Polynomial.C (t : ℂ))) *
    ∏ t ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (t : ℂ))) * h1

/-! ### The linear part -/

/-- A sum of negative powers of `s` has no residue off `0`. -/
theorem residue_inv_sum {ι : Type*} [Fintype ι] (κ : ι → ℂ) (j : ι → ℕ) {b : ℂ} (hb : b ≠ 0) :
    residue (fun s => (∑ i, κ i * s⁻¹ ^ j i) / s) b = 0 :=
  residue_eq_zero_of_analyticAt ((Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.fun_mul ((analyticAt_inv hb).fun_pow (j i))).fun_div analyticAt_id hb)

/-- The difference of one polynomial `u (1 + u) γ'` at `u1` and at `u2` is exact after a division
by `s`. -/
theorem residue_tail_sub (lam : ℂ) (γ : Polynomial ℂ) (b : ℂ) :
    residue (fun s =>
      ((Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).eval (u1 lam s) -
        (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).eval (u2 s)) / s) b = 0 := by
  set P := Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ with hP
  have hm : ∀ c : ℂ, MeromorphicAt (fun s : ℂ => γ.eval (c * s / (1 - c * s))) b := fun c => by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const _ b).fun_mul
      ((((MeromorphicAt.const c b).fun_mul (MeromorphicAt.id b)).fun_div
        ((MeromorphicAt.const _ b).fun_sub
          ((MeromorphicAt.const c b).fun_mul (MeromorphicAt.id b)))).fun_pow i)
  rw [residue_congr (g := deriv fun s =>
      γ.eval (lam * s / (1 - lam * s)) - γ.eval (1 * s / (1 - 1 * s))) ?_,
    residue_deriv ((hm lam).fun_sub (hm 1))]
  have hne' : ∀ x : ℂ, ∀ᶠ s in 𝓝[≠] b, s ≠ x := fun x => by
    rcases eq_or_ne b x with rfl | hx
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (eventually_ne_nhds hx)
  have hne : ∀ c : ℂ, ∀ᶠ s in 𝓝[≠] b, 1 - c * s ≠ 0 := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    filter_upwards [hne' c⁻¹] with s hs h
    refine hs ?_
    field_simp
    linear_combination -h
  filter_upwards [hne lam, hne 1, hne' 0] with s h1 h2 hs
  have hd : ∀ c : ℂ, 1 - c * s ≠ 0 →
      HasDerivAt (fun z => γ.eval (c * z / (1 - c * z)))
        (P.eval (c * s / (1 - c * s)) / s) s := by
    intro c hc
    have h3 : HasDerivAt (fun z : ℂ => c * z / (1 - c * z)) (c / (1 - c * s) ^ 2) s := by
      have h4 := ((hasDerivAt_id' s).const_mul c).fun_div
        (((hasDerivAt_id' s).const_mul c).const_sub 1) hc
      refine h4.congr_deriv ?_
      field_simp
      ring
    refine ((γ.hasDerivAt _).comp s h3).congr_deriv ?_
    simp only [hP, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    field_simp
    ring
  rw [((hd lam h1).fun_sub (hd 1 h2)).deriv, u1, u2, sub_div, one_mul]

/-! ### The data -/

/-- The structure of the vertex series over a square of indices of any size. -/
theorem exists_vertexSeries_residuePolynomial (r : ℕ) : ∃ β : ℕ → ℕ → Polynomial ℂ,
    (∀ (N : ℕ), r < N → ∀ (c a : ℂ) (n : ℤ),
      (if 0 ≤ n then PowerSeries.coeff r (vertexSeries c a n.toNat) else 0) =
        ∑ p : Fin N, ∑ q : Fin N,
          (vertexFactor p q * β p q * residuePolynomial c p q n).eval a) ∧
    (r = 0 → ∀ p q, p ≠ 0 ∨ q ≠ 0 → β p q = 0) ∧
    (0 < r → (∀ p q, (vertexFactor p q * β p q).eval 0 = 0) ∧
      ∃ γ : Polynomial ℂ,
        (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).natDegree ≤ r ∧ ∀ p q,
        (Polynomial.derivative (vertexFactor p q * β p q)).eval 0 =
          (if q = 0 then (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).coeff p
            else 0) -
          (if p = 0 then (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).coeff q
            else 0)) := by
  obtain ⟨β, -, hexp, hpos⟩ := exists_vertexSeries_structure r
  refine ⟨fun p q => if p ≤ r ∧ q ≤ r then β p q else 0, fun N hN c a n => ?_,
    fun hr p q h => if_neg (by omega), fun hr => ?_⟩
  · rcases lt_or_ge n 0 with hn | hn
    · rw [if_neg (not_le.2 hn)]
      exact (Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
        rw [residuePolynomial, if_neg (not_le.2 hn), mul_zero, Polynomial.eval_zero]).symm
    have hs : ∀ F : ℕ → ℂ, (∀ p, r < p → F p = 0) →
        ∑ p ∈ Finset.range (r + 1), F p = ∑ p : Fin N, F p := fun F hF => by
      rw [Fin.sum_univ_eq_sum_range]
      exact Finset.sum_subset (fun p hp => Finset.mem_range.2 (by
        have := Finset.mem_range.1 hp; omega)) fun p _ hp => hF p (by
        simp only [Finset.mem_range] at hp; omega)
    rw [if_pos hn, hexp, Finset.mul_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (hs (fun p => ∑ q : Fin N,
      (vertexFactor p q * (if p ≤ r ∧ (q : ℕ) ≤ r then β p q else 0) *
        residuePolynomial c p q n).eval a) fun p hp =>
          Finset.sum_eq_zero fun q _ => by simp [show ¬p ≤ r by omega])
    rw [Finset.mul_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun q hq => ?_) (hs (fun q =>
      (vertexFactor p q * (if p ≤ r ∧ q ≤ r then β p q else 0) *
        residuePolynomial c p q n).eval a) fun q hq => by simp [show ¬q ≤ r by omega])
    rw [Finset.mem_range] at hp hq
    rw [if_pos ⟨by omega, by omega⟩, Polynomial.eval_mul (p := vertexFactor p q * β p q),
      eval_residuePolynomial, if_pos hn, ← PowerSeries.coeff_C_mul]
    congr 1
    ring
  · obtain ⟨h0, γ, hdeg, hγ⟩ := hpos hr
    refine ⟨fun p q => ?_, γ, hdeg, fun p q => ?_⟩
    · by_cases h : p ≤ r ∧ q ≤ r
      · simpa [h] using h0 p q
      · simp [h]
    · by_cases h : p ≤ r ∧ q ≤ r
      · simpa [h] using hγ p q
      · have hz : ∀ x, r < x →
            (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).coeff x = 0 :=
          fun x hx => Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hx)
        rcases not_and_or.1 h with h' | h'
        · simp [h, hz p (by omega), show p ≠ 0 by omega]
        · simp [h, hz q (by omega), show q ≠ 0 by omega]

/-- The weight of `z^j` and of the order `r` of the vertex series. -/
def weightPoly (g : ℕ) (K : List ℕ+) (j r : ℕ) : Polynomial ℂ :=
  Polynomial.C ((l : ℂ) ^ (exponentSum K - j)) *
    (partSeries f l lam K j).coeff (((2 * g + K.length : ℕ) : ℤ) - r)

/-- The weights of the connected part of nothing. -/
theorem exists_weightPoly_nil_eq (g r : ℕ) :
    ∃ d : ℂ, weightPoly f l lam g [] 0 r = Polynomial.C d * Polynomial.X ^ (2 * g - r) ∧
      (2 * g < r → d = 0) := by
  rcases lt_or_ge (2 * g) r with h | h
  · refine ⟨0, ?_, fun _ => rfl⟩
    rw [weightPoly, partSeries_nil, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range, mul_zero, map_zero, zero_mul]
    rintro ⟨j, hj⟩
    simp at hj
    omega
  · refine ⟨(l : ℂ) ^ (exponentSum [] - ((0 : ℕ) : ℤ)) *
      algebraMap ℚ ℂ (PowerSeries.coeff (2 * g - r) (sinhSeries (1 : ℚ))⁻¹), ?_,
      fun h' => absurd h' (by omega)⟩
    rw [weightPoly, List.length_nil, add_zero,
      show ((2 * g : ℕ) : ℤ) - r = ((2 * g - r : ℕ) : ℤ) by omega, coeff_partSeries_nil, map_mul]
    ring

/-- The value at `0` of a weight vanishes but for the connected part of nothing in the top
order. -/
theorem eval_zero_weightPoly (g : ℕ) (K : List ℕ+) {j : ℕ} (hj : j ≤ (polyPart f K).natDegree)
    {r : ℕ} (h : K ≠ [] ∨ r ≠ 2 * g) : (weightPoly f l lam g K j r).eval 0 = 0 := by
  rcases eq_or_ne K [] with rfl | hK
  · obtain rfl : j = 0 := by
      rw [polyPart_nil, Polynomial.natDegree_one] at hj
      omega
    obtain ⟨d, hd, hd0⟩ := exists_weightPoly_nil_eq f l lam g r
    rcases lt_or_ge (2 * g) r with h' | h'
    · simp [hd, hd0 h']
    · have : 2 * g - r ≠ 0 := by have := h.resolve_left (by simp); omega
      simp [hd, zero_pow this]
  · simp [weightPoly, eval_zero_coeff_partSeries f l lam hK]

/-- A weight times a polynomial of the vertex series vanishes at `0`, and its derivative there. -/
theorem eval_derivative_weight {A V : Polynomial ℂ} :
    (Polynomial.derivative (A * V)).eval 0 =
      (Polynomial.derivative A).eval 0 * V.eval 0 + A.eval 0 * (Polynomial.derivative V).eval 0 := by
  simp [Polynomial.derivative_mul]

variable {f} {g : ℕ} {K : List ℕ+}

/-- The scaled numerator as a combination of the residue polynomials. -/
theorem C_mul_coeff_numerator {N : ℕ}
    (hN : ∀ j ≤ (polyPart f K).natDegree, ∀ n < ((2 * g + K.length : ℕ) : ℤ) - N + 1,
      (partSeries f l lam K j).coeff n = 0)
    {β : ℕ → ℕ → ℕ → Polynomial ℂ}
    (hexp : ∀ r N : ℕ, r < N → ∀ (c a : ℂ) (n : ℤ),
      (if 0 ≤ n then PowerSeries.coeff r (vertexSeries c a n.toNat) else 0) =
        ∑ p : Fin N, ∑ q : Fin N,
          (vertexFactor p q * β r p q * residuePolynomial c p q n).eval a) (m : ℤ) :
    Polynomial.C ((l : ℂ) ^ (m + exponentSum K)) *
        (numerator f l lam m K).coeff ((2 * g + K.length : ℕ) : ℤ) =
      ∑ i : Fin ((polyPart f K).natDegree + 1) × Fin N × Fin N × Fin N,
        vertexFactor i.2.2.1 i.2.2.2 * (weightPoly f l lam g K i.1 i.2.1 *
            β i.2.1 i.2.2.1 i.2.2.2) *
          residuePolynomial lam i.2.2.1 i.2.2.2 (m + (i.1 : ℕ)) := by
  refine Polynomial.funext fun a => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_coeff_numerator f l lam _ K hN m a,
    Polynomial.eval_finsetSum, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hexp r N r.2, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [weightPoly, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- A finite combination of residues is the residue of the combination. -/
theorem residue_structureW_mul {ι : Type*} [Fintype ι] (R : ι → Polynomial ℂ) (p q j : ι → ℕ)
    (lam x a : ℂ) (m : ℤ) :
    residue (fun s => structureW R (fun i => structureTerm lam (p i) (q i) (j i)) x s *
        vPow lam a s * (s ^ (m + 1))⁻¹) 0 =
      ∑ i, (R i).eval x * (residuePolynomial lam (p i) (q i) (m + j i)).eval a := by
  have hm : ∀ i, MeromorphicAt (fun s : ℂ =>
      structureTerm lam (p i) (q i) (j i) s * vPow lam a s * (s ^ (m + 1))⁻¹) 0 := fun i =>
    ((meromorphicAt_structureTerm lam _ _ _ 0).fun_mul
      (analyticAt_vPow lam a).meromorphicAt).fun_mul ((MeromorphicAt.id 0).fun_zpow _).fun_inv
  rw [residue_congr (g := fun s => ∑ i, (R i).eval x *
    (structureTerm lam (p i) (q i) (j i) s * vPow lam a s * (s ^ (m + 1))⁻¹))
    (Eventually.of_forall fun s => by simp [structureW, Finset.sum_mul, mul_assoc]),
    residue_sum _ fun i _ => (MeromorphicAt.const _ 0).fun_mul (hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residue_const_mul (hm i), residue_structureTerm_mul_vPow]

/-- The same with a factor `log V`. -/
theorem residue_vLog_mul_structureW_mul {ι : Type*} [Fintype ι] (R : ι → Polynomial ℂ)
    (p q j : ι → ℕ) (lam x a : ℂ) (m : ℤ) :
    residue (fun s => vLog lam s * structureW R
        (fun i => structureTerm lam (p i) (q i) (j i)) x s *
        vPow lam a s * (s ^ (m + 1))⁻¹) 0 =
      ∑ i, (R i).eval x *
        (Polynomial.derivative (residuePolynomial lam (p i) (q i) (m + j i))).eval a := by
  have hm : ∀ i, MeromorphicAt (fun s => vLog lam s *
      (structureTerm lam (p i) (q i) (j i) s * vPow lam a s * (s ^ (m + 1))⁻¹)) 0 := fun i =>
    (analyticAt_vLog lam).meromorphicAt.fun_mul (((meromorphicAt_structureTerm lam _ _ _ 0).fun_mul
      (analyticAt_vPow lam a).meromorphicAt).fun_mul ((MeromorphicAt.id 0).fun_zpow _).fun_inv)
  rw [residue_congr (g := fun s => ∑ i, (R i).eval x * (vLog lam s *
    (structureTerm lam (p i) (q i) (j i) s * vPow lam a s * (s ^ (m + 1))⁻¹)))
    (Eventually.of_forall fun s => by
      simp only [structureW, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring),
    residue_sum _ fun i _ => (MeromorphicAt.const _ 0).fun_mul (hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residue_const_mul (hm i), residue_vLog_mul_structureTerm]

/-- The linear part without further exponents. -/
theorem sum_linear_nil {J N e : ℕ} (hJ : J = 1) (he : e < N) {κ : ℂ} {Q : Polynomial ℂ}
    (hQ : Q.natDegree < N) (lam : ℂ) {c : Fin J × Fin N × Fin N × Fin N → ℂ}
    (hc : ∀ i, c i = if (i.2.1 : ℕ) = e then κ *
      ((if (i.2.2.2 : ℕ) = 0 then Q.coeff i.2.2.1 else 0) -
        if (i.2.2.1 : ℕ) = 0 then Q.coeff i.2.2.2 else 0) else 0) (s : ℂ) :
    ∑ i, c i * structureTerm lam i.2.2.1 i.2.2.2 i.1 s =
      κ * (Q.eval (u1 lam s) - Q.eval (u2 s)) := by
  subst hJ
  have hQe : ∀ u : ℂ, Q.eval u = ∑ p : Fin N, Q.coeff p * u ^ (p : ℕ) := fun u => by
    rw [Fin.sum_univ_eq_sum_range fun p => Q.coeff p * u ^ p]
    exact Polynomial.eval_eq_sum_range' hQ u
  simp only [hc, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (0 : Fin 1)
    (fun j hj => absurd (Subsingleton.elim _ _) hj), Fintype.sum_prod_type,
    Fintype.sum_eq_single (⟨e, he⟩ : Fin N)
      (fun r hr' => Finset.sum_eq_zero fun _ _ => if_neg fun h => hr' (Fin.ext h)),
    Fintype.sum_prod_type]
  simp only [if_true, structureTerm, Fin.val_zero, pow_zero, mul_one, mul_sub, sub_mul,
    Finset.sum_sub_distrib, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [hQe, hQe, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_eq_single (⟨0, by omega⟩ : Fin N)
      (fun q hq => if_neg fun h => hq (Fin.ext h)), if_pos rfl]
    simp
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single (⟨0, by omega⟩ : Fin N)
      (fun p hp => if_neg fun h => hp (Fin.ext h)), if_pos rfl]
    simp
    ring

/-- **The one-variable structure of the stable coefficients.** -/
theorem exists_expansion_data {f : ℂ} (hb : IsInsertionBase f) (hf : f ≠ 0) (g : ℕ)
    (K : List ℕ+) (hgK : 2 ≤ 2 * g + K.length) :
    ∃ (N : ℕ) (a : Fin N → Polynomial ℂ) (p q j : Fin N → ℕ),
      residue (fun s => structureW (fun i => structurePoly (a i) (p i) (q i))
        (fun i => structureTerm lam (p i) (q i) (j i)) 0 s / s) 1 = 0 ∧
      (lam ≠ 0 → residue (fun s => structureW (fun i => structurePoly (a i) (p i) (q i))
        (fun i => structureTerm lam (p i) (q i) (j i)) 0 s / s)
          lam⁻¹ = 0) ∧
      ∀ m : ℤ,
        expansionCoeff f l lam g m K = residue (fun s => structureW
            (fun i => structurePoly (a i) (p i) (q i))
            (fun i => structureTerm lam (p i) (q i) (j i)) (f * m) s *
              vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 ∧
        insertionCoeff f l lam g m K = residue (fun s => (structureW
            (fun i => Polynomial.derivative (structurePoly (a i) (p i) (q i)))
            (fun i => structureTerm lam (p i) (q i) (j i)) (f * m) s +
          vLog lam s * structureW (fun i => structurePoly (a i) (p i) (q i))
            (fun i => structureTerm lam (p i) (q i) (j i)) (f * m) s) *
            vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := by
  obtain ⟨N, heN, hN⟩ : ∃ N, 2 * g + K.length < N ∧ ∀ j ≤ (polyPart f K).natDegree,
      ∀ n < ((2 * g + K.length : ℕ) : ℤ) - N + 1, (partSeries f l lam K j).coeff n = 0 := by
    refine ⟨(∑ j ∈ Finset.range ((polyPart f K).natDegree + 1), (((2 * g + K.length : ℕ) : ℤ) + 1 -
      (partSeries f l lam K j).order).toNat) + (2 * g + K.length) + 1,
        by omega, fun j hj n hn => ?_⟩
    refine HahnSeries.coeff_eq_zero_of_lt_order ?_
    have h1 := Finset.single_le_sum (f := fun j => (((2 * g + K.length : ℕ) : ℤ) + 1 -
      (partSeries f l lam K j).order).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (show j < (polyPart f K).natDegree + 1 by omega))
    omega
  choose β hexp hz hpos using exists_vertexSeries_residuePolynomial
  let ι := Fin ((polyPart f K).natDegree + 1) × Fin N × Fin N × Fin N
  let V : ι → Polynomial ℂ := fun i => vertexFactor i.2.2.1 i.2.2.2 * β i.2.1 i.2.2.1 i.2.2.2
  let α : ι → Polynomial ℂ := fun i => weightPoly f l lam g K i.1 i.2.1 * β i.2.1 i.2.2.1 i.2.2.2
  let P : ι → Polynomial ℂ := fun i =>
    structurePoly (termPoly (α i) i.2.2.1 i.2.2.2) i.2.2.1 i.2.2.2
  let T : ι → ℂ → ℂ := fun i => structureTerm lam i.2.2.1 i.2.2.2 i.1
  have hsplit : ∀ i : ι, vertexFactor i.2.2.1 i.2.2.2 * α i =
      weightPoly f l lam g K i.1 i.2.1 * V i := fun i => mul_left_comm _ _ _
  have hj : ∀ i : ι, (i.1 : ℕ) ≤ (polyPart f K).natDegree := fun i => Nat.le_of_lt_succ i.1.2
  have hV0 : ∀ i : ι, (i.2.1 : ℕ) ≠ 0 → (V i).eval 0 = 0 := fun i hi =>
    (hpos _ (Nat.pos_of_ne_zero hi)).1 _ _
  have hXP : ∀ i : ι, Polynomial.X * P i = vertexFactor i.2.2.1 i.2.2.2 * α i := fun i => by
    refine X_mul_structurePoly_termPoly ?_
    rw [hsplit, Polynomial.eval_mul]
    rcases eq_or_ne (i.2.1 : ℕ) 0 with hr | hr
    · rw [eval_zero_weightPoly f l lam g K (hj i) ?_, zero_mul]
      rcases eq_or_ne K [] with rfl | hK
      · right
        simp at hgK
        omega
      · exact Or.inl hK
    · rw [hV0 i hr, mul_zero]
  have hP0 : ∀ i : ι, (P i).eval 0 = (Polynomial.derivative
      (weightPoly f l lam g K i.1 i.2.1)).eval 0 *
      (V i).eval 0 + (weightPoly f l lam g K i.1 i.2.1).eval 0 *
        (Polynomial.derivative (V i)).eval 0 := fun i => by
    rw [← eval_derivative_weight, ← hsplit, ← hXP]
    simp [Polynomial.derivative_mul]
  have he : ((2 * g + K.length : ℕ) : ℤ) = 2 * (g : ℤ) + K.length := by push_cast; ring
  have hgK' : g ≠ 0 ∨ K ≠ [] := by
    rcases eq_or_ne K [] with rfl | hK
    · left; simp at hgK; omega
    · exact Or.inr hK
  have hsum : ∀ m : ℤ, Polynomial.C ((l : ℂ) ^ (m + exponentSum K)) *
      ((numerator f l lam m K).coeff (2 * (g : ℤ) + K.length)).divX =
        ∑ i : ι, P i * residuePolynomial lam i.2.2.1 i.2.2.2 (m + (i.1 : ℕ)) := by
    intro m
    refine mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℂ)) ?_
    have hX := Polynomial.X_mul_divX_add ((numerator f l lam m K).coeff (2 * (g : ℤ) + K.length))
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_zero_coeff_numerator f l lam g m K hgK', map_zero,
      add_zero] at hX
    rw [mul_left_comm, hX, Finset.mul_sum, ← he, C_mul_coeff_numerator l lam hN hexp m]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc Polynomial.X, hXP]
  have hW0 : ∀ b : ℂ, b ≠ 0 → residue (fun s => (∑ i, (P i).eval 0 * T i s) / s) b = 0 := by
    rcases eq_or_ne K [] with rfl | hK
    · simp only [List.length_nil, add_zero] at hgK heN
      obtain ⟨-, γ, hdeg, hγ⟩ := hpos (2 * g) (by omega)
      set κ := (weightPoly f l lam g [] 0 (2 * g)).eval 0 with hκ
      have hj0 : ∀ i : ι, (i.1 : ℕ) = 0 := fun i => by
        have h := hj i
        have : (polyPart f []).natDegree = 0 := by rw [polyPart_nil, Polynomial.natDegree_one]
        omega
      have hval : ∀ i : ι, (P i).eval 0 = if (i.2.1 : ℕ) = 2 * g then κ *
          ((if (i.2.2.2 : ℕ) = 0 then
              (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).coeff i.2.2.1 else 0) -
            if (i.2.2.1 : ℕ) = 0 then
              (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).coeff i.2.2.2 else 0)
          else 0 := by
        intro i
        rw [hP0, hj0]
        by_cases hre : (i.2.1 : ℕ) = 2 * g
        · rw [if_pos hre, hV0 i (by omega), mul_zero, zero_add, hre, ← hκ]
          simp only [V, hre, hγ]
        · rw [if_neg hre, eval_zero_weightPoly f l lam g [] (Nat.zero_le _) (Or.inr hre), zero_mul,
            add_zero]
          rcases eq_or_ne (i.2.1 : ℕ) 0 with hr0 | hr0
          · obtain ⟨d, hd, -⟩ := exists_weightPoly_nil_eq f l lam g 0
            rw [hr0, hd]
            simp [Polynomial.derivative_X_pow, zero_pow (show 2 * g - 1 ≠ 0 by omega)]
          · rw [hV0 i hr0, mul_zero]
      have hfun : ∀ s, ∑ i, (P i).eval 0 * T i s =
          κ * ((Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).eval
              (u1 lam s) -
            (Polynomial.X * (1 + Polynomial.X) * Polynomial.derivative γ).eval (u2 s)) :=
        fun s => sum_linear_nil (by rw [polyPart_nil, Polynomial.natDegree_one]) heN
          (hdeg.trans_lt heN) _ hval s
      intro b _
      simp only [hfun, mul_div_assoc]
      rcases eq_or_ne κ 0 with hκ0 | hκ0
      · simp [hκ0, residue_eq_zero_of_analyticAt analyticAt_const]
      rw [residue_const_mul, residue_tail_sub lam γ, mul_zero]
      have hu : ∀ c : ℂ, MeromorphicAt (fun s : ℂ => c * s / (1 - c * s)) b := fun c =>
        ((MeromorphicAt.const c b).fun_mul (MeromorphicAt.id b)).fun_div
          ((MeromorphicAt.const _ b).fun_sub
            ((MeromorphicAt.const c b).fun_mul (MeromorphicAt.id b)))
      have h2' : (fun s => u2 s) = fun s : ℂ => 1 * s / (1 - 1 * s) := by
        funext s
        simp [u2]
      have hu2 : MeromorphicAt (fun s => u2 s) b := h2' ▸ hu 1
      have hu1 : MeromorphicAt (fun s => u1 lam s) b := hu _
      simp only [Polynomial.eval_eq_sum, Polynomial.sum_def]
      exact ((MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const _ b).fun_mul
        (hu1.fun_pow i)).fun_sub (MeromorphicAt.fun_sum fun i _ =>
          (MeromorphicAt.const _ b).fun_mul (hu2.fun_pow i))).fun_div (MeromorphicAt.id b)
    · have hval : ∀ i : ι, (P i).eval 0 = (Polynomial.derivative
          (weightPoly f l lam g K i.1 i.2.1)).eval 0 * (V i).eval 0 := fun i => by
        rw [hP0, eval_zero_weightPoly f l lam g K (hj i) (Or.inl hK), zero_mul, add_zero]
      have hfun : ∀ s, ∑ i, (P i).eval 0 * T i s =
          ∑ i, (P i).eval 0 * s⁻¹ ^ (i.1 : ℕ) := fun s => Finset.sum_congr rfl fun i _ => by
        by_cases hi : (i.2.1 : ℕ) = 0 ∧ (i.2.2.1 : ℕ) = 0 ∧ (i.2.2.2 : ℕ) = 0
        · simp [T, structureTerm, hi.2.1, hi.2.2]
        · suffices (P i).eval 0 = 0 by rw [this, zero_mul, zero_mul]
          rcases eq_or_ne (i.2.1 : ℕ) 0 with hr | hr
          · rw [hval]
            simp only [V, hz _ hr _ _ (not_and_or.1 fun h => hi ⟨hr, h⟩), mul_zero,
              Polynomial.eval_zero]
          · rw [hval, hV0 i hr, mul_zero]
      simp only [hfun]
      exact fun b hb => residue_inv_sum (fun i : ι => (P i).eval 0) (fun i => (i.1 : ℕ)) hb
  let φ := (Fintype.equivFin ι).symm
  have hw : ∀ (R : ι → Polynomial ℂ) (x s : ℂ), structureW (fun i => R (φ i))
      (fun i => T (φ i)) x s = ∑ i, (R i).eval x * T i s := fun R x s =>
    φ.sum_comp fun i => (R i).eval x * T i s
  refine ⟨Fintype.card ι, fun i => termPoly (α (φ i)) (φ i).2.2.1 (φ i).2.2.2,
    fun i => (φ i).2.2.1, fun i => (φ i).2.2.2, fun i => (φ i).1, ?_, ?_, fun m => ?_⟩
  · show residue (fun s => structureW (fun i => P (φ i)) (fun i => T (φ i)) 0 s / s) 1 = 0
    simp only [hw]
    exact hW0 1 one_ne_zero
  · intro hlam
    show residue (fun s => structureW (fun i => P (φ i)) (fun i => T (φ i)) 0 s / s) _ = 0
    simp only [hw]
    exact hW0 _ (inv_ne_zero hlam)
  have h0 := eval_zero_coeff_numerator f l lam g m K hgK'
  refine ⟨?_, ?_⟩
  · rw [residue_structureW_mul, expansionCoeff_eq l lam hb hf g m K h0,
      ← Polynomial.eval_C_mul, hsum,
      Polynomial.eval_finsetSum]
    refine Eq.trans ?_ (φ.sum_comp fun i => (P i).eval (f * m) *
      (residuePolynomial lam i.2.2.1 i.2.2.2 (m + (i.1 : ℕ))).eval (f * m)).symm
    exact Finset.sum_congr rfl fun i _ => Polynomial.eval_mul
  · have hd := congrArg (fun R => (Polynomial.derivative R).eval (f * m)) (hsum m)
    rw [Polynomial.derivative_C_mul, Polynomial.eval_C_mul] at hd
    simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Finset.sum_add_distrib] at hd
    rw [insertionCoeff_eq f l lam g m K h0, hd]
    simp only [add_mul]
    have hm : ∀ R : ι → Polynomial ℂ, MeromorphicAt (fun s => structureW (fun i => R (φ i))
        (fun i => T (φ i)) (f * m) s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 :=
      fun R => ((MeromorphicAt.fun_sum fun i _ => (MeromorphicAt.const _ 0).fun_mul
        (meromorphicAt_structureTerm _ _ _ _ 0)).fun_mul
        (analyticAt_vPow _ _).meromorphicAt).fun_mul ((MeromorphicAt.id 0).fun_zpow _).fun_inv
    have hm' : MeromorphicAt (fun s => vLog lam s * structureW (fun i => P (φ i))
        (fun i => T (φ i)) (f * m) s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := by
      simpa only [mul_assoc] using (analyticAt_vLog _).meromorphicAt.fun_mul (hm P)
    rw [residue_add (hm fun i => Polynomial.derivative (P i)) hm', residue_structureW_mul,
      residue_vLog_mul_structureW_mul]
    refine congrArg₂ _ (φ.sum_comp fun i => (Polynomial.derivative (P i)).eval (f * m) *
      (residuePolynomial lam i.2.2.1 i.2.2.2 (m + (i.1 : ℕ))).eval (f * m)).symm
      (φ.sum_comp fun i => (P i).eval (f * m) * (Polynomial.derivative
        (residuePolynomial lam i.2.2.1 i.2.2.2 (m + (i.1 : ℕ)))).eval (f * m)).symm

end Homfly.TorusKnot
