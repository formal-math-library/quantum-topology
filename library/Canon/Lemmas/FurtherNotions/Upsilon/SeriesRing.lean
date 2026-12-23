/-
Complexes over rings of series in a variable with real exponents, and their values at `v = 1`.
-/
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Complexes over a ring of series in one variable

The `t`-modified knot Floer complex is a free module over a ring of series in a variable `v` with
non-negative real exponents over the field with two elements: the polynomials in `v ^ (1 / n)` for
`t = m / n`, the long power series in general.  Its generators have real degrees, `v` lowers the
degree by one, and so does the differential.  Then the homogeneous cycles of degree `g` are the
cycles at `v = 1` of the generators of degree at least `g`, and no power of `v` kills the class of
such a cycle exactly if it is no boundary at `v = 1`.

## Main definitions

* `FurtherNotions.Upsilon.SeriesRing R`: the exponents, the powers of `v` and the coefficients of `R`.
* `FurtherNotions.Upsilon.SeriesRing.polynomial n`, `FurtherNotions.Upsilon.SeriesRing.longPowerSeries`: the
  polynomials in `v ^ (1 / n)` and the long power series.
* `FurtherNotions.Upsilon.IsHomogeneous S gr g c`: the chain `c` is homogeneous of degree `g`.

## Main results

* `FurtherNotions.Upsilon.exists_isHomogeneous_iff`: the classes that no power of `v` kills.
-/

open scoped NNReal Polynomial

noncomputable section

namespace FurtherNotions.Upsilon

/-- A commutative ring `R` whose elements are series `∑ v ^ α` over the field with two elements:
the real exponents that occur, the powers of the variable `v`, and the coefficients. -/
structure SeriesRing (R : Type*) [CommRing R] [Algebra (ZMod 2) R] where
  /-- The exponents of the variable. -/
  exponents : AddSubmonoid ℝ
  /-- The power `v ^ α`, for an exponent `α`. -/
  v : ℝ → R
  /-- The coefficient of `v ^ α`. -/
  coeff : R →ₗ[ZMod 2] ℝ → ZMod 2
  /-- The exponents are not negative. -/
  nonneg : ∀ α ∈ exponents, 0 ≤ α
  /-- The variable itself is in the ring. -/
  one_mem : 1 ∈ exponents
  /-- A series without coefficients is zero. -/
  eq_zero : ∀ r, coeff r = 0 → r = 0
  /-- Only exponents have coefficients. -/
  coeff_eq_zero : ∀ r, ∀ α ∉ exponents, coeff r α = 0
  /-- The coefficients of `1`. -/
  coeff_one : ∀ β, coeff 1 β = if β = 0 then 1 else 0
  /-- Multiplication by `v ^ α` moves the coefficients. -/
  coeff_v_mul : ∀ α ∈ exponents, ∀ r β, coeff (v α * r) β = coeff r (β - α)

variable {R : Type*} [CommRing R] [Algebra (ZMod 2) R]

namespace SeriesRing

/-- A ring of series whose exponents are indexed by an additive monoid. -/
def ofIndex {ι : Type*} [AddCommMonoid ι] (e : ι →+ ℝ) (he : Function.Injective e)
    (nonneg : ∀ i, 0 ≤ e i) (one_mem : ∃ i, e i = 1) (v : ι → R) (coeff : R → ι → ZMod 2)
    (hzero : coeff 0 = 0) (hadd : ∀ r s, coeff (r + s) = coeff r + coeff s)
    (eq_zero : ∀ r, coeff r = 0 → r = 0) (coeff_one : ∀ i, coeff 1 i = if e i = 0 then 1 else 0)
    (coeff_add : ∀ i r j, coeff (v i * r) (i + j) = coeff r j)
    (coeff_ne : ∀ i r k, (∀ j, i + j ≠ k) → coeff (v i * r) k = 0) : SeriesRing R where
  exponents := AddMonoidHom.mrange e
  v := Function.extend e v 0
  coeff := AddMonoidHom.toZModLinearMap 2
    { toFun := fun r => Function.extend e (coeff r) 0
      map_zero' := by rw [hzero, Function.extend_zero]
      map_add' := fun r s => by rw [hadd, ← Function.extend_add, add_zero] }
  nonneg := by rintro _ ⟨i, rfl⟩; exact nonneg i
  one_mem := one_mem
  eq_zero := fun r hr => eq_zero r (funext fun i => by
    have := congrFun hr (e i)
    simpa [he.extend_apply] using this)
  coeff_eq_zero := fun r α hα => Function.extend_apply' _ _ _ hα
  coeff_one := fun β => by
    by_cases hβ : ∃ i, e i = β
    · obtain ⟨i, rfl⟩ := hβ
      simp [he.extend_apply, coeff_one]
    · rw [if_neg fun h => hβ ⟨0, by rw [map_zero, h]⟩]
      exact Function.extend_apply' _ _ _ hβ
  coeff_v_mul := by
    rintro _ ⟨i, rfl⟩ r β
    simp only [AddMonoidHom.coe_toZModLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      he.extend_apply]
    by_cases hβ : ∃ j, e j = β - e i
    · obtain ⟨j, hj⟩ := hβ
      rw [← hj, he.extend_apply, show β = e (i + j) by rw [map_add, hj]; ring, he.extend_apply,
        coeff_add]
    · rw [Function.extend_apply' _ _ _ hβ]
      by_cases hk : ∃ k, e k = β
      · obtain ⟨k, rfl⟩ := hk
        rw [he.extend_apply]
        exact coeff_ne i r k fun j hj => hβ ⟨j, by rw [← hj, map_add]; ring⟩
      · exact Function.extend_apply' _ _ _ hk

/-- The multiples of `1 / n` by different numbers are different. -/
theorem injective_natCast_mul_inv {n : ℕ} (hn : 0 < n) :
    Function.Injective ((AddMonoidHom.mulRight ((n : ℝ)⁻¹)).comp (Nat.castAddMonoidHom ℝ)) :=
  fun i j h => by simpa [hn.ne'] using h

/-- The polynomials over the field with two elements in the variable `v ^ (1 / n)`. -/
def polynomial (n : ℕ) (hn : 0 < n) : SeriesRing (ZMod 2)[X] :=
  ofIndex (ι := ℕ) ((AddMonoidHom.mulRight ((n : ℝ)⁻¹)).comp (Nat.castAddMonoidHom ℝ))
    (injective_natCast_mul_inv hn)
    (fun k => mul_nonneg (Nat.cast_nonneg k) (inv_nonneg.2 (Nat.cast_nonneg n)))
    ⟨n, by simp [hn.ne']⟩ (fun k => Polynomial.X ^ k) Polynomial.coeff rfl
    (fun _ _ => funext fun _ => Polynomial.coeff_add _ _ _)
    (fun r hr => Polynomial.ext fun k => congrFun hr k)
    (fun i => by simp [Polynomial.coeff_one, hn.ne'])
    (fun i r j => by simp [Polynomial.coeff_X_pow_mul'])
    fun i r k hk => by
      have : ¬ i ≤ k := fun h => hk (k - i) (by omega)
      simp [Polynomial.coeff_X_pow_mul', this]

/-- The ring of long power series: the series `∑ v ^ α` over the well-ordered sets of non-negative
real exponents. -/
def longPowerSeries : SeriesRing (HahnSeries ℝ≥0 (ZMod 2)) :=
  ofIndex (ι := ℝ≥0) NNReal.toRealHom.toAddMonoidHom NNReal.coe_injective
    (fun α => α.2) ⟨1, rfl⟩ (fun α => HahnSeries.single α 1) HahnSeries.coeff rfl
    (fun _ _ => rfl)
    (fun r hr => HahnSeries.ext hr)
    (fun i => by simp [HahnSeries.coeff_one])
    (fun i r j => by
      have := HahnSeries.coeff_single_mul_add (r := (1 : ZMod 2)) (x := r) (a := j) (b := i)
      rw [add_comm] at this
      simpa using this)
    fun i r k hk => by
      change (HahnSeries.single i (1 : ZMod 2) * r).coeff k = 0
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨h1, -, h2⟩ := Finset.mem_antidiagonal.1 hp
      obtain rfl : p.1 = i := of_not_not fun h => h1 (HahnSeries.coeff_single_of_ne h)
      exact absurd h2 (hk p.2)

section

variable {n : ℕ} {hn : 0 < n}

/-- The exponents of the polynomials in `v ^ (1 / n)`. -/
theorem mem_exponents_polynomial {α : ℝ} :
    α ∈ (polynomial n hn).exponents ↔ ∃ k : ℕ, (k : ℝ) / n = α := by
  simp [polynomial, ofIndex, div_eq_mul_inv]

/-- The indeterminate of the polynomials in `v ^ (1 / n)`. -/
theorem polynomial_v (k : ℕ) : (polynomial n hn).v (k / n) = Polynomial.X ^ k :=
  (injective_natCast_mul_inv hn).extend_apply _ _ k

/-- The coefficients of the polynomials in `v ^ (1 / n)`. -/
theorem polynomial_coeff (p : (ZMod 2)[X]) (k : ℕ) :
    (polynomial n hn).coeff p (k / n) = p.coeff k :=
  (injective_natCast_mul_inv hn).extend_apply _ _ k

end

/-- The exponents of the long power series. -/
theorem mem_exponents_longPowerSeries {α : ℝ} : α ∈ longPowerSeries.exponents ↔ 0 ≤ α :=
  ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨α, h⟩, rfl⟩⟩

/-- The powers of the variable among the long power series. -/
theorem longPowerSeries_v (α : ℝ≥0) : longPowerSeries.v α = HahnSeries.single α 1 :=
  NNReal.coe_injective.extend_apply (fun α => HahnSeries.single α 1) 0 α

/-- The coefficients of the long power series. -/
theorem longPowerSeries_coeff (r : HahnSeries ℝ≥0 (ZMod 2)) (α : ℝ≥0) :
    longPowerSeries.coeff r α = r.coeff α :=
  NNReal.coe_injective.extend_apply _ _ α

variable (S : SeriesRing R)

/-- An element is determined by its coefficients. -/
theorem ext {r s : R} (h : ∀ β, S.coeff r β = S.coeff s β) : r = s :=
  sub_eq_zero.1 (S.eq_zero _ (funext fun β => by simp [h β]))

/-- The natural numbers are exponents. -/
theorem natCast_mem (n : ℕ) : (n : ℝ) ∈ S.exponents := by
  simpa using nsmul_mem S.one_mem n

/-- The coefficients of a power of the variable. -/
theorem coeff_v {α : ℝ} (hα : α ∈ S.exponents) (β : ℝ) :
    S.coeff (S.v α) β = if β = α then 1 else 0 := by
  rw [← mul_one (S.v α), S.coeff_v_mul α hα, S.coeff_one]
  simp only [sub_eq_zero]

/-- Powers of the variable multiply by adding the exponents. -/
theorem v_mul_v {α β : ℝ} (hα : α ∈ S.exponents) (hβ : β ∈ S.exponents) :
    S.v α * S.v β = S.v (α + β) := S.ext fun γ => by
  rw [S.coeff_v_mul α hα, S.coeff_v hβ, S.coeff_v (add_mem hα hβ)]
  simp only [sub_eq_iff_eq_add']

/-- Powers of powers of the variable. -/
theorem v_pow {α : ℝ} (hα : α ∈ S.exponents) (k : ℕ) : S.v α ^ k = S.v (k * α) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact S.ext fun β => by rw [S.coeff_v (zero_mem _), S.coeff_one]
  | succ k ih =>
    rw [pow_succ, ih, S.v_mul_v (by simpa using nsmul_mem hα k) hα]
    congr 1
    push_cast
    ring

/-- An element with at most one exponent is a multiple of a power of the variable. -/
theorem eq_smul_v {r : R} {α : ℝ} (h : ∀ β, S.coeff r β ≠ 0 → β = α) :
    r = S.coeff r α • S.v α := S.ext fun β => by
  by_cases hα : α ∈ S.exponents
  · rw [map_smul, Pi.smul_apply, S.coeff_v hα, smul_eq_mul]
    by_cases hβ : β = α
    · simp [hβ]
    · rw [if_neg hβ, mul_zero]
      exact of_not_not fun h' => hβ (h β h')
  · rw [S.coeff_eq_zero r α hα, zero_smul, map_zero, Pi.zero_apply]
    exact of_not_not fun h' => h' (h β h' ▸ S.coeff_eq_zero r α hα)

end SeriesRing

/-- The entries of a linear map on a free module. -/
theorem apply_eq_sum {A G : Type*} [CommSemiring A] (L : (G →₀ A) →ₗ[A] (G →₀ A)) (e : G →₀ A)
    (y : G) : L e y = e.sum fun x r => r * L (Finsupp.single x 1) y := by
  conv_lhs => rw [← e.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

variable {G : Type*} (S : SeriesRing R) (gr : G → ℝ)

/-- The chain on the generators whose coefficient at `x` is that of `v ^ (gr x - h)` in the
coefficient of `e`: the part of degree `h` of `e` at `v = 1`. -/
def part (h : ℝ) (e : G →₀ R) : G →₀ ZMod 2 :=
  Finsupp.onFinset e.support (fun x => S.coeff (e x) (gr x - h)) fun x hx =>
    Finsupp.mem_support_iff.2 fun h0 => hx (by simp [h0])

/-- The chain `∑ u x • v ^ (gr x - h) • x` of degree `h` whose value at `v = 1` is `u`. -/
def lift (h : ℝ) (u : G →₀ ZMod 2) : G →₀ R :=
  Finsupp.onFinset u.support (fun x => u x • S.v (gr x - h)) fun x hx =>
    Finsupp.mem_support_iff.2 fun h0 => hx (by simp [h0])

/-- The coefficients of a part. -/
@[simp] theorem part_apply (h : ℝ) (e : G →₀ R) (x : G) :
    part S gr h e x = S.coeff (e x) (gr x - h) := rfl

/-- The coefficients of a lift. -/
@[simp] theorem lift_apply (h : ℝ) (u : G →₀ ZMod 2) (x : G) :
    lift S gr h u x = u x • S.v (gr x - h) := rfl

variable {S gr} in
/-- The generators of a part are generators of the chain. -/
theorem support_part_subset (h : ℝ) (e : G →₀ R) : (part S gr h e).support ⊆ e.support :=
  Finsupp.support_onFinset_subset

variable {S gr} in
/-- The generators of a lift are generators of the chain. -/
theorem support_lift_subset (h : ℝ) (u : G →₀ ZMod 2) : (lift S gr h u).support ⊆ u.support :=
  Finsupp.support_onFinset_subset

/-- A chain is homogeneous of degree `g` if every `v ^ α • x` in it has `gr x - α = g`. -/
def IsHomogeneous (g : ℝ) (c : G →₀ R) : Prop :=
  ∀ x α, S.coeff (c x) α ≠ 0 → gr x - α = g

variable {S gr}

/-- A homogeneous chain comes from its part. -/
theorem IsHomogeneous.lift_part {g : ℝ} {c : G →₀ R} (hc : IsHomogeneous S gr g c) :
    lift S gr g (part S gr g c) = c := Finsupp.ext fun x =>
  (S.eq_smul_v fun β hβ => by linarith [hc x β hβ]).symm

/-- The part of a lift. -/
theorem part_lift {g : ℝ} {u : G →₀ ZMod 2} (hu : ∀ x, u x ≠ 0 → gr x - g ∈ S.exponents) :
    part S gr g (lift S gr g u) = u := Finsupp.ext fun x => by
  rw [part_apply, lift_apply, map_smul, Pi.smul_apply]
  by_cases hx : u x = 0
  · simp [hx]
  · simp [S.coeff_v (hu x hx)]

/-- A lift is homogeneous. -/
theorem isHomogeneous_lift {g : ℝ} {u : G →₀ ZMod 2}
    (hu : ∀ x, u x ≠ 0 → gr x - g ∈ S.exponents) : IsHomogeneous S gr g (lift S gr g u) := by
  intro x α hα
  rw [lift_apply, map_smul, Pi.smul_apply] at hα
  have hx : u x ≠ 0 := fun h => hα (by simp [h])
  rw [S.coeff_v (hu x hx)] at hα
  have : α = gr x - g := by
    by_contra hne
    simp [hne] at hα
  linarith

variable {d : (G →₀ R) →ₗ[R] (G →₀ R)} {D : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  (hd : ∀ x y, d (Finsupp.single x 1) y = D (Finsupp.single x 1) y • S.v (gr y - gr x + 1))
  (hD : ∀ x y, D (Finsupp.single x 1) y ≠ 0 → gr y - gr x + 1 ∈ S.exponents)

include hd hD

/-- Taking parts turns the differential into the one at `v = 1`. -/
theorem map_part (h : ℝ) (e : G →₀ R) :
    D (part S gr h e) = part S gr (h - 1) (d e) := Finsupp.ext fun y => by
  rw [part_apply, apply_eq_sum, apply_eq_sum,
    Finsupp.sum_of_support_subset _ (support_part_subset h e) _ (by simp),
    Finsupp.sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hd, mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul, part_apply, mul_comm]
  by_cases hxy : D (Finsupp.single x 1) y = 0
  · simp [hxy]
  · rw [mul_comm (e x), S.coeff_v_mul _ (hD x y hxy),
      show gr y - (h - 1) - (gr y - gr x + 1) = gr x - h by ring]

/-- The square of the differential is zero if it is at `v = 1`. -/
theorem comp_self_eq_zero (hDD : D ∘ₗ D = 0) : d ∘ₗ d = 0 := by
  refine LinearMap.ext fun e => Finsupp.ext fun y => S.ext fun β => ?_
  have h := DFunLike.congr_fun (map_part hd hD (gr y - β + 2 - 1) (d e)) y
  rw [← map_part hd hD, ← LinearMap.comp_apply, hDD, part_apply,
    show gr y - (gr y - β + 2 - 1 - 1) = β by ring] at h
  simpa using h.symm

/-- The differential of a lift. -/
theorem map_lift {h : ℝ} {u : G →₀ ZMod 2} (hu : ∀ x, u x ≠ 0 → gr x - h ∈ S.exponents) :
    d (lift S gr h u) = lift S gr (h - 1) (D u) := Finsupp.ext fun y => by
  rw [lift_apply, apply_eq_sum, apply_eq_sum,
    Finsupp.sum_of_support_subset _ (support_lift_subset h u) _ (by simp),
    Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hd, lift_apply, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (D _ _)]
  by_cases hxy : D (Finsupp.single x 1) y = 0
  · simp [hxy]
  · rw [S.v_mul_v (hu x (Finsupp.mem_support_iff.1 hx)) (hD x y hxy)]
    congr 2
    ring

/-- **Homogeneous classes that no power of the variable kills**, at `v = 1`.  The differences of the
degrees of the generators are differences of exponents. -/
theorem exists_isHomogeneous_iff
    (hgr : ∀ (F : Finset G) (y : G), ∃ n : ℕ, ∀ x ∈ F, gr x - gr y + n ∈ S.exponents) (g : ℝ) :
    (∃ c, IsHomogeneous S gr g c ∧ d c = 0 ∧ ∀ n : ℕ, S.v n • c ∉ LinearMap.range d) ↔
      ∃ u, (∀ x, u x ≠ 0 → gr x - g ∈ S.exponents) ∧ D u = 0 ∧ u ∉ LinearMap.range D := by
  constructor
  · rintro ⟨c, hc, hdc, hne⟩
    have hex : ∀ x, part S gr g c x ≠ 0 → gr x - g ∈ S.exponents := fun x hx =>
      of_not_not fun h => hx (S.coeff_eq_zero _ _ h)
    refine ⟨part S gr g c, hex, ?_, ?_⟩
    · rw [map_part hd hD, hdc]
      ext y
      simp
    · rintro ⟨b, hb⟩
      obtain ⟨y, hy⟩ : ∃ y, part S gr g c y ≠ 0 := by
        by_contra hall
        push Not at hall
        refine hne 0 ⟨0, ?_⟩
        rw [map_zero, ← hc.lift_part]
        ext y
        simp [hall y]
      obtain ⟨n, hn⟩ := hgr b.support y
      have hbn : ∀ x, b x ≠ 0 → gr x - (g - (n + 1) + 1) ∈ S.exponents := fun x hx => by
        have := add_mem (hn x (Finsupp.mem_support_iff.2 hx)) (hex y hy)
        convert this using 1
        ring
      refine hne (n + 1) ⟨lift S gr (g - (n + 1) + 1) b, ?_⟩
      rw [map_lift hd hD hbn, hb]
      ext x
      have hcx : part S gr g c x • S.v (gr x - g) = c x := DFunLike.congr_fun hc.lift_part x
      rw [Finsupp.smul_apply, ← hcx, lift_apply, smul_eq_mul, mul_smul_comm]
      by_cases hx : part S gr g c x = 0
      · simp [hx]
      · rw [S.v_mul_v (S.natCast_mem _) (hex x hx)]
        refine congrArg (fun α => part S gr g c x • S.v α) ?_
        push_cast
        ring
  · rintro ⟨u, hu, hDu, hne⟩
    refine ⟨lift S gr g u, isHomogeneous_lift hu, ?_, fun n ⟨e, he⟩ => hne ?_⟩
    · rw [map_lift hd hD hu, hDu]
      ext y
      simp
    · refine ⟨part S gr (g - n + 1) e, ?_⟩
      rw [map_part hd hD, he]
      conv_rhs => rw [← part_lift hu]
      ext x
      rw [part_apply, Finsupp.smul_apply, smul_eq_mul, S.coeff_v_mul _ (S.natCast_mem n),
        part_apply, show gr x - (g - n + 1 - 1) - n = gr x - g by ring]

end FurtherNotions.Upsilon
