/-
The signed Laplacian of the checkerboard graph of a diagram code, and integrality of the Jones
state sum.
-/
import Canon.LinkPoly.Jones
import Canon.Lemmas.JonesCounting.TaitTables
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.LinearCombination

/-!
# The signed Laplacian of the checkerboard graph

The checkerboard graph of a code has the circles of the checkerboard state as vertices and the
crossings as edges, each with a sign (`JonesCounting.taitEdges`).  Its signed Laplacian
`LinkPoly.taitLaplacian` is written on all the numbers of the darts.  This file has what the
values of the Jones polynomial at the roots of unity of order `8` and `12` take from it:

* `JonesCounting.dotProduct_map_lapEntry_mulVec`: the quadratic form of the signed Laplacian of
  a list of edges is the sum over the edges of the signed squares of the differences of the
  values at the two ends.
* `JonesCounting.pow_val_sum`: for an `n`-th root of unity `ζ`, the map `a ↦ ζ ^ a.val` on
  `ZMod n` turns sums into products.
* `LinkPoly.isIntegral_jonesAt`: the Jones state sum at a unit that is integral over `ℤ` together
  with its inverse is integral over `ℤ`.
* `LinkPoly.le_of_pow_mul_eq_of_isIntegral`: if `d ^ 2` is a natural number `q ≥ 2` and
  `d ^ a * V = u * d ^ b` with `V` integral and `u` a unit with integral inverse, then `a ≤ b`.
-/

open Finset Matrix

namespace JonesCounting

/-- The entry of the signed Laplacian of a list of edges given by a function, as a sum over the
edges. -/
theorem lapEntry_ofFn {n : ℕ} (g : Fin n → ℕ × ℕ × Bool) (i j : ℕ) :
    lapEntry (List.ofFn g) i j =
      ∑ c, (if (g c).2.2 then 1 else -1) *
        (((if (g c).1 = i then 1 else 0) - (if (g c).2.1 = i then 1 else 0)) *
          ((if (g c).1 = j then 1 else 0) - (if (g c).2.1 = j then 1 else 0))) := by
  rw [lapEntry, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The signed Laplacian of a list of edges is symmetric. -/
theorem lapEntry_comm (es : List (ℕ × ℕ × Bool)) (i j : ℕ) :
    lapEntry es i j = lapEntry es j i := by
  unfold lapEntry
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  ring

/-- **The quadratic form of the signed Laplacian.**  For a list of `n` edges with the ends
`u c`, `w c` among `N` vertices and the signs `τ c`, and a vector `y` over a commutative ring,
`yᵀ L y` is the sum over the edges of `± (y (u c) - y (w c)) ^ 2`, with `+` for the sign
`true`. -/
theorem dotProduct_map_lapEntry_mulVec {S : Type*} [CommRing S] {N n : ℕ} (u w : Fin n → Fin N)
    (τ : Fin n → Bool) (y : Fin N → S) :
    y ⬝ᵥ ((Matrix.of fun i j : Fin N =>
        lapEntry (List.ofFn fun c => ((u c : ℕ), (w c : ℕ), τ c)) i j).map
          (Int.cast : ℤ → S)) *ᵥ y =
      ∑ c, (if τ c then 1 else -1) * (y (u c) - y (w c)) ^ 2 := by
  have hL : ∀ i j : Fin N,
      ((lapEntry (List.ofFn fun c => ((u c : ℕ), (w c : ℕ), τ c)) i j : ℤ) : S) =
      ∑ c, (if τ c then 1 else -1) *
        (((if u c = i then 1 else 0) - (if w c = i then 1 else 0)) *
          ((if u c = j then 1 else 0) - (if w c = j then 1 else 0))) := by
    intro i j
    rw [lapEntry_ofFn, Int.cast_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [Fin.val_inj]
    push_cast
    rfl
  have hy : ∀ c, ∑ i, y i * ((if u c = i then 1 else 0) - (if w c = i then 1 else 0)) =
      y (u c) - y (w c) := by
    intro c
    simp [mul_sub, sum_sub_distrib]
  calc y ⬝ᵥ ((Matrix.of fun i j : Fin N =>
        lapEntry (List.ofFn fun c => ((u c : ℕ), (w c : ℕ), τ c)) i j).map
          (Int.cast : ℤ → S)) *ᵥ y
      = ∑ i, ∑ c, ∑ j, (if τ c then 1 else -1) *
          ((y i * ((if u c = i then 1 else 0) - (if w c = i then 1 else 0))) *
            (y j * ((if u c = j then 1 else 0) - (if w c = j then 1 else 0)))) := by
        simp only [dotProduct, mulVec, map_apply, of_apply, hL, mul_sum, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun c _ => sum_congr rfl fun j _ => by ring
    _ = ∑ c, (if τ c then 1 else -1) * (y (u c) - y (w c)) ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [← hy c, sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]

/-- For an `n`-th root of unity `ζ`, the map `a ↦ ζ ^ a.val` on `ZMod n` turns a sum of two
terms into a product. -/
theorem pow_val_add {R : Type*} [Monoid R] {n : ℕ} [NeZero n] {ζ : R} (hζ : ζ ^ n = 1)
    (a b : ZMod n) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hζ]

/-- For an `n`-th root of unity `ζ`, the map `a ↦ ζ ^ a.val` on `ZMod n` turns finite sums into
products. -/
theorem pow_val_sum {R : Type*} [CommMonoid R] {n : ℕ} [NeZero n] {ζ : R} (hζ : ζ ^ n = 1)
    {ι : Type*} (s : Finset ι) (f : ι → ZMod n) :
    ζ ^ (∑ c ∈ s, f c).val = ∏ c ∈ s, ζ ^ (f c).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, pow_val_add hζ, ih]

end JonesCounting

namespace LinkPoly

open Diagram JonesCounting

/-- The signed Laplacian of the checkerboard graph of a code, on all the numbers of the darts:
the entry `(i, j)` is the sum over the crossings of `± ([u = i] - [w = i]) * ([u = j] - [w = j])`,
where `u` and `w` are the labels of the circles of the checkerboard state through the darts `0`
and `2` of the crossing, with `+` where the checkerboard state has the `A`-smoothing. -/
noncomputable def taitLaplacian (D : PD) :
    Matrix (Fin (4 * D.numCrossings)) (Fin (4 * D.numCrossings)) ℤ :=
  Matrix.of fun i j => lapEntry (taitEdges (edgeTableOf D) (overTableOf D)) i j

/-- The signed Laplacian of the checkerboard graph of a code is symmetric. -/
theorem isSymm_taitLaplacian (D : PD) : (taitLaplacian D).IsSymm :=
  IsSymm.ext fun i j => lapEntry_comm _ j i

/-- The Jones state sum at a unit `x` is integral over `ℤ` when `x` and `x⁻¹` are. -/
theorem isIntegral_jonesAt {R : Type*} [CommRing R] (x : Rˣ) (hx : IsIntegral ℤ (x : R))
    (hx' : IsIntegral ℤ ((x⁻¹ : Rˣ) : R)) (D : PD) (o : D.Orientation) :
    IsIntegral ℤ (jonesAt x D o) :=
  (((isIntegral_one.neg.pow _).mul (hx.pow _)).mul (hx'.pow _)).mul
    (IsIntegral.sum _ fun _ _ => (hx.pow _).mul ((hx.neg.sub hx').pow _))

/-- In a field of characteristic zero the inverse of a natural number `M ≥ 2` is not integral
over `ℤ`. -/
theorem not_isIntegral_inv_natCast {K : Type*} [Field K] [CharZero K] {M : ℕ} (hM : 2 ≤ M) :
    ¬ IsIntegral ℤ ((M : K)⁻¹) := by
  intro h
  have h1 : IsIntegral ℤ (algebraMap ℚ K ((M : ℚ)⁻¹)) := by
    rwa [map_inv₀, map_natCast]
  rw [isIntegral_algebraMap_iff (algebraMap ℚ K).injective] at h1
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (z : ℚ) * (M : ℚ) = 1 := by
    have : (z : ℚ) = (M : ℚ)⁻¹ := by simpa using hz
    rw [this, inv_mul_cancel₀ hM0]
  have h3 : z * (M : ℤ) = 1 := by exact_mod_cast h2
  have h4 : (M : ℤ) ∣ 1 := Dvd.intro_left z h3
  have h5 := Int.le_of_dvd one_pos h4
  omega

/-- **Integrality bounds the exponent.**  In a field of characteristic zero let `d ^ 2` be a
natural number `q ≥ 2`.  If `d ^ a * V = u * d ^ b` with `V` integral over `ℤ` and `u` a unit
whose inverse `u'` is integral over `ℤ`, then `a ≤ b`: otherwise a power of `q⁻¹` would be
integral. -/
theorem le_of_pow_mul_eq_of_isIntegral {K : Type*} [Field K] [CharZero K] {d V u u' : K}
    {q a b : ℕ} (hq : 2 ≤ q) (hd : d ^ 2 = q) (hV : IsIntegral ℤ V) (hu : u * u' = 1)
    (hu' : IsIntegral ℤ u') (h : d ^ a * V = u * d ^ b) : a ≤ b := by
  by_contra hlt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hlt)
  have hd0 : d ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hd
    exact (Nat.cast_ne_zero (R := K)).mpr (by omega) hd.symm
  have h1 : d ^ (k + 1) * (V * u') = 1 := by
    have hb : d ^ b ≠ 0 := pow_ne_zero _ hd0
    have : d ^ b * (d ^ (k + 1) * (V * u')) = d ^ b * 1 := by
      have e : d ^ (b + k + 1) = d ^ b * d ^ (k + 1) := by rw [add_assoc, pow_add]
      rw [e] at h
      linear_combination u' * h + d ^ b * hu
    exact mul_left_cancel₀ hb this
  have h2 : ((q ^ (k + 1) : ℕ) : K)⁻¹ = (V * u') ^ 2 := by
    rw [inv_eq_iff_eq_inv, eq_comm]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Nat.cast_pow, ← hd]
    linear_combination (1 + d ^ (k + 1) * (V * u')) * h1
  refine not_isIntegral_inv_natCast (K := K) (M := q ^ (k + 1)) ?_ (h2 ▸ (hV.mul hu').pow 2)
  calc 2 ≤ q := hq
    _ = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)

end LinkPoly
