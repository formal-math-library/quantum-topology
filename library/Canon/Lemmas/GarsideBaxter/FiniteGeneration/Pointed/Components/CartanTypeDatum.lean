/-
A braiding of finite Cartan type with its roots of unity and a longest word.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.CartanType.Dimension
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.Basic

/-!
# Braidings of finite Cartan type

What the classification of large braidings with finite Nichols algebra gives, in one bundle.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.CartanTypeDatum`: the bundle.
* `CartanTypeDatum.rootOrder`: the order of the diagonal entry of a letter of the word.

## Main statements

* `CartanTypeDatum.nonempty`: its existence.
* `CartanTypeDatum.ζ_eq_of_component_eq`, `CartanTypeDatum.rootOrder_eq`: constancy on components.
* `CartanTypeDatum.finrank_nullQuotient`: the dimension of the Nichols algebra.
* `CartanTypeDatum.chi_mul_chi_ne_one`: linked indices are in different components.
-/

noncomputable section

open QuantumGroup

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]

/-- A braiding of finite Cartan type, with roots of unity for its components and a longest
word. -/
structure CartanTypeDatum (q : ι → ι → k) where
  /-- The Cartan datum. -/
  C : CartanDatum ι
  /-- It is of finite type. -/
  finite : C.IsFiniteType
  /-- Its matrix is that of the strings. -/
  cartan_eq : C.cartan = stringMatrix q
  /-- The entries are large roots of unity. -/
  large : IsLargeBraiding q
  /-- The diagonal entries are not one. -/
  diag_ne_one : ∀ i, q i i ≠ 1
  /-- The braiding is of Cartan type. -/
  isCartan : IsCartanBraiding q C.cartan
  /-- Two opposite entries have product at most three. -/
  mul_le : ∀ i j, i ≠ j → C.cartan i j * C.cartan j i ≤ 3
  /-- The symmetrisers have no prime factor above three. -/
  prime_le : ∀ i (p : ℕ), p.Prime → p ∣ C.d i → p ≤ 3
  /-- The roots of unity. -/
  ζ : ι → kˣ
  /-- The diagonal. -/
  diag : ∀ i, q i i = (ζ i : k) ^ (2 * C.d i)
  /-- Their orders. -/
  orderOf_ζ : ∀ i, orderOf (ζ i : k) = orderOf (q i i)
  /-- They are constant along the edges. -/
  ζ_eq : ∀ i j, C.cartan i j ≠ 0 → ζ i = ζ j
  /-- A word. -/
  w : List ι
  /-- It is a longest word. -/
  longest : C.IsLongestWord w

namespace CartanTypeDatum

variable {q : ι → ι → k}

/-- **A large braiding with finite Nichols algebra has such a datum.** -/
theorem nonempty [CharZero k] [Module.Finite k (NullQuotient q)] (hq : IsLargeBraiding q) :
    Nonempty (CartanTypeDatum q) := by
  obtain ⟨C, hC, hfin, hp, ζ, hζ, hζe⟩ := exists_cartanDatum hq
  obtain ⟨w, hw⟩ := hfin.exists_isLongestWord
  have h0 : ∀ i, ζ i ≠ 0 := fun i h => hq.ne_zero i i (by
    rw [(hζ i).1, h, zero_pow (by have := C.d_pos i; omega)])
  exact ⟨{
    C := C
    finite := hfin
    cartan_eq := hC
    large := hq
    diag_ne_one := fun i => Pointed.diag_ne_one i
    isCartan := hC ▸ isCartanBraiding_stringMatrix hq
    mul_le := fun i j h => hC ▸ (stringMatrix_bounds hq h).1
    prime_le := hp
    ζ := fun i => Units.mk0 (ζ i) (h0 i)
    diag := fun i => (hζ i).1
    orderOf_ζ := fun i => (hζ i).2
    ζ_eq := fun i j h => Units.ext (hζe i j h)
    w := w
    longest := hw }⟩

variable (T : CartanTypeDatum q)

/-- The root of unity is constant on a component. -/
theorem ζ_eq_of_component_eq {i j : ι} (h : component T.C i = component T.C j) : T.ζ i = T.ζ j :=
  eq_of_component_eq T.ζ_eq h

/-- The order of the diagonal entry of a letter. -/
def rootOrder (r : Fin T.w.length) : ℕ :=
  orderOf (q (T.w.get r) (T.w.get r))

include T in
/-- The diagonal entries have order at least eleven. -/
theorem eleven_le_orderOf (i : ι) : 11 ≤ orderOf (q i i) :=
  (T.large.orderOf_diag (T.diag_ne_one i)).1

/-- The order of a root of a component is that of each of its indices. -/
theorem rootOrder_eq {i : ι} {r : Fin T.w.length}
    (h : component T.C (T.w.get r) = component T.C i) : T.rootOrder r = orderOf (q i i) := by
  rw [rootOrder, ← T.orderOf_ζ, ← T.orderOf_ζ, T.ζ_eq_of_component_eq h]

/-- The orders are prime to the symmetrisers. -/
theorem coprime (i j : ι) : (orderOf (q i i)).Coprime (T.C.d j) :=
  Nat.coprime_of_dvd fun p hp h1 h2 =>
    (T.large.orderOf_diag (T.diag_ne_one i)).2 p hp ((T.prime_le j p hp h2).trans_lt (by norm_num))
      h1

include T in
/-- The diagonal entries have odd order. -/
theorem odd (i : ι) : Odd (orderOf (q i i)) :=
  Nat.not_even_iff_odd.1 fun h =>
    (T.large.orderOf_diag (T.diag_ne_one i)).2 2 Nat.prime_two (by norm_num)
      (even_iff_two_dvd.1 h)

/-- **The dimension of the Nichols algebra.** -/
theorem finrank_nullQuotient [CharZero k] [Module.Finite k (NullQuotient q)] :
    Module.finrank k (NullQuotient q) = ∏ r, T.rootOrder r :=
  finrank_nullQuotient_eq_prod T.large T.cartan_eq T.longest

/-- An edge between different components is trivial. -/
theorem edge_of_component_ne {a b : ι} (h : component T.C a ≠ component T.C b) :
    q a b * q b a = 1 := by
  rw [T.isCartan.edge, cartan_eq_zero_of_component_ne h, zpow_zero]

variable {Γ : Type*} [CommGroup Γ] {D : Datum k Γ ι}

/-- **Indices with inverse characters are in different components or joined by an edge.** -/
theorem chi_mul_chi_ne_one (T : CartanTypeDatum D.braiding) {i j : ι}
    (hc : component T.C i = component T.C j) (h0 : T.C.cartan i j = 0) :
    D.χ i * D.χ j ≠ 1 := by
  intro h
  have val : ∀ m, D.braiding m i * D.braiding m j = 1 := fun m => by
    simpa [Datum.braiding] using congrArg Units.val (DFunLike.congr_fun h (D.g m))
  have hedge := T.isCartan.edge i j
  rw [h0, zpow_zero] at hedge
  have h1 : D.braiding i i * D.braiding j j = 1 := by
    linear_combination (D.braiding j i * D.braiding j j) * val i -
      D.braiding i i * D.braiding j j * hedge + val j
  rw [T.diag, T.diag, T.ζ_eq_of_component_eq hc, ← pow_add, ← mul_add] at h1
  have hdvd : orderOf (D.braiding j j) ∣ 2 * (T.C.d i + T.C.d j) :=
    T.orderOf_ζ j ▸ orderOf_dvd_of_pow_eq_one h1
  have hdvd' : orderOf (D.braiding j j) ∣ T.C.d i + T.C.d j :=
    (Nat.coprime_two_right.2 (T.odd j)).dvd_of_dvd_mul_left hdvd
  obtain ⟨r, hr, hd | hd⟩ := exists_d_eq_mul_of_component_eq T.finite hc
  · rw [hd, show T.C.d i + r * T.C.d i = (1 + r) * T.C.d i by ring] at hdvd'
    have := Nat.le_of_dvd (by omega) ((T.coprime j i).dvd_of_dvd_mul_right hdvd')
    have := T.eleven_le_orderOf j
    omega
  · rw [hd, show r * T.C.d j + T.C.d j = (1 + r) * T.C.d j by ring] at hdvd'
    have := Nat.le_of_dvd (by omega) ((T.coprime j j).dvd_of_dvd_mul_right hdvd')
    have := T.eleven_le_orderOf j
    omega

end CartanTypeDatum

end GarsideBaxter.FiniteGeneration.Pointed
