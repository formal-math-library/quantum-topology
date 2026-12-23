/-
Actions over a finite quotient that tell the translates of a cyclic subgroup apart.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Actions along an arc

Let `q : F →* Q` be a quotient of a group, and let `F` act on `Q × A` over the translations of `Q`,
so that the kernel of `q` acts by translations of the fibres.  Suppose that an element `w` moves the
fibres at one point by `1`, at another by `-1`, and no others.  For the group of a surface and a
boundary circle `w` this is the intersection number with an arc from the circle to itself.  Then the
powers of `w` in the kernel are told apart from those of the conjugates of `w` by all elements that
are not powers of `w` in `Q`.

## Main definitions

* `UniversalPairing.IsFibredAction`: the actions.
* `UniversalPairing.IsArcAction`: those along an arc.

## Main results

* `UniversalPairing.IsArcAction.mem_zpowers_of_conj`
-/

open Subgroup

namespace UniversalPairing

section Product

variable (B A : Type*)

/-- The translations of the fibres of a product. -/
def fibreTranslation [AddCommGroup A] : Multiplicative (B → A) →* Equiv.Perm (B × A) where
  toFun f :=
    { toFun := fun p => (p.1, p.2 + f.toAdd p.1)
      invFun := fun p => (p.1, p.2 - f.toAdd p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  map_one' := Equiv.ext fun p => by simp
  map_mul' f g := Equiv.ext fun p => by simp [add_left_comm, add_comm]

/-- The translations of a group on the first factor of a product. -/
def baseTranslation [Group B] : B →* Equiv.Perm (B × A) where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl A)
  map_one' := Equiv.ext fun p => Prod.ext (one_mul p.1) rfl
  map_mul' g h := Equiv.ext fun p => Prod.ext (mul_assoc g h p.1) rfl

variable {B A}

@[simp]
theorem fibreTranslation_apply [AddCommGroup A] (f : Multiplicative (B → A)) (p : B × A) :
    fibreTranslation B A f p = (p.1, p.2 + f.toAdd p.1) :=
  rfl

@[simp]
theorem baseTranslation_apply [Group B] (g : B) (p : B × A) :
    baseTranslation B A g p = (g * p.1, p.2) :=
  rfl

end Product

variable {F Q A : Type*} [Group F] [Group Q] [AddCommGroup A]

/-- An action of `F` on `Q × A` over the translations of the quotient `Q`. -/
def IsFibredAction (q : F →* Q) (Ψ : F →* Equiv.Perm (Q × A)) (κ : F → Q → A) : Prop :=
  ∀ x h a, Ψ x (h, a) = (q x * h, a + κ x h)

namespace IsFibredAction

variable {q : F →* Q} {Ψ : F →* Equiv.Perm (Q × A)} {κ : F → Q → A} (hΨ : IsFibredAction q Ψ κ)
include hΨ

theorem map_mul (x y : F) (h : Q) : κ (x * y) h = κ y h + κ x (q y * h) := by
  have h1 := congrArg Prod.snd (hΨ (x * y) h 0)
  rw [_root_.map_mul, Equiv.Perm.mul_apply, hΨ, hΨ] at h1
  simpa using h1.symm

theorem map_one (h : Q) : κ 1 h = 0 := by
  have h1 := hΨ.map_mul 1 1 h
  simpa using h1

theorem map_inv (x : F) (h : Q) : κ x⁻¹ h = -κ x (q x⁻¹ * h) := by
  have h1 := hΨ.map_mul x x⁻¹ h
  rw [mul_inv_cancel, hΨ.map_one] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

/-- The translations of conjugates. -/
theorem map_conj {x : F} (hx : q x = 1) (s : F) (h : Q) :
    κ (s * x * s⁻¹) h = κ x ((q s)⁻¹ * h) := by
  rw [hΨ.map_mul, hΨ.map_mul, hx, one_mul, hΨ.map_inv, _root_.map_inv]
  abel

/-- The translations of powers. -/
theorem map_zpow {x : F} (hx : q x = 1) (k : ℤ) (h : Q) : κ (x ^ k) h = k • κ x h := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, hΨ.map_one, zero_smul]
  | succ k ih => rw [zpow_add_one, hΨ.map_mul, hx, one_mul, ih, add_smul, one_smul, add_comm]
  | pred k ih =>
    rw [zpow_sub_one, hΨ.map_mul, _root_.map_inv, hx, inv_one, one_mul, ih, hΨ.map_inv,
      _root_.map_inv, hx, inv_one, one_mul, sub_smul, one_smul, sub_eq_add_neg, add_comm]

/-- The elements of the kernel of `q` act by translations. -/
theorem apply_of_eq_one {x : F} (hx : q x = 1) (h : Q) (a : A) : Ψ x (h, a) = (h, a + κ x h) := by
  rw [hΨ, hx, one_mul]

/-- The elements of the kernel of `q` commute in the action. -/
theorem commute {x y : F} (hx : q x = 1) (hy : q y = 1) : Commute (Ψ x) (Ψ y) :=
  Equiv.ext fun ⟨h, a⟩ => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hΨ.apply_of_eq_one hy,
      hΨ.apply_of_eq_one hx, hΨ.apply_of_eq_one hx, hΨ.apply_of_eq_one hy, add_right_comm]

/-- The order of the elements of the kernel of `q` in the action. -/
theorem pow_eq_one {p : ℕ} (hp : ∀ a : A, p • a = 0) {x : F} (hx : q x = 1) : Ψ x ^ p = 1 :=
  Equiv.ext fun ⟨h, a⟩ => by
    rw [← map_pow, hΨ.apply_of_eq_one (by rw [map_pow, hx, one_pow]), ← zpow_natCast,
      hΨ.map_zpow hx, natCast_zsmul, hp, add_zero]
    rfl

end IsFibredAction

/-- The element `w` moves the fibre at `1` by `-1`, that at `(q w)⁻¹ * b` by `1`, and no other
one. -/
structure IsArcAction {p : ℕ} (q : F →* Q) (w : F) (b : Q) (Ψ : F →* Equiv.Perm (Q × ZMod p))
    (κ : F → Q → ZMod p) : Prop where
  fibred : IsFibredAction q Ψ κ
  eq_zero {h : Q} : h ≠ 1 → q w * h ≠ b → κ w h = 0
  eq_neg_one : q w ≠ b → κ w 1 = -1

namespace IsArcAction

variable {p : ℕ} {q : F →* Q} {w : F} {b : Q} {Ψ : F →* Equiv.Perm (Q × ZMod p)}
  {κ : F → Q → ZMod p} (hΨ : IsArcAction q w b Ψ κ)
include hΨ

/-- Powers of `w` move the fibres at powers of `w` and at their products with `b` only. -/
theorem map_zpow_eq_zero (k : ℤ) {h : Q} (h1 : h ∉ zpowers (q w)) (h2 : h * b⁻¹ ∉ zpowers (q w)) :
    κ (w ^ k) h = 0 := by
  have hw : ∀ {g h : Q}, g ∈ zpowers (q w) → h ∉ zpowers (q w) → g * h ∉ zpowers (q w) :=
    fun hg hh => mt (mul_mem_cancel_left hg).1 hh
  have key : ∀ {h : Q}, h ∉ zpowers (q w) → h * b⁻¹ ∉ zpowers (q w) → κ w h = 0 := fun h1 h2 =>
    hΨ.eq_zero (fun h => h1 (h ▸ one_mem _)) fun h => hw (mem_zpowers _) h2
      (by rw [← mul_assoc, h, mul_inv_cancel]; exact one_mem _)
  induction k using Int.induction_on generalizing h with
  | zero => rw [zpow_zero, hΨ.fibred.map_one]
  | succ k ih =>
    rw [zpow_add_one, hΨ.fibred.map_mul, key h1 h2, zero_add]
    exact ih (hw (mem_zpowers _) h1) (by rw [mul_assoc]; exact hw (mem_zpowers _) h2)
  | pred k ih =>
    have hi : q w⁻¹ ∈ zpowers (q w) := by rw [map_inv]; exact inv_mem (mem_zpowers _)
    have h3 := hw hi h1
    have h4 : q w⁻¹ * h * b⁻¹ ∉ zpowers (q w) := by rw [mul_assoc]; exact hw hi h2
    rw [zpow_sub_one, hΨ.fibred.map_mul, hΨ.fibred.map_inv, key h3 h4, neg_zero, zero_add]
    exact ih h3 h4

variable (hb : b ∉ zpowers (q w))
include hb

/-- The first power of `w` in the kernel of `q` moves the fibre at `1` by `-1`. -/
theorem map_pow_orderOf [Finite Q] : κ (w ^ orderOf (q w)) 1 = -1 := by
  have key : ∀ j < orderOf (q w), κ (w ^ (j + 1)) 1 = -1 := fun j => by
    induction j with
    | zero =>
      intro _
      rw [zero_add, pow_one]
      exact hΨ.eq_neg_one fun h => hb (h ▸ mem_zpowers _)
    | succ j ih =>
      intro hj
      rw [pow_succ', hΨ.fibred.map_mul, ih (by omega), mul_one, map_pow, hΨ.eq_zero, add_zero]
      · exact pow_ne_one_of_lt_orderOf (Nat.succ_ne_zero j) hj
      · rw [← pow_succ']
        exact fun h => hb (h ▸ pow_mem (mem_zpowers _) _)
  have h0 := orderOf_pos (q w)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' h0
  rw [hj]
  exact key j (by omega)

/-- The powers of `w` in the kernel of `q` move the fibres at the powers of `w`, unless `p` divides
the exponent. -/
theorem map_zpow_ne_zero [Finite Q] {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) (hwk : q w ^ k = 1) (i : ℤ) :
    κ (w ^ k) (q w ^ i) ≠ 0 := by
  have h1 := hΨ.fibred.map_conj (x := w ^ k) (by rw [map_zpow, hwk]) (w ^ i) (q w ^ i)
  rw [← zpow_add, ← zpow_neg, ← zpow_add, add_neg_cancel_comm, map_zpow, inv_mul_cancel] at h1
  obtain ⟨l, hl⟩ := orderOf_dvd_iff_zpow_eq_one.2 hwk
  rw [h1, hl, zpow_mul, zpow_natCast, hΨ.fibred.map_zpow (by rw [map_pow, pow_orderOf_eq_one]),
    hΨ.map_pow_orderOf hb, smul_neg, neg_ne_zero, zsmul_one]
  exact fun h => hk (hl ▸ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h).mul_left _)

/-- The powers of `w` in the kernel of `q` act non-trivially, unless `p` divides the exponent. -/
theorem map_zpow_ne_one [Finite Q] {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) (hwk : q w ^ k = 1) :
    Ψ (w ^ k) ≠ 1 := fun h => by
  have h1 := hΨ.fibred.apply_of_eq_one (x := w ^ k) (by rw [map_zpow, hwk]) (q w ^ (0 : ℤ)) 0
  rw [h, Equiv.Perm.one_apply, zero_add] at h1
  exact hΨ.map_zpow_ne_zero hb hk hwk 0 (congrArg Prod.snd h1).symm

omit hb in
/-- **Translates of a circle are told apart.**  If a power of `w` acts like a power of a conjugate
of `w`, then in `Q` the conjugating element is a power of `w`. -/
theorem mem_zpowers_of_conj [Finite Q] (hb : b * q w * b⁻¹ ∉ zpowers (q w)) {k l : ℤ}
    (hk : ¬ (p : ℤ) ∣ k) (hwk : q w ^ k = 1) {s : F} (h : Ψ (w ^ k) = Ψ (s * w ^ l * s⁻¹)) :
    q s ∈ zpowers (q w) := by
  have hb' : b ∉ zpowers (q w) := fun h => hb (mul_mem (mul_mem h (mem_zpowers _)) (inv_mem h))
  have hqk : q (w ^ k) = 1 := by rw [map_zpow, hwk]
  have hq : q (s * w ^ l * s⁻¹) = 1 := by
    have h1 := congrArg Prod.fst (hΨ.fibred (s * w ^ l * s⁻¹) 1 0)
    rw [← h, hΨ.fibred.apply_of_eq_one hqk] at h1
    simpa using h1.symm
  have hql : q (w ^ l) = 1 := by
    rwa [map_mul, map_mul, map_inv, conj_eq_one_iff] at hq
  -- the fibres at the powers of `w` are moved by the conjugate
  have key : ∀ i : ℤ, (q s)⁻¹ * q w ^ i ∈ zpowers (q w) ∨
      (q s)⁻¹ * q w ^ i * b⁻¹ ∈ zpowers (q w) := fun i => by
    by_contra! hi
    have h1 := hΨ.map_zpow_eq_zero l hi.1 hi.2
    rw [← hΨ.fibred.map_conj hql] at h1
    have h2 := hΨ.fibred.apply_of_eq_one hqk (q w ^ i) 0
    rw [h, hΨ.fibred.apply_of_eq_one hq, h1] at h2
    exact hΨ.map_zpow_ne_zero hb' hk hwk i (by simpa using (congrArg Prod.snd h2).symm)
  have hs : ∀ i : ℤ, (q s)⁻¹ * q w ^ i ∈ zpowers (q w) → q s ∈ zpowers (q w) := fun i hi =>
    inv_mem_iff.1 ((mul_mem_cancel_right (zpow_mem (mem_zpowers _) i)).1 hi)
  rcases key 0 with h0 | h0
  · exact hs 0 h0
  rcases key 1 with h1 | h1
  · exact hs 1 h1
  refine absurd ?_ hb
  have h2 := mul_mem (inv_mem h0) h1
  rwa [show ((q s)⁻¹ * q w ^ (0 : ℤ) * b⁻¹)⁻¹ * ((q s)⁻¹ * q w ^ (1 : ℤ) * b⁻¹) = b * q w * b⁻¹ by
    group] at h2

end IsArcAction

end UniversalPairing
