/-
The germ of a balanced lattice is a Garside germ.
-/
import Canon.Published3.Garside.BalancedInterval
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Algebra.Order.Ring.Nat

/-!
# The germ of a balanced lattice

Let `l` be a length on a group with values in the natural numbers that vanishes only at `1` and
satisfies the triangle inequality.

* `Published3.Links.IntervalGerm.mul_eq_some_iff`: the product of the germ of a balanced interval.
* `Published3.Links.IntervalGerm.leftDvd_iff`: divisibility in the germ is the order of the group.
* `Published3.Links.IntervalGerm.isGarside`: the germ of a balanced lattice `[1, w]` is a Garside
  germ bounded by `w`.
* `Published3.Links.IntervalGerm.isBalancedLattice_of_meet`: a balanced interval in which any two
  elements have a greatest lower bound is a balanced lattice.
-/

namespace Published3.Links.IntervalGerm

variable {G : Type*} [Group G]

section Product

variable {R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R] {l : G → R} {w : G}
  (h1 : l 1 = 0) (hl : ∀ x y, l (x * y) ≤ l x + l y) (hb : IsBalancedInterval l w)

/-- The product of two elements of the germ. -/
theorem mul_eq_some_iff (x y t : {x // PrefixLE l x w}) :
    (intervalGerm l w h1 hl hb).mul x y = some t ↔
      l (x.1 * y.1) = l x.1 + l y.1 ∧ x.1 * y.1 = t.1 := by
  rw [intervalGerm, Option.dite_none_right_eq_some]
  exact ⟨fun ⟨h, ht⟩ => ⟨h.1, congrArg Subtype.val (Option.some.inj ht)⟩,
    fun ⟨h, ht⟩ => ⟨⟨h, ht ▸ t.2⟩, congrArg some (Subtype.ext ht)⟩⟩

/-- An element of the germ divides another one on the left exactly when it is below it. -/
theorem leftDvd_iff (x y : {x // PrefixLE l x w}) :
    (intervalGerm l w h1 hl hb).LeftDvd x y ↔ PrefixLE l x.1 y.1 := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨h2, h3⟩ := (mul_eq_some_iff h1 hl hb x z y).1 hz
    rw [PrefixLE, ← h3, inv_mul_cancel_left, h2]
  · intro h
    have h2 : l (x.1 * (x.1⁻¹ * y.1)) = l x.1 + l (x.1⁻¹ * y.1) := by
      rw [mul_inv_cancel_left]
      exact h.symm
    refine ⟨⟨x.1⁻¹ * y.1, PrefixLE.of_mul_right hl hb h2 ?_⟩,
      (mul_eq_some_iff h1 hl hb x _ y).2 ⟨h2, mul_inv_cancel_left _ _⟩⟩
    rw [mul_inv_cancel_left]
    exact y.2

end Product

variable {l : G → ℕ} {w : G} (h1 : l 1 = 0) (hl : ∀ x y, l (x * y) ≤ l x + l y)

include h1 in
theorem prefixLE_refl (x : G) : PrefixLE l x x := by
  rw [PrefixLE, inv_mul_cancel, h1, add_zero]

include hl in
theorem prefixLE_trans {x y z : G} (hxy : PrefixLE l x y) (hyz : PrefixLE l y z) : PrefixLE l x z := by
  have h := PrefixLE.of_mul_left hl (w := z) (x := x) (y := x⁻¹ * y)
  rw [mul_inv_cancel_left] at h
  exact h hxy.symm hyz

/-- The germ of a balanced lattice `[1, w]` is a Garside germ bounded by `w`. -/
theorem isGarside (h0 : ∀ x, l x = 0 → x = 1) (h : IsBalancedLattice l w) :
    (intervalGerm l w h1 hl h.isBalancedInterval).IsGarside ⟨w, prefixLE_refl h1 w⟩ where
  left {a b b' c} hb hb' := by
    obtain ⟨-, h2⟩ := (mul_eq_some_iff h1 hl _ _ _ _).1 hb
    obtain ⟨-, h3⟩ := (mul_eq_some_iff h1 hl _ _ _ _).1 hb'
    exact Subtype.ext (mul_left_cancel (h2.trans h3.symm))
  right {a a' b c} hb hb' := by
    obtain ⟨-, h2⟩ := (mul_eq_some_iff h1 hl _ _ _ _).1 hb
    obtain ⟨-, h3⟩ := (mul_eq_some_iff h1 hl _ _ _ _).1 hb'
    exact Subtype.ext (mul_right_cancel (h2.trans h3.symm))
  leftDvd a := (leftDvd_iff h1 hl _ _ _).2 a.2
  rightDvd a := by
    have h2 := (h.isBalancedInterval a.1).1 a.2
    have h3 : l (w * a.1⁻¹ * a.1) = l (w * a.1⁻¹) + l a.1 := by
      rw [inv_mul_cancel_right]
      exact h2.symm
    refine ⟨⟨w * a.1⁻¹, PrefixLE.of_mul_left hl h3 ?_⟩,
      (mul_eq_some_iff h1 hl h.isBalancedInterval _ _ _).2 ⟨h3, inv_mul_cancel_right _ _⟩⟩
    rw [inv_mul_cancel_right]
    exact prefixLE_refl h1 w
  exists_norm := ⟨fun a => l a.1, fun a ha => Subtype.ext (h0 a.1 ha), fun a b c hc => by
    obtain ⟨h2, h3⟩ := (mul_eq_some_iff h1 hl _ _ _ _).1 hc
    exact (h3 ▸ h2).ge⟩
  exists_gcd a b := by
    obtain ⟨d, hda, hdb, hd⟩ := h.exists_meet a.2 b.2
    refine ⟨⟨d, prefixLE_trans hl hda a.2⟩, (leftDvd_iff h1 hl _ _ _).2 hda,
      (leftDvd_iff h1 hl _ _ _).2 hdb, fun c hca hcb => (leftDvd_iff h1 hl _ _ _).2 ?_⟩
    exact hd _ ((leftDvd_iff h1 hl _ _ _).1 hca) ((leftDvd_iff h1 hl _ _ _).1 hcb)

include h1 hl in
/-- In a balanced interval least upper bounds exist when greatest lower bounds do. -/
theorem isBalancedLattice_of_meet (h0 : ∀ x, l x = 0 → x = 1) (hb : IsBalancedInterval l w)
    (hm : ∀ x y, PrefixLE l x w ∧ PrefixLE l y w →
      ∃ d, PrefixLE l d x ∧ PrefixLE l d y ∧ ∀ c, PrefixLE l c x ∧ PrefixLE l c y → PrefixLE l c d) :
    IsBalancedLattice l w where
  isBalancedInterval := hb
  exists_meet {x y} hx hy := by
    obtain ⟨d, hdx, hdy, hd⟩ := hm x y ⟨hx, hy⟩
    exact ⟨d, hdx, hdy, fun c hcx hcy => hd c ⟨hcx, hcy⟩⟩
  exists_join {x y} hx hy := by
    classical
    let s : Set G := {m | PrefixLE l m w ∧ PrefixLE l x m ∧ PrefixLE l y m}
    have hs : s.Nonempty := ⟨w, prefixLE_refl h1 w, hx, hy⟩
    obtain ⟨m, hms, hmin⟩ : ∃ m ∈ s, ∀ d ∈ s, l m ≤ l d :=
      ⟨_, Function.argminOn_mem l _ hs, fun _ hd => Function.argminOn_le l _ hd⟩
    refine ⟨m, hms.1, hms.2.1, hms.2.2, fun c hc hxc hyc => ?_⟩
    obtain ⟨d, hdm, hdc, hd⟩ := hm m c ⟨hms.1, hc⟩
    have h2 := hmin d ⟨prefixLE_trans hl hdm hms.1, hd x ⟨hms.2.1, hxc⟩, hd y ⟨hms.2.2, hyc⟩⟩
    have h3 : d⁻¹ * m = 1 := h0 _ (by
      have h4 : l d + l (d⁻¹ * m) = l m := hdm
      omega)
    rwa [← inv_mul_eq_one.1 h3]

end Published3.Links.IntervalGerm
