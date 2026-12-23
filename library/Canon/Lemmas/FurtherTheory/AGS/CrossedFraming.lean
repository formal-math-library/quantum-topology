import Canon.Lemmas.CoendAlgebra.CrossedCoend
import Canon.TensorCat.Ribbon
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ribbon structure and framing roots on crossed sets

Moving every point by its degree is a ribbon structure on the crossed sets of a group `G`.  If
`g ^ (2 n + 1) = 1` for all `g`, moving a point by the `n`-th power of its degree is an automorphism
of the identity functor whose square inverts this twist: a framing factor of combinatorial
quantisation.  `Affine` is a group with `1029` elements on which this is evaluated.

## Main definitions

* `FurtherTheory.CrossedFraming.degPow G n`: every point is moved by a power of its degree.
* `FurtherTheory.CrossedFraming.Affine`: triples over `ZMod 7` extended by `ZMod 3`.

## Main results

* `FurtherTheory.CrossedFraming.isRibbon_degPow_one`: the twist of degrees is a ribbon structure.
* `FurtherTheory.CrossedFraming.degPow_sq`: in odd exponent a power of the degree squares to the
  inverse twist.
-/

open CategoryTheory MonoidalCategory CategoryTheory.CrossedRel

namespace FurtherTheory.CrossedFraming

variable (G : Type) [Group G]

/-- The degree of a moved point is unchanged by the powers of its degree. -/
theorem deg_zpow_smul (X : CrossedRel G) (n : ℤ) (x : X.α) :
    X.deg ((X.deg x) ^ n • x) = X.deg x := by
  rw [X.deg_smul, ← zpow_add_one, ← zpow_neg, ← zpow_add, show n + 1 + -n = (1 : ℤ) by ring,
    zpow_one]

/-- The automorphism of the identity functor that moves a point by a power of its degree. -/
def degPow (n : ℤ) : 𝟭 (CrossedRel G) ≅ 𝟭 (CrossedRel G) :=
  NatIso.ofComponents
    (fun X => isoOfEquiv
      { toFun := fun x => (X.deg x) ^ n • x
        invFun := fun x => (X.deg x) ^ (-n) • x
        left_inv := fun x => by
          show X.deg ((X.deg x) ^ n • x) ^ (-n) • (X.deg x) ^ n • x = x
          rw [deg_zpow_smul, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
        right_inv := fun x => by
          show X.deg ((X.deg x) ^ (-n) • x) ^ n • (X.deg x) ^ (-n) • x = x
          rw [deg_zpow_smul, smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul] }
      (fun g x => by
        show X.deg (g • x) ^ n • g • x = g • (X.deg x) ^ n • x
        rw [X.deg_smul, conj_zpow, smul_smul, smul_smul, inv_mul_cancel_right])
      fun x => deg_zpow_smul G X n x)
    fun {X Y} f => hom_ext fun x y => by
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(X.deg x) ^ n • x, rfl, ?_⟩
        have h := smul_rel f ((X.deg x) ^ n) hz
        rwa [deg_eq f hz] at h ⊢
      · rintro ⟨_, rfl, h⟩
        refine ⟨(X.deg x) ^ (-n) • y, ?_, ?_⟩
        · rw [zpow_neg]
          exact (rel_smul_left f _).1 h
        · have hd : X.deg x = Y.deg y := by
            rw [← deg_eq f h]
            exact (deg_zpow_smul G X n x).symm
          show Y.deg ((X.deg x) ^ (-n) • y) ^ n • (X.deg x) ^ (-n) • y = y
          rw [hd, deg_zpow_smul, smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

/-- The components of `degPow` on points. -/
theorem rel_degPow_hom (n : ℤ) (X : CrossedRel G) (x y : X.α) :
    Hom.rel ((degPow G n).hom.app X) x y ↔ (X.deg x) ^ n • x = y :=
  Iff.rfl

/-- The powers of the degree compose additively. -/
theorem degPow_trans (n p : ℤ) : degPow G n ≪≫ degPow G p = degPow G (n + p) :=
  Iso.ext (NatTrans.ext (funext fun X => hom_ext fun x y => by
    constructor
    · rintro ⟨z, hz, hy⟩
      obtain rfl : (X.deg x) ^ n • x = z := hz
      change X.deg ((X.deg x) ^ n • x) ^ p • (X.deg x) ^ n • x = y at hy
      rw [deg_zpow_smul, smul_smul, ← zpow_add, add_comm] at hy
      exact hy
    · intro h
      refine ⟨(X.deg x) ^ n • x, rfl, ?_⟩
      show X.deg ((X.deg x) ^ n • x) ^ p • (X.deg x) ^ n • x = y
      rw [deg_zpow_smul, smul_smul, ← zpow_add, add_comm]
      exact h))

/-- The inverse of a power of the degree is the opposite power. -/
theorem degPow_symm (n : ℤ) : (degPow G n).symm = degPow G (-n) :=
  Iso.ext (NatTrans.ext (funext fun _ => hom_ext fun _ _ => Iff.rfl))

/-- The first power of the degree is a ribbon structure: it is balanced for the braiding
`(x, y) ↦ (|x| • y, x)`, and on the dual it is the mate. -/
theorem isRibbon_degPow_one : TensorCat.IsRibbon (degPow G 1) := by
  refine ⟨fun X Y => hom_ext fun p q => ?_, fun X => hom_ext fun e d => ?_⟩
  · rw [rel_degPow_hom, zpow_one]
    simp only [rel_comp, rel_braiding_hom, rel_tensorHom, exists_eq_left', rel_degPow_hom,
      zpow_one, deg_tensorObj, smul_tensorObj]
    obtain ⟨x, y⟩ := p
    obtain ⟨x', y'⟩ := q
    dsimp only
    simp only [X.deg_smul, Y.deg_smul, smul_smul]
    refine Iff.trans _root_.Prod.ext_iff ?_
    refine and_congr (Eq.congr ?_ rfl) (Eq.congr ?_ rfl)
    · group
    · group
  · rw [rel_rightAdjointMate, rel_degPow_hom, zpow_one]
    constructor
    · rintro ⟨v, w, hv, hf, hw⟩
      obtain rfl : v = d := hv
      obtain rfl : e = w := hw
      obtain rfl : (X.deg v) ^ (1 : ℤ) • v = e := hf
      show (X.deg ((X.deg v) ^ (1 : ℤ) • v))⁻¹ • (X.deg v) ^ (1 : ℤ) • v = v
      rw [deg_zpow_smul, zpow_one, inv_smul_smul]
    · intro h
      refine ⟨d, e, rfl, ?_, rfl⟩
      have hd : (X.deg e)⁻¹ • (e : X.α) = d := h
      subst hd
      show X.deg ((X.deg e)⁻¹ • (e : X.α)) ^ (1 : ℤ) • (X.deg e)⁻¹ • (e : X.α) = e
      rw [← zpow_neg_one, deg_zpow_smul, zpow_one, zpow_neg_one, smul_inv_smul]

variable {G}

/-- If every element has order dividing `2 n + 1`, the `n`-th power of the degree is a root of
the inverse twist. -/
theorem degPow_sq {n : ℕ} (h : ∀ g : G, g ^ (2 * n + 1) = 1) :
    degPow G n ≪≫ degPow G n = (degPow G 1).symm := by
  rw [degPow_trans, degPow_symm]
  refine Iso.ext (NatTrans.ext (funext fun X => hom_ext fun x y => ?_))
  rw [rel_degPow_hom, rel_degPow_hom]
  have e : (X.deg x) ^ ((n : ℤ) + n) = (X.deg x) ^ (-1 : ℤ) := by
    rw [zpow_neg_one]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← zpow_add_one, show (n : ℤ) + n + 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
    exact h _
  rw [e]

/-- The affine triples: `ZMod 7`-Heisenberg triples extended by `ZMod 3`, which acts by powers
of `2` on the first two coordinates. -/
@[ext]
structure Affine where
  /-- The class in `ZMod 3`. -/
  k : ZMod 3
  /-- The first coordinate. -/
  a : ZMod 7
  /-- The second coordinate. -/
  b : ZMod 7
  /-- The central coordinate of the Heisenberg triples. -/
  c : ZMod 7
deriving DecidableEq

namespace Affine

/-- The cube root of unity `2 ^ k` by which the class `k` scales. -/
def wt (k : ZMod 3) : ZMod 7 :=
  2 ^ k.val

/-- The scaling is multiplicative. -/
theorem wt_add (k l : ZMod 3) : wt (k + l) = wt k * wt l := by
  revert k l
  decide

/-- The trivial class does not scale. -/
theorem wt_zero : wt 0 = 1 := rfl

/-- The product of triples with classes. -/
instance : Mul Affine :=
  ⟨fun x y => ⟨x.k + y.k, x.a + wt x.k * y.a, x.b + wt x.k * y.b,
    x.c + wt x.k * wt x.k * y.c + x.a * (wt x.k * y.b)⟩⟩

/-- The neutral element. -/
instance : One Affine :=
  ⟨⟨0, 0, 0, 0⟩⟩

/-- The inverse. -/
instance : Inv Affine :=
  ⟨fun x => ⟨-x.k, -(wt (-x.k) * x.a), -(wt (-x.k) * x.b),
    wt (-x.k) * wt (-x.k) * (x.a * x.b - x.c)⟩⟩

@[simp] theorem mul_k (x y : Affine) : (x * y).k = x.k + y.k := rfl
@[simp] theorem mul_a (x y : Affine) : (x * y).a = x.a + wt x.k * y.a := rfl
@[simp] theorem mul_b (x y : Affine) : (x * y).b = x.b + wt x.k * y.b := rfl
@[simp] theorem mul_c (x y : Affine) :
    (x * y).c = x.c + wt x.k * wt x.k * y.c + x.a * (wt x.k * y.b) := rfl
@[simp] theorem one_k : (1 : Affine).k = 0 := rfl
@[simp] theorem one_a : (1 : Affine).a = 0 := rfl
@[simp] theorem one_b : (1 : Affine).b = 0 := rfl
@[simp] theorem one_c : (1 : Affine).c = 0 := rfl
@[simp] theorem inv_k (x : Affine) : x⁻¹.k = -x.k := rfl
@[simp] theorem inv_a (x : Affine) : x⁻¹.a = -(wt (-x.k) * x.a) := rfl
@[simp] theorem inv_b (x : Affine) : x⁻¹.b = -(wt (-x.k) * x.b) := rfl
@[simp] theorem inv_c (x : Affine) :
    x⁻¹.c = wt (-x.k) * wt (-x.k) * (x.a * x.b - x.c) := rfl

/-- The triples with classes form a group. -/
instance : Group Affine where
  mul_assoc x y z := by
    ext <;> simp [wt_add] <;> ring
  one_mul x := by ext <;> simp [wt_zero]
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by
    ext <;> simp
    ring

/-- The generator of the classes, which scales the coordinates. -/
def dilation : Affine :=
  ⟨1, 0, 0, 0⟩

/-- The unit of the first coordinate. -/
def first : Affine :=
  ⟨0, 1, 0, 0⟩

/-- The unit of the second coordinate. -/
def second : Affine :=
  ⟨0, 0, 1, 0⟩

/-- The order of every element divides `21`. -/
theorem pow_eq_one (g : Affine) : g ^ 21 = 1 := by
  have h3 : (g ^ 3).k = 0 := by
    rw [pow_succ, pow_two, mul_k, mul_k]
    generalize g.k = k
    revert k
    decide
  have h7 : ∀ a b c : ZMod 7, (⟨0, a, b, c⟩ : Affine) ^ 7 = 1 := by
    decide +kernel
  rw [show 21 = 3 * 7 from rfl, pow_mul]
  generalize g ^ 3 = h at h3
  obtain ⟨k, a, b, c⟩ := h
  obtain rfl : k = 0 := h3
  exact h7 a b c

end Affine

end FurtherTheory.CrossedFraming
