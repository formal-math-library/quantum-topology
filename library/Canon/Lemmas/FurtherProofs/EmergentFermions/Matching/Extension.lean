import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Involution
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Relabel
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Extensions of a group by `ℤ/2`

A cocycle of degree two of a group `Q` with values in `ℤ/2` makes `Q × ℤ/2` a group with a central
involution. Every group with a central involution that is not the unit is of this form.

## Main definitions

* `FurtherProofs.EmergentFermions.CentralInvolution.Congruent`: elements that agree up to a
  central involution.
* `FurtherProofs.EmergentFermions.BitCocycle`: the cocycles.
* `FurtherProofs.EmergentFermions.BitExtension`: the group.
-/

universe u

namespace FurtherProofs.EmergentFermions

namespace CentralInvolution

variable {K : Type u} [Group K] (c : CentralInvolution K)

/-- Elements that agree up to the involution. -/
def Congruent (k l : K) : Prop := ∃ e, k = c.shift e l

namespace Congruent

variable {c} {k l m n : K}

theorem of_eq (h : k = l) : c.Congruent k l := ⟨0, h.trans (c.shift_zero l).symm⟩

theorem shift (e : ZMod 2) (k : K) : c.Congruent (c.shift e k) k := ⟨e, rfl⟩

theorem elt_one : c.Congruent c.elt 1 := ⟨1, by rw [c.shift_one, mul_one]⟩

theorem symm (h : c.Congruent k l) : c.Congruent l k := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, by rw [c.shift_shift, CharTwo.add_self_eq_zero, c.shift_zero]⟩

theorem trans (h : c.Congruent k l) (h' : c.Congruent l m) : c.Congruent k m := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨e', rfl⟩ := h'
  exact ⟨_, c.shift_shift e' e m⟩

theorem mul (h : c.Congruent k l) (h' : c.Congruent m n) : c.Congruent (k * m) (l * n) := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨e', rfl⟩ := h'
  exact ⟨_, c.shift_mul_shift e e' l n⟩

end Congruent

variable {c} {G : Type u} [Group G] {d : CentralInvolution G} (f : K ≃* G) (h : f c.elt = d.elt)
include h

theorem equiv_shift (e : ZMod 2) (k : K) : f (c.shift e k) = d.shift e (f k) :=
  map_shift f.toMonoidHom h e k

theorem congruent_map_iff {k l : K} : d.Congruent (f k) (f l) ↔ c.Congruent k l :=
  exists_congr fun e => by rw [← equiv_shift f h, f.injective.eq_iff]

end CentralInvolution

/-- A cocycle of degree two of a group with values in `ℤ/2`. -/
structure BitCocycle (Q : Type u) [Group Q] where
  /-- The cocycle. -/
  val : Q → Q → ZMod 2
  closed (p q r : Q) : val p (q * r) + val q r = val (p * q) r + val p q

namespace BitCocycle

variable {Q : Type u} [Group Q] (t : BitCocycle Q)

theorem val_one_left (q : Q) : t.val 1 q = t.val 1 1 := by
  have h := t.closed 1 1 q
  rw [one_mul, one_mul] at h
  exact add_left_cancel h

theorem val_one_right (q : Q) : t.val q 1 = t.val 1 1 := by
  have h := t.closed q 1 1
  rw [mul_one, mul_one] at h
  exact (add_left_cancel h).symm

end BitCocycle

/-- The elements of the extension of a group by `ℤ/2` with a given cocycle. -/
@[ext]
structure BitExtension {Q : Type u} [Group Q] (t : BitCocycle Q) where
  /-- The element of the group. -/
  elt : Q
  /-- The bit. -/
  bit : ZMod 2

namespace BitExtension

variable {Q : Type u} [Group Q] {t : BitCocycle Q}

instance : Group (BitExtension t) where
  mul x y := ⟨x.elt * y.elt, x.bit + y.bit + t.val x.elt y.elt⟩
  one := ⟨1, t.val 1 1⟩
  inv x := ⟨x.elt⁻¹, x.bit + t.val x.elt⁻¹ x.elt + t.val 1 1⟩
  mul_assoc x y z := BitExtension.ext (mul_assoc _ _ _) (by
    change x.bit + y.bit + t.val x.elt y.elt + z.bit + t.val (x.elt * y.elt) z.elt =
      x.bit + (y.bit + z.bit + t.val y.elt z.elt) + t.val x.elt (y.elt * z.elt)
    linear_combination -t.closed x.elt y.elt z.elt)
  one_mul x := BitExtension.ext (one_mul _) (by
    change t.val 1 1 + x.bit + t.val 1 x.elt = x.bit
    rw [t.val_one_left x.elt, add_right_comm, CharTwo.add_self_eq_zero, zero_add])
  mul_one x := BitExtension.ext (mul_one _) (by
    change x.bit + t.val 1 1 + t.val x.elt 1 = x.bit
    rw [t.val_one_right x.elt, add_assoc, CharTwo.add_self_eq_zero, add_zero])
  inv_mul_cancel x := BitExtension.ext (inv_mul_cancel _) (by
    change x.bit + t.val x.elt⁻¹ x.elt + t.val 1 1 + x.bit + t.val x.elt⁻¹ x.elt = t.val 1 1
    have h : (2 : ZMod 2) = 0 := rfl
    linear_combination (x.bit + t.val x.elt⁻¹ x.elt) * h)

@[simp] theorem elt_mul (x y : BitExtension t) : (x * y).elt = x.elt * y.elt := rfl

@[simp] theorem elt_inv (x : BitExtension t) : x⁻¹.elt = x.elt⁻¹ := rfl

@[simp] theorem elt_one : (1 : BitExtension t).elt = 1 := rfl

@[simp] theorem bit_mul (x y : BitExtension t) :
    (x * y).bit = x.bit + y.bit + t.val x.elt y.elt := rfl

instance [Finite Q] : Finite (BitExtension t) :=
  Finite.of_injective (fun x => (x.elt, x.bit)) fun _ _ h =>
    BitExtension.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable (t) in
/-- The involution changes the bit. -/
def involution : CentralInvolution (BitExtension t) where
  elt := ⟨1, t.val 1 1 + 1⟩
  mul_self := BitExtension.ext (one_mul 1) (by
    change t.val 1 1 + 1 + (t.val 1 1 + 1) + t.val 1 1 = t.val 1 1
    rw [CharTwo.add_self_eq_zero, zero_add])
  comm k := BitExtension.ext ((mul_one _).trans (one_mul _).symm) (by
    change k.bit + (t.val 1 1 + 1) + t.val k.elt 1 = t.val 1 1 + 1 + k.bit + t.val 1 k.elt
    rw [t.val_one_left k.elt, t.val_one_right k.elt, add_comm k.bit])

theorem shift_involution (e : ZMod 2) (k : BitExtension t) :
    (involution t).shift e k = ⟨k.elt, k.bit + e⟩ := by
  obtain rfl | rfl := bit_cases e
  · rw [CentralInvolution.shift_zero, add_zero]
  · refine BitExtension.ext (one_mul _) ?_
    change t.val 1 1 + 1 + k.bit + t.val 1 k.elt = k.bit + 1
    have h : (2 : ZMod 2) = 0 := rfl
    rw [t.val_one_left k.elt]
    linear_combination t.val 1 1 * h

theorem congruent_iff {k l : BitExtension t} : (involution t).Congruent k l ↔ k.elt = l.elt := by
  refine ⟨fun ⟨e, h⟩ => ?_, fun h => ⟨k.bit + l.bit, ?_⟩⟩
  · rw [h, shift_involution]
  · rw [shift_involution, add_left_comm, CharTwo.add_self_eq_zero, add_zero, ← h]

theorem involution_ne_one : (involution t).elt ≠ 1 := fun h =>
  one_ne_zero (α := ZMod 2) (add_eq_left.1 (congrArg bit h))

end BitExtension

namespace CentralInvolution

variable {K : Type u} [Group K] (c : CentralInvolution K)

/-- The subgroup of the powers of the involution. -/
def powers : Subgroup K where
  carrier := Set.range fun e => c.shift e 1
  one_mem' := ⟨0, c.shift_zero 1⟩
  mul_mem' := by
    rintro _ _ ⟨e, rfl⟩ ⟨e', rfl⟩
    exact ⟨e + e', by simp [c.shift_mul_shift]⟩
  inv_mem' := by
    rintro _ ⟨e, rfl⟩
    refine ⟨e, eq_inv_of_mul_eq_one_left ?_⟩
    simp [c.shift_mul_shift, CharTwo.add_self_eq_zero]

theorem shift_eq (e : ZMod 2) (k : K) : c.shift e k = k * c.shift e 1 := by
  have h := c.shift_mul_shift 0 e k 1
  rwa [c.shift_zero, zero_add, mul_one, eq_comm] at h

instance : c.powers.Normal := ⟨by
  rintro _ ⟨e, rfl⟩ k
  refine ⟨e, ?_⟩
  have h := c.shift_mul_shift e 0 1 k
  rw [c.shift_zero, add_zero, one_mul, c.shift_eq e k] at h
  exact eq_mul_inv_of_mul_eq h⟩

/-- **Every group with a central involution is an extension by `ℤ/2`.** -/
theorem exists_bitExtension (hc : c.elt ≠ 1) :
    ∃ (Q : Type u) (_ : Group Q) (t : BitCocycle Q) (e : BitExtension t ≃* K),
      e (BitExtension.involution t).elt = c.elt := by
  let Q := K ⧸ c.powers
  let s (q : Q) : K := q.out
  have hs (q : Q) : (s q : Q) = q := q.out_eq
  have hi (k : K) : ∃ e, k = c.shift e (s k) := by
    obtain ⟨e, he⟩ := QuotientGroup.eq.1 (hs k)
    exact ⟨e, (mul_eq_of_eq_inv_mul he).symm.trans (c.shift_eq e _).symm⟩
  choose i hi using hi
  have hq (e : ZMod 2) (q : Q) : (c.shift e (s q) : Q) = q := by
    have h : (s q)⁻¹ * c.shift e (s q) ∈ c.powers :=
      ⟨e, eq_inv_mul_of_mul_eq (c.shift_eq e (s q)).symm⟩
    exact (QuotientGroup.eq.2 h).symm.trans (hs q)
  have hi' (e : ZMod 2) (q : Q) : i (c.shift e (s q)) = e := by
    have h := hi (c.shift e (s q))
    rw [hq] at h
    exact (c.shift_injective hc _ h).symm
  have hmul (p q : Q) : s p * s q = c.shift (i (s p * s q)) (s (p * q)) := by
    have h := hi (s p * s q)
    rwa [QuotientGroup.mk_mul, hs, hs] at h
  let t : BitCocycle Q :=
    { val := fun p q => i (s p * s q)
      closed := fun p q r => by
        have h1 : s p * s q * s r =
            c.shift (i (s p * s q) + i (s (p * q) * s r)) (s (p * q * r)) := by
          have h := c.shift_mul_shift (i (s p * s q)) 0 (s (p * q)) (s r)
          rw [← hmul, c.shift_zero, add_zero, hmul (p * q), c.shift_shift] at h
          rw [h, add_comm]
        have h2 : s p * (s q * s r) =
            c.shift (i (s q * s r) + i (s p * s (q * r))) (s (p * q * r)) := by
          have h := c.shift_mul_shift 0 (i (s q * s r)) (s p) (s (q * r))
          rw [← hmul, c.shift_zero, zero_add, hmul p, c.shift_shift] at h
          rw [h, add_comm, mul_assoc]
        rw [mul_assoc] at h1
        have h3 := c.shift_injective hc _ (h1.symm.trans h2)
        change i (s p * s (q * r)) + i (s q * s r) = i (s (p * q) * s r) + i (s p * s q)
        rw [add_comm, ← h3, add_comm] }
  let e : BitExtension t →* K := MonoidHom.mk' (fun x => c.shift x.bit (s x.elt)) fun x y => by
    change c.shift (x.bit + y.bit + i (s x.elt * s y.elt)) (s (x.elt * y.elt)) =
      c.shift x.bit (s x.elt) * c.shift y.bit (s y.elt)
    rw [c.shift_mul_shift, add_comm, ← c.shift_shift, ← hmul]
  refine ⟨Q, inferInstance, t, MulEquiv.ofBijective e ⟨?_, fun k => ⟨⟨k, i k⟩, (hi k).symm⟩⟩, ?_⟩
  · intro x y h
    have h1 : x.elt = y.elt := (hq _ _).symm.trans ((congrArg _ h).trans (hq _ _))
    exact BitExtension.ext h1 ((hi' _ _).symm.trans ((congrArg i h).trans (hi' _ _)))
  · have h := congrArg e (BitExtension.shift_involution 1 (1 : BitExtension t))
    rw [CentralInvolution.shift_one, mul_one] at h
    refine h.trans ?_
    have h1 : e 1 = 1 := map_one e
    change c.shift (t.val 1 1 + 1) (s 1) = c.elt
    rw [← c.shift_shift]
    change c.shift 1 (e 1) = c.elt
    rw [h1, c.shift_one, mul_one]

end CentralInvolution

end FurtherProofs.EmergentFermions
