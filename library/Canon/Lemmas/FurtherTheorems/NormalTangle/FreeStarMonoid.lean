/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.NormalTangle.Duals
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.ULift

/-!
# Free monoids with involution

The free monoid with involution on an element `x` consists of the words in `x` and `x*`, and the
free commutative one of the elements `xⁿ (x*)ᵐ`.

## Main results

* `FurtherTheorems.isFreeStarMonoidOn_zero_iff`: the free monoids with involution.
* `FurtherTheorems.isFreeStarMonoidOn_succ_iff`: the free commutative monoids with involution.
-/

universe v u w

namespace FurtherTheorems

variable {M : Type u} [Monoid M] [StarMul M] {x : M} {k : ℕ}

/-- A free monoid with involution has its maps to all monoids in lower universes, too. -/
theorem IsFreeStarMonoidOn.existsUnique (h : IsFreeStarMonoidOn.{max w v} k x) {N : Type w}
    [Monoid N] [StarMul N] (hN : 0 < k → ∀ a b : N, a * b = b * a) (y : N) :
    ∃! F : M →* N, F x = y ∧ ∀ a, F (star a) = star (F a) := by
  let _ : StarMul (ULift.{v} N) :=
    { star := fun a => ⟨star a.down⟩
      star_involutive := fun a => congrArg ULift.up (star_star a.down)
      star_mul := fun a b => congrArg ULift.up (star_mul a.down b.down) }
  obtain ⟨F, ⟨hF, hF'⟩, hu⟩ := h.2 (ULift.{v} N) (fun hk a b => ULift.ext _ _ (hN hk _ _)) ⟨y⟩
  refine ⟨(MulEquiv.ulift : ULift.{v} N ≃* N).toMonoidHom.comp F, ⟨congrArg ULift.down hF, fun a =>
    congrArg ULift.down (hF' a)⟩, fun F' hF₁ => ?_⟩
  rw [← hu ((MulEquiv.ulift : ULift.{v} N ≃* N).symm.toMonoidHom.comp F')
    ⟨congrArg ULift.up hF₁.1, fun a => congrArg ULift.up (hF₁.2 a)⟩]
  rfl

/-- The elements of a free monoid with involution are the products of copies of `x` and `x*`. -/
theorem IsFreeStarMonoidOn.closure_eq_top (h : IsFreeStarMonoidOn.{max u v} k x) :
    Submonoid.closure {x, star x} = ⊤ := by
  let S := Submonoid.closure {x, star x}
  have hS : ∀ a ∈ S, star a ∈ S := fun a ha => by
    induction ha using Submonoid.closure_induction with
    | mem a ha =>
      refine Submonoid.subset_closure ?_
      obtain rfl | rfl := ha
      exacts [.inr rfl, .inl (star_star x)]
    | one => exact (star_one M).symm ▸ one_mem S
    | mul a b _ _ ha hb => exact (star_mul a b).symm ▸ mul_mem hb ha
  let _ : StarMul S :=
    { star := fun a => ⟨star a.1, hS _ a.2⟩
      star_involutive := fun a => Subtype.ext (star_star a.1)
      star_mul := fun a b => Subtype.ext (star_mul a.1 b.1) }
  obtain ⟨F, ⟨hF, hF'⟩, -⟩ := h.existsUnique.{v} (N := S) (fun hk a b => Subtype.ext (h.1 hk _ _))
    ⟨x, Submonoid.subset_closure (.inl rfl)⟩
  have hid := (h.existsUnique.{v} h.1 x).unique (y₁ := S.subtype.comp F) (y₂ := .id M)
    ⟨congrArg Subtype.val hF, fun a => congrArg Subtype.val (hF' a)⟩ ⟨rfl, fun _ => rfl⟩
  exact eq_top_iff.2 fun a _ => (show (F a : M) = a from DFunLike.congr_fun hid a) ▸ (F a).2

/-- **The free monoid with involution on `x`** consists of the words in `x` and `x*`. -/
theorem isFreeStarMonoidOn_zero_iff : IsFreeStarMonoidOn.{max u v} 0 x ↔
    ∀ a : M, ∃! w : List Bool, (w.map fun b => bif b then x else star x).prod = a := by
  have hφ : (∀ a : M, ∃! w : List Bool, (w.map fun b => bif b then x else star x).prod = a) ↔
      Function.Bijective (FreeMonoid.lift fun b => bif b then x else star x) := by
    rw [Function.bijective_iff_existsUnique]
    exact forall_congr' fun a => by simp only [FreeMonoid.lift_apply]; rfl
  rw [hφ]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨fun h => (lt_irrefl 0 h).elim, fun N _ _ _ y => ?_⟩⟩
  · let _ : StarMul (FreeMonoid Bool) :=
      { star := fun w => (FreeMonoid.map not w).reverse
        star_involutive := fun w => by
          induction w using FreeMonoid.inductionOn' with
          | one => rfl
          | of_mul b w ih => simp_all [FreeMonoid.reverse_mul]
        star_mul := fun w w' => by rw [map_mul, FreeMonoid.reverse_mul] }
    obtain ⟨F, ⟨hF, hF'⟩, -⟩ := h.existsUnique.{max u v} (N := FreeMonoid Bool)
      (fun h => (lt_irrefl 0 h).elim) (.of true)
    refine Function.LeftInverse.injective (g := F) fun w => DFunLike.congr_fun
      (FreeMonoid.hom_eq (f := F.comp (FreeMonoid.lift _)) (g := .id _) fun b => ?_) w
    cases b
    · exact (hF' x).trans (congrArg star hF)
    · exact hF
  · refine MonoidHom.mrange_eq_top.1 ?_
    rw [FreeMonoid.mrange_lift, Bool.range_eq, Set.pair_comm]
    exact h.closure_eq_top
  · let e := MulEquiv.ofBijective _ h
    let G := (FreeMonoid.lift fun b => bif b then y else star y).comp e.symm.toMonoidHom
    have hG : ∀ b, G (e (.of b)) = bif b then y else star y := fun b => by
      simp [G]
    refine ⟨G, ⟨hG true, e.surjective.forall.2 fun w => ?_⟩, fun G' hG' => ?_⟩
    · induction w using FreeMonoid.inductionOn' with
      | one => simp
      | of_mul b w ih =>
        have hb : G (star (e (.of b))) = star (G (e (.of b))) := by
          rw [show star (e (.of b)) = e (.of !b) by cases b <;> simp [e], hG, hG]
          cases b <;> simp
        rw [map_mul e, star_mul, map_mul G, map_mul G, star_mul, ih, hb]
    · refine MonoidHom.ext (e.surjective.forall.2 fun w => DFunLike.congr_fun
        (FreeMonoid.hom_eq (f := G'.comp e.toMonoidHom) (g := G.comp e.toMonoidHom) fun b => ?_) w)
      refine Eq.trans ?_ (hG b).symm
      cases b
      · simpa [e, hG'.1] using hG'.2 x
      · simpa [e] using hG'.1

/-- **The free commutative monoid with involution on `x`** consists of the elements `xⁿ (x*)ᵐ`. -/
theorem isFreeStarMonoidOn_succ_iff : IsFreeStarMonoidOn.{max u v} (k + 1) x ↔
    (∀ a b : M, a * b = b * a) ∧ ∀ a : M, ∃! n : ℕ × ℕ, x ^ n.1 * star x ^ n.2 = a := by
  refine ⟨fun h => ?_, fun ⟨hM, h⟩ => ⟨fun _ => hM, fun N _ _ hN y => ?_⟩⟩
  · let _ : CommMonoid M := { mul_comm := h.1 k.succ_pos }
    refine ⟨mul_comm, Function.bijective_iff_existsUnique _ |>.1 ⟨?_, fun a => ?_⟩⟩
    · let _ : StarMul (Multiplicative (ℕ × ℕ)) :=
        { star := fun n => .ofAdd n.toAdd.swap
          star_involutive := fun _ => rfl
          star_mul := fun n m =>
            mul_comm (Multiplicative.ofAdd n.toAdd.swap) (.ofAdd m.toAdd.swap) }
      obtain ⟨F, ⟨hF, hF'⟩, -⟩ := h.existsUnique.{max u v} (N := Multiplicative (ℕ × ℕ))
        (fun _ => mul_comm) (.ofAdd (1, 0))
      have hF₁ : F (star x) = .ofAdd (0, 1) := (hF' x).trans (congrArg star hF)
      refine Function.LeftInverse.injective (g := fun a => (F a).toAdd) fun n => ?_
      simp [hF, hF₁]
    · obtain ⟨m, n, h⟩ := (Submonoid.mem_closure_pair x (star x) a).1
        (h.closure_eq_top.ge (Submonoid.mem_top a))
      exact ⟨(m, n), h⟩
  · let _ : CommMonoid M := { mul_comm := hM }
    let _ : CommMonoid N := { mul_comm := hN k.succ_pos }
    choose p hp hu using h
    have hp (a) : x ^ (p a).1 * star x ^ (p a).2 = a := hp a
    have hu {a m n} (h : x ^ m * star x ^ n = a) : p a = (m, n) := (hu a (m, n) h).symm
    let G : M →* N :=
      { toFun := fun a => y ^ (p a).1 * star y ^ (p a).2
        map_one' := by simp [hu (m := 0) (n := 0) (a := 1) (by simp)]
        map_mul' := fun a b => by
          rw [hu (a := a * b) (m := (p a).1 + (p b).1) (n := (p a).2 + (p b).2) (by
            rw [pow_add, pow_add, mul_mul_mul_comm, hp, hp]), pow_add, pow_add, mul_mul_mul_comm] }
    refine ⟨G, ⟨?_, fun a => ?_⟩, fun G' hG' => MonoidHom.ext fun a => ?_⟩
    · simp [G, hu (a := x) (m := 1) (n := 0) (by simp)]
    · have ha : star a = x ^ (p a).2 * star x ^ (p a).1 := by
        rw [← congrArg star (hp a), star_mul, star_pow, star_pow, star_star]
      change y ^ (p (star a)).1 * star y ^ (p (star a)).2 = star (y ^ (p a).1 * star y ^ (p a).2)
      rw [hu ha.symm, star_mul, star_pow, star_pow, star_star]
    · rw [← hp a, map_mul, map_pow, map_pow, hG'.2, hG'.1, hp a]
      rfl

end FurtherTheorems
