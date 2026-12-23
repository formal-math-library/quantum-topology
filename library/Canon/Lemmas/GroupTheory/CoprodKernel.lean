/-
The kernel of the map from a free product to the direct product is free.
-/
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# The cartesian subgroup of a free product

For groups `A` and `B`, the kernel of `A ∗ B → A × B` is free on the commutators of the
non-trivial elements `a ∈ A` and `b ∈ B`.  The proof lets `A ∗ B` act on the right on
`F × A × B`, where `F` is the free group on the pairs, by the rule that rewrites
`w a₀ b₀ a` as `w [a₀, b₀] [a₀ a, b₀]⁻¹ (a₀ a) b₀`.

## Main results

* `Monoid.Coprod.isFreeGroup_ker_toProd`: the kernel of `A ∗ B → A × B` is a free group.
-/

namespace Monoid.Coprod

open scoped commutatorElement

variable (A B : Type*) [Group A] [Group B]

/-- The kernel of the map from a free product to the direct product is a free group. -/
theorem isFreeGroup_ker_toProd :
    IsFreeGroup (toProd : Coprod A B →* A × B).ker := by
  classical
  let α := { a : A // a ≠ 1 } × { b : B // b ≠ 1 }
  let u : A → B → FreeGroup α := fun a b =>
    if h : a ≠ 1 ∧ b ≠ 1 then FreeGroup.of (⟨a, h.1⟩, ⟨b, h.2⟩) else 1
  have u1l : ∀ b, u 1 b = 1 := fun b => dif_neg fun h => h.1 rfl
  have u1r : ∀ a, u a 1 = 1 := fun a => dif_neg fun h => h.2 rfl
  let ι : FreeGroup α →* Coprod A B :=
    FreeGroup.lift fun x => ⁅(inl x.1.1 : Coprod A B), inr x.2.1⁆
  have hιu : ∀ a b, ι (u a b) = ⁅(inl a : Coprod A B), inr b⁆ := by
    intro a b
    by_cases h : a ≠ 1 ∧ b ≠ 1
    · simp [u, ι, dif_pos h]
    · rcases not_and_or.1 h with h | h <;> obtain rfl := not_not.1 h <;>
        simp [u1l, u1r, commutatorElement_def]
  let Ω := FreeGroup α × A × B
  let eval : Ω → Coprod A B := fun x => ι x.1 * inl x.2.1 * inr x.2.2
  let σA : A → Ω → Ω := fun a x =>
    (x.1 * u x.2.1 x.2.2 * (u (x.2.1 * a) x.2.2)⁻¹, x.2.1 * a, x.2.2)
  have σA1 : ∀ x, σA 1 x = x := fun x => by simp [σA]
  have σAmul : ∀ a a' x, σA (a * a') x = σA a' (σA a x) := fun a a' x => by
    simp [σA, mul_assoc]
  let fA : A →* Equiv.Perm Ω :=
    { toFun := fun a =>
        { toFun := σA a⁻¹
          invFun := σA a
          left_inv := fun x => by rw [← σAmul, inv_mul_cancel, σA1]
          right_inv := fun x => by rw [← σAmul, mul_inv_cancel, σA1] }
      map_one' := Equiv.ext fun x => by simp [σA1]
      map_mul' := fun a a' => Equiv.ext fun x => by
        show σA (a * a')⁻¹ x = σA a⁻¹ (σA a'⁻¹ x)
        rw [mul_inv_rev, σAmul] }
  let fB : B →* Equiv.Perm Ω :=
    { toFun := fun b => (Equiv.refl _).prodCongr ((Equiv.refl A).prodCongr (Equiv.mulRight b⁻¹))
      map_one' := by ext x <;> simp
      map_mul' := fun b b' => by ext x <;> simp [mul_assoc] }
  let Φ : Coprod A B →* Equiv.Perm Ω := lift fA fB
  have hΦa : ∀ a x, Φ (inl a)⁻¹ x = σA a x := fun a x => by
    rw [← map_inv (inl : A →* Coprod A B), show Φ (inl a⁻¹) = fA a⁻¹ from lift_apply_inl ..]
    show σA (a⁻¹)⁻¹ x = _
    rw [inv_inv]
  have hΦb : ∀ b x, Φ (inr b)⁻¹ x = (x.1, x.2.1, x.2.2 * b) := fun b x => by
    rw [← map_inv (inr : B →* Coprod A B), show Φ (inr b⁻¹) = fB b⁻¹ from lift_apply_inr ..]
    simp [fB]
    rfl
  have heval : ∀ g x, eval (Φ g⁻¹ x) = eval x * g := by
    intro g
    induction g using induction_on with
    | inl a =>
      intro x
      rw [hΦa]
      simp only [eval, σA, map_mul, map_inv, hιu, commutatorElement_def]
      group
    | inr b =>
      intro x
      rw [hΦb]
      simp only [eval, map_mul, mul_assoc]
    | mul g h hg hh =>
      intro x
      rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, hh, hg, mul_assoc]
  have hinv : ∀ v w, Φ (ι v)⁻¹ ((w, 1, 1) : Ω) = (w * v, 1, 1) := by
    intro v
    induction v using FreeGroup.induction_on with
    | C1 => simp
    | of x =>
      intro w
      have hι : ι (FreeGroup.of x) = ⁅(inl x.1.1 : Coprod A B), inr x.2.1⁆ := by simp [ι]
      have hu : u x.1.1 x.2.1 = FreeGroup.of x := by
        simp only [u]
        rw [dif_pos ⟨x.1.2, x.2.2⟩]
      rw [hι, commutatorElement_def, ← map_inv (inl : A →* Coprod A B), ← map_inv (inr : B →* Coprod A B), mul_inv_rev, mul_inv_rev,
        mul_inv_rev, map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hΦa, hΦb, hΦa, hΦb]
      simp [σA, u1l, u1r, hu]
    | inv_of x hx =>
      intro w
      have h := hx (w * (FreeGroup.of x)⁻¹)
      rw [inv_mul_cancel_right, map_inv, Equiv.Perm.inv_eq_iff_eq] at h
      simp only [map_inv, inv_inv]
      exact h.symm
    | mul a b ha hb =>
      intro w
      rw [map_mul, mul_inv_rev, map_mul, Equiv.Perm.mul_apply, ha, hb, mul_assoc]
  have hι : Function.Injective ι := by
    intro v v' h
    have e := hinv v 1
    rw [h, hinv v' 1, one_mul, one_mul] at e
    exact (congrArg Prod.fst e).symm
  have hrange : ι.range = (toProd : Coprod A B →* A × B).ker := by
    have h0 : toProd.comp ι = 1 := FreeGroup.ext_hom _ _ fun x => by
      simp [ι, commutatorElement_def]
    refine le_antisymm (fun g hg => ?_) fun g hg => ?_
    · obtain ⟨v, rfl⟩ := hg
      exact DFunLike.congr_fun h0 v
    · have e := heval g (1, 1, 1)
      generalize Φ g⁻¹ (1, 1, 1) = z at e
      simp only [eval, map_one, one_mul] at e
      have e' := congrArg toProd e
      rw [MonoidHom.mem_ker.1 hg, map_mul, map_mul, ← MonoidHom.comp_apply, h0,
        MonoidHom.one_apply, one_mul, toProd_apply_inl, toProd_apply_inr, Prod.mk_mul_mk,
        mul_one, one_mul, Prod.mk_eq_one] at e'
      refine ⟨z.1, ?_⟩
      rw [← e, e'.1, e'.2, map_one, map_one, mul_one, mul_one]
  exact IsFreeGroup.ofMulEquiv ((MonoidHom.ofInjective hι).trans (MulEquiv.subgroupCongr hrange))

end Monoid.Coprod
