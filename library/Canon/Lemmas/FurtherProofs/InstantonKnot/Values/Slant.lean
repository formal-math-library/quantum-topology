/-
Endomorphisms from two pairings, and when their fourth power is one.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Endomorphisms from pairings

A pairing of the linear forms on two vector spaces and a pairing of the vector spaces give an
endomorphism of the first.  Two pairs of such pairings have four endomorphisms.  If two of them are
one and the other two are equal, up to signs which depend on degrees, then the fourth powers of the
other two are one.

## Main definition

* `FurtherProofs.InstantonKnot.slant`: the endomorphism.

## Main result

* `FurtherProofs.InstantonKnot.slant_pow_four_eq_one`: its fourth power.
-/

open Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The fourth power of `u` is one if `u` is, up to involutions, `m` and a left inverse of `m`. -/
private theorem pow_four_eq_one {R : Type*} [Monoid R] {S : Submonoid R} (hS : ∀ x ∈ S, x * x = 1)
    {u b m s₀ s₁ s : R} (hs₀ : s₀ ∈ S) (hs₁ : s₁ ∈ S) (hs : s ∈ S)
    (hb : ∀ x ∈ S, ∃ y ∈ S, b * x = y * b) (h0 : u = s₀ * m) (h1 : b * m = s₁) (h2 : u = b * s) :
    u ^ 4 = 1 := by
  obtain ⟨y, hy, h⟩ := hb _ (mul_mem hs hs₀)
  have h3 : u * u = y * s₁ := by
    nth_rw 1 [h2]
    rw [h0, ← mul_assoc, mul_assoc b, h, mul_assoc, h1]
  rw [show u ^ 4 = u * u * (u * u) by simp only [pow_succ, pow_zero, one_mul, mul_assoc], h3]
  exact hS _ (mul_mem hy hs₁)

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The operators which multiply each vector of a basis by a sign that depends on its degree. -/
private def signOperators {β : Type*} (b : Basis β k V) (d : β → ZMod 2) : Submonoid (End k V) where
  carrier := {X | ∃ s : ZMod 2 → ℤˣ, ∀ i, X (b i) = s (d i) • b i}
  one_mem' := ⟨1, fun i => (one_smul ℤˣ (b i)).symm⟩
  mul_mem' := by
    rintro X Y ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s * t, fun i => ?_⟩
    rw [End.mul_apply, ht, Units.smul_def, map_zsmul, hs, ← Units.smul_def, smul_smul, mul_comm]
    rfl

variable [FiniteDimensional k V]

/-- The endomorphism of `V` given by a pairing of the linear forms on `V` and `W` and a pairing of
`V` and `W`. -/
def slant (A : Dual k V →ₗ[k] Dual k W →ₗ[k] k) (B : V →ₗ[k] W →ₗ[k] k) : End k V :=
  (evalEquiv k V).symm.toLinearMap ∘ₗ A.flip ∘ₗ B

theorem apply_slant (A : Dual k V →ₗ[k] Dual k W →ₗ[k] k) (B : V →ₗ[k] W →ₗ[k] k) (ξ : Dual k V)
    (x : V) : ξ (slant A B x) = A ξ (B x) :=
  apply_evalEquiv_symm_apply ..

theorem apply_slant_eq_sum {β : Type*} [Fintype β] (e : Basis β k W)
    (A : Dual k V →ₗ[k] Dual k W →ₗ[k] k) (B : V →ₗ[k] W →ₗ[k] k) (ξ : Dual k V) (x : V) :
    ξ (slant A B x) = ∑ i, A ξ (e.coord i) * B x (e i) := by
  rw [apply_slant]
  conv_lhs => rw [← e.sum_dual_apply_smul_coord (B x), map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (mul_comm _ _)

/-- The endomorphism commutes with each operator which has an adjoint for both pairings. -/
theorem commute_slant {A : Dual k V →ₗ[k] Dual k W →ₗ[k] k} {B : V →ₗ[k] W →ₗ[k] k} {P : End k V}
    {Q : End k W} (hA : ∀ ξ η, A (ξ ∘ₗ P) η = A ξ (η ∘ₗ Q)) (hB : ∀ x y, B (P x) y = B x (Q y)) :
    Commute P (slant A B) := by
  refine LinearMap.ext fun x => eval_apply_injective k (LinearMap.ext fun ξ => ?_)
  refine (apply_slant A B (ξ ∘ₗ P) x).trans ((hA ξ (B x)).trans ?_)
  exact (congrArg (A ξ) (LinearMap.ext (hB x))).symm.trans (apply_slant A B ξ (P x)).symm

/-- **The fourth power** of an endomorphism from two pairings. -/
theorem slant_pow_four_eq_one [FiniteDimensional k W] (hVW : finrank k W = finrank k V)
    {A A' : Dual k V →ₗ[k] Dual k W →ₗ[k] k} {B B' : V →ₗ[k] W →ₗ[k] k} {β : Type*} [Finite β]
    (b : Basis β k V) (d : β → ZMod 2) {σ σ' τ : ZMod 2 → ZMod 2 → ℤˣ}
    (h : ∀ i j, b.coord j (slant A B (b i)) = σ (d i) (d j) • b.coord j (b i))
    (h' : ∀ i j, b.coord j (slant A' B' (b i)) = σ' (d i) (d j) • b.coord j (b i))
    (hAB : ∀ i j, b.coord j (slant A B' (b i)) = τ (d i) (d j) • b.coord j (slant A' B (b i)))
    {t : ZMod 2} (ht : ∀ i j, b.coord j (slant A B' (b i)) ≠ 0 → d j = d i + t) :
    slant A B' ^ 4 = 1 := by
  have := Fintype.ofFinite β
  have hu {X : End k V} {σ : ZMod 2 → ZMod 2 → ℤˣ}
      (h : ∀ i j, b.coord j (X (b i)) = σ (d i) (d j) • b.coord j (b i)) (i) :
      X (b i) = σ (d i) (d i) • b i := by
    refine b.ext_elem fun j => (h i j).trans ?_
    rw [Units.smul_def, Units.smul_def, map_zsmul, Finsupp.smul_apply, b.coord_apply]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [b.repr_self, Finsupp.single_eq_of_ne hij.symm, smul_zero, smul_zero]
  have hS : ∀ X ∈ signOperators b d, X * X = 1 := by
    rintro X ⟨s, hs⟩
    refine b.ext fun i => ?_
    rw [End.mul_apply, hs, Units.smul_def, map_zsmul, hs, ← Units.smul_def, smul_smul,
      Int.units_mul_self, one_smul, End.one_apply]
  have hc (i j) (h1 : b.coord j (slant A' B (b i)) ≠ 0) : d j = d i + t :=
    ht i j (hAB i j ▸ (smul_ne_zero_iff_ne _).2 h1)
  have hi : Function.Injective B := by
    have h1 := hS _ ⟨fun p => σ p p, hu h⟩
    refine Function.Injective.of_comp (f := fun y => slant A B ((evalEquiv k V).symm (A.flip y)))
      fun x y hxy => ?_
    exact (LinearMap.congr_fun h1 x).symm.trans (hxy.trans (LinearMap.congr_fun h1 y))
  let e : V ≃ₗ[k] Dual k W :=
    B.linearEquivOfInjective hi (hVW.symm.trans Subspace.dual_finrank_eq.symm)
  let m : End k V := e.symm.toLinearMap ∘ₗ B'
  have hm (x : V) : B (m x) = B' x := e.apply_symm_apply (B' x)
  have hsl (A) : slant A B * m = slant A B' := LinearMap.ext fun x =>
    congrArg (fun y => (evalEquiv k V).symm (A.flip y)) (hm x)
  refine pow_four_eq_one (S := signOperators b d) (b := slant A' B) (m := m) hS
    ⟨fun p => σ p p, hu h⟩ ⟨fun p => σ' p p, hu h'⟩
    (s := b.constr k fun i => τ (d i) (d i + t) • b i)
    ⟨fun p => τ p (p + t), fun i => b.constr_basis k _ i⟩ ?_ (hsl A).symm (hsl A') ?_
  · rintro X ⟨s, hs⟩
    refine ⟨b.constr k fun i => s (d i - t) • b i, ⟨fun p => s (p - t), fun i =>
      b.constr_basis k _ i⟩, b.ext fun i => ?_⟩
    rw [End.mul_apply, End.mul_apply, hs, Units.smul_def, map_zsmul, ← Units.smul_def,
      b.constr_apply_fintype (S := k), ← b.sum_equivFun (slant A' B (b i)), Finset.smul_sum,
      b.sum_equivFun]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne (b.coord j (slant A' B (b i))) 0 with h1 | h1
    · rw [show b.equivFun (slant A' B (b i)) j = 0 from h1, zero_smul, zero_smul, smul_zero]
    · rw [hc i j h1, add_sub_cancel_right, smul_comm]
  · refine b.ext fun i => b.ext_elem fun j => ?_
    rw [End.mul_apply, b.constr_basis, Units.smul_def, map_zsmul, map_zsmul, ← Units.smul_def]
    refine (hAB i j).trans ?_
    rcases eq_or_ne (b.coord j (slant A' B (b i))) 0 with h1 | h1
    · exact (congrArg _ h1).trans (smul_zero _) |>.trans ((congrArg _ h1).trans (smul_zero _)).symm
    · rw [hc i j h1]
      rfl

end FurtherProofs.InstantonKnot
