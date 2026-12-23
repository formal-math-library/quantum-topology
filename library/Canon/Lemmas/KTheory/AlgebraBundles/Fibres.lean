/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlgebraBundles.Automorphisms
import Canon.Lemmas.KTheory.TwistingFibre
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The bundle of algebras of a twisting

Let `P` be the bundle of frames of a twisting over `X`.  The fibre over `x` of the bundle of
algebras of compact operators consists of the functions `a` on the fibre `P_x` with compact
operators as values and with `a (p u) = u⁻¹ a(p) u`.  Its points are written as functions on `P`
that vanish off `P_x`.  The evaluation at a frame over `x` is an isomorphism with the algebra
`K(H)`.

## Main definitions

* `KTheory.CompactOperatorBundle.fibreAlgebra`, `KTheory.CompactOperatorBundle.Fibre`: the algebra
  over a point.
* `KTheory.CompactOperatorBundle.evalFrame`: the evaluation at a frame.
-/

noncomputable section

open Checks.CompactQuantumGroup Bundle Topology

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The **fibre over `x` of the bundle of algebras** of a twisting: the functions `a` on the frames
over `x`, with compact operators as values and with `a (p u) = u⁻¹ a(p) u`; off the fibre `P_x` they
are extended by zero. -/
def fibreAlgebra (x : X) : NonUnitalStarSubalgebra ℂ (P → compactOperators H) where
  carrier := {a | (∀ (p : P) (u : unitary (H →L[ℂ] H)),
    (a (τ.act p u) : H →L[ℂ] H) = star (u : H →L[ℂ] H) * a p * u) ∧ ∀ p, τ.proj p ≠ x → a p = 0}
  add_mem' {a b} ha hb := ⟨fun p u => by
      change (a (τ.act p u) : H →L[ℂ] H) + b (τ.act p u) = star (u : H →L[ℂ] H) * (a p + b p) * u
      rw [ha.1, hb.1, mul_add, add_mul], fun p hp => by
      rw [Pi.add_apply, ha.2 p hp, hb.2 p hp, add_zero]⟩
  zero_mem' := ⟨fun p u => by
      change (0 : H →L[ℂ] H) = star (u : H →L[ℂ] H) * 0 * u
      rw [mul_zero, zero_mul], fun p _ => rfl⟩
  mul_mem' {a b} ha hb := ⟨fun p u => by
      have hu : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem u.2
      change (a (τ.act p u) : H →L[ℂ] H) * b (τ.act p u) = star (u : H →L[ℂ] H) * (a p * b p) * u
      rw [ha.1, hb.1]
      calc star (u : H →L[ℂ] H) * a p * u * (star (u : H →L[ℂ] H) * b p * u)
          = star (u : H →L[ℂ] H) * a p * (u * star (u : H →L[ℂ] H)) * b p * u := by
            simp only [mul_assoc]
        _ = star (u : H →L[ℂ] H) * (a p * b p) * u := by
            rw [hu, mul_one, mul_assoc _ (a p : H →L[ℂ] H)],
    fun p hp => by rw [Pi.mul_apply, ha.2 p hp, zero_mul]⟩
  smul_mem' c {a} ha := ⟨fun p u => by
      change c • (a (τ.act p u) : H →L[ℂ] H) = star (u : H →L[ℂ] H) * (c • (a p : H →L[ℂ] H)) * u
      rw [ha.1, mul_smul_comm, smul_mul_assoc], fun p hp => by
      rw [Pi.smul_apply, ha.2 p hp, smul_zero]⟩
  star_mem' {a} ha := ⟨fun p u => by
      change star (a (τ.act p u) : H →L[ℂ] H) = star (u : H →L[ℂ] H) * star (a p : H →L[ℂ] H) * u
      rw [ha.1, star_mul, star_mul, star_star, mul_assoc], fun p hp => by
      rw [Pi.star_apply, ha.2 p hp, star_zero]⟩

/-- The algebra over `x` as a type. -/
def Fibre (x : X) : Type _ :=
  τ.fibreAlgebra x

instance (x : X) : NonUnitalRing (τ.Fibre x) :=
  inferInstanceAs (NonUnitalRing (τ.fibreAlgebra x))

instance (x : X) : Module ℂ (τ.Fibre x) :=
  inferInstanceAs (Module ℂ (τ.fibreAlgebra x))

instance (x : X) : StarRing (τ.Fibre x) :=
  inferInstanceAs (StarRing (τ.fibreAlgebra x))

variable {τ} {x : X}

/-- The values of an element of a fibre change with the frame as those of a section do. -/
theorem Fibre.apply_act (a : τ.Fibre x) (p : P) (u : unitary (H →L[ℂ] H)) :
    (a.1 (τ.act p u) : H →L[ℂ] H) = star (u : H →L[ℂ] H) * a.1 p * u :=
  a.2.1 p u

/-- An element of a fibre is determined by its value at one frame. -/
theorem Fibre.ext {a b : τ.Fibre x} {p : P} (hp : τ.proj p = x) (h : a.1 p = b.1 p) :
    a = b := by
  refine Subtype.ext (funext fun q => ?_)
  rcases eq_or_ne (τ.proj q) x with hq | hq
  · obtain ⟨u, rfl⟩ := τ.exists_act_eq p q (hp.trans hq.symm)
    exact Subtype.ext ((Fibre.apply_act a p u).trans
      ((congrArg (fun T : compactOperators H => star (u : H →L[ℂ] H) * (T : H →L[ℂ] H) * u) h).trans
        (Fibre.apply_act b p u).symm))
  · rw [a.2.2 q hq, b.2.2 q hq]

/-- Every compact operator is the value of an element of the fibre at a given frame. -/
theorem Fibre.exists_apply_eq {p : P} (hp : τ.proj p = x) (T : compactOperators H) :
    ∃ a : τ.Fibre x, a.1 p = T := by
  classical
  subst hp
  obtain ⟨a, ⟨ha, hau⟩, -⟩ := τ.existsUnique_fibre_function p T
  have hc : ∀ q, a q ∈ compactOperators H := fun q => by
    obtain ⟨u, hu⟩ := τ.exists_act_eq p q.1 q.2.symm
    have h := hau ⟨p, rfl⟩ u
    rw [ha] at h
    have hq : q = ⟨τ.act p u, (τ.proj_act p u).trans rfl⟩ := Subtype.ext hu.symm
    rw [hq, h]
    exact (T.2.clm_comp (star (u : H →L[ℂ] H))).comp_clm (u : H →L[ℂ] H)
  let f : P → compactOperators H := fun q => if h : τ.proj q = τ.proj p then ⟨a ⟨q, h⟩, hc _⟩ else 0
  have hf : ∀ q (h : τ.proj q = τ.proj p), f q = ⟨a ⟨q, h⟩, hc _⟩ := fun q h => dif_pos h
  have hf' : ∀ q, τ.proj q ≠ τ.proj p → f q = 0 := fun q h => dif_neg h
  refine ⟨⟨f, fun q u => ?_, hf'⟩, (hf p rfl).trans (Subtype.ext ha)⟩
  by_cases hq : τ.proj q = τ.proj p
  · rw [hf q hq, hf _ ((τ.proj_act q u).trans hq)]
    exact hau ⟨q, hq⟩ u
  · rw [hf' q hq, hf' _ fun h => hq ((τ.proj_act q u).symm.trans h)]
    change (0 : H →L[ℂ] H) = star (u : H →L[ℂ] H) * 0 * u
    rw [mul_zero, zero_mul]

/-- **The evaluation at a frame** is an isomorphism of the fibre with the algebra of compact
operators. -/
def evalFrame {p : P} (hp : τ.proj p = x) : τ.Fibre x ≃⋆ₐ[ℂ] compactOperators H where
  toFun a := a.1 p
  invFun T := (Fibre.exists_apply_eq hp T).choose
  left_inv _ := Fibre.ext hp (Fibre.exists_apply_eq hp _).choose_spec
  right_inv T := (Fibre.exists_apply_eq hp T).choose_spec
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

end KTheory.CompactOperatorBundle

end
