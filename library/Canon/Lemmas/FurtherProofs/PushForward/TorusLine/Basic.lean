/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Functorial
import Canon.Lemmas.KTheory.Spinors.GradedSymbol

/-!
# The line of degree one on the product of two circles

For a group that acts trivially on a compact space `X` the equivariant `K_0` of the functions on
`X` is a ring, with a pull-back along every map.  On the product of two circles there is the line
whose sections are the functions with `s(x + 1, y) = s(x, y)` and
`s(x, y + 1) = e^(2πix) s(x, y)`; its pull-backs give, for each integral matrix `B`, the line with
the theta functions of type `B` on a product of tori.

## Main definitions

* `KTheory.SpaceK`: the classes of a space with trivial action, with `pull`, `mul` and `one`.
* `KTheory.SpaceK.thetaClass`: the class of type `B`.
* `KTheory.SpaceK.IsTorusLine`: the class of the line of degree one.
-/

noncomputable section

open Matrix Topology
open scoped OnePoint

namespace KTheory

variable (G : Type*) [Group G] [TopologicalSpace G] {X Y : Type*} [TopologicalSpace X]
  [TopologicalSpace Y]

variable (X) in
/-- The equivariant `K_0` of a compact space on which the group acts trivially. -/
abbrev SpaceK : Type _ :=
  equivariantK0 (1 : G →* (C(X, ℂ) →ₐ[ℂ] C(X, ℂ)))

namespace SpaceK

variable {G}

/-- The pull-back along a map. -/
def pull (f : C(X, Y)) : SpaceK G Y →+ SpaceK G X :=
  equivariantK0.map (ContinuousMap.compRightAlgHom ℂ ℂ f) fun _ _ => rfl

omit [TopologicalSpace G] in
variable (G X) in
/-- Functions commute. -/
theorem isCommutingPair_id : IsCommutingPair (1 : G →* (C(X, ℂ) →ₐ[ℂ] C(X, ℂ))) 1 1
    (AlgHom.id ℂ _) (AlgHom.id ℂ _) :=
  ⟨fun a b => Commute.all a b, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The product of two classes. -/
def mul : SpaceK G X →+ SpaceK G X →+ SpaceK G X :=
  k0Product (isCommutingPair_id G X)

variable (G X) in
/-- The class of the trivial line. -/
def one : SpaceK G X :=
  idemClass 1 (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const 1 IsIdempotentElem.one
    intertwines_one

/-- The product of finitely many classes. -/
def prod : ∀ {n : ℕ}, (Fin n → SpaceK G X) → SpaceK G X
  | 0, _ => one G X
  | _ + 1, a => mul (a 0) (prod fun i => a i.succ)

/-- The class of an idempotent matrix of functions, with the trivial representation. -/
def ofIdem {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Matrix ι ι C(X, ℂ))
    (he : IsIdempotentElem e) : SpaceK G X :=
  idemClass 1 (1 : G →* Matrix ι ι ℂ) continuous_const e he fun g => by
    have h : ((1 : G →* Matrix ι ι ℂ) g).map (algebraMap ℂ C(X, ℂ)) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    rw [h, one_mul, mul_one]
    exact Matrix.ext fun _ _ => rfl

/-- Functions on the compactification of a space with trivial action are fixed. -/
theorem onePointAction_trivial (W : Type*) [TopologicalSpace W] (g : G)
    (F : C(OnePoint (WithTrivialAction G W), ℂ)) :
    onePointAction (WithTrivialAction G W) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g F =
      F := by
  refine ContinuousMap.ext fun z => ?_
  change F (onePointTranslation _ g⁻¹ z) = F z
  induction z using OnePoint.rec with
  | infty => rw [onePointTranslation_infty]
  | coe w => rw [onePointTranslation_coe]; rfl

/-- The pull-back along a map to the compactification of a space. -/
def pullCollapse {W : Type*} [TopologicalSpace W] (c : C(X, OnePoint (WithTrivialAction G W))) :
    equivariantK0 (onePointAction (WithTrivialAction G W) (1 : G →* (ℂ →ₐ[ℂ] ℂ))
      fun _ => continuous_id) →+ SpaceK G X :=
  equivariantK0.map (ContinuousMap.compRightAlgHom ℂ ℂ c) fun g F => by
    rw [onePointAction_trivial]
    rfl

/-- The torus `(S¹)ⁿ × (S¹)ⁿ`. -/
abbrev Torus (n : ℕ) : Type :=
  (Fin n → Circle) × (Fin n → Circle)

/-- The class `∏ ℓ(x_i, ∏ y_j ^ B_ij)` of an integral matrix. -/
def thetaClass (ℓ : SpaceK G (Circle × Circle)) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    SpaceK G (Torus n) :=
  prod fun i => pull ⟨fun p => (p.1 i, ∏ j, p.2 j ^ B i j), by fun_prop⟩ ℓ

/-- The class `ℓ` is that of **the line of degree one** on the product of two circles: the
line of functions with `s(x + 1, y) = s(x, y)` and `s(x, y + 1) = e^(2πix) s(x, y)`. -/
structure IsTorusLine (ℓ : SpaceK G (Circle × Circle)) : Prop where
  /-- Additive in the second variable, up to the trivial line. -/
  pull_mul_right :
    pull ⟨fun p : Circle × Circle × Circle => (p.1, p.2.1 * p.2.2), by fun_prop⟩ ℓ + one G _ =
      pull ⟨fun p => (p.1, p.2.1), by fun_prop⟩ ℓ + pull ⟨fun p => (p.1, p.2.2), by fun_prop⟩ ℓ
  /-- Multiplicative in the first variable. -/
  pull_mul_left :
    pull ⟨fun p : Circle × Circle × Circle => (p.1 * p.2.1, p.2.2), by fun_prop⟩ ℓ =
      mul (pull ⟨fun p => (p.1, p.2.2), by fun_prop⟩ ℓ)
        (pull ⟨fun p => (p.2.1, p.2.2), by fun_prop⟩ ℓ)
  /-- Trivial where the second variable is one. -/
  pull_one : pull ⟨fun p : Circle => (p, (1 : Circle)), by fun_prop⟩ ℓ = one G _
  /-- The class of every line with theta functions of type `B`. -/
  ofIdem_eq : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : Matrix κ κ C(Torus n, ℂ)) (he : IsIdempotentElem e)
    (s : (Fin n → ℝ) × (Fin n → ℝ) → κ → ℂ), Continuous s → (∀ p, s p ≠ 0) →
    (∀ p v, (e.map fun f => f (fun i => Circle.exp (2 * Real.pi * p.1 i),
        fun i => Circle.exp (2 * Real.pi * p.2 i))) *ᵥ v = v ↔ ∃ c : ℂ, v = c • s p) →
    (∀ p (a b : Fin n → ℤ), s (p.1 + (fun i => (a i : ℝ)), p.2 + fun i => (b i : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, ∑ j, (p.1 i * B i j * b j : ℝ)) • s p) →
    ofIdem e he = thetaClass ℓ B
  /-- Up to a sign it is one plus the Bott class of the squares around the unit. -/
  exists_eq_add_bott : ∃ σ : ℤˣ, ∀ (r : ℝ → ℝ), Continuous r → StrictMono r →
    (∀ t, |r t| < Real.pi) → ∀ c : C(Circle × Circle, OnePoint (WithTrivialAction G (Fin 2 → ℝ))),
    (∀ v : Fin 2 → ℝ, c (Circle.exp (r (v 0)), Circle.exp (r (v 1))) =
      (WithTrivialAction.mk v : WithTrivialAction G (Fin 2 → ℝ))) →
    (∀ z, (∀ v : Fin 2 → ℝ, z ≠ (Circle.exp (r (v 0)), Circle.exp (r (v 1)))) → c z = ∞) →
    ℓ = one G _ + (σ : ℤ) • pullCollapse c
      (bottClass (k := 1) G (W := Fin 2 → ℝ) (ContinuousLinearEquiv.refl ℝ _))

end SpaceK

end KTheory

end
