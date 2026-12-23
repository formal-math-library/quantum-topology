/-
The reflections of a regular polygon as Mathlib's dihedral quandle, and the quandle cocycle of
their shadow cochain.
-/
import Canon.Algebra.Quandle.Cocycle
import Canon.Bridge.Proofs.Montesinos.Small.Dihedral
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The reflections of a polygon and the dihedral quandle

Under conjugation the reflections of a regular `n`-gon form Mathlib's dihedral quandle.  For odd
`n` the shadow cochain of the reflections weighs a crossing by the colours of the regions and
strands beside it, and these weights are the values of a quandle `3`-cocycle.

## Main results

* `exists_hom_range_eq_reflections`: the reflections are the dihedral quandle.
* `isThreeCocycle_of_closed`: a closed invariant cochain of four points gives a `3`-cocycle.
* `exists_isThreeCocycle_weight`: the shadow cochain gives a `3`-cocycle, whose values are the
  weights of the crossings.
-/

namespace Published2.Links.Montesinos

open Quandles _root_.Montesinos.Dihedral
open DihedralGroup (sr)

/-- The class `Montesinos.Dihedral.reflections` of the reflections of the `n`-gon, with the
conjugation of the dihedral group, is Mathlib's dihedral quandle `Quandle.Dihedral n`, for every
`n`: numbering the reflections is an injective homomorphism of quandles onto the class. -/
theorem exists_hom_range_eq_reflections (n : ℕ) :
    ∃ φ : Quandle.Dihedral n →◃ Quandle.Conj (DihedralGroup n),
      Function.Injective φ ∧ Set.range φ = (reflections n).carrier := by
  refine ⟨⟨fun i : ZMod n => (sr i : DihedralGroup n), fun {i j : ZMod n} => ?_⟩,
    fun i j h => DihedralGroup.sr.inj h, rfl⟩
  show sr (2 * i - j) = sr i * sr j * (sr i)⁻¹
  rw [DihedralGroup.sr_mul_sr, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr]
  congr 1
  ring

/-- On a quandle, a closed cochain of four points that is invariant under the operation gives a
`3`-cocycle for every first point `q`. -/
theorem isThreeCocycle_of_closed {X A : Type*} [Quandle X] [AddCommGroup A]
    {f : X → X → X → X → A}
    (closed : ∀ a b c d e, f b c d e - f a c d e + f a b d e - f a b c e + f a b c d = 0)
    (invariant : ∀ x a b c d, f (x ◃ a) (x ◃ b) (x ◃ c) (x ◃ d) = f a b c d)
    (degenerate : ∀ a b u, f a b u u = 0) (q : X) :
    Quandle.IsThreeCocycle fun a b c => Multiplicative.ofAdd
      (f q a b c - f q (b ◃ a) b c - f q (c ◃ a) (c ◃ b) c + f q (c ◃ b ◃ a) (c ◃ b) c) := by
  refine ⟨fun a b => ⟨?_, ?_⟩, fun p x y z => ?_⟩
  · simp
  · simp [degenerate]
  · simp only [← ofAdd_add, ← Rack.self_distrib]
    congr 1
    have h₁ := closed q p x y z
    have h₂ := closed q (x ◃ p) x y z
    have h₃ := closed q (y ◃ p) (y ◃ x) y z
    have h₄ := closed q (y ◃ x ◃ p) (y ◃ x) y z
    have h₅ := closed q (z ◃ p) (z ◃ x) (z ◃ y) z
    have h₆ := closed q (z ◃ x ◃ p) (z ◃ x) (z ◃ y) z
    have h₇ := closed q (z ◃ y ◃ p) (z ◃ y ◃ x) (z ◃ y) z
    have h₈ := closed q (z ◃ y ◃ x ◃ p) (z ◃ y ◃ x) (z ◃ y) z
    have k₁ := invariant z p x y z
    have k₂ := invariant z (x ◃ p) x y z
    have k₃ := invariant z (y ◃ p) (y ◃ x) y z
    have k₄ := invariant z (y ◃ x ◃ p) (y ◃ x) y z
    rw [Quandle.fix] at k₁ k₂ k₃ k₄
    linear_combination (norm := abel) h₁ - h₂ - h₃ + h₄ - h₅ + h₆ + h₇ - h₈ + k₁ - k₂ - k₃ + k₄

attribute [local instance] mulAction

/-- For odd `n` a reflection of the `n`-gon turns the integers modulo `n` about its fixed point. -/
theorem smul_eq_of_mem_reflections {n : ℕ} (hn : Odd n) {m : DihedralGroup n}
    (hm : m ∈ (reflections n).carrier) (x : ZMod n) : m • x = 2 * fixedPoint m - x := by
  obtain ⟨i, rfl⟩ := hm
  rw [sr_smul, fixedPoint]
  linear_combination i * two_mul_half hn

/-- For odd `n` the shadow cochain `Montesinos.Dihedral.shadow` of the reflections of the `n`-gon
gives a quandle `3`-cocycle of `Quandle.Dihedral n` with values in `ℤ/n`.  In every colouring of a
diagram by reflections, the weight of a crossing is the value of this cocycle at the point of a
region there and the fixed points of the two strands beside it. -/
theorem exists_isThreeCocycle_weight {n : ℕ} [NeZero n] (hn : Odd n) (q : ZMod n) :
    ∃ θ : Quandle.Dihedral n → Quandle.Dihedral n → Quandle.Dihedral n → Multiplicative (ZMod n),
      Quandle.IsThreeCocycle θ ∧
      ∀ (D : Canon.UnorientedDiagram) (C : D.Colouring (reflections n))
        (R : Fin D.numCrossings × Fin 4 → DihedralGroup n), C.IsRegion R →
        ∀ j, Multiplicative.ofAdd ((shadow hn).weight q fun s => R (j, s)) =
          θ (R (j, 3) • (shadow hn).base) ((shadow hn).axisPoint (R (j, 3) * (R (j, 2))⁻¹))
            ((shadow hn).axisPoint (R (j, 0) * (R (j, 3))⁻¹)) := by
  have hcl : ∀ a b c d e : ZMod n, -cochain b c d e - -cochain a c d e + -cochain a b d e -
      -cochain a b c e + -cochain a b c d = 0 := fun a b c d e => by
    have h : cochain b c d e - cochain a c d e + cochain a b d e - cochain a b c e +
      cochain a b c d = 0 := (shadow hn).closed a b c d e
    linear_combination -h
  have hinv : ∀ x a b c d : ZMod n, -cochain (2 * x - a) (2 * x - b) (2 * x - c) (2 * x - d) =
      -cochain a b c d := fun x a b c d => by
    have h : cochain (sr (-(2 * x)) • a) (sr (-(2 * x)) • b) (sr (-(2 * x)) • c)
      (sr (-(2 * x)) • d) = cochain a b c d := (shadow hn).invariant (sr (-(2 * x))) a b c d
    simpa only [sr_smul, sub_neg_eq_add, neg_add_eq_sub, neg_inj] using h
  refine ⟨_, isThreeCocycle_of_closed (X := Quandle.Dihedral n)
    (f := fun a b c d => -cochain a b c d) hcl hinv
    (fun a b u => neg_eq_zero.2 (cochain_self_last hn a b u)) q, fun D C R hR j => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, R (j, 0) * (R (j, 3))⁻¹ = u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, R (j, 3) * (R (j, 2))⁻¹ = o := ⟨_, rfl⟩
  have hu' : u ∈ (reflections n).carrier := hu ▸ (hR.meridian C (j, 0)).2
  have ho' : o ∈ (reflections n).carrier := ho ▸ (hR.meridian C (j, 3)).2
  have h₀ : R (j, 0) = u * R (j, 3) := by rw [← hu, inv_mul_cancel_right]
  have h₂ : R (j, 2) = o * R (j, 3) := by
    rw [← (reflections n).inv_eq ho', ← ho, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have h₁ : R (j, 1) = u * R (j, 2) := by
    rw [← (reflections n).inv_eq hu', ← hu, ← Canon.ShadowCocycle.lower_meridian C hR j,
      mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have h₃ : R (j, 1) * (R (j, 0))⁻¹ = u * o * u⁻¹ := by
    rw [h₁, h₂, h₀]
    group
  have hs : ∀ x : ZMod n, u • x = 2 * fixedPoint u - x := smul_eq_of_mem_reflections hn hu'
  have hs' : ∀ x : ZMod n, o • x = 2 * fixedPoint o - x := smul_eq_of_mem_reflections hn ho'
  have hf : fixedPoint (u * o * u⁻¹) = 2 * fixedPoint u - fixedPoint o := by
    rw [← hs]
    exact (shadow hn).axisPoint_conj o ho' u
  rw [Canon.ShadowCocycle.weight, h₃, hu, ho, h₁, h₀, h₂]
  simp only [Canon.ShadowCocycle.corner, mul_smul]
  refine congrArg Multiplicative.ofAdd (?_ : cochain q _ (fixedPoint u) (fixedPoint o) -
    cochain q _ (fixedPoint u) (fixedPoint o) - cochain q _ (fixedPoint u) (fixedPoint _) +
      cochain q _ (fixedPoint u) (fixedPoint _) = _)
  rw [hf, hs, hs, hs', cochain_swap_last hn _ _ (fixedPoint o),
    cochain_swap_last hn _ _ (fixedPoint o), cochain_swap_last hn _ _ (_ - _),
    cochain_swap_last hn _ _ (_ - _)]
  rfl

end Published2.Links.Montesinos
