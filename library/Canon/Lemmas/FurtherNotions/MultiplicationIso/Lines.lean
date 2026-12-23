/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.TwistingLifts
import Canon.Lemmas.FurtherNotions.MultiplicationIso.Square

/-!
# The lines of an isomorphism over the multiplication

On a commutative group the frames over an element are moved by a representation, and the product of
the frames over `x` and `y` compares the tensor product of two of these representations with the one
over `x * y`, up to a character of the group: the line over `(x, y)`. The characters form a cocycle,
and another choice of frames and representations changes it by a coboundary.

## Main definitions

* `FurtherNotions.MultiplicationIso.HasLines`: the lines for some choice of frames and representations.

## Main results

* `FurtherNotions.MultiplicationIso.HasLines.iff`: all other lines of the same isomorphism.
-/

open KTheory

noncomputable section

namespace FurtherNotions.MultiplicationIso

variable {G H P : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}

/-- The isomorphism over the multiplication has the **lines** `k`: there are frames over all
elements of the group, moved by representations, for which the product of the frames over `x` and
`y` takes the tensor product of the representations to that over `x * y` times the character
`k x y`. -/
def HasLines (μ : MultiplicationIso τ) (k : G → G → G → UnitAddCircle) : Prop :=
  ∃ (p : G → P) (π : G → G →* unitary (H →L[ℂ] H)) (w : G → G → unitary (H →L[ℂ] H)),
    (∀ x, τ.proj (p x) = Conjugation.mk x) ∧ (∀ g x, g • p x = τ.act (p x) (π x g)) ∧
    (∀ x y, μ.frame (p x) (p y) = τ.act (p (x * y)) (w x y)) ∧
    ∀ x y g, (w x y : H →L[ℂ] H) * (μ.left (π x g) * μ.right (π y g)) =
      (AddCircle.toCircle (k x y g) : ℂ) • ((π (x * y) g : H →L[ℂ] H) * w x y)

/-- **The lines are determined up to coboundaries**: they change by a character for each element of
the group. -/
theorem HasLines.iff {μ : MultiplicationIso τ} {k : G → G → G → UnitAddCircle} (hk : HasLines μ k)
    (k' : G → G → G → UnitAddCircle) :
    HasLines μ k' ↔ ∃ c : G → G → UnitAddCircle, (∀ x g h, c x (g * h) = c x g + c x h) ∧
      ∀ x y g, k' x y g + (c x g + c y g) = k x y g + c (x * y) g := by
  obtain ⟨b, ρ, Ω, hb, hbg, hbf, hΩ⟩ := hk
  obtain ⟨T, hT, hTf, hTp, -⟩ := exists_square μ
  have hT' (a a' : UnitAddCircle) (v v' : unitary (H →L[ℂ] H)) :
      T (phase a * v, phase a' * v') = phase (a + a') * T (v, v') := by
    rw [← Prod.mk_mul_mk, map_mul, hTp]
  have h₁ (x y g) : Ω x y * T (ρ x g, ρ y g) = phase (k x y g) * (ρ (x * y) g * Ω x y) :=
    Subtype.ext ((congrArg _ (hT _ _)).trans
      ((hΩ x y g).trans (coe_phase_mul _ (ρ (x * y) g * Ω x y)).symm))
  constructor
  · rintro ⟨p, π, w, hp, hpg, hpf, hw⟩
    choose u hu using fun x => τ.exists_act_eq (b x) (p x) ((hb x).trans (hp x).symm)
    have hc (x g : G) : ∃ c, ρ x g * u x = phase c * (u x * π x g) := by
      refine τ.exists_phase_of_act_eq (p := b x) ?_
      rw [← τ.act_mul, ← hbg, ← τ.smul_act, hu, hpg, ← hu, τ.act_mul]
    choose c hc using hc
    refine ⟨c, fun x g h => ?_, fun x y g => ?_⟩
    · refine phase_mul_inj (u := u x * π x (g * h)) ?_
      calc phase (c x (g * h)) * (u x * π x (g * h)) = ρ x g * (ρ x h * u x) := by
            rw [← hc, map_mul, mul_assoc]
        _ = phase (c x h) * (ρ x g * u x * π x h) := by rw [hc, mul_phase_mul, mul_assoc]
        _ = phase (c x g + c x h) * (u x * π x (g * h)) := by
            rw [hc, add_comm, phase_add, map_mul]
            simp only [mul_assoc]
    · obtain ⟨e, he⟩ := τ.exists_phase_of_act_eq (p := b (x * y)) (u := Ω x y * T (u x, u y))
        (w := u (x * y) * w x y) (by
          rw [← τ.act_mul, ← hbf, ← hTf, hu, hu, hpf, ← hu (x * y), τ.act_mul])
      have h₂ : w x y * T (π x g, π y g) = phase (k' x y g) * (π (x * y) g * w x y) :=
        Subtype.ext ((congrArg _ (hT _ _)).trans
          ((hw x y g).trans (coe_phase_mul _ (π (x * y) g * w x y)).symm))
      refine phase_mul_inj (u := phase e * (u (x * y) * (π (x * y) g * w x y))) ?_
      calc phase (k' x y g + (c x g + c y g)) * (phase e * (u (x * y) * (π (x * y) g * w x y)))
          = phase (c x g + c y g) * (phase e * (u (x * y) * w x y) * T (π x g, π y g)) := by
            rw [mul_assoc (phase e), mul_assoc (u (x * y)), h₂, mul_phase_mul (u (x * y)),
              mul_phase_mul (phase e), add_comm, phase_add, mul_assoc]
        _ = Ω x y * T (ρ x g, ρ y g) * T (u x, u y) := by
            rw [← he, mul_assoc, mul_assoc, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk,
              hc, hc, hT', mul_phase_mul]
        _ = phase (k x y g + c (x * y) g) * (phase e * (u (x * y) * (π (x * y) g * w x y))) := by
            rw [h₁, mul_assoc, mul_assoc, he, mul_phase_mul (ρ (x * y) g),
              ← mul_assoc (ρ (x * y) g), hc, phase_add, mul_assoc, mul_assoc,
              mul_phase_mul (phase e), mul_assoc]
  · rintro ⟨c, hc, hkk⟩
    refine ⟨b, fun x => MonoidHom.mk' (fun g => phase (-c x g) * ρ x g) fun g h => ?_, Ω, hb,
      fun g x => ?_, hbf, fun x y g => ?_⟩
    · rw [hc, neg_add, phase_add, map_mul, mul_assoc, mul_assoc, mul_phase_mul (ρ x g)]
    · exact (hbg g x).trans (τ.act_phase_mul _ _ _).symm
    · have h : Ω x y * T (phase (-c x g) * ρ x g, phase (-c y g) * ρ y g) =
          phase (k' x y g) * (phase (-c (x * y) g) * ρ (x * y) g * Ω x y) := by
        rw [hT', mul_phase_mul, h₁, mul_assoc (phase _) (ρ _ _), ← mul_assoc, ← mul_assoc (phase _),
          ← phase_add, ← phase_add, eq_sub_of_add_eq (hkk x y g)]
        congr 2
        abel
      exact (congrArg (_ * ·) (hT _ _).symm).trans ((congrArg Subtype.val h).trans
        (coe_phase_mul _ _))

end FurtherNotions.MultiplicationIso
