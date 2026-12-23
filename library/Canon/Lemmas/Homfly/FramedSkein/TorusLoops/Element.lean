/-
The element of the skein of the torus given by a loop of configurations.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Pattern

/-!
# Elements of the skein of the torus from loops

The bands of a loop of configurations give an element of the framed skein of the thickened torus,
which depends only on the class of the loop.

## Main definitions and results

* `Homfly.TorusLoop.element a z δ H`.
* `Homfly.TorusLoop.Homotopic.of_heights`: loops over the same angles with the same order of the
  heights at their meeting points are homotopic.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] (a z δ : R) {n n' : ℕ} {π : Equiv.Perm (Fin n)}
  {y h : Fin n → ℝ → ℝ}

/-- The element of the skein of the thickened torus of a loop. -/
def element (H : IsLoop π y h) :
    FramedSkein (thickenedOrientation Surface.torusOrientation) a z δ :=
  FramedSkein.mk _ a z δ _
    (isBandFamily H (exists_width H).choose_spec (existsUnique_sameCycle_cycleMin π))

variable {a z δ}

/-- A family of bands with the class of a loop gives its element. -/
theorem mk_eq_element (H : IsLoop π y h) {N : ℕ} {b : Fin N → ℝ × ℝ → (Circle × Circle) × ℝ}
    {hb : IsBandFamily Model b} (e : OrientedLinkClass.mk b hb = loopClass H) :
    FramedSkein.mk (thickenedOrientation Surface.torusOrientation) a z δ b hb =
      element a z δ H :=
  FramedSkein.mk_congr _ a z δ e

/-- Loops of one class give one element. -/
theorem element_congr {π' : Equiv.Perm (Fin n')} {y' h' : Fin n' → ℝ → ℝ} {H : IsLoop π y h}
    {H' : IsLoop π' y' h'} (e : loopClass H = loopClass H') :
    element a z δ H = element a z δ H' :=
  FramedSkein.mk_congr _ a z δ e

/-- A number which is no multiple of `2π` lies in a gap. -/
theorem sameGap_self {x : ℝ} (hx : Circle.exp x ≠ 1) : SameGap x x := by
  have hπ := Real.two_pi_pos
  have hne : 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ ≠ x := fun e => hx (by
    rw [← e, mul_comm, Circle.exp_int_mul_two_pi])
  have h1 := (le_div_iff₀ hπ).1 (Int.floor_le (x / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one (x / (2 * Real.pi)))
  have hlt : 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ < x := lt_of_le_of_ne (by linarith) hne
  exact ⟨_, ⟨hlt, by linarith⟩, ⟨hlt, by linarith⟩⟩

/-- Loops over the same angles whose heights are in the same order wherever two strands meet on
the circle, over one turn, are homotopic. -/
theorem Homotopic.of_heights {h' : Fin n → ℝ → ℝ} (H : IsLoop π y h) (H' : IsLoop π y h') {σ : ℝ}
    (horder : ∀ θ ∈ Ico σ (σ + 2 * Real.pi), ∀ k l, k ≠ l →
      Circle.exp (y k θ) = Circle.exp (y l θ) → h k θ < h l θ → h' k θ < h' l θ) :
    Homotopic π y h y h' := by
  have hall : ∀ θ k l, k ≠ l → Circle.exp (y k θ) = Circle.exp (y l θ) → h k θ < h l θ →
      h' k θ < h' l θ := by
    intro θ k l hne he hlt
    obtain ⟨q, θ₀, hθ₀, e⟩ := exists_int_mul_add_mem_Ico (θ - σ)
    have eθ : θ = θ₀ + σ + q * (2 * Real.pi) := by linarith
    rw [eθ, (add_turns H k _ q).1, (add_turns H l _ q).1] at he
    rw [eθ, (add_turns H k _ q).2, (add_turns H l _ q).2] at hlt
    rw [eθ, (add_turns H' k _ q).2, (add_turns H' l _ q).2]
    exact horder _ ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩ _ _ ((π ^ q).injective.ne hne) he hlt
  refine Homotopic.of_pattern H H'.contDiff_y H'.contDiff_h (fun k θ => by simp) H'.shift_h
    fun θ k l hne => ?_
  by_cases he : Circle.exp (y k θ) = Circle.exp (y l θ)
  · left
    rcases lt_trichotomy (h k θ) (h l θ) with e | e | e
    · exact mul_pos_of_neg_of_neg (sub_neg.2 e) (sub_neg.2 (hall θ k l hne he e))
    · exact absurd (H.inj θ k l he e) hne
    · exact mul_pos (sub_pos.2 e) (sub_pos.2 (hall θ l k hne.symm he.symm e))
  · exact Or.inr (sameGap_self fun e => he (by rw [Circle.exp_sub, div_eq_one] at e; exact e))

end Homfly.TorusLoop
