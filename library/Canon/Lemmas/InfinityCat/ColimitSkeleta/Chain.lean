import Canon.AlgebraicTopology.Quasicategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Limits of infinite chains of spans

An infinite chain `V 0 ← Y 0 → V 1 ← Y 1 → V 2 ← ⋯` of simplicial sets has a limit.  A map from
it to the limit of a second chain is a trivial fibration if the first leg is one and each link is
one relative to the leg before it.

## Main results

* `SSet.exists_chainLimit`: the limit.
* `SSet.trivialFibrations_chainMap`: maps out of it.
-/

universe u

open CategoryTheory Limits

namespace SSet

variable {Y V : ℕ → SSet.{u}} (s : ∀ n, Y n ⟶ V n) (t : ∀ n, Y n ⟶ V (n + 1))

/-- A chain of spans has a limit. -/
theorem exists_chainLimit :
    ∃ (U : SSet.{u}) (π : ∀ n, U ⟶ Y n), (∀ n, π (n + 1) ≫ s (n + 1) = π n ≫ t n) ∧
      (∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ Y n), (∀ n, y (n + 1) ≫ s (n + 1) = y n ≫ t n) →
        ∃ f : Z ⟶ U, ∀ n, f ≫ π n = y n) ∧
      ∀ {Z : SSet.{u}} (f g : Z ⟶ U), (∀ n, f ≫ π n = g ≫ π n) → f = g := by
  let a : ∏ᶜ Y ⟶ ∏ᶜ fun n => V (n + 1) := Pi.lift fun n => Pi.π Y (n + 1) ≫ s (n + 1)
  let b : ∏ᶜ Y ⟶ ∏ᶜ fun n => V (n + 1) := Pi.lift fun n => Pi.π Y n ≫ t n
  refine ⟨equalizer a b, fun n => equalizer.ι a b ≫ Pi.π Y n, fun n => ?_, ?_, ?_⟩
  · simpa [a, b] using congrArg (· ≫ Pi.π (fun n => V (n + 1)) n) (equalizer.condition a b)
  · intro Z y hy
    refine ⟨equalizer.lift (Pi.lift y) (Pi.hom_ext _ _ fun n => by simp [a, b, hy n]),
      fun n => by simp⟩
  · intro Z f g h
    exact equalizer.hom_ext (Pi.hom_ext _ _ fun n => by simpa using h n)

variable {s t}

/-- A map from the limit of a chain of spans to that of a second chain is a trivial fibration if
the first leg and the relative links are. -/
theorem trivialFibrations_chainMap {U W : SSet.{u}} {π : ∀ n, U ⟶ Y n}
    (hU : ∀ n, π (n + 1) ≫ s (n + 1) = π n ≫ t n)
    (glue : ∀ {Z : SSet.{u}} (y : ∀ n, Z ⟶ Y n), (∀ n, y (n + 1) ≫ s (n + 1) = y n ≫ t n) →
      ∃ f : Z ⟶ U, ∀ n, f ≫ π n = y n)
    (ext : ∀ {Z : SSet.{u}} (f g : Z ⟶ U), (∀ n, f ≫ π n = g ≫ π n) → f = g)
    {B X : ℕ → SSet.{u}} {φ : ∀ n, V n ⟶ B n} {a : ∀ n, X n ⟶ B n}
    {b : ∀ n, X n ⟶ B (n + 1)} {ψ : ∀ n, Y n ⟶ X n} (hs : ∀ n, s n ≫ φ n = ψ n ≫ a n)
    (ht : ∀ n, t n ≫ φ (n + 1) = ψ n ≫ b n) (hφ : trivialFibrations (φ 0))
    (hlink : ∀ n, trivialFibrations (pullback.lift (s n) (ψ n) (hs n)))
    {ω : ∀ n, W ⟶ X n} (hW : ∀ n, ω (n + 1) ≫ a (n + 1) = ω n ≫ b n)
    (extW : ∀ {Z : SSet.{u}} (f g : Z ⟶ W), (∀ n, f ≫ ω n = g ≫ ω n) → f = g)
    {Φ : U ⟶ W} (hΦ : ∀ n, Φ ≫ ω n = π n ≫ ψ n) : trivialFibrations Φ := by
  intro A Z j hj
  refine ⟨fun {x w} sq => ?_⟩
  let P : ∀ n, (Z ⟶ V n) → Prop :=
    fun n u => j ≫ u = x ≫ π n ≫ s n ∧ u ≫ φ n = w ≫ ω n ≫ a n
  let Q : ∀ n, (Z ⟶ Y n) → Prop :=
    fun n y => j ≫ y = x ≫ π n ∧ y ≫ ψ n = w ≫ ω n
  have step : ∀ n (u : Z ⟶ V n), P n u →
      ∃ y : Z ⟶ Y n, y ≫ s n = u ∧ Q n y ∧ P (n + 1) (y ≫ t n) := fun n u hu => by
    have := hlink n j hj
    have sq' : CommSq (x ≫ π n) j (pullback.lift (s n) (ψ n) (hs n))
        (pullback.lift u (w ≫ ω n) (by rw [hu.2, Category.assoc])) := ⟨by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        exact hu.1.symm
      · simp only [Category.assoc, pullback.lift_snd]
        rw [← hΦ n, reassoc_of% sq.w]⟩
    have e₁ := congrArg (· ≫ pullback.fst _ _) sq'.fac_right
    simp only [Category.assoc, pullback.lift_fst] at e₁
    have e₂ := congrArg (· ≫ pullback.snd _ _) sq'.fac_right
    simp only [Category.assoc, pullback.lift_snd] at e₂
    refine ⟨sq'.lift, e₁, ⟨sq'.fac_left, e₂⟩, ?_, ?_⟩
    · rw [← Category.assoc, sq'.fac_left, Category.assoc, hU]
    · rw [Category.assoc, ht, ← Category.assoc, e₂, Category.assoc, hW]
  have h₀ : ∃ u, P 0 u := by
    have := hφ j hj
    have sq' : CommSq (x ≫ π 0 ≫ s 0) j (φ 0) (w ≫ ω 0 ≫ a 0) := ⟨by
      simp only [Category.assoc, hs]
      rw [← reassoc_of% (hΦ 0), reassoc_of% sq.w]⟩
    exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  choose next hnext using step
  let u : ∀ n, {u : Z ⟶ V n // P n u} := fun n =>
    Nat.rec ⟨h₀.choose, h₀.choose_spec⟩
      (fun n u => ⟨next n u.1 u.2 ≫ t n, (hnext n u.1 u.2).2.2⟩) n
  obtain ⟨f, hf⟩ := glue (fun n => next n (u n).1 (u n).2)
    fun n => (hnext (n + 1) _ (u (n + 1)).2).1
  refine ⟨⟨⟨f, ext _ _ fun n => ?_, extW _ _ fun n => ?_⟩⟩⟩
  · rw [Category.assoc, hf]
    exact (hnext n _ (u n).2).2.1.1
  · rw [Category.assoc, hΦ, ← Category.assoc, hf]
    exact (hnext n _ (u n).2).2.1.2

end SSet
