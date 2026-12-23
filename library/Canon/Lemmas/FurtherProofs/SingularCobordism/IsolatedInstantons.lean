/-
Isolated instantons over a cobordism of links are the points of regular moduli spaces of dimension
zero.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevInstantons
import Canon.Lemmas.FurtherProofs.SingularSigns.IndexZero

/-!
# Isolated instantons over a cobordism

A moduli space of instantons over a cobordism of links is regular if the linearised operator with
gauge fixing is onto at every solution, and then its dimension at a solution is the index of this
operator.  Its points of dimension zero are the gauge classes of the solutions of
`SingularInstanton.IsIsolatedInstanton`.

## Main results

* `SingularInstanton.CobordismData.isIsolatedInstanton_iff`: isolated solutions are regular ones of
  index zero.
* `SingularInstanton.CobordismData.image_isIsolatedInstanton`: their classes among those of the
  solutions of class `L²_k`.
* `SingularInstanton.CobordismData.moduliSpace_zero`: the moduli space of dimension zero.
-/

open scoped Quaternion
open Metric (sphere)

noncomputable section

namespace SingularInstanton.CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} {k : ℕ} {A : PairPath}

variable (c : CobordismData S a₁ a₀)
  (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
  (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
  (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
include hs₁ hs₀ ha₁ ha₀

section Critical

variable (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
include hβ₁ hβ₀

/-- **Isolated solutions** over a cobordism are the solutions at which the linearised operator with
gauge fixing is onto and has the index zero. -/
theorem isIsolatedInstanton_iff
    (hA : IsOrbifoldForm S c.complement c.metric c.model (A - c.model)) :
    IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A ↔
      c.IsInstanton β₁ β₀ A ∧ IsRegularAt c.complement c.metric c.perturbation A ∧
        HasIndex c.complement c.metric c.perturbation A 0 :=
  ⟨fun h => ⟨⟨hA, h.1⟩, h.2.surjOn, .of_bijOn h.2⟩, fun h =>
    c.isIsolatedInstanton_of_hasIndex hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀ h.1 h.2.1 h.2.2⟩

/-- **The classes of isolated solutions** are, for `k ≥ 3`, the gauge classes of those solutions of
class `L²_k` at which the linearised operator with gauge fixing is onto and has the index zero. -/
theorem image_isIsolatedInstanton (hk : 3 ≤ k) :
    sobolevGaugeOrbit c.complement ''
        {A | IsOrbifoldForm S c.complement c.metric c.model (A - c.model) ∧
          IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A} =
      {O ∈ sobolevGaugeOrbit c.complement '' c.sobolevSolutions β₁ β₀ k |
        ∃ A ∈ O, c.IsInstanton β₁ β₀ A ∧ IsRegularAt c.complement c.metric c.perturbation A ∧
          HasIndex c.complement c.metric c.perturbation A 0} := by
  have h {A A' : PairPath} := sobolevGaugeOrbit_eq_iff (A := A) (A' := A') c.isOpen_complement
    fun _ _ hx => hx.1
  rw [(c.image_sobolevSolutions hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀ hk).1]
  ext O
  constructor
  · rintro ⟨A, ⟨hA, hA'⟩, rfl⟩
    obtain ⟨h1, h2⟩ := (c.isIsolatedInstanton_iff hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀ hA).1 hA'
    exact ⟨⟨A, h1, rfl⟩, A, h.1 rfl, h1, h2⟩
  · rintro ⟨⟨A, -, rfl⟩, A', hA', h1, h2⟩
    exact ⟨A', ⟨h1.1, (c.isIsolatedInstanton_iff hs₁ hs₀ ha₁ ha₀ hβ₁ hβ₀ h1.1).2 ⟨h1, h2⟩⟩,
      (h.2 hA').symm⟩

end Critical

/-- **The zero-dimensional moduli space** of a cobordism with regular data consists of the gauge
classes of the isolated solutions. -/
theorem moduliSpace_zero (hc : c.IsTransverse) :
    c.moduliSpace β₁ β₀ 0 = {O | ∃ B₁ ∈ a₁.gaugeClass β₁, ∃ B₀ ∈ a₀.gaugeClass β₀, ∃ A,
      O = cobordismGaugeOrbit c.complement A ∧
        IsOrbifoldForm S c.complement c.metric c.model (A - c.model) ∧
          IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ B₁ B₀ A} := by
  ext O
  constructor
  · rintro ⟨B₁, h₁, B₀, h₀, A, rfl, hA, hi⟩
    exact ⟨B₁, h₁, B₀, h₀, A, rfl, hA.1, (c.isIsolatedInstanton_iff hs₁ hs₀ ha₁ ha₀ h₁.2.1 h₀.2.1
      hA.1).2 ⟨hA, hc B₁ h₁.2.1 B₀ h₀.2.1 A hA, hi⟩⟩
  · rintro ⟨B₁, h₁, B₀, h₀, A, rfl, hA, h⟩
    exact ⟨B₁, h₁, B₀, h₀, A, rfl, ⟨hA, h.1⟩, .of_bijOn h.2⟩

end SingularInstanton.CobordismData
