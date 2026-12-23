/-
The signs of isolated rectangles.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.BorderSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Regular

/-!
# Isolated rectangles

A regular rectangle of index `-1` has a bijective linearisation in the height and the section, so
the height column alone frames, and its sign is the same at all readings.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleOrientation.rigidRectangleSign_eq`: the sign at any
  reading.
* `FloerTheory.RectangleSigns.IsRectangleOrientation.rigidRectangleSign_eq_one_or`: it is one or
  minus one.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {o : RectangleSignFunction S d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- An isolated rectangle has one sign. -/
theorem IsRectangleOrientation.hasRigidRectangleSign_unique
    (ho : IsRectangleOrientation a b c e J M o) (hq : q ∈ M) {ε ε' : ℤ}
    (h₁ : HasRigidRectangleSign a b c e J o q ε) (h₂ : HasRigidRectangleSign a b c e J o q ε') :
    ε = ε' := by
  obtain ⟨h, hh, Φ, Ψ, δ, ξ, hr, hf, rfl⟩ := h₁
  obtain ⟨h', hh', Φ', Ψ', δ', ξ', hr', hf', rfl⟩ := h₂
  exact (ho.height_eq q hq h h' hh hh' Φ Φ' Ψ Ψ' δ δ' ξ ξ' hr hr' hf hf').symm

/-- **The sign at any reading.** -/
theorem IsRectangleOrientation.rigidRectangleSign_eq (ho : IsRectangleOrientation a b c e J M o)
    (hq : q ∈ M) {h : ℝ} {hh : 1 / 5 ≤ h}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {δ : ℝ} {ξ : RectangleW d hh}
    (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ)
    (hb : Function.Bijective (heightLinearization J hh Φ δ ξ)) :
    rigidRectangleSign a b c e J o q =
        o h hh Φ δ ξ (heightBorder (heightLinearization J hh Φ δ ξ)) ∧
      HasRigidRectangleSign a b c e J o q (rigidRectangleSign a b c e J o q) := by
  have h1 : HasRigidRectangleSign a b c e J o q
      (o h hh Φ δ ξ (heightBorder (heightLinearization J hh Φ δ ξ))) :=
    ⟨h, hh, Φ, Ψ, δ, ξ, hr, (isFraming_heightBorder_iff _).2 hb, rfl⟩
  have h2 : ∃ ε, HasRigidRectangleSign a b c e J o q ε := ⟨_, h1⟩
  have h3 : HasRigidRectangleSign a b c e J o q (rigidRectangleSign a b c e J o q) := by
    rw [rigidRectangleSign, dif_pos h2]
    exact h2.choose_spec
  exact ⟨ho.hasRigidRectangleSign_unique hq h3 h1, h3⟩

/-- A regular rectangle of index `-1` has a reading with bijective linearisation. -/
theorem exists_reading_bijective {x y z v : SymmetricProductSpace S d}
    {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v}
    (hμ : Polygon.IsRectangleClassIndex a b c e R (-1)) (hq : q ∈ rectangleModuli J R)
    (hreg : IsRegularRectangle a b c e 4 J q) :
    ∃ (h : ℝ) (hh : 1 / 5 ≤ h) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (δ : ℝ) (ξ : RectangleW d hh),
      IsRectangleReading a b c e J q hh Φ Ψ δ ξ ∧
        Function.Bijective (heightLinearization J hh Φ δ ξ) := by
  obtain ⟨h, hh, Φ, Ψ, δ, ξ, hr, hsurj, hfin, hdim, -⟩ := exists_reading_of_regular hμ hq hreg
  have h0 : Module.finrank ℝ (heightLinearization J hh Φ δ ξ).ker = 0 := by
    simpa using hdim
  exact ⟨h, hh, Φ, Ψ, δ, ξ, hr, LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h0), hsurj⟩

/-- **An isolated regular rectangle has the sign one or minus one.** -/
theorem IsRectangleOrientation.rigidRectangleSign_eq_one_or
    (ho : IsRectangleOrientation a b c e J M o) {x y z v : SymmetricProductSpace S d}
    {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v}
    (hμ : Polygon.IsRectangleClassIndex a b c e R (-1)) (hqM : q ∈ M)
    (hq : q ∈ rectangleModuli J R) (hreg : IsRegularRectangle a b c e 4 J q) :
    rigidRectangleSign a b c e J o q = 1 ∨ rigidRectangleSign a b c e J o q = -1 := by
  obtain ⟨h, hh, Φ, Ψ, δ, ξ, hr, hb⟩ := exists_reading_bijective hμ hq hreg
  rw [(ho.rigidRectangleSign_eq hqM hr hb).1]
  exact ho.eq_one_or q hqM h hh Φ Ψ δ ξ _ hr ((isFraming_heightBorder_iff _).2 hb)

end FloerTheory.RectangleSigns

end
