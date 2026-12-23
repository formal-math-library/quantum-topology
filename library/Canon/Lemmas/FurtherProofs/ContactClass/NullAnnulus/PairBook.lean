/-
Open books with two more binding circles about a meridian of the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.PolarStrip
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Two more binding circles

Near a point of its binding an open book is the product of a half plane with the circle of angles.
Multiply the angle by that of a complex function on the half plane with one zero of either sign.
This gives another open book of the same manifold.  Its page is the old one without two points, and
its binding has two more circles.  Near them the pages are turned by rotations of the half plane.

## Main definitions

* `FurtherProofs.ContactClass.roundMap T j t₀ σ`: the coordinates about the binding.
* `FurtherProofs.ContactClass.pairFunction`: the complex function.
* `FurtherProofs.ContactClass.pairPoint`: the coordinate in which its angle is that of the plane.
* `FurtherProofs.ContactClass.IsPairBook T ρ H j t₀ σ T' ρ' H' e a b`: the new open book.
* `FurtherProofs.ContactClass.IsPairStrip T j t₀ σ T' ρ' a b r δ f`: a strip between the new
  circles.
* `FurtherProofs.ContactClass.IsRadialStrip T j t₀ σ T' ρ' ε δ f`: a strip from the binding to
  one of them.
-/

open Set Function FarFloer.Contact
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- The complex function with the zeros `-i` and `i`.  Its angle is that of
`(ζ + i) * (conj ζ + i)` near them and zero far from them. -/
def pairFunction (ζ : ℂ) : ℂ :=
  ⟨‖ζ‖ ^ 2 - 1, 2 * Real.smoothTransition (5 - ‖ζ‖ ^ 2 / 4) * ζ.re⟩

/-- The point `ζ` with `(ζ + i) / (ζ - i) = m`. -/
def pairPoint (m : ℂ) : ℂ := Complex.I * (m + 1) / (m - 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n n' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'}

/-- Coordinates about the point `L j t₀` of the binding: the coordinate `ζ` of the half plane, in
which the binding is the line `im ζ = -40`, in units of length `σ`, and the angle `θ`. -/
def roundMap (T : Knot.Tube L) (j : Fin n) (t₀ σ : ℝ) (ζ : ℂ) (θ : ℝ) : M :=
  T j (t₀ + σ * ζ.re, ((σ * (40 + ζ.im) : ℝ) : ℂ) * Complex.exp (θ * Complex.I))

variable [IsManifold (𝓡 3) ∞ M]

/-- The open book with the tubes `T'`, the angle `ρ'` and the page turn `H'` arises from that with
`T`, `ρ` and `H` by two more binding circles about the point `L j t₀` of the binding, in units of
length `σ`.  The old binding circles are `e`, the new ones `a` and `b`. -/
structure IsPairBook (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ)
    (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (j : Fin n) (t₀ σ : ℝ) (T' : Knot.Tube L') (ρ' : M → ℂ)
    (H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (e : Fin n → Fin n') (a b : Fin n') : Prop where
  isTurnedBook : IsTurnedBook o T' ρ' H'
  /-- The binding circles are the old ones and two more. -/
  injective : Injective e
  ne : a ≠ b
  range_eq : range e = {a, b}ᶜ
  /-- Near the old binding circles the tubes do not change. -/
  exists_tube_eq : ∃ r > 0, ∀ i t (w : ℂ), ‖w‖ ≤ r → T' (e i) (t, w) = T i (t, w)
  /-- The tube about the circle over `-i`. -/
  tube_left : ∃ κ : ℝ, 0 < κ ∧ ∀ t (w : ℂ), ‖w‖ ≤ 1 →
    T' a (t, w) = roundMap T j t₀ σ (pairPoint (κ * w * Complex.exp (-t * Complex.I))) t
  /-- The tube about the circle over `i`. -/
  tube_right : ∃ κ : ℝ, 0 < κ ∧ ∀ t (w : ℂ), ‖w‖ ≤ 1 →
    T' b (t, w) = roundMap T j t₀ σ (-pairPoint (κ * conj w * Complex.exp (-t * Complex.I))) (-t)
  /-- The angle in the coordinates about the binding. -/
  angle_ring : ∀ ζ θ, ‖ζ‖ < 36 → pairFunction ζ ≠ 0 → ρ' (roundMap T j t₀ σ ζ θ) =
    Complex.exp (θ * Complex.I) * pairFunction ζ / (‖pairFunction ζ‖ : ℂ)
  /-- Away from the two new circles nothing changes. -/
  angle_eq : ∀ x, (∀ ζ θ, ‖ζ‖ ≤ 5 → roundMap T j t₀ σ ζ θ ≠ x) → ρ' x = ρ x
  turn_eq : ∀ u x, (∀ ζ θ, ‖ζ‖ ≤ 5 → roundMap T j t₀ σ ζ θ ≠ x) → H' u x = H u x
  /-- Between the new circles the pages are turned by rotations. -/
  turn_ring : ∀ r ψ θ u : ℝ, 0 < r →
    (∀ y ∈ Icc (0 : ℝ) 1, ‖pairPoint (r * Complex.exp ((ψ + y * u : ℝ) * Complex.I))‖ ≤ 7 / 2) →
      H' u (roundMap T j t₀ σ (pairPoint (r * Complex.exp (ψ * Complex.I))) θ) =
        roundMap T j t₀ σ (pairPoint (r * Complex.exp ((ψ + u : ℝ) * Complex.I))) θ

/-- The strip `f` joins the new binding circle `b` to `a`, along the circles on which the angle of
`(ζ + i) / (ζ - i)` is constant. -/
structure IsPairStrip (T : Knot.Tube L) (j : Fin n) (t₀ σ : ℝ) (T' : Knot.Tube L') (ρ' : M → ℂ)
    (a b : Fin n') (r : ℝ → ℝ) (δ : ℝ) (f : ℝ × ℝ → M) : Prop where
  isStripSystem : IsStripSystem ρ' T' δ fun _ : Unit => f
  continuousOn : ContinuousOn r (Ioo 0 1)
  image_eq : r '' Ioo 0 1 = Ioi 0
  apply_zero : ∀ u ∈ Icc (-1 : ℝ) 1, f (0, u) = L' b (-(3 * π / 4 * u))
  apply_one : ∀ u ∈ Icc (-1 : ℝ) 1, f (1, u) = L' a (3 * π / 4 * u)
  apply_eq : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Icc (-1 : ℝ) 1, f (s, u) = roundMap T j t₀ σ
    (pairPoint (r s * Complex.exp ((π - 3 * π / 4 * u : ℝ) * Complex.I))) (3 * π / 4 * u)

/-- The strip `f` joins the new binding circle `a` to the old binding, near the shortest way.  It
crosses the annulus `10 ≤ ‖ζ‖ ≤ 20` along the radii. -/
structure IsRadialStrip (T : Knot.Tube L) (j : Fin n) (t₀ σ : ℝ) (T' : Knot.Tube L') (ρ' : M → ℂ)
    (ε δ : ℝ) (f : ℝ × ℝ → M) : Prop where
  pos : 0 < ε
  le_one : ε ≤ 1
  isStripSystem : IsStripSystem ρ' T' δ fun _ : Unit => f
  exists_eq : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∃ ζ θ, |ζ.re| ≤ 36 ∧ -40 ≤ ζ.im ∧ ζ.im ≤ 36 ∧
    f p = roundMap T j t₀ σ ζ θ ∧ (‖ζ‖ ≤ 4 → ∃ x ψ : ℝ, 0 ≤ x ∧ |ψ| ≤ π / 8 ∧
      ζ = pairPoint (x * Complex.exp (ψ * Complex.I)) ∧ θ = π - ψ)
  apply_eq : ∀ p : ℝ × ℝ, 1 / 3 ≤ p.1 → p.1 ≤ 2 / 3 →
    f p = polarStrip (fun z => roundMap T j t₀ σ (-10 * Complex.I * z) π) 0 3 ε p
  mem_of_eq : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ ζ : ℂ, 10 ≤ ‖ζ‖ → ‖ζ‖ ≤ 20 →
    f p = roundMap T j t₀ σ ζ π → p.1 ∈ Icc (1 / 3 : ℝ) (2 / 3)

end FurtherProofs.ContactClass
