/-
Cables of a framed knot are thin rings.
-/
import Canon.Lemmas.Links3.Knot.CableRing

/-!
# Cables of a framed knot as thin rings

The data `Jacobi.ThinRing.RingData` of a thin ring in the proofs are a closed curve, a number of
laps and a displacement that keeps the laps apart.  The official `(p, q)`-cables of a framed knot
are the thin rings whose displacement is the vector of the framing, turned `q` times about the knot
while the `p` laps are run through; for `p < 0` the laps are those of the knot run through in the
opposite direction.  The proofs allow other displacements as well.

## Main result

* `Published3.Links.CableRing.isFramedCable_iff`: the official cables are the curves of the thin
  ring `Published3.Links.CableRing.cableRing`.
-/

open Jacobi.ThinRing Set
open scoped Manifold

namespace Published3.Links.CableRing

variable (K : Knot.FramedLink Space 1) {p q : ℤ} (hp : p ≠ 0) (hpq : IsCoprime p q)

/-- **Cables are thin rings.**  A knot is officially the `(p, q)`-cable of a framed knot exactly
when it is the curve of the thin ring of `p` and `q` at a distance up to which all these curves are
knots. -/
theorem isFramedCable_iff {C : Knot.Link 𝓘(ℝ, Space) Space 1} :
    IsFramedCable K p q C ↔ ∃ ε > 0, C 0 = ringCurve (cableRing K hp hpq) ε ∧
      ∀ δ ∈ Ioc 0 ε, ∃ C' : Knot.Link 𝓘(ℝ, Space) Space 1,
        C' 0 = ringCurve (cableRing K hp hpq) δ := by
  constructor
  · rintro ⟨-, -, ε, F, hε, rfl, h⟩
    have h' (δ : ℝ) (hδ : δ ∈ Ioc 0 ε) : F δ 0 = ringCurve (cableRing K hp hpq) δ :=
      funext fun θ => (h δ hδ θ).trans (ringCurve_cableRing K hp hpq δ θ).symm
    exact ⟨ε, hε, h' ε ⟨hε, le_rfl⟩, fun δ hδ => ⟨F δ, h' δ hδ⟩⟩
  · rintro ⟨ε, hε, hC, h⟩
    have : Nonempty (Knot.Link 𝓘(ℝ, Space) Space 1) := ⟨C⟩
    choose! F hF using h
    refine ⟨hp, hpq, ε, Function.update F ε C, hε, Function.update_self .., fun δ hδ θ => ?_⟩
    rw [← ringCurve_cableRing K hp hpq]
    obtain rfl | hne := eq_or_ne δ ε
    · rw [Function.update_self, hC]
    · rw [Function.update_of_ne hne, hF δ hδ]

end Published3.Links.CableRing
