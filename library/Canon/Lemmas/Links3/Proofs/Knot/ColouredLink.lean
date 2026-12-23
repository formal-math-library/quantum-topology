import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.BypassCode
import Canon.Published3.Knot.ColouredLink

/-!
# Links coloured by the points of space

Some proofs colour a link of `ℝ³` of period one by a function on the points of space that is
constant on each component. This is a coloured link: the colour of a component is the value at its
points.

## Main results

* `Published3.Links.ColouredLink.isColouredBy_iff`: a function on space colours a link if and only
  if its values are the colours of a coloured link, which is then unique.
* `Published3.Links.ColouredLink.exists_isColouredBy`: every coloured link is given by such a
  function.
-/

open scoped Manifold
open Knot

namespace Published3.Links.ColouredLink

variable {n : ℕ} {κ : Type}

/-- A function on space is constant on each component of a link if and only if there is a coloured
link of which its values are the colours. This coloured link is unique. -/
theorem isColouredBy_iff (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents)
    (χ : EuclideanSpace ℝ (Fin 3) → κ) :
    M.IsColouredBy χ ↔ ∃! K : Published3.ColouredLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n κ,
      K.link = Link.ofPeriodOne M e ∧ ∀ i t, χ (K.link i t) = K.colour i := by
  constructor
  · refine fun h => ⟨⟨Link.ofPeriodOne M e, fun i => χ (M.curve (e i) 0)⟩,
      ⟨rfl, fun i t => h (e i) _⟩, ?_⟩
    rintro ⟨_, c⟩ ⟨rfl, hc⟩
    refine congrArg (Published3.ColouredLink.mk _) (funext fun i => (hc i 0).symm.trans ?_)
    rw [Link.ofPeriodOne_apply, mul_zero]
  · rintro ⟨⟨_, c⟩, ⟨rfl, hc⟩, -⟩ i t
    have h : ∀ s, χ (M.curve i s) = c (e.symm i) := fun s => by
      have h := hc (e.symm i) (2 * Real.pi * s)
      rwa [Link.ofPeriodOne_apply, e.apply_symm_apply,
        inv_mul_cancel_left₀ Real.two_pi_pos.ne'] at h
    rw [h, h]

/-- Every coloured link is coloured by a function on space. -/
theorem exists_isColouredBy [Nonempty κ]
    (K : Published3.ColouredLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n κ) :
    ∃ χ : EuclideanSpace ℝ (Fin 3) → κ,
      K.link.toPeriodOne.IsColouredBy χ ∧ ∀ i t, χ (K.link i t) = K.colour i := by
  classical
  have h : ∃ χ : EuclideanSpace ℝ (Fin 3) → κ, ∀ i t, χ (K.link i t) = K.colour i := by
    refine ⟨fun x => if h : ∃ i t, K.link i t = x then K.colour h.choose else
      Classical.arbitrary κ, fun i t => ?_⟩
    have h : ∃ j s, K.link j s = K.link i t := ⟨i, t, rfl⟩
    obtain ⟨s, hs⟩ := h.choose_spec
    exact (dif_pos h).trans (congrArg K.colour (K.link.injective hs).1)
  obtain ⟨χ, hχ⟩ := h
  exact ⟨χ, fun i t => (hχ i _).trans (hχ i _).symm, hχ⟩

end Published3.Links.ColouredLink
