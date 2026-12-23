import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Knot.AffineFamily

/-!
# The unlink of period one and the trivial link

`Canon.Link.unlink n` is a row of `n` unit circles of a plane with centres three apart, each of
period one; the official `Knot.trivialLink n` is a row of `n` circles of diameter one half with
centres one apart, each of period `2π`. After the change of parameter the two are isotopic, with the
numbers and the directions of the components, so the links isotopic to one are the links isotopic to
the other.

## Main results

* `Published2.Links.TrivialLink.ofPeriodOne_unlink_isotopicB`: the two models are isotopic.
* `Published2.Links.TrivialLink.isIsotopic_unlink_iff`,
  `Published2.Links.TrivialLink.isIsotopicUnoriented_unlink_iff`: a link is isotopic to one of them
  exactly when it is isotopic to the other.
-/

open scoped Manifold

namespace Published2.Links.TrivialLink

variable {n : ℕ}

/-- The unlink of period one, read in period `2π`, is isotopic to the trivial link: its `i`-th
circle is carried to the `i`-th circle, with its direction. -/
theorem ofPeriodOne_unlink_isotopicB (n : ℕ) :
    (Knot.Link.ofPeriodOne (Canon.Link.unlink n) (Equiv.refl (Fin n))).IsotopicB
      (Knot.trivialLink n) := by
  have h : Knot.Link.ofPeriodOne (Canon.Link.unlink n) (Equiv.refl (Fin n)) = Knot.unlink n := by
    refine Knot.Link.ext fun i t => ?_
    have ht : 2 * Real.pi * ((2 * Real.pi)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
    change Canon.Link.unitCircleAt (i : ℕ) ((2 * Real.pi)⁻¹ * t) = Knot.unlinkCurve i t
    rw [Canon.Link.unitCircleAt, ht, Knot.unlinkCurve]
  exact h ▸ Knot.unlink_isotopic_trivialLink n

/-- A numbered link that becomes isotopic to the trivial link when its components are renumbered and
some of them are reversed is isotopic to it as it stands. -/
theorem unorientedEquivalent_trivialLink_iff
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    L.UnorientedEquivalent (Knot.trivialLink n) ↔ L.IsotopicB (Knot.trivialLink n) := by
  refine ⟨fun h => ?_, fun h => h.equivalent.unorientedEquivalent⟩
  obtain ⟨σ, ε, h⟩ := (h.trans
    (Knot.unlink_isotopic_trivialLink n).equivalent.unorientedEquivalent.symm).symm
  have h₁ : ((Knot.unlink n).reindex σ).IsotopicB (Knot.unlink n) :=
    Knot.Link.isotopic_of_xyCircle _ _ (fun i => 3 * ((σ i : ℕ) : ℝ)) (fun i => 3 * (i : ℝ))
      (fun _ _ => rfl) fun _ _ => rfl
  have h₂ : (((Knot.unlink n).reindex σ).reorient ε).IsotopicB ((Knot.unlink n).reindex σ) :=
    Knot.Link.reorient_isotopic_of_xyCircle _ (fun i => 3 * ((σ i : ℕ) : ℝ)) (fun _ _ => rfl) ε
  exact h.symm.trans (h₂.trans (h₁.trans (Knot.unlink_isotopic_trivialLink n)))

/-- A link is isotopic, up to the directions of its components, to the unlink of period one exactly
when it is isotopic to the trivial link. -/
theorem isIsotopicUnoriented_unlink_iff
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toPeriodOne.IsIsotopicUnoriented (Canon.Link.unlink n) ↔
      L.IsotopicB (Knot.trivialLink n) :=
  Knot.Link.isUnlink_toPeriodOne_iff.trans unorientedEquivalent_trivialLink_iff

/-- A link is isotopic to the unlink of period one exactly when it is isotopic to the trivial
link. -/
theorem isIsotopic_unlink_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} :
    L.toPeriodOne.IsIsotopic (Canon.Link.unlink n) ↔ L.IsotopicB (Knot.trivialLink n) := by
  refine ⟨fun h => isIsotopicUnoriented_unlink_iff.1 h.isIsotopicUnoriented, fun h => ?_⟩
  rw [← Knot.Link.toPeriodOne_unlink]
  exact Knot.Link.isIsotopic_toPeriodOne (h.trans (Knot.trivialLink_isotopic_unlink n))

end Published2.Links.TrivialLink
