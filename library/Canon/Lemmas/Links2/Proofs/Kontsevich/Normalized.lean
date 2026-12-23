import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Lemmas.Kontsevich.RationalReduction
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Unframed
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Invariance.Relation

/-!
# The normalised Kontsevich integral

The proof of the invariance of the Kontsevich integral speaks of the normalised integrals of a
family of closed curves of period one, a set of series. It is empty unless the curves are those of a
Morse link, and for a Morse link it has one element, the official `Kontsevich.normalizedIntegral` of
the link.

## Main results

* `Published2.Links.Kontsevich.isMorseCurves_iff`
* `Published2.Links.Kontsevich.mem_normalizedIntegrals_iff`
* `Published2.Links.Kontsevich.normalizedIntegrals_eq_singleton`
-/

noncomputable section

open scoped Manifold
open Real
open Canon.FiniteType (Skeleton ChordSpace UnframedCircleSeries)
open ChordDiagram (Completed)

namespace Published2.Links.Kontsevich

variable {n : ℕ}

/-- A family of curves is a family of Morse curves exactly when it consists of the components of an
official Morse link, run through with period one. -/
theorem isMorseCurves_iff {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.Kontsevich.IsMorseCurves γ ↔
      ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsMorse ∧ γ = fun i s ↦ L i (2 * π * s) := by
  constructor
  · intro h
    have hγ : γ = fun i s ↦ Knot.Link.ofPeriodOne h.toIsLinkCurves.toLink (Equiv.refl (Fin n)) i
        (2 * π * s) := funext fun i ↦ funext fun s ↦ by
      change γ i s = γ i ((2 * π)⁻¹ * (2 * π * s))
      rw [inv_mul_cancel_left₀ (by positivity)]
    refine ⟨_, (Knot.Link.isMorse_toPeriodOne_iff _).1 fun i ↦ ?_, hγ⟩
    have h' := h.morse i
    rw [hγ] at h'
    exact h'
  · rintro ⟨L, hL, rfl⟩
    exact Canon.Kontsevich.isMorseCurves_curve ((Knot.Link.isMorse_toPeriodOne_iff L).2 hL)

variable (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The correction of a series by the powers of exponent `c / 2 - 1` of a series `h` on the circle
is the connected sum, along each circle, with these powers. -/
theorem ofUnframedTerms_curveCorrection (h : UnframedCircleSeries ℂ)
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles n) m) :
    Completed.ofUnframedTerms (Canon.Kontsevich.curveCorrection (fun i s ↦ L i (2 * π * s)) h Y) =
      (List.finRange n).foldr
        (fun i x ↦ Completed.connectedSum i
          (Completed.ofCircleSeries h ^ (_root_.Kontsevich.finalIntegral.numMaxima L i - 1)) x)
        (Completed.ofUnframedTerms Y) := by
  refine (Completed.ofUnframedTerms_foldr (k := n) (fun i ↦ h ^ (Canon.Kontsevich.criticalCount
    (fun i s ↦ L i (2 * π * s)) i / 2 - 1)) (List.finRange n) Y).trans ?_
  have hc : ∀ i, Canon.Kontsevich.criticalCount (fun i s ↦ L i (2 * π * s)) i =
      _root_.Kontsevich.numCritical L i := L.numCriticalPoints_toPeriodOne
  simp only [Completed.ofCircleSeries_pow, hc]
  rfl

/-- For an official Morse link the set of normalised integrals of its components, run through with
period one, has exactly one element, the official normalised Kontsevich integral. -/
theorem normalizedIntegrals_eq_singleton (hL : L.IsMorse) :
    Canon.Kontsevich.normalizedIntegrals (fun i s ↦ L i (2 * π * s)) =
      {ChordDiagram.unframedSeriesEquiv.symm (_root_.Kontsevich.normalizedIntegral L)} := by
  obtain ⟨H, -, hH, -⟩ := Canon.SpatialFramedLink.exists_nu
  obtain ⟨Z, hZ⟩ := Canon.Link.exists_isKontsevichIntegral
    ((Knot.Link.isMorse_toPeriodOne_iff L).2 hL)
  have hu := _root_.Kontsevich.isUnit_integral _root_.Kontsevich.hump
  ext Y
  rw [Set.mem_singleton_iff, LinearEquiv.eq_symm_apply, ChordDiagram.unframedSeriesEquiv_apply,
    _root_.Kontsevich.normalizedIntegral_of_isMorse hL]
  have key : ∀ H', Canon.Kontsevich.hump.IsKontsevichIntegral H' →
      (Completed.ofUnframedTerms (Canon.Kontsevich.curveCorrection (fun i s ↦ L i (2 * π * s))
          (UnframedCircleSeries.mk H') Y) = _root_.Kontsevich.integral L ↔
        Completed.ofUnframedTerms Y = _root_.Kontsevich.normalizedIntegral.ofMorse L) := by
    intro H' hH'
    rw [ofUnframedTerms_curveCorrection, Completed.ofCircleSeries_mk,
      _root_.Kontsevich.ofUnframedTerms_eq_integral_hump hH',
      _root_.Kontsevich.normalizedIntegral.ofMorse]
    constructor
    · intro h
      rw [← h, ← Completed.foldr_connectedSum_mul]
      simp only [← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      exact (Completed.foldr_connectedSum_one _ _).symm
    · intro h
      rw [h, ← Completed.foldr_connectedSum_mul]
      simp only [← mul_pow, Ring.mul_inverse_cancel _ hu, one_pow]
      exact Completed.foldr_connectedSum_one _ _
  constructor
  · rintro ⟨Z', H', -, hH', hZ', rfl⟩
    exact (key H' hH').1
      (_root_.Kontsevich.ofUnframedTerms_eq_integral_of_hasIntegral L hL hZ')
  · intro h
    refine ⟨Z, H, isMorseCurves_iff.2 ⟨L, hL, rfl⟩, hH, hZ.2, ?_⟩
    refine ChordDiagram.unframedSeriesEquiv.injective (((key H hH).2 h).trans ?_)
    exact (_root_.Kontsevich.ofUnframedTerms_eq_integral L hL hZ).symm

/-- For every family of curves the normalised integrals are the official normalised Kontsevich
integrals of the Morse links whose components, run through with period one, are the curves. -/
theorem mem_normalizedIntegrals_iff {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    {Y : ∀ m, ChordSpace ℂ (Skeleton.circles n) m} :
    Y ∈ Canon.Kontsevich.normalizedIntegrals γ ↔
      ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
        L.IsMorse ∧ (γ = fun i s ↦ L i (2 * π * s)) ∧
          ChordDiagram.unframedSeriesEquiv Y = _root_.Kontsevich.normalizedIntegral L := by
  constructor
  · intro h
    obtain ⟨Z, H, hγ, -⟩ := id h
    obtain ⟨L, hL, rfl⟩ := isMorseCurves_iff.1 hγ
    rw [normalizedIntegrals_eq_singleton L hL, Set.mem_singleton_iff,
      LinearEquiv.eq_symm_apply] at h
    exact ⟨L, hL, rfl, h⟩
  · rintro ⟨L, hL, rfl, h⟩
    rw [normalizedIntegrals_eq_singleton L hL, Set.mem_singleton_iff, LinearEquiv.eq_symm_apply]
    exact h

end Published2.Links.Kontsevich

end
