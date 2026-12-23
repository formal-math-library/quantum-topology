import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Surgery.Framing

/-!
# The framed and the modified Kontsevich integral of framed links

`Canon.SpatialFramedLink.IsFramedKontsevichIntegral` and
`Canon.SpatialFramedLink.IsModifiedKontsevichIntegral` are relations between a framed link of period
one, with a vector field as framing, and a series of framed chord diagrams. A framed link that is
not a Morse link is related to no series, a Morse link to exactly one: the official
`Kontsevich.finalFramedIntegral` and `LMO.modifiedIntegral` of the same link with period `2π` and
with its framing numbers.

## Main results

* `Published2.Links.Kontsevich.isFramedKontsevichIntegral_iff`
* `Published2.Links.Kontsevich.isModifiedKontsevichIntegral_iff`
-/

noncomputable section

open scoped Manifold
open ChordDiagram (Space)
open Canon.FiniteType (Skeleton ChordSpace CircleChordSeries FramedChordSpace UnframedCircleSeries
  framingFactor)
open Knot.Link (ofPeriodOne)

namespace Published2.Links.Kontsevich

/-- A series of chord diagrams on `n` circles modulo the four-term relations, given by its terms, is
an official series of chord diagrams. -/
def framedSeriesEquiv {R : Type*} [CommRing R] {n : ℕ} :
    (∀ m, FramedChordSpace R (Skeleton.circles n) m) ≃ₗ[R] Space.Completed R n :=
  LinearEquiv.piCongrRight fun m ↦ (Space.degreeEquiv n m R).symm

/-- The official series of a family of terms is the one that the bridge to the official Kontsevich
integral uses. -/
theorem framedSeriesEquiv_apply {R : Type*} [CommRing R] {n : ℕ}
    (Y : ∀ m, FramedChordSpace R (Skeleton.circles n) m) :
    framedSeriesEquiv Y = Space.Completed.ofFramedTerms Y :=
  rfl

section

variable {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The framed integral, as the proofs form it from the unframed integral `Y` of a Morse link
divided by the maxima, is the official one. -/
theorem framedSeriesEquiv_foldr_framingFactor (w : Fin n → ℤ)
    {Y : ∀ m, ChordSpace ℂ (Skeleton.circles n) m}
    (hY : ChordDiagram.Completed.ofUnframedTerms Y = _root_.Kontsevich.finalIntegral.ofMorse L) :
    framedSeriesEquiv ((List.finRange n).foldr
        (fun i ↦ CircleChordSeries.connectSumAt (.inl i) (framingFactor (w i)))
        fun m ↦ ChordSpace.deframeOnComponents (Y m)) =
      _root_.Kontsevich.finalFramedIntegral L w := by
  rw [framedSeriesEquiv_apply, Space.Completed.ofFramedTerms_foldr,
    _root_.Kontsevich.framedIntegral.toFramed_ofUnframedTerms, hY,
    _root_.Kontsevich.finalFramedIntegral_eq_foldr_toFramed]
  simp only [_root_.Kontsevich.framedIntegral.ofCircleSeries_framingFactor]

/-- Joining the lifted inverse of the integral of the hump to every component of the framed integral
of a Morse link gives the official modified integral. -/
theorem framedSeriesEquiv_foldr_deframe (w : Fin n → ℤ) (hL : L.IsMorse)
    {H : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν : UnframedCircleSeries ℂ}
    (hH : Canon.Kontsevich.hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1)
    {Y : ∀ m, FramedChordSpace ℂ (Skeleton.circles n) m}
    (hY : framedSeriesEquiv Y = _root_.Kontsevich.finalFramedIntegral L w) :
    framedSeriesEquiv ((List.finRange n).foldr
        (fun i ↦ CircleChordSeries.connectSumAt (.inl i) ν.deframe) Y) =
      LMO.modifiedIntegral ⟨L, w⟩ := by
  rw [framedSeriesEquiv_apply, Space.Completed.ofFramedTerms_foldr, ← framedSeriesEquiv_apply, hY,
    _root_.Kontsevich.ofCircleSeries_deframe_nu hH hν]
  exact Eq.symm (FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hL)

end

/-- A link of period one is a Morse link exactly when it is one after the change to period `2π`. -/
theorem isMorse_ofPeriodOne_iff (M : Canon.Link) :
    (ofPeriodOne M (Equiv.refl _)).IsMorse ↔ M.IsMorse := by
  rw [← Knot.Link.isMorse_toPeriodOne_iff, Knot.Link.toPeriodOne_ofPeriodOne]

/-- The correction of the integral of a Morse link of period one by its maxima is the official final
integral of the link with period `2π`. -/
theorem ofUnframedTerms_maximaCorrection_ofPeriodOne (M : Canon.Link)
    {Z : ∀ m, ChordSpace ℂ (Skeleton.circles M.numComponents) m} (hZ : M.IsKontsevichIntegral Z)
    {H : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν : UnframedCircleSeries ℂ}
    (hH : Canon.Kontsevich.hump.IsKontsevichIntegral H)
    (hν : ν * UnframedCircleSeries.mk H = 1) :
    ChordDiagram.Completed.ofUnframedTerms (M.maximaCorrection ν Z) =
      _root_.Kontsevich.finalIntegral.ofMorse (ofPeriodOne M (Equiv.refl _)) := by
  obtain ⟨n, L, rfl⟩ : ∃ n, ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.toPeriodOne = M := ⟨_, _, Knot.Link.toPeriodOne_ofPeriodOne M⟩
  rw [Knot.Link.ofPeriodOne_toPeriodOne]
  exact _root_.Kontsevich.ofUnframedTerms_maximaCorrection
    ((Knot.Link.isMorse_toPeriodOne_iff L).1 hZ.1) hZ hH hν

variable (F : Canon.SpatialFramedLink)
  {J : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m}

/-- The series `Canon.SpatialFramedLink.IsFramedKontsevichIntegral` relates to a framed link is the
official final framed Kontsevich integral of the link, reparametrised to period `2π`, for its
framing numbers, if it is a Morse link. Otherwise there is none. -/
theorem isFramedKontsevichIntegral_iff :
    F.IsFramedKontsevichIntegral J ↔ (ofPeriodOne F.toLink (Equiv.refl _)).IsMorse ∧
      framedSeriesEquiv J = _root_.Kontsevich.finalFramedIntegral
        (ofPeriodOne F.toLink (Equiv.refl _)) F.framingNumber := by
  have key : ∀ {J}, F.IsFramedKontsevichIntegral J →
      (ofPeriodOne F.toLink (Equiv.refl _)).IsMorse ∧
        framedSeriesEquiv J = _root_.Kontsevich.finalFramedIntegral
          (ofPeriodOne F.toLink (Equiv.refl _)) F.framingNumber := by
    rintro _ ⟨Z, H, ν, hZ, hH, hν, rfl⟩
    exact ⟨(isMorse_ofPeriodOne_iff _).2 hZ.1, framedSeriesEquiv_foldr_framingFactor _ _
      (ofUnframedTerms_maximaCorrection_ofPeriodOne _ hZ hH hν)⟩
  refine ⟨key, fun ⟨hL, hJ⟩ ↦ ?_⟩
  obtain ⟨J', hJ'⟩ := F.exists_isFramedKontsevichIntegral ((isMorse_ofPeriodOne_iff _).1 hL)
  obtain rfl : J = J' := framedSeriesEquiv.injective (hJ.trans (key hJ').2.symm)
  exact hJ'

/-- The series `Canon.SpatialFramedLink.IsModifiedKontsevichIntegral` relates to a framed link is
the official modified Kontsevich integral of the link, reparametrised to period `2π` and framed by
its framing numbers, if it is a Morse link. Otherwise there is none. -/
theorem isModifiedKontsevichIntegral_iff :
    F.IsModifiedKontsevichIntegral J ↔ (ofPeriodOne F.toLink (Equiv.refl _)).IsMorse ∧
      framedSeriesEquiv J =
        LMO.modifiedIntegral (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)) := by
  have key : ∀ {J}, F.IsModifiedKontsevichIntegral J →
      (ofPeriodOne F.toLink (Equiv.refl _)).IsMorse ∧ framedSeriesEquiv J =
        LMO.modifiedIntegral (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)) := by
    rintro _ ⟨J', H, ν, hJ', hH, hν, rfl⟩
    obtain ⟨hL, e⟩ := (isFramedKontsevichIntegral_iff F).1 hJ'
    exact ⟨hL, framedSeriesEquiv_foldr_deframe _ _ hL hH hν e⟩
  refine ⟨key, fun ⟨hL, hJ⟩ ↦ ?_⟩
  obtain ⟨J', hJ'⟩ := F.exists_isModifiedKontsevichIntegral ((isMorse_ofPeriodOne_iff _).1 hL)
  obtain rfl : J = J' := framedSeriesEquiv.injective (hJ.trans (key hJ').2.symm)
  exact hJ'

end Published2.Links.Kontsevich
