import Canon.Bridge.Proofs.Skein.Marked.SurgeryPieces
import Canon.Lemmas.Skein.CrossingChange
import Canon.Published2.FramedCrossing.Basic

/-!
# Crossings of bands in a thickened surface

The proofs consider crossings of systems of annuli and of rectangles that end on the boundary, in a
chart of the thickened surface whose image is open.  For systems of annuli these are the official
crossings of framed links, and the smoothings are the official ones for all systems.

## Main results

* `Published2.Links.FramedCrossing.isBallCrossing_iff`: crossings of annuli.
* `Published2.Links.FramedCrossing.smoothedSet_eq`: smoothings.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.FramedCrossing

open Canon.Skein Skein Skein.MarkedBridge

variable {F : Type*} {n m : ℕ}

/-- **The smoothings of a crossing** are the official ones, for all systems of annuli and
rectangles. -/
theorem smoothedSet_eq (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (s : Bool) :
    smoothedSet c a φ s = Published2.FramedCrossing.smoothing φ s (bandSystemSet c a) :=
  rfl

/-- **Crossings of annuli.** In a chart of the oriented thickened surface with open image a system
of annuli has a crossing in the sense of the proofs exactly when, in the official sense, one of the
annuli passes over one of them. -/
theorem isBallCrossing_iff [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin 0 → ℝ × ℝ → F × ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hφ : Topology.IsOpenEmbedding φ)
    (hs : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation o) φ) :
    IsBallCrossing c a φ ↔
      ∃ i j, Published2.FramedCrossing.IsCrossing (thickenedOrientation o) c φ i j := by
  have hb : IsOrientedBall (thickenedOrientation o) φ := ⟨hs, ho, hφ.injective.injOn⟩
  have ha : bandSystemSet c a = bandSet c := by
    simp [bandSystemSet, arcBandSet]
  constructor
  · intro h
    have hstrip (w : Fin 2) : ∃ i, IsCrossStrip (fun _ : Fin 1 => c i) φ (crossStrip w) := by
      obtain ⟨i, h⟩ | ⟨j, -⟩ := h.strip w
      exacts [⟨i, 0, h⟩, j.elim0]
    obtain ⟨i, hi⟩ := hstrip 0
    obtain ⟨j, hj⟩ := hstrip 1
    exact ⟨i, j, h.bands.1, hb, ha ▸ h.inter, hi, hj⟩
  · rintro ⟨i, j, hc, -, hi, ⟨_, hi'⟩, _, hj'⟩
    refine ⟨⟨hc, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩,
      hφ, hs, fun p => hb.bijective_mfderiv p, fun p => ?_, fun w => ?_, ha ▸ hi⟩
    · simp [arcBandSet]
    · have h : thickeningModel.IsInteriorPoint (φ p) :=
        (hs.mdifferentiable (by simp) p).isInteriorPoint_of_surjective_mfderiv
          (hb.bijective_mfderiv p).2 BoundarylessManifold.isInteriorPoint
      have h' : φ p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (F × ℝ) := h
      rw [ModelWithCorners.interior_prod] at h'
      exact h'.1
    · fin_cases w
      exacts [.inl ⟨i, hi'⟩, .inl ⟨j, hj'⟩]

end Published2.Links.FramedCrossing
