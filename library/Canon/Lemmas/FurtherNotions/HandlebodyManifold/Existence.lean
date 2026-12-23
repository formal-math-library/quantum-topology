/-
Every relative 2-handlebody is a 4-manifold.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfTubes
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TotalSpace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Tubes
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.TwoHandles
import Canon.Lemmas.FurtherNotions.KirbySlide.FrontOrientation

/-!
# Existence of the total space

The framed link of a relative 2-handlebody consists of the bands of disjoint tubes in the front
boundary, these extend to half tubes in the 4-manifold of the 1-handles, and 2-handles can be
attached along them.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isTotalSpace_of_bands`: the half tubes can be
  chosen along given bands.
* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isTotalSpace`: every relative 2-handlebody has a
  total space.
-/

open Set Module Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Handlebody

variable {s t : ℕ} (W : Handlebody s t)

/-- When the framed link of a relative 2-handlebody is swept out by the bands `b`, it has a total
space whose half tubes run along these bands. -/
theorem exists_isTotalSpace_of_bands {n : ℕ} {b : Fin n → ℝ × ℝ → W.region.Front}
    (hb : IsBandFamily (𝓡 3) b) (hW : (W.link : Set W.region.Front) = bandSet b) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
      (_ : IsManifold (𝓡∂ 4) ∞ X) (_ : IsManifold (𝓡∂ 4) 1 X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 4) X)
      (T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body) (f : W.region.Body → X)
      (h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X), W.IsTotalSpace o T f h ∧
        ∀ i x r, |r| ≤ 1 → T i (Circle.exp (2 * Real.pi * x), ⟨!₂[0, r, 0], le_rfl⟩) =
          W.region.frontFace (b i (x, r)) := by
  obtain ⟨o, -⟩ := W.region.exists_orientation (finBasis ℝ Space).orientation
  obtain ⟨τ, h1, h2, h3⟩ := exists_tubes o finrank_euclideanSpace_fin hb
  obtain ⟨T, hT, hTτ⟩ := W.region.exists_halfTubes h1 h2
  obtain ⟨X, t1, t2, t3, t4, t5, o, f, h, hX, ho⟩ :=
    exists_isTwoHandleAttachment W.region.bodyOrientation hT
  have key (i : Fin n) (x r : ℝ) (hr : |r| ≤ 1) :
      T i (Circle.exp (2 * Real.pi * x), ⟨!₂[0, r, 0], le_rfl⟩) =
        W.region.frontFace (b i (x, r)) := by
    rw [← h3 i x r hr]
    exact hTτ i _ r hr
  refine ⟨X, t1, t2, t3, t4, t5, o, T, f, h, ⟨hT, ?_, hX, ho⟩, key⟩
  rw [hW]
  ext y
  constructor
  · rintro ⟨_, ⟨i, x, r, hr, rfl⟩, rfl⟩
    exact ⟨i, _, r, abs_le.1 hr, key i x r hr⟩
  · rintro ⟨i, u, r, hr, rfl⟩
    refine ⟨_, ⟨i, (u : ℂ).arg / (2 * Real.pi), r, abs_le.2 hr, rfl⟩, ?_⟩
    rw [← key i _ r (abs_le.2 hr), mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

/-- **Existence.**  Every relative 2-handlebody is an oriented smooth 4-manifold with boundary. -/
theorem exists_isTotalSpace :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 4) X)
      (_ : IsManifold (𝓡∂ 4) ∞ X) (_ : IsManifold (𝓡∂ 4) 1 X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 4) X) (n : ℕ)
      (T : Fin n → Circle × EuclideanHalfSpace 3 → W.region.Body) (f : W.region.Body → X)
      (h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X), W.IsTotalSpace o T f h := by
  obtain ⟨n, b, hb, hL⟩ := W.link.exists_bands
  obtain ⟨X, t1, t2, t3, t4, t5, o, T, f, h, hX, -⟩ := W.exists_isTotalSpace_of_bands hb hL
  exact ⟨X, t1, t2, t3, t4, t5, o, n, T, f, h, hX⟩

end FurtherNotions.RelativeHandlebody.Handlebody

end
