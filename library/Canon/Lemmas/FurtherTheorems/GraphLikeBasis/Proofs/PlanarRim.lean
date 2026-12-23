/-
The rim curves of a part of an open disc with holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Plane
import Canon.Lemmas.FurtherProofs.CurveIsotopy.Proofs.Transport
import Canon.Lemmas.Port.Manifold.LocalExtremum
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlanarRim

/-!
# Open discs with holes drawn in the plane

A surface that is an open disc with holes has a drawing in the plane that misses finitely many
points only.  If `0 ≤ ρ` is compact there and `ρ` has no critical point where `ρ ≤ 0`, then the
line `ρ = 0` is drawn as finitely many disjoint smooth circles.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isPlanarRim`: the drawing.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Jordan

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {g : ℕ} {ρ : F → ℝ}

/-- An open disc with holes is drawn in the plane with the rim of a part of it. -/
theorem exists_isPlanarRim (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)))
    (o : Manifold.Orientation (𝓡 2) F) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : IsCompact {x | 0 ≤ ρ x}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    ∃ (e : F → ℂ) (𝒞 : Set (Set ℂ)), IsPlanarRim ρ e 𝒞 ∧ IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e ∧
      ∀ J ∈ 𝒞, ∀ z ∈ J, PlaneCurve.IsCurveAt J z := by
  obtain ⟨P, e, -, hi, hr, he, -⟩ := Standardisation.Extraction.exists_planar_embedding hF o
  have hcomp : IsCompact (e '' {x | ρ x = 0}) :=
    (hc.of_isClosed_subset (isClosed_eq hρ.continuous continuous_const) fun x hx => hx.ge).image
      he.contMDiff.continuous
  have hcurve : ∀ z ∈ e '' {x | ρ x = 0}, PlaneCurve.IsCurveAt (e '' {x | ρ x = 0}) z := by
    rintro _ ⟨x, hx, rfl⟩
    have : Nonempty F := ⟨x⟩
    obtain ⟨g, hg, hgd⟩ := FurtherProofs.CurveIsotopy.exists_leftInverse he hi
    have hs : ∀ y, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (ρ ∘ g) (e y) := fun y =>
      hρ.contMDiffAt.comp (e y) (hgd y).contMDiffAt
    refine ⟨range e, ρ ∘ g, he.isLocalHomeomorph.isOpenMap.isOpen_range, mem_range_self x, ?_, ?_,
      ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact (contMDiffAt_iff_contDiffAt.1 (hs y)).contDiffWithinAt
    · intro h
      refine h0 x (le_of_eq hx) ?_
      have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ((ρ ∘ g) ∘ e) x =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (ρ ∘ g) (e x)).comp (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e x) :=
        mfderiv_comp x ((hs x).mdifferentiableAt (by simp))
          (he.contMDiff.mdifferentiableAt (by simp))
      rw [show (ρ ∘ g) ∘ e = ρ from funext fun y => congrArg ρ (hg y), mfderiv_eq_fderiv, h] at h1
      exact h1.trans (ContinuousLinearMap.zero_comp _)
    · ext z
      refine and_congr_left ?_
      rintro ⟨y, rfl⟩
      rw [hi.mem_set_image]
      exact iff_of_eq (congrArg (ρ · = 0) (hg y).symm)
  obtain ⟨𝒞, h1, h2, h3, h4⟩ := PlaneCurve.exists_circles hcomp hcurve
  refine ⟨e, 𝒞, ⟨?_, ?_, hρ.continuous, fun x hx hm => h0 x hx hm.mfderiv_eq_zero', h1, h2, h3,
    fun J hJ => (h4 J hJ).1⟩, he, fun J hJ => (h4 J hJ).2⟩
  · exact he.isLocalHomeomorph.isOpenEmbedding_of_injective hi
  · rw [hr, compl_compl]
    exact finite_range P

end FurtherTheorems.GraphLikeBasis
