/-
Isotopies between two surfaces of the three-sphere relative to a common point.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.KeepingSides
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.SphereTurn
import Canon.Lemmas.FurtherTheory.FloerNaturality.Turning.PointSide

/-!
# Isotopies between surfaces relative to a point

When an isotopy of the three-sphere carries the sides of one surface to those of a connected one,
so does an isotopy which fixes a given common point of the two surfaces.  When the negative sides
agree near this point, the isotopy may be taken at rest near it.

## Main results

* `FurtherTheory.FloerNaturality.IsIsotopyOn.exists_singleton`
* `FurtherTheory.FloerNaturality.IsIsotopyOn.exists_atRest`
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- The unit sphere of four-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {f₀ f₁ : S3 → ℝ} {Ψ : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3} {p : S3}

/-- An isotopy which carries the sides of one surface to those of a connected one may be taken to
fix a common point of the two. -/
theorem IsIsotopyOn.exists_singleton (hΨ : IsIsotopyOn univ ∅ Ψ)
    (hs : ∀ x, SignType.sign (f₁ (Ψ 1 x)) = SignType.sign (f₀ x))
    (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₁)
    (hreg : ∀ x, f₁ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₁ x ≠ 0) (hconn : IsPreconnected {x | f₁ x = 0})
    (hp₀ : f₀ p = 0) (hp₁ : f₁ p = 0) :
    ∃ Ψ : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, IsIsotopyOn univ {p} Ψ ∧
      ∀ x, SignType.sign (f₁ (Ψ 1 x)) = SignType.sign (f₀ x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hq : f₁ (Ψ 1 p) = 0 := by rw [← sign_eq_zero_iff, hs, hp₀, sign_zero]
  obtain ⟨Θ, hΘ, hΘp⟩ := exists_isLevelIsotopy_apply_eq h₁ hreg hconn hq hp₁
  obtain ⟨Φ, hΦ, h⟩ := exists_isIsotopyOn_singleton (p := p) (Ψ := fun t => (Ψ t).trans (Θ t))
    ⟨hΘ.contMDiff.comp (contMDiff_fst.prodMk hΨ.contMDiff),
      fun x => (congrArg (Θ 0) (hΨ.apply_zero x)).trans (hΘ.apply_zero x),
      fun _ x hx => (hx (mem_univ x)).elim, fun _ _ hx => hx.elim⟩ hΘp
  refine ⟨Φ, hΦ, fun x => ?_⟩
  rw [h]
  exact (hΘ.sign_eq 1 (Ψ 1 x)).trans (hs x)

/-- When the negative sides agree near a common point of the two surfaces, the isotopy may be taken
at rest near it. -/
theorem IsIsotopyOn.exists_atRest (hΨ : IsIsotopyOn univ ∅ Ψ)
    (hs : ∀ x, SignType.sign (f₁ (Ψ 1 x)) = SignType.sign (f₀ x))
    (h₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₁)
    (hreg : ∀ x, f₁ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₁ x ≠ 0) (hconn : IsPreconnected {x | f₁ x = 0})
    (hp₀ : f₀ p = 0) (hp₁ : f₁ p = 0) (hp : ∀ᶠ x in 𝓝 p, (f₀ x < 0 ↔ f₁ x < 0)) :
    ∃ Ψ : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, IsIsotopyOn univ {p} Ψ ∧ (∀ᶠ x in 𝓝 p, ∀ t, Ψ t x = x) ∧
      ∀ x, SignType.sign (f₁ (Ψ 1 x)) = SignType.sign (f₀ x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨Φ, hΦ, hs⟩ := hΨ.exists_singleton hs h₁ hreg hconn hp₀ hp₁
  obtain ⟨A, B, hA, hAp, -, hB, hAB⟩ := hΦ.exists_factor_of_function h₁ hp₁
    (hreg p hp₁) (mem_singleton p) (.of_forall fun x hx => hx)
    (hp.mono fun x hx => by rw [← hx, ← sign_eq_neg_one_iff, hs, sign_eq_neg_one_iff]) univ_mem
  exact ⟨A, hA, hAp, fun x => by rw [← hs, hAB, hB]⟩

end FurtherTheory.FloerNaturality
