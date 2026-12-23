/-
The framing number of the standard end link against a Thurston–Bennequin number.
-/
import Canon.Lemmas.Lasagna.SphereSquare.EndLinkModel.DiagonalTerms
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm
import Canon.Lemmas.Legendrian.CuspParity
import Canon.Lemmas.Legendrian.GenericFront

/-!
# The framing number of the standard end link

The Legendrian model of the standard link has a Thurston–Bennequin number that falls short of
the framing number of the standard link by at most a bound in the number of meridians.

## Main results

* `Lasagna.EndLinkModel.exists_standardFramed_bound`: the bound.
-/

open scoped Manifold ContDiff Real Topology
open Knot Filter

noncomputable section

namespace Lasagna.EndLinkModel

/-- **The standard link is good for the support bound**: it has a framing number and is isotopic
to a Legendrian link whose Thurston–Bennequin number is at most `C k₂` smaller. -/
theorem exists_standardFramed_bound :
    ∃ C : ℕ → ℤ, ∀ (k₁ k₂ : ℕ) (σ : Fin k₁ ⊕ Fin k₂ → Bool), 1 ≤ k₁ →
      ∃ (Λ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k₁ + k₂)) (w z : ℤ),
        SphereSquare.HasFramingNumber (standardFramed k₁ k₂ σ) w ∧
          (standardFramed k₁ k₂ σ).toLink.IsotopicB Λ ∧ Λ.IsThurstonBennequinNumber z ∧
            w - z ≤ C k₂ := by
  choose C hC using exists_framedLinking_bound
  refine ⟨C, fun k₁ k₂ σ hk => ?_⟩
  obtain ⟨w, hw⟩ := (standardFramed k₁ k₂ σ).exists_int_framedLinking
  -- the number is read off a generic front
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (legendrianModel σ).IsThurstonBennequinNumber z := by
    obtain ⟨F, hF, h0, hFleg, h1, h2, h3⟩ :=
      Link.exists_isLegendrian_family_generic (isLegendrian_legendrianModel σ)
    obtain ⟨c, hc⟩ := Link.even_frontCuspCount (F 1) h1
    refine ⟨(F 1).frontWrithe - c, isLegendrian_legendrianModel σ, F 1,
      ⟨1, F, hF, by rw [h0, Link.reindex_one], rfl, hFleg⟩, ⟨hFleg 1, h1, h2, h3⟩, ?_⟩
    rw [Link.IsFrontNumber, hc]
    push_cast
    ring
  refine ⟨legendrianModel σ, w, z, hw, isotopicB_legendrianModel σ, hz, ?_⟩
  obtain ⟨δ, h1, h2, h3⟩ := (hw.and ((hC k₂ k₁ σ).and
    (hz.eventually_pushoffLinking_eq.filter_mono (nhdsGT_le_nhdsNE 0)))).exists
  rw [h1, h3, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)] at h2
  have h4 : (w : ℝ) - z ≤ C k₂ := (abs_le.1 (le_of_mul_le_mul_left h2 (by positivity))).2
  exact_mod_cast h4

end Lasagna.EndLinkModel
