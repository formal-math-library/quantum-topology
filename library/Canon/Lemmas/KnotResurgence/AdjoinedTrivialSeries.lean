/-
Stokes constants with the series at the trivial connection adjoined.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.Lemmas.FurtherTheory.KnotResurgence.MirrorBranch

/-!
# The series at the trivial connection

The series `1` at the trivial connection of a knot has no singularities in the Borel plane, so
adjoining it to a family of exponential series adds Stokes constants `0`.

## Main result

* `Resurgence.ExponentialFamily.isStokesData_iff_adjoinTrivial_one`
-/

noncomputable section

open Complex Filter StatementNotions.MirrorBranch

namespace Resurgence.ExponentialFamily

variable {J : Type*} (F : ExponentialFamily J)

/-- The sums over the singular points on a ray, when the terms at the adjoined series are `0`. -/
private theorem hasSum_iff (S : J → J → ℤ → ℂ) (φ₀ : PowerSeries ℂ) (σ : J) (θ : ℝ) (τ a : ℂ)
    (lower : Option J → ℂ) :
    HasSum (fun p : (F.adjoinTrivial φ₀).onRay (some σ) θ =>
        p.1.1.elim 0 (fun σ' => S σ σ' p.1.2) *
          exp (-(F.adjoinTrivial φ₀).singularPoint (some σ) p.1.1 p.1.2 / τ) * lower p.1.1) a ↔
      HasSum (fun p : F.onRay σ θ =>
        S σ p.1.1 p.1.2 * exp (-F.singularPoint σ p.1.1 p.1.2 / τ) * lower (some p.1.1)) a := by
  have hi : Function.Injective fun p : F.onRay σ θ =>
      (⟨(some p.1.1, p.1.2), p.2⟩ : (F.adjoinTrivial φ₀).onRay (some σ) θ) := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext (Option.some.inj h1) h2)
  refine (hi.hasSum_iff ?_).symm
  rintro ⟨⟨_ | σ', k⟩, hp⟩ h
  · simp
  · exact absurd ⟨⟨(σ', k), hp⟩, rfl⟩ h

/-- **The Stokes constants of a family remain its Stokes constants when the series `1` at the
trivial connection is adjoined**, all constants at this series being `0`.  The converse holds if
the Borel transforms of the family continue off its own singular points. -/
theorem isStokesData_iff_adjoinTrivial_one (S : J → J → ℤ → ℂ) :
    F.IsStokesData S ↔
      (∀ σ, (F.series σ).ContinuesOutside {ι | ∃ σ' k, F.singularPoint σ σ' k = ι}) ∧
        (F.adjoinTrivial 1).IsStokesData fun σ σ' k =>
          σ.elim 0 fun σ => σ'.elim 0 fun σ' => S σ σ' k := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_, fun θ => ?_⟩
    · rintro (_ | σ)
      · exact (continuesOutside_one_X _).1
      · exact ⟨(h1 σ).1, fun γ h0 hγ => (h1 σ).2 γ h0 fun t ht ⟨σ', k, h⟩ =>
          hγ t ht ⟨some σ', k, h⟩⟩
    · rintro (_ | σ) (_ | σ') k h
      exacts [rfl, rfl, rfl, h2 σ σ' k h]
    · obtain ⟨r, hr, H⟩ := h3 θ
      refine ⟨r, hr, fun t ht => ?_⟩
      obtain ⟨upper, lower, hlim, hsum⟩ := H t ht
      refine ⟨fun σ => σ.elim 1 upper, fun σ => σ.elim 1 lower, ?_, ?_⟩
      · rintro (_ | σ)
        · exact ⟨lateralLimit_one _ nhdsWithin_le_nhds, lateralLimit_one _ nhdsWithin_le_nhds⟩
        · exact hlim σ
      · rintro (_ | σ)
        · refine (sub_self (1 : ℂ)).symm ▸ hasSum_zero.congr_fun fun p => ?_
          simp
        · exact (F.hasSum_iff S 1 σ θ _ _ fun σ => σ.elim 1 lower).2 (hsum σ)
  · rintro ⟨h1, -, h2, h3⟩
    refine ⟨h1, fun σ σ' k => h2 (some σ) (some σ') k, fun θ => ?_⟩
    obtain ⟨r, hr, H⟩ := h3 θ
    refine ⟨r, hr, fun t ht => ?_⟩
    obtain ⟨upper, lower, hlim, hsum⟩ := H t ht
    exact ⟨fun σ => upper (some σ), fun σ => lower (some σ), fun σ => hlim (some σ), fun σ =>
      (F.hasSum_iff S 1 σ θ _ _ lower).1 (hsum (some σ))⟩

end Resurgence.ExponentialFamily
