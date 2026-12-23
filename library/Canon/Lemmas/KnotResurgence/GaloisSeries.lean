/-
The exponential series at the Galois conjugates of a solution are Galois conjugate.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.Lemmas.KnotResurgence.ConjugateSeries

/-!
# Galois conjugate exponential series

The expansions of the state integral at the Galois conjugates of a solution of the gluing equations
have, in the variable `ħ = 2πiτ` and up to constant factors, Galois conjugate coefficients.

## Main results

* `NeumannZagierDatum.IsGaloisFamily.exists_series_eq_map`
* `NeumannZagierDatum.isGaloisFamily_iff_isSolutionFamily`: the family at all critical points.
-/

open Complex
open scoped Real

noncomputable section

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : NeumannZagierDatum ι}

/-- The series at a conjugate solution has the conjugate coefficients. -/
theorem normalisedSeries_conjugate_eq_map (n : ℤ) (σ : ℂ →+* ℂ) :
    (D.conjugate σ).normalisedSeries n = PowerSeries.map σ (D.normalisedSeries n) := by
  have h : (D.conjugate σ).perturbativeSeries = PowerSeries.map σ D.perturbativeSeries :=
    PowerSeries.ext fun k => by
      rw [ConjugateSeries.coeff_perturbativeSeries_conjugate, PowerSeries.coeff_map]
  rw [normalisedSeries, normalisedSeries, map_mul, h]
  congr 1
  ext k
  simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_ofNat]

/-- **The series at the conjugates are Galois conjugate.**  In a family of expansions at critical
points, let `f` be the series in `ħ` at the solution of the datum.  Then the series at its conjugate
by an embedding `σ` is, up to a constant factor, the series with the coefficients `σ (f k)`. -/
theorem IsGaloisFamily.exists_series_eq_map {P : Set (ι → ℂ)} {F : Resurgence.ExponentialFamily P}
    (hF : D.IsGaloisFamily F) :
    ∃ (h : ∀ σ : ℂ →+* ℂ, (fun t => σ (D.z t)) ∈ P) (f : PowerSeries ℂ),
      F.series ⟨D.z, h (RingHom.id ℂ)⟩ = PowerSeries.rescale (2 * π * I) f ∧
        ∀ σ : ℂ →+* ℂ, ∃ c : ℂ, c ≠ 0 ∧
          F.series ⟨_, h σ⟩ = c • PowerSeries.rescale (2 * π * I) (PowerSeries.map σ f) := by
  obtain ⟨hP, G, ⟨-, m, n, ω, hω, hG⟩, hF⟩ := hF
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  have key (σ : ℂ →+* ℂ) : ∃ c : ℂ, c ≠ 0 ∧ F.series ⟨_, hP ⟨σ, fun _ => rfl⟩⟩ =
      c • PowerSeries.rescale (2 * π * I) (PowerSeries.map σ (D.normalisedSeries n)) := by
    obtain ⟨h, -, hs⟩ := hF ⟨_, hP ⟨σ, fun _ => rfl⟩⟩
    obtain ⟨-, c, hc, he⟩ := hG ⟨_, h⟩
    refine ⟨c, fun h0 => hω0 (by rw [← hc, h0]; simp), hs.trans (he.trans ?_)⟩
    rw [← normalisedSeries_conjugate_eq_map]
    rfl
  obtain ⟨a, ha, h1⟩ := key (RingHom.id ℂ)
  refine ⟨fun σ => hP ⟨σ, fun _ => rfl⟩, a • D.normalisedSeries n, ?_, fun σ => ?_⟩
  · refine h1.trans ?_
    ext k
    simp [PowerSeries.coeff_rescale, mul_left_comm]
  · obtain ⟨c, hc, h2⟩ := key σ
    refine ⟨c / σ a, div_ne_zero hc ((map_ne_zero σ).2 ha), h2.trans ?_⟩
    have hσ : σ a ≠ 0 := (map_ne_zero σ).2 ha
    ext k
    simp only [PowerSeries.coeff_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      smul_eq_mul, map_mul]
    field_simp

/-- The family at all non-degenerate critical points, where the conjugates of the solution are among
them, is the family of expansions of the state integral at its critical points. -/
theorem isGaloisFamily_iff_isSolutionFamily (h : D.galoisOrbit ⊆ D.nondegenerateCriticalPoints)
    (F : Resurgence.ExponentialFamily D.nondegenerateCriticalPoints) :
    D.IsGaloisFamily F ↔ D.IsSolutionFamily F := by
  refine ⟨fun ⟨_, G, hG, hF⟩ => ?_, fun hF => ⟨h, F, hF, fun p => ⟨p.2, rfl, rfl⟩⟩⟩
  have e : F = G := by
    cases F
    cases G
    exact congrArg₂ _ (funext fun p => (hF p).2.1) (funext fun p => (hF p).2.2)
  exact e ▸ hG

end NeumannZagierDatum

end
