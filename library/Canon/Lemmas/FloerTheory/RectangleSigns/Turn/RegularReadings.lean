/-
The readings of regular rectangles at their own heights.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Regular
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.HeightColumn
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.MovedReading
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Agreement

/-!
# Regular readings at the own height

A regular rectangle of a class of index `μ` has at its own height, without translation, a reading
at which the linearisation in the height and the section is onto with a kernel of dimension
`μ + 1`: the band move carries the regular reading there and the height columns differ by a value
of the linearisation at the fixed height.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleReading.contDiffOn_rep`: sections of readings are smooth.
* `FloerTheory.RectangleSigns.exists_regularReading`: **the reading at the own height**.
* `FloerTheory.RectangleSigns.hasRegularReadings_of_regular`: index zero.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v x₀ y₀ z₀ v₀ : SymmetricProductSpace S d}
  {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {h δ : ℝ} {hh : 1 / 5 ≤ h}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {ξ : RectangleW d hh}

/-- The section of a reading is smooth off the punctures. -/
theorem IsRectangleReading.contDiffOn_rep (hr : IsRectangleReading a b c e J q hh Φ Ψ δ ξ)
    (hH : 1 / 5 ≤ h + δ) : ContDiffOn ℝ ∞ (Punctured.rep ξ) (rectangleStrip h) := by
  obtain ⟨x', y', z', v', V, W, ρ, R, hsm, hc, hq, hδ, hs, -⟩ := hr
  set g := isHeightMove_band hh hδ
  obtain ⟨R', hc'⟩ := (isHeightMove_bandBack hh hδ).exists_isRectangleChart (by linarith) hc
  have hsec : IsRectangleSection (h + δ) (moveChart (bandBack h δ) Φ) ρ
      (Punctured.rep ((moveSections g hh hH).symm ξ)) q.2 := by
    rw [rep_moveSections_symm]
    exact isRectangleSection_moveChart hh hδ hs
  rw [hq] at hsm
  have hη := contDiffOn_section hc' (isBandSection_zero.2 hsec) hsm
  rw [← rectangleStrip_eq] at hη
  have he := rep_moveSections (hg := g) (hh := hh) (hH := hH) ((moveSections g hh hH).symm ξ)
  rw [(moveSections g hh hH).apply_symm_apply] at he
  rw [he]
  exact hη.comp g.contDiff_movePoint.contDiffOn g.mapsTo_rectangleStrip

/-- **The reading at the own height.** -/
theorem exists_regularReading (hS : IsRectangleSpace a b c e J x₀ y₀ z₀ v₀ M')
    {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v} {μ : ℤ}
    (hμ : Polygon.IsRectangleClassIndex a b c e R μ) (hq : q ∈ rectangleModuli J R)
    (hreg : IsRegularRectangle a b c e 4 J q) {H : ℝ} (hH : 1 / 5 ≤ H) (hqH : q.1 = H) :
    ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (ξ : RectangleW d hH),
      IsRectangleReading a b c e J q hH Φ Ψ 0 ξ ∧
      Function.Surjective (heightLinearization J hH Φ 0 ξ) ∧
      FiniteDimensional ℝ (heightLinearization J hH Φ 0 ξ).ker ∧
      (Module.finrank ℝ (heightLinearization J hH Φ 0 ξ).ker : ℤ) = μ + 1 ∧
      (sliceLinearization J hH Φ 0 ξ).IsFredholm := by
  obtain ⟨h, hh, Φ, Ψ, δ, ξ, hr, hsurj, hfin, hdim, hF⟩ := exists_reading_of_regular hμ hq hreg
  obtain rfl : H = h + δ := by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, hq', -⟩ := hr
    exact hqH.symm.trans hq'
  have hsm := hr.contDiffOn_rep hH
  have hr0 := hr
  obtain ⟨x', y', z', v', V, W, ρ, R', -, hc, -, hδ, hbs, -⟩ := hr0
  have hr' := hr.moved hδ hH
  obtain ⟨w, hw⟩ := exists_heightColumn hS hc hδ hH hbs hsm hr'
  set g := isHeightMove_band hh hδ
  set P := (moveSections (d := d) g hh hH).symm
  set Q := (moveFields (d := d) g hh hH).symm
  set D := heightLinearization J hh Φ δ ξ
  set D' := heightLinearization J hH (moveChart (bandBack h δ) Φ) 0 (P ξ)
  refine ⟨_, _, P ξ, hr', ?_⟩
  let φ : (ℝ × RectangleW d hh) ≃ₗ[ℝ] ℝ × RectangleW d hH :=
    (LinearEquiv.refl ℝ ℝ).skewProd P.toLinearEquiv (LinearMap.toSpanSingleton ℝ _ w)
  have hφ : ∀ z, D' (φ z) = Q (D z) := fun z => by
    rw [← z.eta, hw z.1 z.2]
    rfl
  have hker : D.ker.map (φ : (ℝ × RectangleW d hh) →ₗ[ℝ] ℝ × RectangleW d hH) = D'.ker := by
    ext z
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker]
    refine Iff.symm ?_
    conv_lhs => rw [← φ.apply_symm_apply z]
    exact (congrArg (· = 0) (hφ _)).to_iff.trans Q.map_eq_zero_iff
  have hslice : sliceLinearization J hH (moveChart (bandBack h δ) Φ) 0 (P ξ) =
      (Q : RectangleE d h →L[ℝ] RectangleE d (h + δ)).comp
        ((sliceLinearization J hh Φ δ ξ).comp (P.symm : RectangleW d hH →L[ℝ] RectangleW d hh)) :=
    ContinuousLinearMap.ext fun u => by
      simpa [sliceLinearization] using (hw 0 (P.symm u)).symm
  refine ⟨fun r => ?_, hker ▸ inferInstance, by rw [← hker, LinearEquiv.finrank_map_eq]; exact hdim,
    hslice ▸ ?_⟩
  · obtain ⟨z, hz⟩ := hsurj (Q.symm r)
    exact ⟨φ z, by rw [hφ, hz, Q.apply_symm_apply]⟩
  · exact (FloerAnalysis.isFredholm_equiv_comp hF P.symm Q).1

/-- Regular rectangles of a class of index zero have regular readings. -/
theorem hasRegularReadings_of_regular (hS : IsRectangleSpace a b c e J x₀ y₀ z₀ v₀ M')
    {R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v}
    (hμ : Polygon.IsRectangleClassIndex a b c e R 0) (hM : M ⊆ rectangleModuli J R)
    (hreg : ∀ q ∈ M, IsRegularRectangle a b c e 4 J q) :
    HasRegularReadings a b c e J M := fun q hq h hh hqh => by
  obtain ⟨Φ, Ψ, ξ, hr, hD, -, hdim, -⟩ := exists_regularReading hS hμ (hM hq) (hreg q hq) hh hqh
  exact ⟨Φ, Ψ, ξ, hr, hD, by exact_mod_cast hdim⟩

end FloerTheory.RectangleSigns

end
