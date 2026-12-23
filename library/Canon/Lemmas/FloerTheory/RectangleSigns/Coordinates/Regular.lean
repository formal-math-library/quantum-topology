/-
The readings of regular rectangles of a class.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Space

/-!
# Regular rectangles and their readings

A regular rectangle of a class of index `μ` has a reading at which the linearisation in the height
and the section is onto with a kernel of dimension `μ + 1`.

## Main results

* `FloerTheory.RectangleSigns.exists_reading_of_regular`: the reading.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}

/-- **The reading of a regular rectangle**: onto, with a kernel of dimension one more than the
index. -/
theorem exists_reading_of_regular {R : RectangleClass (torus fun k => range (a k))
      (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
      x y z v} {μ : ℤ} (hμ : Polygon.IsRectangleClassIndex a b c e R μ)
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hq : q ∈ rectangleModuli J R)
    (hreg : IsRegularRectangle a b c e 4 J q) :
    ∃ (h : ℝ) (hh : 1 / 5 ≤ h) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (δ : ℝ) (ξ : RectangleW d hh),
      IsRectangleReading a b c e J q hh Φ Ψ δ ξ ∧
      Function.Surjective (heightLinearization J hh Φ δ ξ) ∧
      FiniteDimensional ℝ (heightLinearization J hh Φ δ ξ).ker ∧
      (Module.finrank ℝ (heightLinearization J hh Φ δ ξ).ker : ℤ) = μ + 1 ∧
      (sliceLinearization J hh Φ δ ξ).IsFredholm := by
  obtain ⟨x', y', z', v', h, δ, Φ, Ψ, V₀, W₀, ρ, R₀, hC, ξ, hsm, hc, hq0, hh, hδ, hs, h0, hsurj,
    hF, hindex⟩ := hreg
  obtain ⟨hq₁, hu, -, rfl⟩ := hq
  have e₀ := fun k => (apply_rectangleVertex hu k).symm.trans (apply_rectangleVertex hsm.2.1 k)
  obtain rfl : x = x' := e₀ 0
  obtain rfl : y = y' := e₀ 1
  obtain rfl : z = z' := e₀ 2
  obtain rfl : v = v' := e₀ 3
  set A := fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, δ), ξ)
  have hι : Function.Surjective ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ).prodMap
      (ContinuousLinearMap.id ℝ (RectangleW d hh))) := fun w =>
    ⟨(w.1.2, w.2), Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩
  have hslice : sliceLinearization J hh Φ δ ξ =
      A.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ) (RectangleW d hh)) :=
    ContinuousLinearMap.ext fun w => rfl
  have hF' : (sliceLinearization J hh Φ δ ξ).IsFredholm := hslice ▸ hF
  obtain ⟨hfin, hdim⟩ :=
    finrank_ker_of_surjective (heightLinearization J hh Φ δ ξ) (hsurj.comp hι) hF'
  refine ⟨h, hh, Φ, Ψ, δ, ξ, ⟨x, y, z, v, V₀, W₀, ρ, R₀, hsm, hc, hq0, hδ, hs, h0⟩,
    hsurj.comp hι, hfin, ?_, hF'⟩
  rw [hdim, show ((heightLinearization J hh Φ δ ξ).comp
      (ContinuousLinearMap.inr ℝ ℝ (RectangleW d hh))).toLinearMap.index = μ from
    (congrArg (fun L => L.toLinearMap.index) hslice).trans (hindex hq₁ hu μ hμ),
    Module.finrank_self]
  rfl

end FloerTheory.RectangleSigns

end
