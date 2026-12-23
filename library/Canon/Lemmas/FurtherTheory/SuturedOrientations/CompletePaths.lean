/-
A coherent system of a balanced diagram is determined by a complete set of paths.
-/
import Canon.Lemmas.Sutured.Orientations.Equivalent

/-!
# Complete sets of paths determine a coherent system

Choose a generator, one class of discs from it to each generator that it is joined to, and look at
the periodic classes at it.  Two coherent systems of orientations that agree on these classes agree
on every class between the generators joined to the chosen one.

## Main results

* `FurtherTheory.SuturedOrientations.hasSignRatio_one_of_completePaths`: ratios.
* `FurtherTheory.SuturedOrientations.sign_eq_of_completePaths`: signs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Sutured

noncomputable section

namespace FurtherTheory.SuturedOrientations

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- The classes of discs from the generator `x` to the generator `y`. -/
abbrev DiscClass (D : BalancedDiagram γ) (x y : D.Generator) : Type _ :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y

/-- The ratio of two systems is one on every class between generators joined to `x₀` when it is one
on a class from `x₀` to each of them and on the periodic classes at `x₀`. -/
theorem hasSignRatio_one_of_completePaths {or or' : T.Orientations} {x₀ : D.Generator}
    (hpath : ∀ y, Nonempty (DiscClass D x₀ y) → ∃ θ : DiscClass D x₀ y, HasSignRatio or or' θ 1)
    (hper : ∀ φ : DiscClass D x₀ x₀, HasSignRatio or or' φ 1) {y z : D.Generator}
    (hy : Nonempty (DiscClass D x₀ y)) (φ : DiscClass D y z) : HasSignRatio or or' φ 1 := by
  obtain ⟨θ, hθ⟩ := hpath y hy
  obtain ⟨θ', hθ'⟩ := hpath z ⟨juxtapose θ φ⟩
  obtain ⟨η, -⟩ := exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    x₀.2 z.2 θ'
  obtain ⟨ε, hε⟩ := SurfaceFloerData.exists_hasSignRatio or or' φ
  obtain ⟨e, he⟩ := SurfaceFloerData.exists_hasSignRatio or or' η
  have h1 : 1 * e = 1 := SurfaceFloerData.hasSignRatio_unique
    (SurfaceFloerData.hasSignRatio_juxtapose hθ' he) (hper _)
  have h2 : 1 * ε * e = 1 := SurfaceFloerData.hasSignRatio_unique
    (SurfaceFloerData.hasSignRatio_juxtapose (SurfaceFloerData.hasSignRatio_juxtapose hθ hε) he)
    (hper _)
  rw [one_mul] at h1 h2
  rw [h1, mul_one] at h2
  exact h2 ▸ hε

/-- **A complete set of paths determines the system.**  Two coherent systems with the same signs on a
class from `x₀` to each generator joined to it and on the periodic classes at `x₀` have the same signs
on every class between these generators. -/
theorem sign_eq_of_completePaths {or or' : T.Orientations} {x₀ : D.Generator}
    (θ : ∀ y, Nonempty (DiscClass D x₀ y) → DiscClass D x₀ y)
    (hpath : ∀ y (h : Nonempty (DiscClass D x₀ y)) J r b, J ∈ T.paths → r.IsOver (θ y h) →
      b.IsFraming (r.operator J) (stripSections D.size) (stripTargets D.size)
        (stripForms D.size) → or.sign (θ y h) J r b = or'.sign (θ y h) J r b)
    (hper : ∀ (φ : DiscClass D x₀ x₀) J r b, J ∈ T.paths → r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections D.size) (stripTargets D.size)
        (stripForms D.size) → or.sign φ J r b = or'.sign φ J r b) {y z : D.Generator}
    (hy : Nonempty (DiscClass D x₀ y)) (φ : DiscClass D y z)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct) (r : StripRep D.size D.SymProduct)
    (b : StripBorder D.size) (hJ : J ∈ T.paths) (hr : r.IsOver φ)
    (hb : b.IsFraming (r.operator J) (stripSections D.size) (stripTargets D.size)
      (stripForms D.size)) : or.sign φ J r b = or'.sign φ J r b := by
  have h := hasSignRatio_one_of_completePaths (or := or) (or' := or')
    (fun y h => ⟨θ y h, fun J r hJ hr b hb => by
      rw [Units.val_one, one_mul]; exact (hpath y h J r b hJ hr hb).symm⟩)
    (fun φ J r hJ hr b hb => by
      rw [Units.val_one, one_mul]; exact (hper φ J r b hJ hr hb).symm) hy φ J r hJ hr b hb
  rw [Units.val_one, one_mul] at h
  exact h.symm

end FurtherTheory.SuturedOrientations

end
