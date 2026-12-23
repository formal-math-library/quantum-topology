/-
Zeros of two maps with the same derivative.
-/
import Mathlib.Analysis.Calculus.Implicit

/-!
# Zeros of two maps with the same derivative

Near a point where two maps have the same derivative, which is onto, their zeros form manifolds of
the same dimension.  So if one set of zeros contains the other, they are equal.

## Main results

* `SeidelSmith.eventually_eq_zero_of_imp`
-/

open Filter Function Set Topology

namespace SeidelSmith

/-- **Zeros of two maps with the same derivative.** -/
theorem eventually_eq_zero_of_imp {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [FiniteDimensional 𝕜 Y] {f g : X → Y} {L : X →L[𝕜] Y} {x₀ : X}
    (hf : HasStrictFDerivAt f L x₀) (hg : HasStrictFDerivAt g L x₀) (hL : Surjective L)
    (hf0 : f x₀ = 0) (h : ∀ᶠ x in 𝓝 x₀, f x = 0 → g x = 0) :
    ∀ᶠ x in 𝓝 x₀, g x = 0 → f x = 0 := by
  have hr : L.range = ⊤ := LinearMap.range_eq_top.2 hL
  let φ := hf.implicitToOpenPartialHomeomorph f L hr
  let ψ := hg.implicitToOpenPartialHomeomorph g L hr
  have hφ : ∀ x, (φ x).1 = f x := hf.implicitToOpenPartialHomeomorph_fst hr
  have hψ : ∀ x, (ψ x).1 = g x := hg.implicitToOpenPartialHomeomorph_fst hr
  have hs : ∀ x, (φ x).2 = (ψ x).2 := fun x => rfl
  have hx₀ : x₀ ∈ φ.source := hf.mem_implicitToOpenPartialHomeomorph_source hr
  have h0 : φ x₀ = (0, (φ x₀).2) := Prod.ext ((hφ x₀).trans hf0) rfl
  -- the zero of `f` with the same second coordinate
  let y : X → X := fun x => φ.symm (0, (φ x).2)
  have hc : Tendsto (fun x => ((0 : Y), (φ x).2)) (𝓝 x₀) (𝓝 (φ x₀)) := by
    have h1 : ContinuousAt (fun x => ((0 : Y), (φ x).2)) x₀ :=
      continuousAt_const.prodMk (φ.continuousAt hx₀).snd
    rw [h0]
    exact h1
  have hy : Tendsto y (𝓝 x₀) (𝓝 x₀) := by
    have h1 := (φ.continuousAt_symm (φ.map_source hx₀)).tendsto.comp hc
    rwa [φ.left_inv hx₀] at h1
  filter_upwards [hc.eventually (φ.open_target.mem_nhds (φ.map_source hx₀)), hy.eventually h,
    hy.eventually (ψ.open_source.mem_nhds (hg.mem_implicitToOpenPartialHomeomorph_source hr)),
    ψ.open_source.mem_nhds (hg.mem_implicitToOpenPartialHomeomorph_source hr)] with x h1 h2 h3 h4 h5
  have h6 : φ (y x) = (0, (φ x).2) := φ.right_inv h1
  have h7 : f (y x) = 0 := by rw [← hφ, h6]
  have h8 : ψ (y x) = ψ x := Prod.ext (by rw [hψ, hψ, h2 h7, h5]) (by rw [← hs, ← hs, h6])
  rw [← ψ.injOn h3 h4 h8, h7]

end SeidelSmith
