/-
Charts of subsets of a product of lines, and the cuspidal cubic.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Charts in coordinates, and the cuspidal cubic

A map `h` whose restriction to a set `U` is a topological embedding, with image the part `M ∩ W`
of a set `M`, gives a homeomorphism from `U` onto the subset of the subspace `M` cut out by `W`.
This turns a parametrization written in the coordinates of the ambient space into a homeomorphism
between subspaces.  The identity of `ℝⁿ` is such a parametrization: its partial derivatives are
the vectors of the standard basis.

The cuspidal cubic is the curve `t ↦ (t², t³)` of the plane.  It is a topological embedding of
the line with polynomial coordinates, but its velocity at `t = 0` is zero, and so is the velocity
there of every differentiable curve that runs inside it.
-/

open Set Filter Topology

namespace CoordinateChart

/-- If the restriction of `h` to `U` is a topological embedding whose image `h '' U` is the part
`M ∩ W` of a set `M`, then `h` restricts to a homeomorphism from `U` onto the subset of the
subspace `M` consisting of its points in `W`. -/
theorem exists_homeomorph_of_isEmbedding_restrict {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {U : Set X} {M W : Set Y} {h : X → Y}
    (hemb : IsEmbedding (U.domRestrict h)) (himg : h '' U = M ∩ W) :
    ∃ e : U ≃ₜ ((↑) ⁻¹' W : Set M), ∀ u : U, ((e u : M) : Y) = h u := by
  have hmem : ∀ u : U, h u ∈ M ∩ W := fun u => himg ▸ mem_image_of_mem h u.2
  let g : U → ((↑) ⁻¹' W : Set M) := fun u => ⟨⟨h u, (hmem u).1⟩, (hmem u).2⟩
  have hgc : Continuous g :=
    Continuous.subtype_mk (Continuous.subtype_mk hemb.continuous _) _
  have hg : IsEmbedding g :=
    IsEmbedding.of_comp hgc (continuous_subtype_val.comp continuous_subtype_val) hemb
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨y, hyM⟩, hyW⟩
    obtain ⟨u, hu, rfl⟩ : y ∈ h '' U := himg ▸ ⟨hyM, hyW⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  exact ⟨hg.toHomeomorphOfSurjective hsurj, fun u => rfl⟩

/-- The partial derivatives of the identity of `ℝⁿ` are the vectors of the standard basis, so
they are linearly independent. -/
theorem linearIndependent_fderiv_apply {n : ℕ} (u : Fin n → ℝ) :
    LinearIndependent ℝ fun j : Fin n => fun a : Fin n =>
      fderiv ℝ (fun w : Fin n → ℝ => w a) u (Pi.single j 1) := by
  have h : (fun j : Fin n => fun a : Fin n =>
      fderiv ℝ (fun w : Fin n → ℝ => w a) u (Pi.single j 1)) =
      fun j => Pi.basisFun ℝ (Fin n) j := by
    funext j a
    rw [(hasFDerivAt_apply (𝕜 := ℝ) a u).fderiv]
    simp [Pi.basisFun_apply]
  rw [h]
  exact (Pi.basisFun ℝ (Fin n)).linearIndependent

/-- The cuspidal cubic, as a curve in the plane with parameter in `ℝ¹`: `u ↦ (u₀², u₀³)`. -/
def cuspCurve (u : Fin 1 → ℝ) : Fin 2 → ℝ := ![u 0 ^ 2, u 0 ^ 3]

/-- The first coordinate of the cuspidal cubic is the square of the parameter. -/
theorem cuspCurve_zero (u : Fin 1 → ℝ) : cuspCurve u 0 = u 0 ^ 2 := rfl

/-- The second coordinate of the cuspidal cubic is the cube of the parameter. -/
theorem cuspCurve_one (u : Fin 1 → ℝ) : cuspCurve u 1 = u 0 ^ 3 := rfl

/-- The points `(x, y)` of the cuspidal cubic satisfy `y² = x³`. -/
theorem sq_eq_cube_of_mem_range_cuspCurve {p : Fin 2 → ℝ} (hp : p ∈ range cuspCurve) :
    p 1 ^ 2 = p 0 ^ 3 := by
  obtain ⟨u, rfl⟩ := hp
  rw [cuspCurve_zero, cuspCurve_one]
  ring

/-- Each coordinate of the cuspidal cubic is a polynomial, hence a smooth function, of the
parameter. -/
theorem contDiff_cuspCurve_apply (a : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) fun u : Fin 1 → ℝ => cuspCurve u a := by
  fin_cases a
  · exact (contDiff_apply ℝ ℝ (0 : Fin 1)).pow 2
  · exact (contDiff_apply ℝ ℝ (0 : Fin 1)).pow 3

/-- The cuspidal cubic is a topological embedding of `ℝ¹` in the plane: its second coordinate
`u ↦ u₀³` is already one, the cube being strictly increasing and continuous. -/
theorem isEmbedding_cuspCurve : IsEmbedding cuspCurve := by
  have h3 : IsEmbedding fun t : ℝ => t ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)).isEmbedding_of_ordConnected
      (isPreconnected_range (continuous_pow 3)).ordConnected
  have hc : Continuous cuspCurve := by
    refine continuous_pi fun a => ?_
    exact (contDiff_cuspCurve_apply a).continuous
  refine IsEmbedding.of_comp hc (continuous_apply (1 : Fin 2)) ?_
  exact h3.comp (Homeomorph.funUnique (Fin 1) ℝ).isEmbedding

/-- Let `φ` and `ψ` be real functions with `φ² = ψ³` near `0`, both differentiable at `0`, with
`φ 0 = 0`, `ψ 0 = 0` and `ψ' 0 = 0`.  Then `φ' 0 = 0`: the quotient `(φ t / t)²` equals
`(ψ t / t)² · ψ t`, which tends to `0`. -/
theorem deriv_eq_zero_of_sq_eq_cube {φ ψ : ℝ → ℝ} {c : ℝ} (hφ : HasDerivAt φ c 0)
    (hψ : HasDerivAt ψ 0 0) (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), φ t ^ 2 = ψ t ^ 3) : c = 0 := by
  have h1 : Tendsto (fun t : ℝ => t⁻¹ * φ t) (𝓝[≠] 0) (𝓝 c) := by
    have := hφ.tendsto_slope_zero
    simpa [hφ0] using this
  have h2 : Tendsto (fun t : ℝ => t⁻¹ * ψ t) (𝓝[≠] 0) (𝓝 0) := by
    have := hψ.tendsto_slope_zero
    simpa [hψ0] using this
  have h3 : Tendsto ψ (𝓝[≠] 0) (𝓝 0) := by
    have := hψ.continuousAt.tendsto
    rw [hψ0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun t : ℝ => (t⁻¹ * φ t) ^ 2) (𝓝[≠] 0) (𝓝 (c ^ 2)) := h1.pow 2
  have h5 : Tendsto (fun t : ℝ => (t⁻¹ * ψ t) ^ 2 * ψ t) (𝓝[≠] 0) (𝓝 (0 ^ 2 * 0)) :=
    (h2.pow 2).mul h3
  have h6 : (fun t : ℝ => (t⁻¹ * φ t) ^ 2) =ᶠ[𝓝[≠] 0] fun t => (t⁻¹ * ψ t) ^ 2 * ψ t := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
    rw [mul_pow, ht]
    ring
  have h7 : c ^ 2 = 0 ^ 2 * 0 := tendsto_nhds_unique (h4.congr' h6) h5
  have h8 : c ^ 2 = 0 := by rw [h7]; ring
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h8

end CoordinateChart
