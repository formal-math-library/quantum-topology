/-
Anti-self-dual matrix forms in a chart as systems for the curvature estimates.
-/
import Canon.Lemmas.Gauge.ChartBridge.Duality
import Canon.Lemmas.Gauge.CurvatureEstimates.SpecialUnitary

/-!
# From matrix forms in a chart to the curvature estimates

Forms with values in the Lie algebra of `SU(2)`, as matrices, satisfy the coordinate equation of
anti-self-duality exactly when their coordinates in Euclidean three-space do.  In a chart with
positive frame such forms then make up a system on every part with compact closure in the chart.

## Main results

* `Gauge.ChartBridge.antiSelfDual_map`: linear maps preserve the coordinate equation.
* `Gauge.ChartBridge.antiSelfDual_su2Coord_iff`: matrices and coordinates.
* `Gauge.ChartBridge.exists_isSystem_of_chart`: the system.
-/

open Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates

noncomputable section

namespace Gauge.ChartBridge

/-- Linear maps preserve the coordinate equation of anti-self-duality; conjugation is one. -/
theorem antiSelfDual_map {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (L : V →ₗ[ℝ] V') {F : Fin 4 → Fin 4 → V} {G : Fin 4 → Fin 4 → ℝ} {ρ : ℝ}
    (h : ∀ p q, ρ • ∑ r, ∑ s, (G p r * G q s) • F r s = -dualForm F p q) (p q : Fin 4) :
    ρ • ∑ r, ∑ s, (G p r * G q s) • L (F r s) = -dualForm (fun i j => L (F i j)) p q := by
  rw [← map_dualForm, ← map_neg, ← h p q]
  simp only [map_smul, map_sum]

/-- The curvature of the coordinates of a form with values in the Lie algebra, as a matrix. -/
theorem su2Matrix_curv_su2Coord {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {A : Fin n → Space n → Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (hmem : ∀ i, ∀ x ∈ U, A i x ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    {x : Space n} (hx : x ∈ U) (i j : Fin n) :
    su2Matrix (curv su2Bracket (fun i y => su2Coord (A i y)) i j x) =
      pd i (A j) x - pd j (A i) x + (A i x * A j x - A j x * A i x) := by
  rw [su2Matrix_curv
    fun k => differentiableAt_of_contDiffOn hU (contDiffOn_su2Coord (hA k)) hx]
  rw [pd_congr hU (g := A j) (fun y hy => su2Matrix_su2Coord (hmem j y hy)) hx,
    pd_congr hU (g := A i) (fun y hy => su2Matrix_su2Coord (hmem i y hy)) hx,
    su2Matrix_su2Coord (hmem i x hx), su2Matrix_su2Coord (hmem j x hx)]

/-- A form with values in the Lie algebra satisfies the coordinate equation of anti-self-duality
exactly when its coordinates do. -/
theorem antiSelfDual_su2Coord_iff {U : Set (Space 4)} (hU : IsOpen U)
    {A : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (hmem : ∀ i, ∀ x ∈ U, A i x ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    {x : Space 4} (hx : x ∈ U) (G : Fin 4 → Fin 4 → ℝ) (ρ : ℝ) :
    (∀ p q, ρ • ∑ r, ∑ s, (G p r * G q s) • curv su2Bracket (fun i y => su2Coord (A i y)) r s x =
        -dualForm (fun i j => curv su2Bracket (fun i y => su2Coord (A i y)) i j x) p q) ↔
      ∀ p q, ρ • ∑ r, ∑ s,
        (G p r * G q s) • (pd r (A s) x - pd s (A r) x + (A r x * A s x - A s x * A r x)) =
          -dualForm
            (fun i j => pd i (A j) x - pd j (A i) x + (A i x * A j x - A j x * A i x)) p q := by
  have e := su2Matrix_curv_su2Coord hU hA hmem hx
  refine ⟨fun h p q => ?_, fun h p q => ?_⟩
  · have h2 := antiSelfDual_map su2Matrix.toLinearMap h p q
    simpa only [LinearIsometry.coe_toLinearMap, e] using h2
  · have h2 := antiSelfDual_map (su2Coord : _ →ₗ[ℝ] Space 3) h p q
    simpa only [ContinuousLinearMap.coe_coe, ← e, su2Coord_su2Matrix] using h2

/-- **The system in a chart.**  Anti-self-dual forms with values in the Lie algebra of `SU(2)`,
given in matrices on an open part `U` with compact closure inside a positive part `W` of a chart,
are a system in their coordinates. -/
theorem exists_isSystem_of_chart {ι M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M) {e : OpenPartialHomeomorph M (Space 4)}
    {W K U : Set (Space 4)} (hW : IsOpen W) (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    (hKW : K ⊆ W) (hpos : ∀ z ∈ W, IsPositiveAt o e z)
    (hgram : ∀ p q, ContDiffOn ℝ ∞ (fun z => gram g e z p q) W)
    {A : ι → Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ c i, ContDiffOn ℝ ∞ (A c i) U)
    (hmem : ∀ c i, ∀ z ∈ U, A c i z ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hASD : ∀ c, ∀ z ∈ U, ∀ p q, √(gram g e z).det • ∑ r, ∑ s,
      ((gram g e z)⁻¹ p r * (gram g e z)⁻¹ q s) •
        (pd r (A c s) z - pd s (A c r) z + (A c r z * A c s z - A c s z * A c r z)) =
      -dualForm (fun i j =>
        pd i (A c j) z - pd j (A c i) z + (A c i z * A c j z - A c j z * A c i z)) p q) :
    ∃ μ, IsSystem su2Bracket U (fun _ i j z => (gram g e z)⁻¹ i j)
      (fun _ => divCoeff (fun i j z => (gram g e z)⁻¹ i j) (fun i j z => gram g e z i j)
        (fun z => √(gram g e z).det))
      (fun c i z => su2Coord (A c i z)) μ := by
  obtain ⟨hG, hρ⟩ := contDiffOn_inv_gram g o hpos hgram
  exact exists_isSystem_of_antiSelfDual hW hU hK hUK hKW hG hgram hρ
    (fun z hz => (Real.sqrt_pos.2 ((hpos z hz).det_gram_pos g o)).ne')
    (fun i j z hz => (hpos z hz).inv_gram_symm g o i j)
    (fun z hz ξ hξ => (hpos z hz).inv_gram_pos g o hξ)
    (fun z hz k p => (hpos z hz).sum_gram_mul_inv g o k p)
    (fun c i => contDiffOn_su2Coord (hA c i))
    fun c z hz => (antiSelfDual_su2Coord_iff hU (hA c) (hmem c) hz
      (fun i j => (gram g e z)⁻¹ i j) _).2 (hASD c z hz)

end Gauge.ChartBridge

end
