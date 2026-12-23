/-
Charts along their first coordinate axis, and charts of a normed space given by translations.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Charts along the first coordinate axis

Tools for reading a map in a chart centred at a point along the first coordinate axis of the
chart, as needed to tell apart the two fold normal forms `(x₀² + γ, x₁, …)` and
`(-x₀² + γ, x₁, …)`.

## Main results

* `Manifold.axisPoint`: the point `(s, 0, …, 0)` of `ℝⁿ⁺¹`.
* `Manifold.eventually_symm_axisPoint`: what holds near the centre of a chart holds along its
  first coordinate axis near the centre.
* `Manifold.not_eventually_sq_eq_neg_sq`: near its centre and on its first coordinate axis, the
  square of the first coordinate of a chart is not minus a square.
* `Manifold.translationChart`, `Manifold.translationChart_mem_maximalAtlas`: the translation
  `x ↦ x - v` of a normed space is a chart of its maximal atlas.
* `Manifold.exists_norm_sub_le_of_mem_maximalAtlas`: a chart of the smooth maximal atlas of a
  normed space does not contract distances to a point by more than a bounded factor.
* `Manifold.cubeChart`: the coordinates `(x₀³, x₁)` of the plane, a chart that is continuous
  with a continuous inverse.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

section Axis

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- The point `(s, 0, …, 0)` of `ℝⁿ⁺¹`. -/
def axisPoint (n : ℕ) (s : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  s • EuclideanSpace.single 0 1

/-- The first coordinate of `(s, 0, …, 0)` is `s`. -/
@[simp] theorem axisPoint_zero_apply (s : ℝ) : axisPoint n s 0 = s := by
  simp [axisPoint]

/-- The other coordinates of `(s, 0, …, 0)` vanish. -/
@[simp] theorem axisPoint_succ_apply (s : ℝ) (j : Fin n) : axisPoint n s j.succ = 0 := by
  simp [axisPoint, Fin.succ_ne_zero]

/-- For `s = 0` the point `(s, 0, …, 0)` is the origin. -/
@[simp] theorem axisPoint_zero : axisPoint n 0 = 0 := by
  simp [axisPoint]

/-- The point `(s, 0, …, 0)` depends continuously on `s`. -/
theorem continuous_axisPoint : Continuous (axisPoint n) := by
  unfold axisPoint; fun_prop

/-- The point `(s, 0, …, 0)` determines `s`. -/
theorem axisPoint_injective : Function.Injective (axisPoint n) := by
  intro s t h
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h

/-- Every neighbourhood of `0` in `ℝ` contains a point other than `0`. -/
theorem exists_ne_zero_of_eventually_nhds_zero {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℝ), P s) :
    ∃ s, s ≠ 0 ∧ P s := by
  have h' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 ∧ P s :=
    eventually_mem_nhdsWithin.and (h.filter_mono nhdsWithin_le_nhds)
  exact h'.exists

/-- What holds near the centre `p` of a chart holds along the first coordinate axis of the chart
near the centre, and there the chart takes the value `(s, 0, …, 0)`. -/
theorem eventually_symm_axisPoint (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
    {p : M} (hp : p ∈ φ.source) (h0 : φ p = 0) {P : M → Prop} (h : ∀ᶠ x in 𝓝 p, P x) :
    ∀ᶠ s in 𝓝 (0 : ℝ), P (φ.symm (axisPoint n s)) ∧
      φ (φ.symm (axisPoint n s)) = axisPoint n s := by
  have h0t : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ φ.target := h0 ▸ φ.map_source hp
  have hc : Tendsto (axisPoint n) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_axisPoint (n := n)).tendsto 0
  have hsymm : Tendsto φ.symm (𝓝 0) (𝓝 p) := by
    have := φ.continuousAt_symm h0t
    rwa [ContinuousAt, ← h0, φ.left_inv hp, h0] at this
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), P (φ.symm (axisPoint n s)) := (hsymm.comp hc).eventually h
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), axisPoint n s ∈ φ.target :=
    hc.eventually (φ.open_target.mem_nhds h0t)
  filter_upwards [h1, h2] with s hs1 hs2
  exact ⟨hs1, φ.right_inv hs2⟩

/-- The curve `s ↦ φ⁻¹(s, 0, …, 0)` through the centre `p` of a chart `φ` is continuous at
`0`, where it passes through `p`. -/
theorem continuousAt_symm_axisPoint (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
    {p : M} (hp : p ∈ φ.source) (h0 : φ p = 0) :
    ContinuousAt (fun s : ℝ => φ.symm (axisPoint n s)) 0 ∧ φ.symm (axisPoint n 0) = p := by
  have h0t : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ φ.target := h0 ▸ φ.map_source hp
  refine ⟨?_, by rw [axisPoint_zero, ← h0, φ.left_inv hp]⟩
  have h1 : ContinuousAt φ.symm (axisPoint n 0) := by
    rw [axisPoint_zero]; exact φ.continuousAt_symm h0t
  exact h1.comp (continuous_axisPoint (n := n)).continuousAt

/-- Near its centre and on its first coordinate axis, the square of the first coordinate of a
chart is not minus a square. -/
theorem not_eventually_sq_eq_neg_sq (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
    {p : M} (hp : p ∈ φ.source) (h0 : φ p = 0) (u : M → ℝ)
    (h : ∀ᶠ x in 𝓝 p, (∀ j : Fin n, φ x j.succ = 0) → φ x 0 ^ 2 = -u x ^ 2) : False := by
  obtain ⟨s, hs, h1, h2⟩ := exists_ne_zero_of_eventually_nhds_zero
    (eventually_symm_axisPoint φ hp h0 h)
  have h3 := h1 (fun j => by rw [h2]; simp)
  rw [h2, axisPoint_zero_apply] at h3
  have : s ^ 2 = 0 :=
    le_antisymm (by rw [h3]; nlinarith [sq_nonneg (u (φ.symm (axisPoint n s)))]) (sq_nonneg s)
  exact hs (by simpa using this)

/-- The norm of `(s, 0, …, 0)` is `|s|`. -/
theorem norm_axisPoint (s : ℝ) : ‖axisPoint n s‖ = |s| := by
  simp [axisPoint, norm_smul]

/-- A point of `ℝⁿ⁺¹` whose coordinates after the first vanish is `(s, 0, …, 0)`, with `s` its
first coordinate. -/
theorem eq_axisPoint_of_forall_succ_eq_zero {y : EuclideanSpace ℝ (Fin (n + 1))}
    (h : ∀ j : Fin n, y j.succ = 0) : y = axisPoint n (y 0) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp [h j]

end Axis

section Translation

variable {E : Type*} [NormedAddCommGroup E]

/-- The translation `x ↦ x - v` of a normed space, as a chart defined everywhere. -/
def translationChart (v : E) : OpenPartialHomeomorph E E :=
  (Homeomorph.addRight (-v)).toOpenPartialHomeomorph

/-- The translation chart has the values `x - v`. -/
@[simp] theorem translationChart_apply (v x : E) : translationChart v x = x - v := by
  simp [translationChart, sub_eq_add_neg]

variable [NormedSpace ℝ E]

/-- The translation `x ↦ x - v` of a normed space belongs to the maximal atlas of the space,
for every degree of smoothness. -/
theorem translationChart_mem_maximalAtlas (v : E) (k : WithTop ℕ∞) :
    translationChart v ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k E := by
  refine (contDiffGroupoid k 𝓘(ℝ, E)).mem_maximalAtlas_of_mem_groupoid ?_
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid, translationChart] using
      (contDiff_id.add contDiff_const : ContDiff ℝ k fun x : E => x + -v).contDiffOn
  · have h : ⇑(Homeomorph.addRight (-v)).symm = fun x : E => x + v := by
      funext x; simp [Homeomorph.addRight]
    simpa [contDiffPregroupoid, translationChart, h] using
      (contDiff_id.add contDiff_const : ContDiff ℝ k fun x : E => x + v).contDiffOn (s := univ)

/-- The identity chart of a normed space belongs to its maximal atlas. -/
theorem refl_mem_maximalAtlas (k : WithTop ℕ∞) :
    OpenPartialHomeomorph.refl E ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k E :=
  (contDiffGroupoid k 𝓘(ℝ, E)).id_mem_maximalAtlas

/-- A chart of the smooth maximal atlas of a normed space does not contract distances to a
point of its domain by more than a bounded factor, near that point: its inverse is
differentiable. -/
theorem exists_norm_sub_le_of_mem_maximalAtlas {φ : OpenPartialHomeomorph E E}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E) {p : E} (hp : p ∈ φ.source) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 p, ‖x - p‖ ≤ C * ‖φ x - φ p‖ := by
  have h := IsManifold.compatible_of_mem_maximalAtlas hφ (refl_mem_maximalAtlas (E := E) ∞)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target := by
    simpa [contDiffPregroupoid] using h.1
  have ht : φ p ∈ φ.target := φ.map_source hp
  have hd : DifferentiableAt ℝ φ.symm (φ p) :=
    (hsymm.contDiffAt (φ.open_target.mem_nhds ht)).differentiableAt (by simp)
  obtain ⟨C, hC⟩ := hd.hasFDerivAt.isBigO_sub.bound
  refine ⟨C, ?_⟩
  have h1 : ∀ᶠ x in 𝓝 p, ‖φ.symm (φ x) - φ.symm (φ p)‖ ≤ C * ‖φ x - φ p‖ :=
    (φ.continuousAt hp).eventually hC
  filter_upwards [h1, φ.open_source.mem_nhds hp] with x hx hxs
  rwa [φ.left_inv hxs, φ.left_inv hp] at hx

end Translation

section Cube

/-- Every real number is a cube. -/
theorem cube_surjective : Function.Surjective fun t : ℝ => t ^ 3 := by
  refine Continuous.surjective (by fun_prop) (tendsto_pow_atTop (by norm_num)) ?_
  have h : (fun t : ℝ => t ^ 3) = fun t => -((-t) ^ 3) := by funext t; ring
  rw [h]
  exact tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (by norm_num)).comp tendsto_neg_atBot_atTop)

/-- The cube `t ↦ t³`, as a homeomorphism of the line. -/
def cubeHomeomorph : ℝ ≃ₜ ℝ :=
  ((Odd.strictMono_pow (by decide : Odd 3)).orderIsoOfSurjective (fun t : ℝ => t ^ 3)
    cube_surjective).toHomeomorph

/-- The homeomorphism `t ↦ t³` has the values `t³`. -/
@[simp] theorem cubeHomeomorph_apply (t : ℝ) : cubeHomeomorph t = t ^ 3 := rfl

/-- The coordinates `(x₀³, x₁)` of the plane: a chart defined everywhere, continuous with a
continuous inverse. -/
def cubeChart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  Homeomorph.toOpenPartialHomeomorph
    { toFun := fun x => !₂[x 0 ^ 3, x 1]
      invFun := fun y => !₂[cubeHomeomorph.symm (y 0), y 1]
      left_inv := fun x => by
        ext i
        fin_cases i
        · simpa using cubeHomeomorph.symm_apply_apply (x 0)
        · simp
      right_inv := fun y => by
        ext i
        fin_cases i
        · exact cubeHomeomorph.apply_symm_apply (y 0)
        · rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The first of the coordinates `(x₀³, x₁)`. -/
@[simp] theorem cubeChart_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : cubeChart x 0 = x 0 ^ 3 :=
  rfl

/-- The second of the coordinates `(x₀³, x₁)`. -/
@[simp] theorem cubeChart_apply_one (x : EuclideanSpace ℝ (Fin 2)) : cubeChart x 1 = x 1 := rfl

end Cube

end Manifold
