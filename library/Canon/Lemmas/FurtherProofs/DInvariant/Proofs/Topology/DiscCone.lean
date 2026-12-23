import Canon.Lemmas.Surface.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extending null-homotopic loops over the disc

The closed unit disc `Metric.closedBall (0 : ℂ) 1` is the cone on its boundary circle: the map
`(t, u) ↦ (1 - t) u` from `[0,1] × Circle` onto the disc is a quotient map that collapses
`{1} × Circle` to the centre.  Hence a homotopy from a loop `γ` to a constant loop descends to a
continuous map of the disc that restricts to `γ` on the boundary circle.

## Main statements

* `FurtherProofs.DInvariant.Circle.isQuotientMap_coneMap`: the cone map is a quotient map.
* `FurtherProofs.DInvariant.Circle.exists_extension_closedBall_of_nullhomotopic`: a null-homotopic
  loop extends over the disc.
* `FurtherProofs.DInvariant.Circle.nullhomotopic_iff_exists_extension_closedBall`: a loop is
  null-homotopic exactly when it extends over the disc.
* `Manifold3.IsProperDiscRel B D`: `D` is an embedded disc that meets the subset `B` exactly in its
  boundary circle. -/

open Topology unitInterval

namespace FurtherProofs.DInvariant.Circle

open _root_.Circle

/-- The cone map `(t, u) ↦ (1 - t) u` from `[0,1] × Circle` to the closed unit disc. -/
noncomputable def coneMap : C(I × Circle, Metric.closedBall (0 : ℂ) 1) where
  toFun p := ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [p.1.2.1, p.1.2.2]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

theorem coneMap_coe (p : I × Circle) :
    (coneMap p : ℂ) = ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ) := rfl

theorem norm_coneMap (p : I × Circle) : ‖(coneMap p : ℂ)‖ = 1 - (p.1 : ℝ) := by
  rw [coneMap_coe, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg]
  linarith [p.1.2.2]

/-- The cone map restricted to `{0} × Circle` is the boundary inclusion. -/
theorem coneMap_zero (u : Circle) : coneMap (0, u) = toClosedBall u := by
  apply Subtype.ext
  rw [coneMap_coe]
  simp [toClosedBall]

/-- The cone map is surjective. -/
theorem surjective_coneMap : Function.Surjective coneMap := by
  intro z
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  by_cases h0 : (z : ℂ) = 0
  · refine ⟨(1, 1), Subtype.ext ?_⟩
    rw [coneMap_coe, h0]
    simp
  · have hpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 h0
    refine ⟨(⟨1 - ‖(z : ℂ)‖, by constructor <;> linarith⟩,
      ⟨(z : ℂ) / ‖(z : ℂ)‖, by
        rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
          norm_div, Complex.norm_real, norm_norm, div_self hpos.ne']⟩), Subtype.ext ?_⟩
    rw [coneMap_coe]
    have hne : ((‖(z : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    change ((1 - (1 - ‖(z : ℂ)‖) : ℝ) : ℂ) * ((z : ℂ) / ‖(z : ℂ)‖) = z
    rw [sub_sub_cancel]
    field_simp

/-- The cone map is a quotient map. -/
theorem isQuotientMap_coneMap : IsQuotientMap coneMap :=
  (coneMap.continuous.isClosedMap).isQuotientMap coneMap.continuous surjective_coneMap

/-- Two points with the same image under the cone map are equal or both lie over the centre. -/
theorem eq_or_of_coneMap_eq {p q : I × Circle} (h : coneMap p = coneMap q) :
    p = q ∨ (p.1 = 1 ∧ q.1 = 1) := by
  have hn : (1 : ℝ) - p.1 = 1 - q.1 := by rw [← norm_coneMap, ← norm_coneMap, h]
  have h1 : (p.1 : ℝ) = q.1 := by linarith
  have h1' : p.1 = q.1 := Subtype.ext h1
  by_cases hp : (p.1 : ℝ) = 1
  · right
    exact ⟨Subtype.ext hp, Subtype.ext (h1 ▸ hp)⟩
  · left
    have hc : (coneMap p : ℂ) = coneMap q := by rw [h]
    rw [coneMap_coe, coneMap_coe, h1] at hc
    have hne : ((1 - (q.1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have : (1 : ℝ) - q.1 ≠ 0 := by
        rw [← h1]
        intro h0
        exact hp (by linarith)
      exact_mod_cast this
    have h2 : (p.2 : ℂ) = q.2 := mul_left_cancel₀ hne hc
    exact Prod.ext h1' (Circle.ext h2)

/-- A null-homotopic loop extends to a continuous map of the closed unit disc. -/
theorem exists_extension_closedBall_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    {γ : C(Circle, X)} (h : γ.Nullhomotopic) :
    ∃ g : C(Metric.closedBall (0 : ℂ) 1, X), ∀ u : Circle, g (toClosedBall u) = γ u := by
  obtain ⟨c, ⟨H⟩⟩ := h
  -- the homotopy is constant on the fibres of the cone map
  have hfib : ∀ p q : I × Circle, coneMap p = coneMap q → H p = H q := by
    intro p q hpq
    rcases eq_or_of_coneMap_eq hpq with rfl | ⟨hp, hq⟩
    · rfl
    · have e1 : H p = c := by
        have := H.apply_one p.2
        rw [← hp] at this
        simpa using this
      have e2 : H q = c := by
        have := H.apply_one q.2
        rw [← hq] at this
        simpa using this
      rw [e1, e2]
  let g : Metric.closedBall (0 : ℂ) 1 → X := fun z => H (Function.surjInv surjective_coneMap z)
  have hg : ∀ p, g (coneMap p) = H p := fun p =>
    hfib _ _ (Function.surjInv_eq surjective_coneMap (coneMap p))
  have hcont : Continuous g := by
    rw [isQuotientMap_coneMap.continuous_iff]
    have : g ∘ coneMap = H := funext hg
    rw [this]
    exact H.continuous
  refine ⟨⟨g, hcont⟩, fun u => ?_⟩
  change g (toClosedBall u) = γ u
  rw [← coneMap_zero, hg]
  exact H.apply_zero u

/-- A loop is null-homotopic exactly when it extends to a continuous map of the closed unit
disc. -/
theorem nullhomotopic_iff_exists_extension_closedBall {X : Type*} [TopologicalSpace X]
    (γ : C(Circle, X)) :
    γ.Nullhomotopic ↔
      ∃ g : C(Metric.closedBall (0 : ℂ) 1, X), ∀ u : Circle, g (toClosedBall u) = γ u := by
  constructor
  · exact exists_extension_closedBall_of_nullhomotopic
  · rintro ⟨g, hg⟩
    have e : γ = g.comp toClosedBall := by
      ext u
      exact (hg u).symm
    rw [e]
    exact nullhomotopic_of_extends_closedBall g

end FurtherProofs.DInvariant.Circle
