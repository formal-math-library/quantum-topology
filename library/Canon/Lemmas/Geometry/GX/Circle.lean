/-
Two `(G, X)`-structures on the circle.
-/
import Canon.Lemmas.Geometry.GX.Developing
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Two structures on the circle

The circle `ℝ/ℤ` is the orbit space of the real line by the group `ℤ` of integer translations.

* `GX.circleTranslation`: the structure of the circle modelled on the line with its group of
  translations, defined by the identity of the line; the integer translations act through
  themselves.
* `GX.circleDilation c`: for `c ≠ 0`, the structure of the circle modelled on the line with the
  group of dilations `x ↦ u * x`, `u ≠ 0`, defined by the map `t ↦ exp (c * t)`; the translation
  by `n` acts through the dilation by `exp (c * n)`.
-/

namespace GX

open Topology Set Filter

/-- The projection of the real line onto the circle `ℝ/ℤ` is a quotient covering map for the
group of integer translations. -/
theorem isQuotientCoveringMap_coe_addCircle :
    IsQuotientCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ))
      (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative

/-- An integer translation of the line, as an element of the group of all translations. -/
def circleTranslationHom :
    Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative (AddSubgroup.zmultiples (1 : ℝ)).subtype

/-- The structure of the circle `ℝ/ℤ` modelled on the real line with its group of translations,
whose charts are the local inverses of the projection `ℝ → ℝ/ℤ` and the charts compatible with
them. -/
noncomputable def circleTranslation : Structure (Multiplicative ℝ) ℝ (AddCircle (1 : ℝ)) :=
  Structure.ofDeveloping isQuotientCoveringMap_coe_addCircle
    (Homeomorph.refl ℝ).isLocalHomeomorph circleTranslationHom fun _ _ => rfl

/-- The dilation of the line by `exp (c * n)`, for an integer translation `n`. -/
noncomputable def circleDilationHom (c : ℝ) :
    Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) →* ℝˣ where
  toFun γ := Units.mk0 (Real.exp (c * (γ.toAdd : ℝ))) (Real.exp_ne_zero _)
  map_one' := by
    ext
    change Real.exp (c * ((0 : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)) = 1
    rw [AddSubgroup.coe_zero, mul_zero, Real.exp_zero]
  map_mul' γ γ' := by
    ext
    change Real.exp (c * ((γ.toAdd + γ'.toAdd : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)) =
      Real.exp (c * (γ.toAdd : ℝ)) * Real.exp (c * (γ'.toAdd : ℝ))
    rw [AddSubgroup.coe_add, mul_add, Real.exp_add]

/-- The map `t ↦ exp (c * t)` of the line is a local homeomorphism when `c ≠ 0`. -/
theorem isLocalHomeomorph_exp_mul {c : ℝ} (hc : c ≠ 0) :
    IsLocalHomeomorph fun t : ℝ => Real.exp (c * t) :=
  (Real.isOpenEmbedding_exp.comp (Homeomorph.mulLeft₀ c hc).isOpenEmbedding).isLocalHomeomorph

/-- The structure of the circle `ℝ/ℤ` modelled on the real line with the group of dilations
`x ↦ u * x`, `u ≠ 0`, whose charts are the local inverses of the projection `ℝ → ℝ/ℤ` followed
by `t ↦ exp (c * t)` and the charts compatible with them. -/
noncomputable def circleDilation {c : ℝ} (hc : c ≠ 0) : Structure ℝˣ ℝ (AddCircle (1 : ℝ)) :=
  Structure.ofDeveloping isQuotientCoveringMap_coe_addCircle (isLocalHomeomorph_exp_mul hc)
    (circleDilationHom c) fun γ e => by
      change Real.exp (c * ((γ.toAdd : ℝ) + e)) = Real.exp (c * (γ.toAdd : ℝ)) * Real.exp (c * e)
      rw [mul_add, Real.exp_add]

/-- Two translations of the line that agree at a point are equal. -/
theorem eq_of_smul_eq_smul_translation {g h : Multiplicative ℝ} {x : ℝ} (hx : g • x = h • x) :
    g = h := by
  have h1 : g.toAdd + x = h.toAdd + x := hx
  exact Multiplicative.toAdd.injective (add_right_cancel h1)

/-- Two dilations of the line that agree at a point other than `0` are equal. -/
theorem eq_of_smul_eq_smul_dilation {u v : ℝˣ} {x : ℝ} (hx0 : x ≠ 0) (hx : u • x = v • x) :
    u = v := by
  have h1 : (u : ℝ) * x = (v : ℝ) * x := hx
  exact Units.ext (mul_right_cancel₀ hx0 h1)

/-- The group of translations of the line is rigid: two translations that agree on a nonempty
set are equal. -/
theorem rigid_translation (g h : Multiplicative ℝ) (U : Set ℝ) (_ : IsOpen U) (hU : U.Nonempty)
    (hgh : ∀ x ∈ U, g • x = h • x) : g = h := by
  obtain ⟨x, hx⟩ := hU
  exact eq_of_smul_eq_smul_translation (hgh x hx)

/-- The group of dilations of the line is rigid: two dilations that agree on a nonempty open
set are equal. -/
theorem rigid_dilation (u v : ℝˣ) (U : Set ℝ) (hU : IsOpen U) (hU' : U.Nonempty)
    (huv : ∀ x ∈ U, u • x = v • x) : u = v := by
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ U, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy⟩ := hU'
    have : U = {0} := Subset.antisymm (fun x hx => hcon x hx) (by
      rintro _ rfl
      rwa [← hcon y hy])
    exact not_isOpen_singleton (0 : ℝ) (this ▸ hU)
  exact eq_of_smul_eq_smul_dilation hx0 (huv x hx)

end GX
