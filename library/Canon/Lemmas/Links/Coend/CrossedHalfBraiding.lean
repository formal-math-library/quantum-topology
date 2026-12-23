/-
A half-braiding on the coend of the crossed sets of a group.
-/
import Canon.Lemmas.TensorCat.CrossedDualCoend
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# A half-braiding on the coend of crossed sets

The coend of the crossed sets of a group `G` is the crossed set of the pairs `(s, c)` of elements
of `G`. The bijections `((s, c), u) ↦ (c • u, (|u|⁻¹ s, c))`, for the points `u` of a crossed set
`U`, form a half-braiding on it.

* `Published.Links.Coend.crossedHalfBraiding G`: this half-braiding.
-/

open CategoryTheory MonoidalCategory CrossedRel

namespace Published.Links.Coend

variable {G : Type} [Group G]

/-- The bijection `((s, c), u) ↦ (c • u, (|u|⁻¹ s, c))`. -/
def crossedSwap (U : CrossedRel G) : CoendPt G × U.α ≃ U.α × CoendPt G where
  toFun p := (p.1.move • p.2, ⟨(U.deg p.2)⁻¹ * p.1.base, p.1.move⟩)
  invFun q := (⟨U.deg (q.2.move⁻¹ • q.1) * q.2.base, q.2.move⟩, q.2.move⁻¹ • q.1)
  left_inv p := Prod.ext (CoendPt.ext (by simp) rfl) (by simp)
  right_inv q := Prod.ext (by simp) (CoendPt.ext (by simp) rfl)

/-- The isomorphism of crossed sets `((s, c), u) ↦ (c • u, (|u|⁻¹ s, c))`. -/
def crossedSwapIso (U : CrossedRel G) : leftCoend G ⊗ U ≅ U ⊗ leftCoend G :=
  isoOfEquiv (X := leftCoend G ⊗ U) (Y := U ⊗ leftCoend G) (crossedSwap U)
    (fun g p => by
      refine Prod.ext ?_ (CoendPt.ext ?_ rfl)
      · change (g * p.1.move * g⁻¹) • g • p.2 = g • p.1.move • p.2
        rw [smul_smul, smul_smul, inv_mul_cancel_right]
      · change (U.deg (g • p.2))⁻¹ * (g * p.1.base * g⁻¹) = g * ((U.deg p.2)⁻¹ * p.1.base) * g⁻¹
        rw [U.deg_smul]
        group)
    fun p => by
      change U.deg (p.1.move • p.2) * (p.1.move * ((U.deg p.2)⁻¹ * p.1.base) * p.1.move⁻¹ *
        ((U.deg p.2)⁻¹ * p.1.base)⁻¹) = p.1.move * p.1.base * p.1.move⁻¹ * p.1.base⁻¹ * U.deg p.2
      rw [U.deg_smul]
      group

/-- The isomorphism on points. -/
theorem rel_crossedSwapIso (U : CrossedRel G) (p : CoendPt G × U.α) (q : U.α × CoendPt G) :
    Hom.rel (crossedSwapIso U).hom p q ↔
      (p.1.move • p.2, ⟨(U.deg p.2)⁻¹ * p.1.base, p.1.move⟩) = q :=
  Iff.rfl

variable (G) in
/-- The half-braiding on the coend of crossed sets given by the bijections
`((s, c), u) ↦ (c • u, (|u|⁻¹ s, c))`. -/
def crossedHalfBraiding : HalfBraiding (leftCoend G) where
  β := crossedSwapIso
  monoidal U U' := hom_ext fun p q => by
    simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
      rel_associator_inv, rel_crossedSwapIso, exists_tensor, exists_eq_left']
    simp [mul_assoc]
  naturality {U U'} f := hom_ext fun p q => by
    simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_crossedSwapIso, exists_tensor,
      exists_eq_left']
    constructor
    · rintro ⟨c, u, ⟨rfl, h⟩, rfl⟩
      exact ⟨smul_rel f _ h, by rw [deg_eq f h]⟩
    · rintro ⟨h, h'⟩
      have h₁ : Hom.rel f p.2 (p.1.move⁻¹ • q.1) := (rel_smul_left f _).1 h
      exact ⟨p.1, p.1.move⁻¹ • q.1, ⟨rfl, h₁⟩,
        Prod.ext (smul_inv_smul _ _) (by rw [← h', deg_eq f h₁])⟩

end Published.Links.Coend
