import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Composites in a left fibration over given triangles

* `SSet.leftFibrations.exists_composite`: two composable edges of a left fibration have a composite
  over any composite of their images.
* `SSet.leftFibrations.exists_comparison`: two edges out of one vertex are joined over any
  comparison of their images.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- Composable edges of a left fibration have a composite over any composite of their images. -/
theorem leftFibrations.exists_composite (hq : leftFibrations q) {x y z : X _⦋0⦌} (e : Edge x y)
    (e' : Edge y z) {b : Edge (q.app _ x) (q.app _ z)}
    (c : Edge.CompStruct (e.map q) (e'.map q) b) :
    ∃ e'' : Edge x z, q.app _ e''.edge = b.edge ∧ Nonempty (Edge.CompStruct e e' e'') := by
  have := hq _ (leftHornInclusions.intro (n := 1) 1 (by decide))
  have w : stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm e'.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      e'.src_eq]
  have sq : CommSq (horn₂₁.isPushout.desc (yonedaEquiv.symm e.edge) (yonedaEquiv.symm e'.edge) w)
      Λ[2, 1].ι q (yonedaEquiv.symm c.simplex) := ⟨horn₂₁.isPushout.hom_ext (by
    rw [IsPushout.inl_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂,
      yonedaEquiv_symm_comp]
    rfl) (by
    rw [IsPushout.inr_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀,
      yonedaEquiv_symm_comp]
    rfl)⟩
  let t := yonedaEquiv sq.lift
  have ht : ∀ i, X.δ i t = yonedaEquiv (stdSimplex.δ i ≫ sq.lift) := fun i => by
    rw [stdSimplex.yonedaEquiv_δ_comp]
  have h₂ : X.δ 2 t = e.edge := by
    rw [ht, ← horn.ι_ι (i := (1 : Fin 3)) 2 (by decide), Category.assoc, sq.fac_left,
      IsPushout.inl_desc, Equiv.apply_symm_apply]
  have h₀ : X.δ 0 t = e'.edge := by
    rw [ht, ← horn.ι_ι (i := (1 : Fin 3)) 0 (by decide), Category.assoc, sq.fac_left,
      IsPushout.inr_desc, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (X.δ 1 t) ?_ ?_, ?_, ⟨Edge.CompStruct.mk t h₂ h₀ rfl⟩⟩
  · exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl t).symm.trans
      ((congrArg (X.δ 1) h₂).trans e.src_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).trans
      ((congrArg (X.δ 0) h₀).trans e'.tgt_eq)
  · change q.app _ (X.δ 1 t) = _
    rw [δ_naturality_apply, ← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply, c.d₁]

/-- Two edges out of one vertex of a left fibration are joined by an edge over any edge joining
their images. -/
theorem leftFibrations.exists_comparison (hq : leftFibrations q) {x y z : X _⦋0⦌} (e : Edge x y)
    (e'' : Edge x z) {b : Edge (q.app _ y) (q.app _ z)}
    (c : Edge.CompStruct (e.map q) b (e''.map q)) :
    ∃ e' : Edge y z, q.app _ e'.edge = b.edge ∧ Nonempty (Edge.CompStruct e e' e'') := by
  have := hq _ (leftHornInclusions.intro (n := 1) 0 (by decide))
  have w : stdSimplex.δ 1 ≫ yonedaEquiv.symm e.edge =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm e''.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      e''.src_eq]
  have sq : CommSq (horn₂₀.isPushout.desc (yonedaEquiv.symm e.edge) (yonedaEquiv.symm e''.edge) w)
      Λ[2, 0].ι q (yonedaEquiv.symm c.simplex) := ⟨horn₂₀.isPushout.hom_ext (by
    rw [IsPushout.inl_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂,
      yonedaEquiv_symm_comp]
    rfl) (by
    rw [IsPushout.inr_desc_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁,
      yonedaEquiv_symm_comp]
    rfl)⟩
  let t := yonedaEquiv sq.lift
  have ht : ∀ i, X.δ i t = yonedaEquiv (stdSimplex.δ i ≫ sq.lift) := fun i => by
    rw [stdSimplex.yonedaEquiv_δ_comp]
  have h₂ : X.δ 2 t = e.edge := by
    rw [ht, ← horn.ι_ι (i := (0 : Fin 3)) 2 (by decide), Category.assoc, sq.fac_left,
      IsPushout.inl_desc, Equiv.apply_symm_apply]
  have h₁ : X.δ 1 t = e''.edge := by
    rw [ht, ← horn.ι_ι (i := (0 : Fin 3)) 1 (by decide), Category.assoc, sq.fac_left,
      IsPushout.inr_desc, Equiv.apply_symm_apply]
  refine ⟨Edge.mk (X.δ 0 t) ?_ ?_, ?_, ⟨Edge.CompStruct.mk t h₂ rfl h₁⟩⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm.trans
      ((congrArg (X.δ 0) h₂).trans e.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm.trans
      ((congrArg (X.δ 0) h₁).trans e''.tgt_eq)
  · change q.app _ (X.δ 0 t) = _
    rw [δ_naturality_apply, ← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply, c.d₀]

end SSet
