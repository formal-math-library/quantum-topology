/-
Cartesian maps of simplicial spaces stay homotopy fibre products on the diagonals.
-/
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Proofs.SharpPullback

/-!
# Cartesian maps of simplicial spaces

A map `p : E ⟶ B` of simplicial spaces is cartesian if its naturality squares are homotopy fibre
products. Then the vertices of `E` are the homotopy fibre product of the vertices of `B` and the
diagonal of `E`: for Kan fibrations in each degree the diagonal of `p` is sharp, with the fibres of
`p`.

## Main results

* `CobordismProgram.Bisimplicial.isHomotopyPullback_vertexToDiag`: the homotopy fibre product.
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra HigherCat
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex)
open CobordismSingularities.Pullback

namespace CobordismProgram.Bisimplicial

open Descent

variable {E B : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B)

/-- The structure maps of a cartesian fibration are weak homotopy equivalences on fibres. -/
theorem isWeakEquivalence_fibreMap [∀ a, Fibration (p.app a)] {a a' : SimplexCategoryᵒᵖ}
    (θ : a ⟶ a') (h : IsHomotopyPullback (E.map θ) (p.app a) (p.app a') (B.map θ))
    (b : Δ[0] ⟶ B.obj a) : IsWeakEquivalence (fibreMap p θ (rfl : b ≫ B.map θ = _)) := by
  have h₁ := (isSharp_of_fibration (p.app a)).isHomotopyPullback (isPullback b (p.app a))
  have h₂ := (isSharp_of_fibration (p.app a')).isHomotopyPullback
    (isPullback (b ≫ B.map θ) (p.app a'))
  have hid : ∀ Z : SSet.{u}, IsWeakEquivalence (𝟙 Z) := isWeakEquivalence_id
  exact ((isHomotopyPullback_paste_iff h h₁.w).1 h₁).isWeakEquivalence_of_map h₂ (hid _) (hid _)
    (hid _) (Category.comp_id _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The vertices of a cartesian map that is a Kan fibration in each degree. -/
theorem isHomotopyPullback_vertexToDiag_of_fibration [∀ a, Fibration (p.app a)]
    (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a'),
      IsHomotopyPullback (E.map θ) (p.app a) (p.app a') (B.map θ)) :
    IsHomotopyPullback (vertexToDiag E) (p.app (op ⦋0⦌)) (diag.map p) (vertexToDiag B) := by
  have hfib : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (b : Δ[0] ⟶ B.obj a),
      IsWeakEquivalence (fibreMap p θ (rfl : b ≫ B.map θ = _)) :=
    fun θ b => isWeakEquivalence_fibreMap p θ (hp θ) b
  have hs := isSharp_diag_map p hfib
  have sq := isPullback (vertexToDiag B) (diag.map p)
  let f : E.obj (op ⦋0⦌) ⟶ (baseChange.complex (vertexToDiag B) (diag.map p) : SSet.{u}) :=
    SSet.Subcomplex.lift (CartesianMonoidalCategory.lift (vertexToDiag E) (p.app (op ⦋0⦌))) (by
      rintro l - ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (vertexToDiag_naturality p) l) x)
  have hf : IsWeakEquivalence f := by
    refine isWeakEquivalence_of_fibrewise (π := Descent.toBase _ _)
      (show IsSharp (f ≫ Descent.toBase _ _) from isSharp_of_fibration (p.app (op ⦋0⦌)))
      (hs.toBase _) fun b => ?_
    exact (isWeakEquivalence_of_bijective _ (compMap_bijective (vertexToDiag B) b
      (diag.map p))).of_comp_right (isWeakEquivalence_fibreToDiag p b hfib)
  have hid : ∀ Z : SSet.{u}, IsWeakEquivalence (𝟙 Z) := isWeakEquivalence_id
  exact (isHomotopyPullback_iff_of_isWeakEquivalence hf (hid _) (hid _) (hid _)
    (show vertexToDiag E ≫ 𝟙 _ = f ≫ toSource _ _ from Category.comp_id _)
    (show p.app (op ⦋0⦌) ≫ 𝟙 _ = f ≫ Descent.toBase _ _ from Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (vertexToDiag_naturality p) sq.w).2
      (hs.isHomotopyPullback sq)

/-- **The vertices of a cartesian map of simplicial spaces are the homotopy fibre product of those
of the base and the diagonal.** -/
theorem isHomotopyPullback_vertexToDiag
    (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a'),
      IsHomotopyPullback (E.map θ) (p.app a) (p.app a') (B.map θ)) :
    IsHomotopyPullback (vertexToDiag E) (p.app (op ⦋0⦌)) (diag.map p) (vertexToDiag B) := by
  let data := MorphismProperty.factorizationData
    (SSet.modelCategoryQuillen.J.{u}.rlp.llp.functorCategory SimplexCategoryᵒᵖ)
    (SSet.modelCategoryQuillen.J.{u}.rlp.functorCategory SimplexCategoryᵒᵖ) p
  have hi : ∀ a, IsWeakEquivalence (data.i.app a) := fun a =>
    IsWeakEquivalence.of_anodyneExtensions (data.hi a)
  have : ∀ a, Fibration (data.p.app a) := fun a => (fibration_iff _).2 (data.hp a)
  have hid : ∀ Z : SSet.{u}, IsWeakEquivalence (𝟙 Z) := isWeakEquivalence_id
  have key := isHomotopyPullback_vertexToDiag_of_fibration data.p fun {a a'} θ =>
    (isHomotopyPullback_iff_of_isWeakEquivalence (hi a) (hi a') (hid _) (hid _)
      (data.i.naturality θ) (by rw [Category.comp_id, ← NatTrans.comp_app, data.fac])
      (by rw [Category.comp_id, ← NatTrans.comp_app, data.fac])
      ((Category.comp_id _).trans (Category.id_comp _).symm) (p.naturality θ)
      (data.p.naturality θ)).1 (hp θ)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (hi _)
    (isWeakEquivalence_diag_map data.i hi) (hid _) (hid _)
    (vertexToDiag_naturality data.i) (by rw [Category.comp_id, ← NatTrans.comp_app, data.fac])
    (by rw [Category.comp_id, ← diag.map_comp, data.fac])
    ((Category.comp_id _).trans (Category.id_comp _).symm) (vertexToDiag_naturality p)
    (vertexToDiag_naturality data.p)).2 key

end CobordismProgram.Bisimplicial
