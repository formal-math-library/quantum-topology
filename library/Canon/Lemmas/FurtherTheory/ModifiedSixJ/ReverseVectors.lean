import Canon.Lemmas.FurtherTheory.ModifiedSixJ.TrivalentInvariance

/-!
# Multiplicity spaces after the reversal of an edge

The reversal of an edge of a labelled tetrahedron, with the dual colour in place of the colour,
identifies the families of vectors at the vertices before and after it.

## Main results

* `CategoryTheory.PivotalCategoryB.TetrahedralLabelling.bijOn_reverseVectors`: the symmetrised
  families before and after the reversal of an edge correspond.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe v u

namespace CategoryTheory.PivotalCategoryB.TetrahedralLabelling

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (L : TetrahedralLabelling C) (s : Sym2 (Fin 4))

attribute [local instance] leftDualPairing edgePairing

/-- **The reversal of an edge keeps the multiplicity spaces**: the symmetrised families of vectors
at the vertices of a labelled tetrahedron correspond, by `reverseVectors`, to those of the
tetrahedron in which the edge `s` is reversed and has the dual colour. -/
theorem bijOn_reverseVectors :
    Set.BijOn (L.reverseVectors s) {x | L.IsSymmetrized x} {x | (L.reverse s).IsSymmetrized x} := by
  have ne (τ : alternatingGroup (Fin 4)) (i j : Fin 4) (h : i ≠ j) : τ.1 i ≠ τ.1 j :=
    τ.1.injective.ne h
  let e (τ : alternatingGroup (Fin 4)) :=
    L.reverseEndIso s _ _ (ne τ 0 1 (by decide)) ⊗ᵢ
      (L.reverseEndIso s _ _ (ne τ 0 3 (by decide)) ⊗ᵢ
        L.reverseEndIso s _ _ (ne τ 0 2 (by decide)))
  have key (τ : alternatingGroup (Fin 4)) (φ : L.multiplicitySpace τ) :
      L.cyclicMap τ φ ≫ (e (τ * turn)).hom = (L.reverse s).cyclicMap τ (φ ≫ (e τ).hom) := by
    refine Eq.trans ?_ ((L.reverse s).cyclicMap_eq τ _).symm
    refine Eq.trans ?_ (rotateFirst_naturality (L.edgeObj (τ.1 1) (τ.1 0) (ne τ 1 0 (by decide))) _
      (L.edgePairing_compatible _ _ _) ((L.reverse s).edgePairing_compatible _ _ _)
      (L.reverseEndIso s _ _ (ne τ 0 1 (by decide))).hom
      (L.reverseEndIso s _ _ (ne τ 0 3 (by decide))).hom
      (L.reverseEndIso s _ _ (ne τ 0 2 (by decide))).hom φ).symm
    rw [L.cyclicMap_eq]
    rfl
  have back (τ : alternatingGroup (Fin 4)) (φ : (L.reverse s).multiplicitySpace τ) :
      (φ ≫ (e τ).inv) ≫ (e τ).hom = φ :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (e τ).inv_hom_id).trans (Category.comp_id _))
  exact ⟨fun x hx => hx.reverseVectors L s, fun x _ y _ h => funext fun τ =>
    (cancel_mono (e τ).hom).1 (congrFun h τ), fun y hy => ⟨fun τ => y τ ≫ (e τ).inv, fun τ =>
    (cancel_mono (e (τ * turn)).hom).1 ((back _ _).trans ((hy τ).trans
      ((congrArg ((L.reverse s).cyclicMap τ) (back τ (y τ))).symm.trans (key τ _).symm))),
    funext fun τ => back τ (y τ)⟩⟩

end CategoryTheory.PivotalCategoryB.TetrahedralLabelling
