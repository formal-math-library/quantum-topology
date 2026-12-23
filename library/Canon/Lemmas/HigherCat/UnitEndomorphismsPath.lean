import Canon.Lemmas.HigherCat.ClosedCellsValue
import Canon.Lemmas.HigherCat.UnitEndomorphisms

/-!
# Paths between the arrows of two scalars

Two morphisms of a category that are isomorphic as arrows give arrows of its classification
diagram in one path component of the space of arrows. For the vector spaces over a field `K`
the multiplications of the unit line by two nonzero scalars `a` and `b` are isomorphic as
arrows, by the identity on the sources and multiplication by `b / a` on the targets. So the
cells under the closed cells of any two nonzero scalars lie in one path component of the space
of arrows, although the closed cells themselves lie in one path component of the space of
closed cells only when the scalars are equal: a path of arrows may move the two ends, which a
path of closed cells keeps at the unit.

## Main statements

* `HigherCat.π₀_mk_isoNerveEdge_eq`: isomorphic arrows lie in one path component.
* `HigherCat.vectGamma.π₀_mk_toCell_scalarCell_eq`: the cells under the closed cells of two
  nonzero scalars lie in one path component.
* `HigherCat.closedCells.π₀_mk_toCell_closedCellsMap_eq`: maps of closed cells respect the
  path components of the cells under them.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- Two morphisms of a category that are isomorphic as arrows give arrows of its classification
diagram in one path component of the space of arrows. -/
theorem π₀_mk_isoNerveEdge_eq {C : Type u} [Category.{v} C] {a b a' b' : C} (f : a ⟶ b)
    (g : a' ⟶ b') (e : ComposableArrows.mk₁ f ≅ ComposableArrows.mk₁ g) :
    SSet.π₀.mk (isoNerveEdge f) = SSet.π₀.mk (isoNerveEdge g) :=
  SSet.π₀.sound (nerve.edgeMk
    (CoreHom.mk e : Core.mk (ComposableArrows.mk₁ f) ⟶ Core.mk (ComposableArrows.mk₁ g)))

namespace TensorFamily

variable {K : Type u} [Field K]

/-- Multiplications of the unit line compose by multiplying the scalars. -/
theorem scalarEnd_comp (E : TensorFamily K 0) (a b : K) :
    scalarEnd E a ≫ scalarEnd E b = scalarEnd E (b * a) := by
  refine Hom.ext_of_atoms (fun _ : Fin 1 => {1}) singleton_one_eq fun _ => ?_
  change (scalarEnd E b).app {1} ∘ₗ (scalarEnd E a).app {1} = _
  rw [scalarEnd_app, scalarEnd_app, scalarEnd_app]
  ext y
  simp [mul_smul]

/-- Multiplication of the unit line by `1` is the identity. -/
theorem scalarEnd_one (E : TensorFamily K 0) : scalarEnd E 1 = 𝟙 (unitObj E) := by
  refine Hom.ext_of_atoms (fun _ : Fin 1 => {1}) singleton_one_eq fun _ => ?_
  rw [scalarEnd_app, one_smul]
  rfl

/-- Multiplication of the unit line by a nonzero scalar is an isomorphism, with inverse the
multiplication by the inverse scalar. -/
noncomputable def scalarEndUnitIso (E : TensorFamily K 0) {a : K} (ha : a ≠ 0) :
    unitObj E ≅ unitObj E where
  hom := scalarEnd E a
  inv := scalarEnd E a⁻¹
  hom_inv_id := by rw [scalarEnd_comp, inv_mul_cancel₀ ha, scalarEnd_one]
  inv_hom_id := by rw [scalarEnd_comp, mul_inv_cancel₀ ha, scalarEnd_one]

/-- The multiplications of the unit line by two nonzero scalars `a` and `b` are isomorphic as
arrows: the square with the identity on the sources and multiplication by `b / a` on the
targets commutes. -/
noncomputable def scalarEndArrowIso (E : TensorFamily K 0) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    ComposableArrows.mk₁ (scalarEnd E a) ≅ ComposableArrows.mk₁ (scalarEnd E b) :=
  ComposableArrows.isoMk₁ (Iso.refl _) (scalarEndUnitIso E (div_ne_zero hb ha)) (by
    change scalarEnd E a ≫ scalarEnd E (b / a) = 𝟙 _ ≫ scalarEnd E b
    rw [scalarEnd_comp, div_mul_cancel₀ b ha, Category.id_comp])

end TensorFamily

/-- The cells under the closed cells of two nonzero scalars lie in one path component of the
space of arrows of the vector spaces. -/
theorem vectGamma.π₀_mk_toCell_scalarCell_eq (K : Type u) [Field K] (E : TensorFamily K 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    SSet.π₀.mk ((closedCells.toCell (n := 0) 1 (vectGamma K) (zeroIndex 0)).app (op ⦋0⦌)
        (vectGamma.scalarCell K E a)) =
      SSet.π₀.mk ((closedCells.toCell (n := 0) 1 (vectGamma K) (zeroIndex 0)).app (op ⦋0⦌)
        (vectGamma.scalarCell K E b)) :=
  (congrArg SSet.π₀.mk (gammaNerve.toCell_closedCell (tensorFamilyGamma K)
    (TensorFamily.scalarEnd E a))).trans
    ((π₀_mk_isoNerveEdge_eq _ _ (TensorFamily.scalarEndArrowIso E ha hb)).trans
      (congrArg SSet.π₀.mk (gammaNerve.toCell_closedCell (tensorFamilyGamma K)
        (TensorFamily.scalarEnd E b))).symm)

/-- A map of functors out of Segal's category sends two closed cells whose cells lie in one
path component of the space of cells to closed cells with the same property. -/
theorem closedCells.π₀_mk_toCell_closedCellsMap_eq {n : ℕ} (k : ℕ)
    {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ A')
    {c ω : (closedCells k A).Obj}
    (h : SSet.π₀.mk ((closedCells.toCell k A (zeroIndex n)).app (op ⦋0⦌) c) =
      SSet.π₀.mk ((closedCells.toCell k A (zeroIndex n)).app (op ⦋0⦌) ω)) :
    SSet.π₀.mk ((closedCells.toCell k A' (zeroIndex n)).app (op ⦋0⦌)
        (objMap (closedCellsMap k α) c)) =
      SSet.π₀.mk ((closedCells.toCell k A' (zeroIndex n)).app (op ⦋0⦌)
        (objMap (closedCellsMap k α) ω)) := by
  have key : ∀ x : (closedCells k A).Obj,
      (closedCells.toCell k A' (zeroIndex n)).app (op ⦋0⦌) (objMap (closedCellsMap k α) x) =
        ((α.app (1 : ℕ)).app (op (loopIndex k (zeroIndex n)))).app (op ⦋0⦌)
          ((closedCells.toCell k A (zeroIndex n)).app (op ⦋0⦌) x) := fun x =>
    congrArg (fun φ => φ.app (op ⦋0⦌) x) (closedCellsMap_app_toCell k α (zeroIndex n))
  rw [key c, key ω]
  exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ _))

/-- The strict model of the identity map acts on closed cells as the map to the resolution. -/
theorem symmMonoidalFun.closedCellsMap_strictify_ofNatTrans_id {n : ℕ} (k : ℕ)
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)) :
    closedCellsMap k (symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans (𝟙 A))) =
      closedCellsMap k (symmMonoidalFun.resolutionUnit A) := by
  rw [symmMonoidalFun.closedCellsMap_strictify_ofNatTrans, closedCellsMap_id, Category.id_comp]

end HigherCat
