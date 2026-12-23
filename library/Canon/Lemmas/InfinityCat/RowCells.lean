import Canon.InfinityCat.Adjunction
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# Morphisms of the first factor as transformations of rows

An edge `e : x ⟶ y` of `C` gives a transformation between the two rows `E ⟶ C × E` at `x` and
`y`.  This respects composition, and restricting an extended transformation to a row gives the
transformation of its component.  So equations between units on the slice `w ↦ (S, w)` of
`Sp × W` become equations between morphisms of the homotopy category of spectra.

## Main results

* `InfinityCat.TwoCells.rowCell`, `InfinityCat.TwoCells.rowCell_comp`, `InfinityCat.TwoCells.rowCell_congr`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatRows (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D E : SSet.QCat.{u}}

/-- The homotopy of rows of an edge. -/
def rowHomotopy (E : SSet.{u}) {n : ℕ} {X : SSet.{u}} (a : Δ[n] ⟶ X) : E ⊗ Δ[n] ⟶ X ⊗ E :=
  lift (snd E Δ[n] ≫ a) (fst E Δ[n])

/-- Restricting the rows of a simplex to a face gives the rows of the face. -/
theorem whiskerLeft_rowHomotopy (E X : SSet.{u}) {n : ℕ} (i : Fin (n + 2)) (s : X _⦋n + 1⦌) :
    (E ◁ stdSimplex.δ i) ≫ rowHomotopy E (SSet.yonedaEquiv.symm s) =
      rowHomotopy E (SSet.yonedaEquiv.symm (X.δ i s)) := by
  rw [rowHomotopy, comp_lift, rowHomotopy, whiskerLeft_snd_assoc, whiskerLeft_fst,
    stdSimplex.δ_comp_yonedaEquiv_symm]

/-- The row of a vertex. -/
theorem lift_rowHomotopy_zero (E : SSet.{u}) {X : SSet.{u}} (x : X _⦋0⦌) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 E) (SSet.const v) ≫ rowHomotopy E (SSet.yonedaEquiv.symm x) =
      lift (SSet.const x) (𝟙 E) := by
  rw [rowHomotopy, comp_lift, lift_snd_assoc, lift_fst, SSet.yonedaEquiv_symm_zero, SSet.comp_const]

theorem ι₀_rowHomotopy {x y : C.obj _⦋0⦌} (e : SSet.Edge x y) :
    ι₀ ≫ rowHomotopy E.obj (SSet.yonedaEquiv.symm e.edge) = (rowMap E x).hom := by
  have h : lift (𝟙 E.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (E.obj ◁ stdSimplex.δ (1 : Fin 2)) = ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext ⟨⟨d⟩⟩ p i
    rfl
  rw [← h, Category.assoc, whiskerLeft_rowHomotopy, e.src_eq, lift_rowHomotopy_zero]
  rfl

theorem ι₁_rowHomotopy {x y : C.obj _⦋0⦌} (e : SSet.Edge x y) :
    ι₁ ≫ rowHomotopy E.obj (SSet.yonedaEquiv.symm e.edge) = (rowMap E y).hom := by
  have h : lift (𝟙 E.obj) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (E.obj ◁ stdSimplex.δ (0 : Fin 2)) = ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext ⟨⟨d⟩⟩ p i
    rfl
  rw [← h, Category.assoc, whiskerLeft_rowHomotopy, e.tgt_eq, lift_rowHomotopy_zero]
  rfl

/-- The transformation of rows of an edge. -/
def rowCell (E : SSet.QCat.{u}) {x y : C.obj _⦋0⦌} (e : SSet.Edge x y) :
    rowMap E x ⟶ rowMap E y :=
  twoCell (rowHomotopy E.obj (SSet.yonedaEquiv.symm e.edge)) (ι₀_rowHomotopy e) (ι₁_rowHomotopy e)

/-- Composable edges give composable transformations of rows. -/
theorem rowCell_comp {x y z : C.obj _⦋0⦌} {f : SSet.Edge x y} {g : SSet.Edge y z}
    {h : SSet.Edge x z} (s : SSet.Edge.CompStruct f g h) :
    rowCell E f ≫ rowCell E g = rowCell E h :=
  (twoCell_comp_twoCell_iff _ _ _ _ _ _ _ _ _).2
    ⟨rowHomotopy E.obj (SSet.yonedaEquiv.symm s.simplex),
      (whiskerLeft_rowHomotopy E.obj C.obj 2 _).trans (by rw [s.d₂]),
      (whiskerLeft_rowHomotopy E.obj C.obj 0 _).trans (by rw [s.d₀]),
      (whiskerLeft_rowHomotopy E.obj C.obj 1 _).trans (by rw [s.d₁])⟩

/-- The row of a degenerate edge is the identity. -/
theorem rowCell_id (x : C.obj _⦋0⦌) : rowCell E (SSet.Edge.id x) = 𝟙 _ := by
  rw [← twoCell_fst (rowMap E x) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _), rowCell]
  congr 1
  change rowHomotopy E.obj (SSet.yonedaEquiv.symm (C.obj.σ 0 x)) =
    fst E.obj Δ[1] ≫ lift (SSet.const x) (𝟙 E.obj)
  rw [rowHomotopy, comp_lift, Category.comp_id, SSet.comp_const,
    ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const,
    SSet.comp_const]

/-- Edges of one class give one transformation of rows. -/
theorem rowCell_congr {x y : C.obj _⦋0⦌} {e e' : SSet.Edge x y}
    (h : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) : rowCell E e = rowCell E e' := by
  have := C.property
  obtain ⟨s⟩ := (nonempty_compStruct_iff e (SSet.Edge.id y) e').2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h))
  rw [← rowCell_comp s, rowCell_id, Category.comp_id]

/-- The row at `x` of an extended transformation is that of its component at `x`. -/
theorem row_timesHomotopy (h : C.obj ⊗ Δ[1] ⟶ D.obj) (x : C.obj _⦋0⦌) :
    ((rowMap E x).hom ▷ Δ[1]) ≫ timesHomotopy h E.obj =
      rowHomotopy E.obj (lift (SSet.const x) (𝟙 Δ[1]) ≫ h) := by
  ext m p <;> rfl

/-- A row followed by a functor on the first factor is a row. -/
theorem rowMap_timesMap (F : C ⟶ D) (x : C.obj _⦋0⦌) :
    rowMap E x ≫ timesMap F E = rowMap E (F.hom.app _ x) := by
  refine ObjectProperty.hom_ext _ ?_
  change lift (SSet.const x) (𝟙 E.obj) ≫ (F.hom ▷ E.obj) = lift (SSet.const (F.hom.app _ x)) (𝟙 E.obj)
  rw [lift_whiskerRight, SSet.const_comp]

/-- The row at `x` of an extended transformation, as a 2-cell. -/
theorem whiskerLeft_rowMap_timesHomotopy {F F' : C ⟶ D} (h : C.obj ⊗ Δ[1] ⟶ D.obj)
    (h₀ : ι₀ ≫ h = F.hom) (h₁ : ι₁ ≫ h = F'.hom)
    (k₀ : ι₀ ≫ timesHomotopy h E.obj = (timesMap F E).hom)
    (k₁ : ι₁ ≫ timesHomotopy h E.obj = (timesMap F' E).hom) (x : C.obj _⦋0⦌) :
    Bicategory.whiskerLeft (rowMap E x) (twoCell (f := timesMap F E) (g := timesMap F' E) (timesHomotopy h E.obj) k₀ k₁) =
      eqToHom (rowMap_timesMap F x) ≫ rowCell E (componentEdge h h₀ h₁ x) ≫
        eqToHom (rowMap_timesMap F' x).symm := by
  have r₀ : ι₀ ≫ ((rowMap E x).hom ▷ Δ[1]) ≫ timesHomotopy h E.obj =
      (rowMap E x ≫ timesMap F E).hom := by
    exact (ι₀_comp_assoc _ _).trans (congrArg ((rowMap E x).hom ≫ ·) k₀)
  have r₁ : ι₁ ≫ ((rowMap E x).hom ▷ Δ[1]) ≫ timesHomotopy h E.obj =
      (rowMap E x ≫ timesMap F' E).hom := by
    exact (ι₁_comp_assoc _ _).trans (congrArg ((rowMap E x).hom ≫ ·) k₁)
  have e : ((rowMap E x).hom ▷ Δ[1]) ≫ timesHomotopy h E.obj =
      rowHomotopy E.obj (SSet.yonedaEquiv.symm (componentEdge h h₀ h₁ x).edge) :=
    (row_timesHomotopy h x).trans
      (congrArg (rowHomotopy E.obj) (SSet.yonedaEquiv.symm_apply_apply _).symm)
  refine (whiskerLeft_twoCell (f := timesMap F E) (g := timesMap F' E) _ k₀ k₁ (rowMap E x)
    r₀ r₁).trans ?_
  refine Eq.trans ?_ (congrArg (eqToHom (rowMap_timesMap F x) ≫ ·)
    (twoCell_comp_eqToHom _ _ _ _ (e ▸ r₁)).symm)
  refine Eq.trans ?_ (eqToHom_comp_twoCell _ _ _ _ (e ▸ r₀)).symm
  congr 1

/-- An adjunction times a quasicategory is an adjunction whose unit is, on each row, the row of
the component of the unit. -/
theorem exists_timesAdjunction_row {l : C ⟶ D} {r : D ⟶ C} (adj : InfinityCat.Adjunction l r)
    (E : SSet.QCat.{u}) :
    ∃ adjE : Bicategory.Adjunction (timesMap l E) (timesMap r E), ∀ x : C.obj _⦋0⦌,
      Bicategory.whiskerLeft (rowMap E x) adjE.unit =
        eqToHom ((Category.comp_id _).trans rfl) ≫
          rowCell E (componentEdge (f := 𝟙 C) (g := l ≫ r) adj.unit adj.ι₀_unit adj.ι₁_unit x) ≫
          eqToHom (((rowMap_timesMap (l ≫ r) x).symm).trans rfl) := by
  obtain ⟨σ, hσ⟩ := adj.left_triangle
  obtain ⟨τ, hτ⟩ := adj.right_triangle
  refine ⟨{
    unit := twoCell (timesHomotopy adj.unit E.obj) (unit_ι₀ adj.ι₀_unit E) (unit_ι₁ adj.ι₁_unit E)
    counit := twoCell (timesHomotopy adj.counit E.obj) (counit_ι₀ adj.ι₀_counit E)
      (counit_ι₁ adj.ι₁_counit E)
    left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 (left_prism σ hσ E)
    right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 (right_prism τ hτ E) },
    fun x => ?_⟩
  exact whiskerLeft_rowMap_timesHomotopy (F := 𝟙 C) (F' := l ≫ r) adj.unit adj.ι₀_unit
    adj.ι₁_unit (unit_ι₀ adj.ι₀_unit E) (unit_ι₁ adj.ι₁_unit E) x

end InfinityCat.TwoCells
