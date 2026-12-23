import Canon.Lemmas.IntegralTransform.BaseChange.Mate
import Canon.Lemmas.IntegralTransform.BaseChange.Pointwise

/-!
# Adjunctions times a quasicategory

An adjunction of quasicategories times the identity of a further quasicategory is an adjunction,
and fixing a vertex of the further factor is compatible with the two adjunctions: the base-change
map of that square is invertible.  This is the setting of the projection formula, whose map is
natural in two variables.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatProduct (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- The product of two quasicategories. -/
def timesQCat (C E : SSet.QCat.{u}) : SSet.QCat.{u} :=
  ⟨C.obj ⊗ E.obj,
    { hornFilling' := fun _ _ σ₀ h0 hn => by
        have := C.property
        have := E.property
        obtain ⟨a, ha⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ fst _ _)
        obtain ⟨b, hb⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ snd _ _)
        exact ⟨lift a b, CartesianMonoidalCategory.hom_ext _ _
          (by rw [Category.assoc, lift_fst, ha]) (by rw [Category.assoc, lift_snd, hb])⟩ }⟩

variable {C D : SSet.QCat.{u}}

/-- The product of a functor with the identity of a quasicategory. -/
def timesMap (F : C ⟶ D) (E : SSet.QCat.{u}) : timesQCat C E ⟶ timesQCat D E :=
  ObjectProperty.homMk (F.hom ▷ E.obj)

/-- Fixing a vertex of the second factor. -/
def sliceMap (C : SSet.QCat.{u}) {E : SSet.QCat.{u}} (n : E.obj _⦋0⦌) : C ⟶ timesQCat C E :=
  ObjectProperty.homMk (lift (𝟙 C.obj) (SSet.const n))

/-- Fixing a vertex of the first factor. -/
def rowMap {C : SSet.QCat.{u}} (E : SSet.QCat.{u}) (x : C.obj _⦋0⦌) : E ⟶ timesQCat C E :=
  ObjectProperty.homMk (lift (SSet.const x) (𝟙 E.obj))

/-- Fixing the second coordinate commutes with a functor in the first. -/
theorem sliceMap_timesMap (F : C ⟶ D) {E : SSet.QCat.{u}} (n : E.obj _⦋0⦌) :
    sliceMap C n ≫ timesMap F E = F ≫ sliceMap D n := by
  refine ObjectProperty.hom_ext _ ?_
  ext m p
  rfl

/-- A transformation, extended by the identity of a factor. -/
def timesHomotopy {X Y S : SSet.{u}} (h : X ⊗ S ⟶ Y) (E : SSet.{u}) :
    (X ⊗ E) ⊗ S ⟶ Y ⊗ E :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ h) (fst _ _ ≫ snd _ _)

/-- An end of an extended transformation is the product with the end. -/
theorem lift_const_timesHomotopy {X Y S : SSet.{u}} (v : S _⦋0⦌) (h : X ⊗ S ⟶ Y)
    (E : SSet.{u}) :
    lift (𝟙 _) (SSet.const v) ≫ timesHomotopy h E = (lift (𝟙 X) (SSet.const v) ≫ h) ▷ E := by
  ext m p <;> rfl

/-- Extension by a factor commutes with restriction along a map into the parameters. -/
theorem whiskerLeft_timesHomotopy {X Y S T : SSet.{u}} (j : T ⟶ S) (h : X ⊗ S ⟶ Y)
    (E : SSet.{u}) :
    ((X ⊗ E) ◁ j) ≫ timesHomotopy h E = timesHomotopy ((X ◁ j) ≫ h) E := by
  ext m p <;> rfl

section

variable {l : C ⟶ D} {r : D ⟶ C} {u : C.obj ⊗ Δ[1] ⟶ C.obj} {c : D.obj ⊗ Δ[1] ⟶ D.obj}

/-- The extended unit starts at the identity. -/
theorem unit_ι₀ (u₀ : ι₀ ≫ u = (𝟙 C : C ⟶ C).hom) (E : SSet.QCat.{u}) :
    ι₀ ≫ timesHomotopy u E.obj = (𝟙 (timesQCat C E) : timesQCat C E ⟶ timesQCat C E).hom :=
  (lift_const_timesHomotopy _ _ _).trans
    ((congrArg (· ▷ E.obj) u₀).trans (MonoidalCategory.id_whiskerRight _ _))

/-- The extended unit ends at the composite of the extended functors. -/
theorem unit_ι₁ (u₁ : ι₁ ≫ u = (l ≫ r).hom) (E : SSet.QCat.{u}) :
    ι₁ ≫ timesHomotopy u E.obj = (timesMap l E ≫ timesMap r E).hom :=
  (lift_const_timesHomotopy _ _ _).trans
    ((congrArg (· ▷ E.obj) u₁).trans (MonoidalCategory.comp_whiskerRight _ _ _))

/-- The extended counit starts at the composite of the extended functors. -/
theorem counit_ι₀ (c₀ : ι₀ ≫ c = (r ≫ l).hom) (E : SSet.QCat.{u}) :
    ι₀ ≫ timesHomotopy c E.obj = (timesMap r E ≫ timesMap l E).hom :=
  (lift_const_timesHomotopy _ _ _).trans
    ((congrArg (· ▷ E.obj) c₀).trans (MonoidalCategory.comp_whiskerRight _ _ _))

/-- The extended counit ends at the identity. -/
theorem counit_ι₁ (c₁ : ι₁ ≫ c = (𝟙 D : D ⟶ D).hom) (E : SSet.QCat.{u}) :
    ι₁ ≫ timesHomotopy c E.obj = (𝟙 (timesQCat D E) : timesQCat D E ⟶ timesQCat D E).hom :=
  (lift_const_timesHomotopy _ _ _).trans
    ((congrArg (· ▷ E.obj) c₁).trans (MonoidalCategory.id_whiskerRight _ _))

/-- The extension of the prism of the first triangle identity. -/
theorem left_prism (σ : C.obj ⊗ Δ[2] ⟶ D.obj)
    (hσ : (C.obj ◁ stdSimplex.δ 2) ≫ σ = u ≫ l.hom ∧
      (C.obj ◁ stdSimplex.δ 0) ≫ σ = (l.hom ▷ Δ[1]) ≫ c ∧
      (C.obj ◁ stdSimplex.δ 1) ≫ σ = fst C.obj Δ[1] ≫ l.hom) (E : SSet.QCat.{u}) :
    ∃ σ' : (timesQCat C E).obj ⊗ Δ[2] ⟶ (timesQCat D E).obj,
      ((timesQCat C E).obj ◁ stdSimplex.δ 2) ≫ σ' =
          timesHomotopy u E.obj ≫ (timesMap l E).hom ∧
        ((timesQCat C E).obj ◁ stdSimplex.δ 0) ≫ σ' =
          ((timesMap l E).hom ▷ Δ[1]) ≫ timesHomotopy c E.obj ∧
        ((timesQCat C E).obj ◁ stdSimplex.δ 1) ≫ σ' =
          fst (timesQCat C E).obj Δ[1] ≫ (timesMap l E).hom := by
  refine ⟨timesHomotopy σ E.obj, (whiskerLeft_timesHomotopy _ _ _).trans ?_,
    (whiskerLeft_timesHomotopy _ _ _).trans ?_, (whiskerLeft_timesHomotopy _ _ _).trans ?_⟩
  · rw [hσ.1]; ext m p <;> rfl
  · rw [hσ.2.1]; ext m p <;> rfl
  · rw [hσ.2.2]; ext m p <;> rfl

/-- The extension of the prism of the second triangle identity. -/
theorem right_prism (τ : D.obj ⊗ Δ[2] ⟶ C.obj)
    (hτ : (D.obj ◁ stdSimplex.δ 2) ≫ τ = (r.hom ▷ Δ[1]) ≫ u ∧
      (D.obj ◁ stdSimplex.δ 0) ≫ τ = c ≫ r.hom ∧
      (D.obj ◁ stdSimplex.δ 1) ≫ τ = fst D.obj Δ[1] ≫ r.hom) (E : SSet.QCat.{u}) :
    ∃ τ' : (timesQCat D E).obj ⊗ Δ[2] ⟶ (timesQCat C E).obj,
      ((timesQCat D E).obj ◁ stdSimplex.δ 2) ≫ τ' =
          ((timesMap r E).hom ▷ Δ[1]) ≫ timesHomotopy u E.obj ∧
        ((timesQCat D E).obj ◁ stdSimplex.δ 0) ≫ τ' =
          timesHomotopy c E.obj ≫ (timesMap r E).hom ∧
        ((timesQCat D E).obj ◁ stdSimplex.δ 1) ≫ τ' =
          fst (timesQCat D E).obj Δ[1] ≫ (timesMap r E).hom := by
  refine ⟨timesHomotopy τ E.obj, (whiskerLeft_timesHomotopy _ _ _).trans ?_,
    (whiskerLeft_timesHomotopy _ _ _).trans ?_, (whiskerLeft_timesHomotopy _ _ _).trans ?_⟩
  · rw [hτ.1]; ext m p <;> rfl
  · rw [hτ.2.1]; ext m p <;> rfl
  · rw [hτ.2.2]; ext m p <;> rfl

end

/-- Fixing a vertex carries a transformation to the extended one. -/
theorem slice_timesHomotopy (h : C.obj ⊗ Δ[1] ⟶ D.obj) {E : SSet.QCat.{u}} (n : E.obj _⦋0⦌) :
    ((sliceMap C n).hom ▷ Δ[1]) ≫ timesHomotopy h E.obj = h ≫ (sliceMap D n).hom := by
  ext m p <;> rfl

/-- A square of equalities between adjunctions whose units correspond under the vertical functors
has an equality as base-change map. -/
theorem mateEquiv_eqToHom {C' D' : SSet.QCat.{u}} {g : C ⟶ C'} {g' : D ⟶ D'} {l : C ⟶ D}
    {r : D ⟶ C} {l' : C' ⟶ D'} {r' : D' ⟶ C'} (adj : Bicategory.Adjunction l r)
    (adj' : Bicategory.Adjunction l' r') (el : g ≫ l' = l ≫ g') (er : r ≫ g = g' ≫ r')
    (u : C.obj ⊗ Δ[1] ⟶ C.obj) (u' : C'.obj ⊗ Δ[1] ⟶ C'.obj) (u₀ : ι₀ ≫ u = (𝟙 C : C ⟶ C).hom)
    (u₁ : ι₁ ≫ u = (l ≫ r).hom) (u₀' : ι₀ ≫ u' = (𝟙 C' : C' ⟶ C').hom)
    (u₁' : ι₁ ≫ u' = (l' ≫ r').hom) (hu : adj.unit = twoCell u u₀ u₁)
    (hu' : adj'.unit = twoCell u' u₀' u₁') (hg : (g.hom ▷ Δ[1]) ≫ u' = u ≫ g.hom) :
    Bicategory.mateEquiv adj adj' (eqToHom el) = eqToHom er := by
  refine Bicategory.mateEquiv_eqToHom_of_unit adj adj' el er
    ((Category.comp_id g).trans (Category.id_comp g).symm)
    ((Category.assoc g l' r').symm.trans ((congrArg (· ≫ r') el).trans ((Category.assoc l g' r').trans
      ((congrArg (l ≫ ·) er.symm).trans (Category.assoc l r g).symm)))) ?_
  rw [hu, hu', whiskerLeft_twoCell u' u₀' u₁' g
    (by rw [ι₀_comp_assoc, u₀']; rfl) (by rw [ι₁_comp_assoc, u₁']; rfl),
    twoCell_whiskerRight u u₀ u₁ g (by rw [← Category.assoc, u₀]; rfl)
    (by rw [← Category.assoc, u₁]; rfl)]
  have h₁' : ι₁ ≫ (g.hom ▷ Δ[1]) ≫ u' = ((l ≫ r) ≫ g).hom := by
    rw [hg, ← Category.assoc, u₁]
    rfl
  have h₀' : ι₀ ≫ u ≫ g.hom = (g ≫ 𝟙 C').hom := by
    rw [← hg, ι₀_comp_assoc, u₀']
    rfl
  refine (twoCell_comp_eqToHom _ _ _ _ h₁').trans
    (Eq.trans ?_ (eqToHom_comp_twoCell _ _ _ _ h₀').symm)
  congr 1

/-- An adjunction of quasicategories times a quasicategory, compatibly with fixing a vertex of
that quasicategory. -/
theorem exists_timesAdjunction {l : C ⟶ D} {r : D ⟶ C} (adj : Bicategory.Adjunction l r)
    (E : SSet.QCat.{u}) :
    ∃ adjE : Bicategory.Adjunction (timesMap l E) (timesMap r E), ∀ n : E.obj _⦋0⦌,
      IsIso (Bicategory.mateEquiv adj adjE
        (eqToHom (sliceMap_timesMap l n) : sliceMap C n ≫ timesMap l E ⟶ l ≫ sliceMap D n)) := by
  obtain ⟨u, u₀, u₁, hu⟩ := exists_twoCell_eq adj.unit
  obtain ⟨c, c₀, c₁, hc⟩ := exists_twoCell_eq adj.counit
  obtain ⟨σ, hσ⟩ := (leftZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
    (by rw [hu, hc]; exact adj.left_triangle)
  obtain ⟨τ, hτ⟩ := (rightZigzag_twoCell_iff u c u₀ u₁ c₀ c₁).1
    (by rw [hu, hc]; exact adj.right_triangle)
  refine ⟨{
    unit := twoCell (timesHomotopy u E.obj) (unit_ι₀ u₀ E) (unit_ι₁ u₁ E)
    counit := twoCell (timesHomotopy c E.obj) (counit_ι₀ c₀ E) (counit_ι₁ c₁ E)
    left_triangle := (leftZigzag_twoCell_iff _ _ _ _ _ _).2 (left_prism σ hσ E)
    right_triangle := (rightZigzag_twoCell_iff _ _ _ _ _ _).2 (right_prism τ hτ E) },
    fun n => ?_⟩
  rw [mateEquiv_eqToHom adj _ (sliceMap_timesMap l n) (sliceMap_timesMap r n).symm u
    (timesHomotopy u E.obj) u₀ u₁ _ _ hu.symm rfl (slice_timesHomotopy u n)]
  infer_instance

end InfinityCat.TwoCells
