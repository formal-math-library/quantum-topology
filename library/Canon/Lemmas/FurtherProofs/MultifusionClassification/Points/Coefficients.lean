/-
The morphisms from values of the central functor to the unit in a base change.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.ActMul
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.Cofree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Character
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.UnitAlgebra

/-!
# Morphisms to the unit in a base change

Let `Φ : X ⟶ Y` be a base change of linear Gray monoids along a braided functor `t : E ⥤ E'`, and
let the object `A` of `E` represent the morphisms from values of the central functor of `X` to the
unit.  Then `t A` represents the morphisms from values of the central functor of `Y` to the unit, on
the values of `t`.

## Main results

* `FurtherProofs.MultifusionClassification.IsBaseChange.bijective_unit`: the morphisms from the
  values of a base change to values of the central functor.
* `FurtherProofs.MultifusionClassification.IsBaseChange.bijective_pushCentral`: the morphisms from
  values of the central functor to the unit.
-/

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

/-! ### Base changes at the unit -/

section

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'} [t.Braided]
  [t.Additive] [t.Linear k] {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'}
  {Φ : X ⟶ restricted t Y}

/-- Acting on a unit changes nothing. -/
private theorem cell_actRight_unit (D : LinearGrayCat.{w, u} k ι) {i : ι} {b : D.hom i i}
    (hb : b = D.unit i) {z z' : D.EndUnit i} (θ : z ⟶ z') :
    cell ((D.actRight b).map θ) = cell θ := by
  rw [cell_actRight, hb, rightCell_unit]

/-- The map on 2-morphisms with coefficients, at the unit. -/
private theorem cell_coefficientMap {a : E} {s : E'} (ε : t.obj a ⟶ s) {i : ι}
    {z : X.toGrayCat.EndUnit i} (η : z ⟶ (X.central.fn i).obj a)
    {η' : z ⟶ 𝟙 _ ≫ (centralAct X (X.toGrayCat.unit i)).obj a} (h : cell η = cell η') :
    cell (coefficientMap Φ ε η') = cell ((Φ.functor.endMap i).map η ≫
      (Φ.compat.iso i).hom.app a ≫ (Y.central.fn i).map ε) := by
  have hb := Φ.functor.obj_unit i
  refine cell_comp ?_ ((cell_eqToHom_comp _ _).trans ((cell_whiskerLeft_eq _ _).trans ?_))
  · exact (congrArg (mapCell _) h.symm).trans (cell_castEnd _ _).symm
  · have h1 : arr (((Φ.functor.fn i i).map (X.toGrayCat.unit i) (X.toGrayCat.unit i)).obj (𝟙 _)) =
      idArr _ := congrArg arr ((Φ.functor.fn i i).map_id _)
    rw [h1, lwhisker_id]
    exact cell_comp ((cell_centralActIso Φ _ a).trans (cell_actRight_unit Y.toGrayCat hb _))
      (cell_actRight_unit Y.toGrayCat hb _)

/-- **The morphisms from the values of a base change** to the values of the central functor. -/
theorem IsBaseChange.bijective_unit (h : IsBaseChange Φ) {a : E} {s : E'} (ε : t.obj a ⟶ s)
    (hε : IsUniversalArrow t ε) {i : ι} (z : X.toGrayCat.EndUnit i) :
    Function.Bijective fun η : z ⟶ (X.central.fn i).obj a =>
      (Φ.functor.endMap i).map η ≫ (Φ.compat.iso i).hom.app a ≫ (Y.central.fn i).map ε := by
  have h1 : arr ((X.central.fn i).obj a) =
      arr (𝟙 _ ≫ (centralAct X (X.toGrayCat.unit i)).obj a) := by
    rw [Bicategory.Strict.id_comp]
    exact ((arr_actRight _ _ _).trans (rightArr_unit _ _)).symm
  have h2 := h.bijective (x := X.toGrayCat.unit i) z (𝟙 _) ε hε
  refine ⟨fun η₁ η₂ h3 => ?_, fun θ => ?_⟩
  · refine eq_of_cell ((cell_castCell η₁ rfl h1).symm.trans (Eq.trans ?_ (cell_castCell η₂ rfl h1)))
    refine congrArg cell (h2.1 (eq_of_cell ?_))
    rw [cell_coefficientMap ε η₁ (cell_castCell _ _ _).symm,
      cell_coefficientMap ε η₂ (cell_castCell _ _ _).symm]
    exact congrArg cell h3
  · have h3 : arr ((Y.central.fn i).obj s) = arr (((Φ.functor.fn i i).map _ _).obj (𝟙 _) ≫
        (centralAct Y (Φ.functor.obj i i (X.toGrayCat.unit i))).obj s) := by
      rw [(Φ.functor.fn i i).map_id, Bicategory.Strict.id_comp]
      refine Eq.trans ?_ (arr_actRight _ _ _).symm
      rw [Φ.functor.obj_unit i]
      exact (rightArr_unit _ _).symm
    obtain ⟨η, hη⟩ := h2.2 (castCell θ (arr_castEnd _ _) h3)
    refine ⟨castCell η rfl h1.symm, eq_of_cell ?_⟩
    refine ((cell_coefficientMap ε _ (cell_castCell η rfl h1.symm)).symm.trans
      (congrArg cell hη)).trans (cell_castCell _ _ _)

end

/-! ### Morphisms to the unit -/

section

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {D : Type u₁} [Category.{v₁} D]
  [MonoidalCategory D] {E' : Type u₂} [Category.{v₂} E'] [MonoidalCategory E'] {D' : Type u₃}
  [Category.{v₃} D'] [MonoidalCategory D'] {J : E ⥤ D} [J.Monoidal] {t : E ⥤ E'} [t.Monoidal]
  {K : E' ⥤ D'} [K.Monoidal] {Ψ : D ⥤ D'} [Ψ.Monoidal] (κ : J ⋙ Ψ ≅ t ⋙ K)

/-- The tensor product of two morphisms to the unit, evaluated in both orders. -/
private theorem map_slice_comp (hκ : NatTrans.IsMonoidal κ.hom) {A R : E} (χ : J.obj A ⟶ 𝟙_ D)
    (ρ : t.obj R ⟶ 𝟙_ E') {X : E} (h : X ⟶ A ⊗ R) :
    Ψ.map (Etale.IsCofree.slice χ h) ≫ κ.hom.app R ≫ K.map ρ ≫ Functor.OplaxMonoidal.η K =
      κ.hom.app X ≫ K.map (t.map h ≫ FreeMod.evalAt t ρ A) ≫ push Ψ κ χ := by
  have h1 := hκ.tensor A R
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Category.assoc] at h1
  have h2 := κ.hom.naturality h
  rw [K.map_comp, Category.assoc, Etale.IsCofree.slice, Ψ.map_comp, Category.assoc]
  rw [Functor.comp_map, Functor.comp_map] at h2
  rw [← reassoc_of% h2]
  refine congrArg (_ ≫ ·) ?_
  rw [← cancel_epi (Ψ.map (Functor.LaxMonoidal.μ J A R)),
    ← cancel_epi (Functor.LaxMonoidal.μ Ψ _ _), reassoc_of% h1, ← K.map_comp_assoc,
    FreeMod.μ_evalAt]
  have h3 : Functor.LaxMonoidal.μ Ψ (J.obj A) (J.obj R) ≫ Ψ.map (Functor.LaxMonoidal.μ J A R) ≫
      Ψ.map (Functor.OplaxMonoidal.δ J A R ≫ χ ▷ J.obj R ≫ (λ_ (J.obj R)).hom) =
        (Ψ.map χ ≫ Functor.OplaxMonoidal.η Ψ) ▷ Ψ.obj (J.obj R) ≫ (λ_ _).hom := by
    rw [← Ψ.map_comp, Functor.Monoidal.μ_δ_assoc, Ψ.map_comp, Functor.Monoidal.map_leftUnitor]
    simp
  rw [reassoc_of% h3, ← hom_comp_push Ψ κ, K.map_comp, Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.map_rightUnitor, Category.assoc,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, ← rightUnitor_naturality, ← leftUnitor_naturality,
    whisker_exchange_assoc, ← unitors_equal, comp_whiskerRight_assoc,
    MonoidalCategory.tensorHom_def_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

/-- The morphisms between values of `t` are the morphisms from values of `K` to the unit, if `A`
represents the morphisms to the unit along `J` and `Ψ` has coefficients in `R`. -/
private theorem bijective_map_push (hκ : NatTrans.IsMonoidal κ.hom) {A A' R R' : E}
    [ExactPairing A A'] [ExactPairing R' R] {χ : J.obj A ⟶ 𝟙_ D}
    (hχ : ∀ X : E, Function.Bijective fun g : X ⟶ A => J.map g ≫ χ) {ρ : t.obj R ⟶ 𝟙_ E'}
    (hρ : ∀ X : E, Function.Bijective fun g : X ⟶ R => t.map g ≫ ρ) {X : E}
    (hΨ : Function.Bijective fun g : J.obj X ⟶ J.obj R => Ψ.map g ≫ κ.hom.app R ≫ K.map ρ) :
    Function.Bijective fun g : t.obj X ⟶ t.obj A => K.map g ≫ push Ψ κ χ := by
  have h1 := bijective_map_evalAt t ρ hρ X (W := A) (W' := A')
  have h2 : Function.Bijective fun h : X ⟶ A ⊗ R => Etale.IsCofree.slice χ h :=
    Etale.IsCofree.slice_bijective (U := J) hχ R'
  rw [← Function.Bijective.of_comp_iff _ h1]
  have h3 : (fun g : t.obj X ⟶ t.obj A => K.map g ≫ push Ψ κ χ) ∘
      (fun h : X ⟶ A ⊗ R => t.map h ≫ FreeMod.evalAt t ρ A) =
        (Iso.homCongr (κ.app X) (Functor.Monoidal.εIso K).symm ∘
          fun g : J.obj X ⟶ J.obj R => Ψ.map g ≫ κ.hom.app R ≫ K.map ρ) ∘
            fun h : X ⟶ A ⊗ R => Etale.IsCofree.slice χ h := by
    funext h
    refine (cancel_epi (κ.hom.app X)).1 ((map_slice_comp κ hκ χ ρ h).symm.trans ?_)
    simp [Iso.homCongr]
  rw [h3]
  exact ((Equiv.bijective _).comp hΨ).comp h2

end

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E'] [Preadditive E']
  [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'} [t.Braided] [t.Additive]
  [t.Linear k] {X : CentralCat.{w, u} k (Fin 1) E} {Y : CentralCat.{w, u} k (Fin 1) E'}

/-- **The morphisms from values of the central functor to the unit** in a base change. -/
theorem IsBaseChange.bijective_pushCentral {Φ : X ⟶ restricted t Y} (h : IsBaseChange Φ)
    {A A' R R' : E} [ExactPairing A A'] [ExactPairing R' R]
    {χ : (X.central.fn 0).obj A ⟶ 𝟙_ (X.toGrayCat.EndUnit 0)}
    (hχ : ∀ Z : E, Function.Bijective fun g : Z ⟶ A => (X.central.fn 0).map g ≫ χ)
    {ρ : t.obj R ⟶ 𝟙_ E'} (hρ : IsUniversalArrow t ρ) (Z : E) :
    Function.Bijective fun g : t.obj Z ⟶ t.obj A =>
      (Y.central.fn 0).map g ≫ pushCentral (Y := restricted t Y) Φ χ :=
  bijective_map_push (t := t) (K := Y.central.fn 0) (A' := A') (R' := R') (Φ.compat.iso 0)
    (Φ.compat.isMonoidal 0) hχ hρ (h.bijective_unit ρ hρ _)

end FurtherProofs.MultifusionClassification
