import Canon.Lemmas.LanglandsSatake.Convolution.LowestDegreeComposite
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Composites of universal maps in shifted degrees

Let `F₁ ⊣ R₁` and `F ⊣ R` be adjunctions of derived categories with triangulated right adjoints
that commute with the shifts. Let `ψ : F (V[0]) ⟶ X` have an adjunct `V[0] ⟶ R X` invertible on
cohomology in degree zero, with `R X` bounded, in non-negative degrees and with higher cohomology
in a class that `R₁` sends to degrees at least `m`. Then for `W` in non-positive degrees
`y ↦ F y ≫ ψ[m]` is a bijection from the maps `F₁ W ⟶ V[m]` to the maps `F (F₁ W) ⟶ X[m]`: the
composite of a lowest degree class of degree `m` with a universal class is universal.

## Main results

* `LanglandsSatake.homEquiv_commShiftIso_comp_map`: adjuncts of shifted maps.
* `LanglandsSatake.bijective_composite_of_isIso_homology`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w w' w'' v v' v'' u u' u''

namespace LanglandsSatake

section Adjunct

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ] {F : C ⥤ D}
  {R : D ⥤ C} (adj : F ⊣ R) [F.CommShift ℤ] [R.CommShift ℤ] [adj.CommShift ℤ]

/-- The adjunct of a shifted map is the shifted adjunct. -/
theorem homEquiv_commShiftIso_comp_map (m : ℤ) {V : C} {X : D} (ψ : F.obj V ⟶ X) :
    adj.homEquiv _ _ ((F.commShiftIso m).hom.app V ≫ ψ⟦m⟧' ) =
      (adj.homEquiv V X ψ)⟦m⟧' ≫ (R.commShiftIso m).inv.app X := by
  simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  rw [Adjunction.shift_unit_app adj m V]
  simp

end Adjunct

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  {C : Type u''} [Category.{v''} C] [Abelian C] [HasDerivedCategory.{w''} C]
  {F₁ : DerivedCategory A ⥤ DerivedCategory B} {R₁ : DerivedCategory B ⥤ DerivedCategory A}
  (adj₁ : F₁ ⊣ R₁) [R₁.CommShift ℤ] [R₁.IsTriangulated]
  {F : DerivedCategory B ⥤ DerivedCategory C} {R : DerivedCategory C ⥤ DerivedCategory B}
  (adj : F ⊣ R) [F.CommShift ℤ] [R.CommShift ℤ] [adj.CommShift ℤ]
  (S : ObjectProperty B) [S.IsClosedUnderIsomorphisms]

include adj₁ in
/-- **A class of degree `m` followed by a universal class.** -/
theorem bijective_composite_of_isIso_homology (m : ℤ)
    (hR₁ : ∀ Y, S Y → (R₁.obj ((singleFunctor B 0).obj Y)).IsGE m) (hzero : ∀ Y, IsZero Y → S Y)
    {V : B} {X : DerivedCategory C} [(R.obj X).IsGE 0] {b : ℤ} [(R.obj X).IsLE b]
    (hX : ∀ i, 1 ≤ i → S ((homologyFunctor B i).obj (R.obj X)))
    (ψ : F.obj ((singleFunctor B 0).obj V) ⟶ X)
    (hψ : IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _ ψ)))
    (W : DerivedCategory A) [W.IsLE 0] :
    Function.Bijective fun y : F₁.obj W ⟶ ((singleFunctor B 0).obj V)⟦m⟧ =>
      F.map y ≫ (F.commShiftIso m).hom.app _ ≫ ψ⟦m⟧' := by
  let φ := adj.homEquiv _ _ ((F.commShiftIso m).hom.app ((singleFunctor B 0).obj V) ≫ ψ⟦m⟧' )
  have hφ : φ = (adj.homEquiv _ _ ψ)⟦m⟧' ≫ (R.commShiftIso m).inv.app X :=
    homEquiv_commShiftIso_comp_map adj m ψ
  have : (((singleFunctor B 0).obj V)⟦m⟧).IsGE (-m) := TStructure.t.isGE_shift _ 0 m (-m) (by omega)
  have : (((singleFunctor B 0).obj V)⟦m⟧).IsLE (-m) := TStructure.t.isLE_shift _ 0 m (-m) (by omega)
  have : ((R.obj X)⟦m⟧).IsGE (-m) := TStructure.t.isGE_shift _ 0 m (-m) (by omega)
  have : ((R.obj X)⟦m⟧).IsLE (b - m) := TStructure.t.isLE_shift _ b m (b - m) (by omega)
  have : TStructure.t.IsGE ((R ⋙ shiftFunctor (DerivedCategory B) m).obj X) (-m) :=
    ‹((R.obj X)⟦m⟧).IsGE (-m)›
  have : TStructure.t.IsLE ((R ⋙ shiftFunctor (DerivedCategory B) m).obj X) (b - m) :=
    ‹((R.obj X)⟦m⟧).IsLE (b - m)›
  have : (R.obj (X⟦m⟧)).IsGE (-m) :=
    TStructure.t.isGE_of_iso ((R.commShiftIso m).app X).symm (-m)
  have : (R.obj (X⟦m⟧)).IsLE (b - m) :=
    TStructure.t.isLE_of_iso ((R.commShiftIso m).app X).symm (b - m)
  have hS : ∀ i, -m + 1 ≤ i → S ((homologyFunctor B i).obj (R.obj (X⟦m⟧))) := fun i hi =>
    S.prop_of_iso ((homologyFunctor B i).mapIso ((R.commShiftIso m).app X) ≪≫
      ((homologyFunctor B 0).shiftIso m i (m + i) rfl).app (R.obj X)).symm (hX (m + i) (by omega))
  have hiso : IsIso ((homologyFunctor B (-m)).map φ) := by
    rw [hφ, Functor.map_comp]
    have : IsIso ((homologyFunctor B (-m)).map ((adj.homEquiv _ _ ψ)⟦m⟧' )) :=
      (NatIso.isIso_map_iff ((homologyFunctor B 0).shiftIso m (-m) 0 (by omega)) _).2 hψ
    infer_instance
  have h := bijective_comp_map_of_isIso_homology R₁ S (-m) (b := b - m) (fun Y hY => by simpa using hR₁ Y hY)
    hzero hS φ hiso W
  have e : (fun y : F₁.obj W ⟶ ((singleFunctor B 0).obj V)⟦m⟧ =>
      F.map y ≫ (F.commShiftIso m).hom.app _ ≫ ψ⟦m⟧' ) =
      (adj.homEquiv _ _).symm ∘ (adj₁.homEquiv _ _).symm ∘
        (fun f => f ≫ R₁.map φ) ∘ adj₁.homEquiv _ _ := by
    funext y
    simp only [Function.comp_apply, Equiv.eq_symm_apply]
    rw [Adjunction.homEquiv_naturality_left]
    exact Adjunction.homEquiv_naturality_right adj₁ y φ
  rw [e]
  exact (adj.homEquiv _ _).symm.bijective.comp ((adj₁.homEquiv _ _).symm.bijective.comp
    (h.comp (adj₁.homEquiv _ _).bijective))

end LanglandsSatake

end
