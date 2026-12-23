import Canon.Lemmas.SatakeTheory.RankOne.Algebra.Homology.DerivedCategory.QuasiIsoSquare

/-!
# A square of derived functors from its mate

A natural map `r₀ ⋙ M ⟶ T ⋙ r₁` of functors of complexes whose mate is a quasi-isomorphism gives
an isomorphism of the composites of derived functors when `M` and `T` induce equivalences: both
composites in the mate have right adjoints, which then agree.  For the transform of D-modules on
an abelian variety this says that it commutes with forgetting the connection.

## Main results

* `LanglandsSpectral.RankOne.nonempty_iso_square_of_mate`: the categorical step.
* `LanglandsSpectral.RankOne.nonempty_iso_descend_square`: the square on derived categories.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

open CategoryTheory Limits CochainComplex
open SatakeTheory.RankOne (IsQuasiIsoSquare)

namespace LanglandsSpectral.RankOne

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- Adjunctions related by equivalences through an isomorphism of the left adjoints are related
through the right adjoints. -/
theorem nonempty_iso_square_of_mate {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D'] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj' : L' ⊣ R') (Φ : C ⥤ C') [Φ.IsEquivalence]
    (F : D ⥤ D') [F.IsEquivalence] (i : L ⋙ F ≅ Φ ⋙ L') :
    Nonempty (R ⋙ Φ ≅ F ⋙ R') := by
  let eΦ := Φ.asEquivalence
  let eF := F.asEquivalence
  -- both composites are right adjoints of `L ⋙ F`
  let a₁ : L ⋙ F ⊣ eF.inverse ⋙ R := adj.comp eF.toAdjunction
  let a₂ : L ⋙ F ⊣ R' ⋙ eΦ.inverse := (eΦ.toAdjunction.comp adj').ofNatIsoLeft i.symm
  let j : eF.inverse ⋙ R ≅ R' ⋙ eΦ.inverse := a₁.rightAdjointUniq a₂
  exact ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight eF.unitIso _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight j Φ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft R' eΦ.counitIso ≪≫ Functor.rightUnitor _)⟩

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {C' : Type u₃} [Category.{v₃} C'] [Abelian C'] {D' : Type u₄} [Category.{v₄} D'] [Abelian D']
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} C']
  [HasDerivedCategory.{w₄} D']
  {l₀ : C ⥤ D} {r₀ : D ⥤ C} [l₀.Additive] [PreservesFiniteLimits l₀] [PreservesFiniteColimits l₀]
  [r₀.Additive] [PreservesFiniteLimits r₀] [PreservesFiniteColimits r₀]
  {l₁ : C' ⥤ D'} {r₁ : D' ⥤ C'} [l₁.Additive] [PreservesFiniteLimits l₁]
  [PreservesFiniteColimits l₁] [r₁.Additive] [PreservesFiniteLimits r₁] [PreservesFiniteColimits r₁]

/-- **The square on derived categories.**  If the mate of `e` is a quasi-isomorphism and both
functors induce equivalences, the derived functors commute with the right adjoints. -/
theorem nonempty_iso_descend_square {adj₀ : l₀ ⊣ r₀} {adj₁ : l₁ ⊣ r₁}
    {M : CochainComplex C ℤ ⥤ CochainComplex C' ℤ} [MapsQuasiIsos M] [(descend M).IsEquivalence]
    {T : CochainComplex D ℤ ⥤ CochainComplex D' ℤ} [MapsQuasiIsos T] [(descend T).IsEquivalence]
    {e : r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
      T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ)} (h : IsQuasiIsoSquare adj₀ adj₁ e) :
    Nonempty (r₀.mapDerivedCategory ⋙ descend M ≅ descend T ⋙ r₁.mapDerivedCategory) := by
  have hiso : ∀ X, IsIso (adj₀.mapDerived.squareMate adj₁.mapDerived (descendSquare e) X) := by
    intro X
    let K := DerivedCategory.Q.objPreimage X
    let τ : l₁.mapDerivedCategory.obj ((descend M).obj (DerivedCategory.Q.obj K)) ⟶ _ :=
      adj₀.mapDerived.squareMate adj₁.mapDerived (descendSquare e) (DerivedCategory.Q.obj K)
    have : IsIso τ := by
      have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (h.mate K)
      dsimp only [τ]
      rw [squareMate_descendSquare]
      exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this inferInstance)
    let i : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
    exact IsIso.of_isIso_fac_left (h := τ ≫ (descend T).map (l₀.mapDerivedCategory.map i.hom))
      (adj₀.mapDerived.squareMate_naturality adj₁.mapDerived (descendSquare e) i.hom)
  exact nonempty_iso_square_of_mate adj₀.mapDerived adj₁.mapDerived (descend M) (descend T)
    (NatIso.ofComponents
      (fun X => @asIso _ _ _ _ (adj₀.mapDerived.squareMate adj₁.mapDerived (descendSquare e) X)
        (hiso X))
      fun f => adj₀.mapDerived.squareMate_naturality adj₁.mapDerived (descendSquare e) f).symm

end LanglandsSpectral.RankOne

end
