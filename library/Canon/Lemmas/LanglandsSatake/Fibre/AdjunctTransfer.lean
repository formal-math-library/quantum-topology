import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Maps natural in an object from a unit

When one composite maps by natural split epimorphisms to the other under the right adjoint of the
outer functor, the unit of an adjunction gives maps `F G X ⟶ Z H X` natural in `X` on a property,
through which every such map at an object factors. For composites of exact functors the classes
they give are read in the derived categories.

## Main results

* `LanglandsSatake.exists_natural_adjunct`, `LanglandsSatake.exists_shifted_comp_map`
* `LanglandsSatake.shiftedHom_conj_comp`
* `LanglandsSatake.mapExactFunctor_mapExactFunctor_hom`
-/

universe w w₁ w₂ t t₁ t₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Limits DerivedCategory CategoryTheory.Abelian

noncomputable section

namespace LanglandsSatake

section Shifted

variable {D' : Type u₁} [Category.{v₁} D'] [HasShift D' ℤ]

/-- The composite of conjugate shifted maps is the conjugate of their composite. -/
theorem shiftedHom_conj_comp {X Y Z X' Y' Z' : D'} (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z')
    {i j p : ℤ} (f : ShiftedHom X Y i) (g : ShiftedHom Y Z j) (h : j + i = p) :
    ShiftedHom.comp (show ShiftedHom X' Y' i from a.inv ≫ f ≫ b.hom⟦i⟧' )
        (show ShiftedHom Y' Z' j from b.inv ≫ g ≫ c.hom⟦j⟧' ) h =
      a.inv ≫ f.comp g h ≫ c.hom⟦p⟧' := by
  have hc : (c.hom⟦j⟧' )⟦i⟧' ≫ (shiftFunctorAdd' D' j i p h).inv.app Z' =
      (shiftFunctorAdd' D' j i p h).inv.app Z ≫ c.hom⟦p⟧' :=
    (shiftFunctorAdd' D' j i p h).inv.naturality c.hom
  simp only [ShiftedHom.comp, Category.assoc, Functor.map_comp, hc]
  rw [← Functor.map_comp_assoc _ b.hom b.inv, b.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

end Shifted

section Adjunct

variable {A A₀ B B₀ C C₀ D D₀ : Type*} [Category A] [Category A₀] [Category B] [Category B₀]
  [Category C] [Category C₀] [Category D] [Category D₀]

/-- An isomorphism of functors on the objects of a property is one into a lift on a smaller
property. -/
def restrictLiftIso {PA PM : ObjectProperty A} (hM : PA ≤ PM) {PC : ObjectProperty C}
    {F F' : A ⥤ C} (e : PM.ι ⋙ F ≅ PM.ι ⋙ F') (h : ∀ X : PA.FullSubcategory, PC (F'.obj X.obj)) :
    PA.ι ⋙ F ≅ PC.lift (PA.ι ⋙ F') h ⋙ PC.ι :=
  NatIso.ofComponents (fun X => e.app ⟨X.obj, hM _ X.property⟩)
    fun {X Y} f => e.hom.naturality (X := ⟨X.obj, hM _ X.property⟩) (Y := ⟨Y.obj, hM _ Y.property⟩)
      (ObjectProperty.homMk f.hom)

/-- A natural transformation on the objects of a property gives one on the objects sent into it. -/
def restrictCompNatTrans {Q : ObjectProperty A} {PB : ObjectProperty B} {H : A ⥤ B}
    (h : ∀ X : Q.FullSubcategory, PB (H.obj X.obj)) {Z : B ⥤ B₀} {Z' : B₀ ⥤ C₀} {R' : C₀ ⥤ C}
    {F' : B ⥤ D₀} {G : D₀ ⥤ C} (τ : PB.ι ⋙ F' ⋙ G ⟶ PB.ι ⋙ Z ⋙ Z' ⋙ R') :
    Q.ι ⋙ H ⋙ F' ⋙ G ⟶ Q.ι ⋙ H ⋙ (Z ⋙ Z') ⋙ R' where
  app X := τ.app ⟨H.obj X.obj, h X⟩
  naturality {X Y} f := τ.naturality (X := ⟨H.obj X.obj, h X⟩) (Y := ⟨H.obj Y.obj, h Y⟩)
    (ObjectProperty.homMk (H.map f.hom))

/-- **Maps natural in an object from a unit.** When on the objects of `Q` the images `G R H` map
naturally onto those of `Z H` under the right adjoint of `F`, by split epimorphisms, the unit of
`H ⊣ R` gives maps `F G X ⟶ Z H X` natural in `X`, and every such map at `X` is one preceded by an
endomorphism when `G` and `H` are full there. -/
theorem exists_natural_adjunct {H : A ⥤ B} {R : B ⥤ A} (adj : H ⊣ R) {G : A ⥤ C} {F : C ⥤ D}
    {R' : D ⥤ C} (adj' : F ⊣ R') {Z : B ⥤ D} {Q : ObjectProperty A}
    (p : Q.ι ⋙ H ⋙ R ⋙ G ⟶ Q.ι ⋙ H ⋙ Z ⋙ R') (hp : ∀ X, IsSplitEpi (p.app X)) :
    ∃ β : ∀ X : Q.FullSubcategory, F.obj (G.obj X.obj) ⟶ Z.obj (H.obj X.obj),
      (∀ {X Y : Q.FullSubcategory} (f : X.obj ⟶ Y.obj),
        F.map (G.map f) ≫ β Y = β X ≫ Z.map (H.map f)) ∧
      ∀ X : Q.FullSubcategory,
        (∀ a : G.obj X.obj ⟶ G.obj (R.obj (H.obj X.obj)), ∃ u, G.map u = a) →
        (∀ v : H.obj X.obj ⟶ H.obj X.obj, ∃ g, H.map g = v) →
        ∀ f : F.obj (G.obj X.obj) ⟶ Z.obj (H.obj X.obj), ∃ g, F.map (G.map g) ≫ β X = f := by
  refine ⟨fun X => (adj'.homEquiv _ _).symm (G.map (adj.unit.app X.obj) ≫ p.app X),
    fun {X Y} f => ?_, fun X hG hH f => ?_⟩
  · rw [← adj'.homEquiv_naturality_left_symm, ← adj'.homEquiv_naturality_right_symm]
    congr 1
    have h₁ := adj.unit.naturality f
    have h₂ := p.naturality (ObjectProperty.homMk f)
    dsimp at h₁ h₂ ⊢
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]
  · obtain ⟨⟨σ⟩⟩ := hp X
    obtain ⟨a, ha⟩ := hG (adj'.homEquiv _ _ f ≫ σ.section_)
    obtain ⟨g, hg⟩ := hH ((adj.homEquiv _ _).symm a)
    refine ⟨g, (adj'.homEquiv _ _).injective ?_⟩
    rw [adj'.homEquiv_naturality_left, Equiv.apply_symm_apply, ← Functor.map_comp_assoc]
    have hunit := adj.unit.naturality g
    dsimp at hunit
    rw [hunit, hg, ← adj.homEquiv_unit, Equiv.apply_symm_apply, ha, Category.assoc, σ.id]
    exact Category.comp_id _

/-- A composite of functors with lifts on properties lifts to the composite. -/
def compLiftIso {iA : A₀ ⥤ A} {iB : B₀ ⥤ B} {iC : C₀ ⥤ C} {F : A ⥤ B} {G : B ⥤ C} {FG : A ⥤ C}
    (e : FG ≅ F ⋙ G) {p : A₀ ⥤ B₀} {q : B₀ ⥤ C₀} (eF : iA ⋙ F ≅ p ⋙ iB)
    (eG : iB ⋙ G ≅ q ⋙ iC) : iA ⋙ FG ≅ (p ⋙ q) ⋙ iC :=
  Functor.isoWhiskerLeft iA e ≪≫ Functor.isoWhiskerRight eF G ≪≫ Functor.isoWhiskerLeft p eG

/-- A functor isomorphic on a property to a full one is full on its objects. -/
theorem exists_map_eq_of_restrictIso {PA : ObjectProperty A} {G : A ⥤ C}
    {p : PA.FullSubcategory ⥤ B}
    [p.Full] {iB : B ⥤ C} [iB.Full] (e : PA.ι ⋙ G ≅ p ⋙ iB) {X Y : A} (hX : PA X) (hY : PA Y)
    (a : G.obj X ⟶ G.obj Y) : ∃ u : X ⟶ Y, G.map u = a := by
  obtain ⟨u, hu⟩ := (p ⋙ iB).map_surjective
    (e.inv.app ⟨X, hX⟩ ≫ a ≫ e.hom.app ⟨Y, hY⟩)
  refine ⟨u.hom, (cancel_mono (e.hom.app ⟨Y, hY⟩)).1 ?_⟩
  have := e.hom.naturality u
  dsimp at this hu ⊢
  rw [this, hu, Iso.hom_inv_id_app_assoc]

/-- A functor commuting with a shift is full on the shift of an object where it is full on
endomorphisms. -/
theorem exists_map_eq_shift [HasShift A ℤ] [HasShift B ℤ]
    {H : A ⥤ B} [H.CommShift ℤ] {X : A}
    (h : ∀ v : H.obj X ⟶ H.obj X, ∃ g, H.map g = v) (m : ℤ)
    (v : H.obj (X⟦m⟧) ⟶ H.obj (X⟦m⟧)) : ∃ g, H.map g = v := by
  obtain ⟨v', hv'⟩ := (shiftFunctor B m).map_surjective
    ((H.commShiftIso m).inv.app X ≫ v ≫ (H.commShiftIso m).hom.app X)
  obtain ⟨g, rfl⟩ := h v'
  refine ⟨g⟦m⟧' , (cancel_mono ((H.commShiftIso m).hom.app X)).1 ?_⟩
  have hn := (H.commShiftIso m).hom.naturality g
  dsimp at hn
  rw [hn, hv', Iso.hom_inv_id_app_assoc]

/-- The unit of a left adjoint of a fully faithful functor which is also its right adjoint
splits. -/
theorem isSplitEpi_unit_app {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) [IsIso adj.counit]
    (adj' : R ⊣ L) [IsIso adj'.unit] (X : A) : IsSplitEpi (adj.unit.app X) := by
  have : R.Full := adj'.fullyFaithfulLOfIsIsoUnit.full
  let e : R.obj (L.obj X) ⟶ R.obj (L.obj X) := adj'.counit.app X ≫ adj.unit.app X
  obtain ⟨a, ha⟩ := R.map_surjective e
  have : IsIso (L.map (adj.unit.app X)) := by
    refine (isIso_comp_right_iff _ (adj.counit.app (L.obj X))).1 ?_
    erw [adj.left_triangle_components]
    exact IsIso.id _
  have : IsIso (L.map (adj'.counit.app X)) := by
    refine (isIso_comp_left_iff (adj'.unit.app (L.obj X)) _).1 ?_
    erw [adj'.right_triangle_components]
    exact IsIso.id _
  have : IsIso (L.map (R.map a)) := by
    rw [ha, L.map_comp]
    infer_instance
  have hn : L.map (R.map a) ≫ adj.counit.app (L.obj X) = adj.counit.app (L.obj X) ≫ a :=
    adj.counit.naturality a
  have : IsIso (adj.counit.app (L.obj X) ≫ a) := hn ▸ inferInstance
  have : IsIso a := IsIso.of_isIso_comp_left (adj.counit.app (L.obj X)) a
  have : IsIso e := ha ▸ inferInstance
  exact IsSplitEpi.mk' ⟨inv e ≫ adj'.counit.app X, by
    rw [Category.assoc]
    exact IsIso.inv_hom_id e⟩

/-- The unit of such an adjunction inserted in a composite is a natural split epimorphism. -/
theorem exists_insert_unit {L : B ⥤ C} {R : C ⥤ B} (adj : L ⊣ R)
    (hunit : ∀ X, IsSplitEpi (adj.unit.app X)) {q : A ⥤ D} {p : A ⥤ B} {r : B ⥤ D} {r' : C ⥤ D}
    (c₀ : q ≅ p ⋙ r) (c₁ : R ⋙ r ≅ r') :
    ∃ c : q ⟶ (p ⋙ L) ⋙ r', ∀ X, IsSplitEpi (c.app X) := by
  refine ⟨c₀.hom ≫ Functor.whiskerLeft p (Functor.whiskerRight adj.unit r) ≫
    Functor.whiskerLeft (p ⋙ L) c₁.hom, fun X => ?_⟩
  obtain ⟨⟨σ⟩⟩ := hunit (p.obj X)
  exact IsSplitEpi.mk' ⟨c₁.inv.app _ ≫ r.map σ.section_ ≫ c₀.inv.app X, by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc,
      Iso.inv_hom_id_app_assoc]
    erw [← Functor.map_comp_assoc, σ.id]
    simp⟩

variable [HasShift B ℤ] [HasShift C ℤ] [HasShift D₀ ℤ]

/-- Right adjoints that are shifted direct images on subcategories map the images of exact
functors into each other by split epimorphisms, when the direct images do. -/
theorem exists_shifted_comp_map (n : ℤ) (a b : ℤ) (D' : ℤ) (hb : b + a = 0) (hn : D' + a = n)
    {iA : A₀ ⥤ A} {iB : B₀ ⥤ B} {iC : C₀ ⥤ C} {iD : D ⥤ D₀}
    {G : A ⥤ B} {R : B ⥤ C} [R.CommShift ℤ] {G' : D₀ ⥤ C} [G'.CommShift ℤ] {R' : A ⥤ D₀}
    {p₁ : A₀ ⥤ B₀} {p₂ : B₀ ⥤ C₀} {p₃ : A₀ ⥤ D} {p₄ : D ⥤ C₀}
    (e₁ : iA ⋙ G ≅ p₁ ⋙ iB) (e₄ : iD ⋙ G' ≅ p₄ ⋙ iC)
    (e₂ : iB ⋙ R ⋙ shiftFunctor C D' ≅ p₂ ⋙ iC)
    (e₃ : iA ⋙ R' ⋙ shiftFunctor D₀ b ≅ p₃ ⋙ iD) (c : p₃ ⋙ p₄ ⟶ p₁ ⋙ p₂)
    (hc : ∀ X, IsSplitEpi (c.app X)) :
    ∃ τ : iA ⋙ R' ⋙ G' ⟶ iA ⋙ G ⋙ shiftFunctor B n ⋙ R, ∀ X, IsSplitEpi (τ.app X) := by
  let s := shiftFunctorAdd' C D' a n hn
  let h₁ : iB ⋙ shiftFunctor B n ⋙ R ≅ p₂ ⋙ iC ⋙ shiftFunctor C a :=
    Functor.isoWhiskerLeft iB (R.commShiftIso n ≪≫ Functor.isoWhiskerLeft R s) ≪≫
      Functor.isoWhiskerRight e₂ (shiftFunctor C a)
  let h₂ : iD ⋙ shiftFunctor D₀ a ⋙ G' ≅ p₄ ⋙ iC ⋙ shiftFunctor C a :=
    Functor.isoWhiskerLeft iD (G'.commShiftIso a) ≪≫
      Functor.isoWhiskerRight e₄ (shiftFunctor C a)
  let h₃ : iA ⋙ R' ≅ p₃ ⋙ iD ⋙ shiftFunctor D₀ a :=
    Functor.isoWhiskerLeft (iA ⋙ R') (shiftFunctorCompIsoId D₀ b a hb).symm ≪≫
      Functor.isoWhiskerRight e₃ (shiftFunctor D₀ a)
  let l : iA ⋙ R' ⋙ G' ≅ (p₃ ⋙ p₄) ⋙ iC ⋙ shiftFunctor C a :=
    Functor.isoWhiskerRight h₃ G' ≪≫ Functor.isoWhiskerLeft p₃ h₂
  let r : (p₁ ⋙ p₂) ⋙ iC ⋙ shiftFunctor C a ≅ iA ⋙ G ⋙ shiftFunctor B n ⋙ R :=
    Functor.isoWhiskerLeft p₁ h₁.symm ≪≫
      Functor.isoWhiskerRight e₁.symm (shiftFunctor B n ⋙ R)
  refine ⟨l.hom ≫ Functor.whiskerRight c (iC ⋙ shiftFunctor C a) ≫ r.hom, fun X => ?_⟩
  obtain ⟨⟨σ⟩⟩ := hc X
  exact IsSplitEpi.mk' ⟨r.inv.app X ≫ (iC ⋙ shiftFunctor C a).map σ.section_ ≫ l.inv.app X, by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc,
      Iso.inv_hom_id_app_assoc]
    erw [← Functor.map_comp_assoc, σ.id]
    simp⟩

end Adjunct

section Exact

variable {B : Type u} [Category.{v} B] [Abelian B] [HasExt.{w} B] [HasDerivedCategory.{t} B]
  {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A] [HasDerivedCategory.{t₁} A]
  {C : Type u₂} [Category.{v₂} C] [Abelian C] [HasExt.{w₂} C] [HasDerivedCategory.{t₂} C]
  (G : B ⥤ A) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (F : A ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The value of two exact functors on a module, in the derived category. -/
def mapDerivedPairSingleIso (M : B) :
    (G.mapDerivedCategory ⋙ F.mapDerivedCategory).obj ((singleFunctor B 0).obj M) ≅
      (singleFunctor C 0).obj (F.obj (G.obj M)) :=
  F.mapDerivedCategory.mapIso ((G.mapDerivedCategorySingleFunctor 0).app M) ≪≫
    (F.mapDerivedCategorySingleFunctor 0).app (G.obj M)

/-- A class under two exact functors, in the derived category. -/
theorem mapExactFunctor_mapExactFunctor_hom {X Y : B} {n : ℕ} (y : Ext.{w} X Y n) :
    ((y.mapExactFunctor G).mapExactFunctor F).hom =
      (mapDerivedPairSingleIso G F X).inv ≫
        ShiftedHom.map y.hom (G.mapDerivedCategory ⋙ F.mapDerivedCategory) ≫
          (mapDerivedPairSingleIso G F Y).hom⟦(n : ℤ)⟧' := by
  rw [Ext.mapExactFunctor_hom, Ext.mapExactFunctor_hom]
  simp [mapDerivedPairSingleIso, ShiftedHom.map, Functor.commShiftIso_comp_hom_app]

end Exact

end LanglandsSatake

end
