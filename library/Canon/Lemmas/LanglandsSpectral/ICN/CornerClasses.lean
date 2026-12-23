import Canon.Lemmas.DerivedGeometry.Laft.ElementwiseColimits
import Canon.Lemmas.LanglandsSpectral.ICN.ColimitClasses
import Canon.Lemmas.LanglandsSpectral.ICN.DegreeParts
import Canon.Lemmas.LanglandsSpectral.ICN.SquareCorners

/-!
# The classes at the corners of the Postnikov squares

The cycles of degree zero at the stage `0` and at the lower right corner of a square are the
classes of degree zero of the algebra, and the top part of the base is the classes one degree
below, naturally in semifree algebras.  So along a diagram that generates and separates homology
their values form filtered colimits on elements.

## Main results

* `LanglandsSpectral.nonempty_isColimit_zeroClasses`
* `LanglandsSpectral.isElementwiseColimit_baseClasses`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory DerivedGeometry InfinityCat
open CommDGAlgCat (homogeneousCycles toHomologyModule homologyModuleMap map_mem_cycles zeroCycles
  homologyModuleMap_toHomologyModule toHomologyModule_eq_zero_iff)
open SSet (ι₁)

noncomputable section

namespace LanglandsSpectral

section Corner

variable {k : Type u} [CommRing k] {I : Type} [SmallCategory I] {F : FormsFamily k I} {i : I}

/-- Natural maps into a corner commute with its maps. -/
theorem comp_cornerMapOf (a : ∀ R : (semifreeAlgebras k).Obj, R.1 ⟶ (F.obj R).obj i)
    (ha : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
      (ψ : R.1 ⟶ (tensorForms S.1).obj d),
      a R ≫ F.app ψ (𝟙 i) = ψ ≫ (tensorFormsHom (a S)).app d)
    {R S : (semifreeAlgebras k).Obj} (g : R.1 ⟶ S.1) :
    a R ≫ cornerMapOf F i g = g ≫ a S := by
  rw [cornerMapOf, ← Category.assoc, ha, Category.assoc, Category.assoc,
    reassoc_of% constants_tensorFormsHom (a S) (op ⦋0⦌), constants_comp_pointValue,
    Category.comp_id]

end Corner

/-- A functor constant on edges followed by a functor is constant on edges. -/
theorem isConstantOnEdges_comp {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {D E : Type (u + 1)} [Category.{u} D] [Category.{u} E] {P : C ⥤ D}
    (h : CoherentNerve.IsConstantOnEdges P) (P' : D ⥤ E) :
    CoherentNerve.IsConstantOnEdges (P ⋙ P') :=
  fun _ _ e => congrArg P'.map (h e)

section Zero

variable {k : Type u} [CommRing k] {A T : CommDGAlgCat.{u} k} (a : A ⟶ T)

/-- The value on a cycle of degree zero, as a cycle. -/
def zeroClass (z : homogeneousCycles A ((0 : ℕ) : ℤ)) : zeroCycles T :=
  ⟨a.hom.toAlgHom z.1, a.hom.map_mem z.2.1, by rw [← a.hom.map_d, z.2.2, map_zero]⟩

/-- Values are natural in squares of maps. -/
theorem zeroCyclesMap_zeroClass {B T' : CommDGAlgCat.{u} k} {g : A ⟶ B} {h : T ⟶ T'} {b : B ⟶ T'}
    (w : a ≫ h = g ≫ b) (z : homogeneousCycles A ((0 : ℕ) : ℤ)) :
    CommDGAlgCat.zeroCyclesMap h (zeroClass a z) =
      zeroClass b ⟨g.hom.toAlgHom z.1, map_mem_cycles g z.2⟩ :=
  Subtype.ext (apply_eq_of_eq w z.1)

variable (hT : ∀ x ∈ T.obj.deg 1, x = 0) (ha : Function.Bijective (homologyModuleMap a 0))
include hT

/-- With nothing in degree one, cycles of degree zero are known by their classes. -/
theorem zeroCycles_ext {x y : zeroCycles T}
    (h : toHomologyModule T 0 ⟨x.1, x.2.1, x.2.2⟩ = toHomologyModule T 0 ⟨y.1, y.2.1, y.2.2⟩) :
    x = y := by
  rw [← sub_eq_zero, ← map_sub] at h
  obtain ⟨w, hw, hdw⟩ := (toHomologyModule_eq_zero_iff _).1 h
  rw [hT w (by simpa using hw), map_zero] at hdw
  exact Subtype.ext (sub_eq_zero.1 hdw.symm)

include ha

/-- Every cycle of degree zero is a value. -/
theorem surjective_zeroClass : Function.Surjective (zeroClass a) := fun x => by
  obtain ⟨h, hh⟩ := ha.2 (toHomologyModule T 0 ⟨x.1, x.2.1, x.2.2⟩)
  obtain ⟨z, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ h
  rw [homologyModuleMap_toHomologyModule] at hh
  exact ⟨z, zeroCycles_ext hT hh⟩

/-- Values agree exactly when the classes do. -/
theorem zeroClass_eq_iff (z z' : homogeneousCycles A ((0 : ℕ) : ℤ)) :
    zeroClass a z = zeroClass a z' ↔
      toHomologyModule A ((0 : ℕ) : ℤ) z = toHomologyModule A ((0 : ℕ) : ℤ) z' := by
  refine ⟨fun h => ha.1 ?_, fun h => zeroCycles_ext hT ?_⟩
  · exact (homologyModuleMap_toHomologyModule a 0 z).trans
      ((congrArg (toHomologyModule T 0) (Subtype.ext (congrArg Subtype.val h :))).trans
        (homologyModuleMap_toHomologyModule a 0 z').symm)
  · exact (homologyModuleMap_toHomologyModule a 0 z).symm.trans
      ((congrArg (homologyModuleMap a 0) h).trans (homologyModuleMap_toHomologyModule a 0 z'))

end Zero

section ZeroColimit

variable {k : Type u} [CommRing k] {I : Type} [SmallCategory I] {F : FormsFamily k I} {i : I}
  {J : Type (u + 1)} [Category.{u} J] [IsFiltered J] {g : nerve J ⊗ Δ[1] ⟶ DGAlgebra k}
  {R : (DGAlgebra k).obj (op ⦋0⦌)} {hg : ι₁ ≫ g = SSet.const R}
  {G : J ⥤ CommAlgCat.{u} k} {c : Cocone G}

/-- **The cycles of degree zero at a corner form a colimit.** -/
theorem nonempty_isColimit_zeroClasses (hF : HasConstantMaps F i)
    (a : ∀ R : (semifreeAlgebras k).Obj, R.1 ⟶ (F.obj R).obj i)
    (ha : ∀ {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
      (ψ : R.1 ⟶ (tensorForms S.1).obj d),
      a R ≫ F.app ψ (𝟙 i) = ψ ≫ (tensorFormsHom (a S)).app d)
    (hdeg : ∀ R, ∀ x ∈ ((F.obj R).obj i).obj.deg 1, x = 0)
    (hbij : ∀ R, Function.Bijective (homologyModuleMap (a R) 0))
    (hgen : LegsGenerate g hg 0) (hsep : LegsSeparate g hg 0)
    (hc : nerveCocone c = g ≫ classNerve
      (isConstantOnEdges_comp hF.isConstantOnEdges CommDGAlgCat.degreeZeroCycles)) :
    Nonempty (IsColimit c) := by
  have := IsFiltered.nonempty (C := J)
  have hnat : ∀ {R S : (semifreeAlgebras k).Obj} (f : R ⟶ S)
      (z : homogeneousCycles R.1 ((0 : ℕ) : ℤ)),
      ((cornerFunctor F i ⋙ CommDGAlgCat.degreeZeroCycles).map f).hom (zeroClass (a R) z) =
        zeroClass (a S)
          ⟨(underlyingAlgMap f).hom.toAlgHom z.1, map_mem_cycles (underlyingAlgMap f) z.2⟩ :=
    fun f z => Subtype.ext (apply_eq_of_eq (comp_cornerMapOf a ha (underlyingAlgMap f)) z.1)
  have hsurj := fun R => surjective_zeroClass (a R) (hdeg R) (hbij R)
  have hiff := fun R => zeroClass_eq_iff (a R) (hdeg R) (hbij R)
  exact nonempty_isColimit_of_elements c
    (fun x => exists_stage_of_classes (U := fun A : CommAlgCat.{u} k => (A : Type u)) c hg
      (fun f x => f.hom x) (fun R => zeroClass (a R)) hiff hsurj hnat _ hc hgen x)
    (fun y y' h => exists_eq_later_of_classes (U := fun A : CommAlgCat.{u} k => (A : Type u)) c hg
      (fun f x => f.hom x) (fun R => zeroClass (a R)) hiff hsurj hnat _ hc hsep y y' h)

end ZeroColimit

/-- The algebra part of a map of degree parts. -/
theorem degreeParts_map_algebraMap {k : Type u} [CommRing k] {T T' : CommDGAlgCat.{u} k}
    (h : T ⟶ T') (m : ℤ) (x : zeroCycles T) :
    ((degreeParts m).map h).algebraMap x = CommDGAlgCat.zeroCyclesMap h x :=
  rfl

section Squares

variable {k : Type u} [Field k] (m : ℕ)

/-- The maps to the lower right corners commute with those of the squares. -/
theorem annMap_app {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) :
    annMap (toStrictSemifree R).deg_eq_bot m ≫
        (postnikovSquareForms k m).app ψ (𝟙 (WithInitial.of WalkingCospan.right)) =
      ψ ≫ (tensorFormsHom (annMap (toStrictSemifree S).deg_eq_bot m)).app d := by
  rw [postnikovSquareForms_app]
  refine (Category.assoc _ _ _).trans ((congrArg
    (postnikovMap (toStrictSemifree R).deg_eq_bot (m + 1) ≫ ·)
    (commQuotientMap_quotientForms _ _ _ (isCarried_semifree ψ m).map_ann)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (postnikovMap_stageForms (toStrictSemifree R).deg_eq_bot (toStrictSemifree S).deg_eq_bot ψ
      (m + 1))).trans ?_)
  rw [Category.assoc, ← NatTrans.comp_app, ← tensorFormsHom_comp]

/-- The maps to the bases commute with those of the squares. -/
theorem baseMap_app {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (ψ : R.1 ⟶ (tensorForms S.1).obj d) :
    baseMap (toStrictSemifree R).deg_eq_bot m ≫
        (postnikovSquareForms k m).app ψ (𝟙 (WithInitial.of WalkingCospan.one)) =
      ψ ≫ (tensorFormsHom (baseMap (toStrictSemifree S).deg_eq_bot m)).app d := by
  have h := annMap_app m ψ
  rw [postnikovSquareForms_app] at h ⊢
  refine (Category.assoc _ _ _).trans ((congrArg
    (annMap (toStrictSemifree R).deg_eq_bot m ≫ ·)
    (SquareZeroIdeals.bottom_baseForms (isCarried_semifree ψ m))).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans
    (congrArg (ψ ≫ ·) ((NatTrans.comp_app _ _ d).symm.trans
      (congrArg (fun t : tensorForms _ ⟶ tensorForms _ => t.app d)
        (tensorFormsHom_comp _ _).symm)))

/-- The maps to the bases commute with the maps of the corner. -/
theorem baseMap_cornerMapOf {R S : (semifreeAlgebras k).Obj} (g : R.1 ⟶ S.1) :
    baseMap (toStrictSemifree R).deg_eq_bot m ≫
        cornerMapOf (postnikovSquareForms k m) (WithInitial.of WalkingCospan.one) g =
      g ≫ baseMap (toStrictSemifree S).deg_eq_bot m :=
  comp_cornerMapOf (F := postnikovSquareForms k m) (i := WithInitial.of WalkingCospan.one)
    (fun R => baseMap (toStrictSemifree R).deg_eq_bot m) (fun ψ => baseMap_app m ψ) g

/-- The top class of the base of a cycle one degree below. -/
def topClass (R : (semifreeAlgebras k).Obj) (z : homogeneousCycles R.1 ((m + 1 : ℕ) : ℤ)) :
    (postnikovSquareZero (toStrictSemifree R).deg_eq_bot m).base.obj.deg ((m : ℤ) + 2) :=
  ⟨_, (baseCycle (toStrictSemifree R).deg_eq_bot m
    ⟨_, map_mem_cycles (postnikovMap (toStrictSemifree R).deg_eq_bot (m + 1)) z.2⟩).2.1⟩

/-- A class of the base is one element. -/
theorem toHomologyModule_base_injective (R : (semifreeAlgebras k).Obj) :
    Function.Injective (toHomologyModule
      (postnikovSquareZero (toStrictSemifree R).deg_eq_bot m).base ((m : ℤ) + 2)) :=
  (injective_iff_map_eq_zero _).2 fun z hz => by
    obtain ⟨w, hw, hdw⟩ := (toHomologyModule_eq_zero_iff z).1 hz
    rw [eq_zero_of_mem_base (toStrictSemifree R).deg_eq_bot m (by omega) (by omega) hw,
      map_zero] at hdw
    exact Subtype.ext hdw.symm

/-- Every element of the top part of a base is a class. -/
theorem surjective_topClass (R : (semifreeAlgebras k).Obj) : Function.Surjective (topClass m R) :=
  fun x => by
    let hR := (toStrictSemifree R).deg_eq_bot
    let xc : homogeneousCycles (postnikovSquareZero hR m).base ((m : ℤ) + 2) :=
      ⟨x.1, x.2, eq_zero_of_mem_base hR m (by omega) (by omega)
        ((postnikovSquareZero hR m).base.obj.d_mem x.2)⟩
    obtain ⟨h, hh⟩ := (bijective_baseClassHom hR m).2
      (toHomologyModule (postnikovSquareZero hR m).base ((m : ℤ) + 2) xc)
    obtain ⟨z, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ h
    rw [baseClassHom_toHomologyModule] at hh
    have e := congrArg Subtype.val (toHomologyModule_base_injective m R hh)
    exact ⟨z, Subtype.ext e⟩

/-- Top classes agree exactly when the classes do. -/
theorem topClass_eq_iff (R : (semifreeAlgebras k).Obj)
    (z z' : homogeneousCycles R.1 ((m + 1 : ℕ) : ℤ)) :
    topClass m R z = topClass m R z' ↔
      toHomologyModule R.1 ((m + 1 : ℕ) : ℤ) z = toHomologyModule R.1 ((m + 1 : ℕ) : ℤ) z' := by
  let hR := (toStrictSemifree R).deg_eq_bot
  refine ⟨fun h => (bijective_baseClassHom hR m).1 ?_, fun h => Subtype.ext ?_⟩
  · refine (baseClassHom_toHomologyModule hR m z).trans (Eq.trans ?_
      (baseClassHom_toHomologyModule hR m z').symm)
    have e := congrArg Subtype.val h
    exact congrArg (toHomologyModule (postnikovSquareZero hR m).base ((m : ℤ) + 2))
      (Subtype.ext e)
  · have e := congrArg Subtype.val (toHomologyModule_base_injective m R
      ((baseClassHom_toHomologyModule hR m z).symm.trans
        ((congrArg (baseClassHom hR m) h).trans (baseClassHom_toHomologyModule hR m z'))))
    exact e

variable [CharZero k]

/-- The classes at the bases are constant on edges. -/
theorem isConstantOnEdges_baseClasses : CoherentNerve.IsConstantOnEdges
    (cornerFunctor (postnikovSquareForms k m) (WithInitial.of WalkingCospan.one) ⋙
      degreeParts ((m : ℤ) + 2)) :=
  isConstantOnEdges_comp (HasConstantMaps.isConstantOnEdges (hasConstantMaps_squareBase m)) _

omit [CharZero k] in
/-- A map of semifree algebras on the algebra parts of the bases. -/
theorem algebraMap_zeroClass {R S : (semifreeAlgebras k).Obj} (f : R ⟶ S)
    (z : homogeneousCycles R.1 ((0 : ℕ) : ℤ)) :
    ((cornerFunctor (postnikovSquareForms k m) (WithInitial.of WalkingCospan.one) ⋙
      degreeParts ((m : ℤ) + 2)).map f).algebraMap
        (zeroClass (baseMap (toStrictSemifree R).deg_eq_bot m) z) =
      zeroClass (baseMap (toStrictSemifree S).deg_eq_bot m)
        ⟨(underlyingAlgMap f).hom.toAlgHom z.1, map_mem_cycles (underlyingAlgMap f) z.2⟩ := by
  have w := baseMap_cornerMapOf m (underlyingAlgMap f)
  exact (degreeParts_map_algebraMap _ _ _).trans (zeroCyclesMap_zeroClass _ w z)

omit [CharZero k] in
/-- A map of semifree algebras on the module parts of the bases. -/
theorem moduleMap_topClass {R S : (semifreeAlgebras k).Obj} (f : R ⟶ S)
    (z : homogeneousCycles R.1 ((m + 1 : ℕ) : ℤ)) :
    ((cornerFunctor (postnikovSquareForms k m) (WithInitial.of WalkingCospan.one) ⋙
      degreeParts ((m : ℤ) + 2)).map f).moduleMap (topClass m R z) = topClass m S
        ⟨(underlyingAlgMap f).hom.toAlgHom z.1, map_mem_cycles (underlyingAlgMap f) z.2⟩ :=
  Subtype.ext (cornerMapOf_baseCycle m (underlyingAlgMap f) z)

omit [CharZero k] in
/-- With nothing in degree one, the zero classes of a base are those of the algebra. -/
theorem eq_zero_of_mem_base_one (R : (semifreeAlgebras k).Obj) :
    ∀ x ∈ (postnikovSquareZero (toStrictSemifree R).deg_eq_bot m).base.obj.deg 1, x = 0 :=
  fun _ hx => eq_zero_of_mem_base _ m (by omega) (by omega) hx

omit [CharZero k] in
/-- Zero classes at the bases are onto. -/
theorem surjective_zeroClass_base (R : (semifreeAlgebras k).Obj) :
    Function.Surjective (zeroClass (baseMap (toStrictSemifree R).deg_eq_bot m)) :=
  surjective_zeroClass _ (eq_zero_of_mem_base_one m R)
    (CommDGAlgCat.bijective_homologyModuleMap_zero
      (bijective_homologyZeroMap_baseMap (toStrictSemifree R).deg_eq_bot m))

omit [CharZero k] in
/-- Zero classes at the bases agree exactly when the classes do. -/
theorem zeroClass_base_eq_iff (R : (semifreeAlgebras k).Obj)
    (z z' : homogeneousCycles R.1 ((0 : ℕ) : ℤ)) :
    zeroClass (baseMap (toStrictSemifree R).deg_eq_bot m) z =
        zeroClass (baseMap (toStrictSemifree R).deg_eq_bot m) z' ↔
      toHomologyModule R.1 ((0 : ℕ) : ℤ) z = toHomologyModule R.1 ((0 : ℕ) : ℤ) z' :=
  zeroClass_eq_iff _ (eq_zero_of_mem_base_one m R)
    (CommDGAlgCat.bijective_homologyModuleMap_zero
      (bijective_homologyZeroMap_baseMap (toStrictSemifree R).deg_eq_bot m)) z z'

variable {J : Type (u + 1)} [Category.{u} J] [IsFiltered J] {g : nerve J ⊗ Δ[1] ⟶ DGAlgebra k}
  {R : (DGAlgebra k).obj (op ⦋0⦌)} {hg : ι₁ ≫ g = SSet.const R}
  {G : J ⥤ AlgebraModule.{u} k} {c : Cocone G}

/-- **The parts of the bases form a colimit on elements.** -/
theorem isElementwiseColimit_baseClasses (hgen₀ : LegsGenerate g hg 0)
    (hsep₀ : LegsSeparate g hg 0) (hgen : LegsGenerate g hg (m + 1))
    (hsep : LegsSeparate g hg (m + 1))
    (hc : nerveCocone c = g ≫ classNerve (isConstantOnEdges_baseClasses m)) :
    AlgebraModule.IsElementwiseColimit c := by
  have := IsFiltered.nonempty (C := J)
  let Q := cornerFunctor (postnikovSquareForms k m) (WithInitial.of WalkingCospan.one) ⋙
    degreeParts ((m : ℤ) + 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact exists_stage_of_classes (Q := Q) (p := 0)
      (U := fun X : AlgebraModule.{u} k => X.algebra) c hg (fun f x => f.algebraMap x)
      (fun R => zeroClass (baseMap (toStrictSemifree R).deg_eq_bot m))
      (zeroClass_base_eq_iff m) (surjective_zeroClass_base m) (algebraMap_zeroClass m) _ hc hgen₀
  · exact exists_eq_later_of_classes (Q := Q) (p := 0)
      (U := fun X : AlgebraModule.{u} k => X.algebra) c hg (fun f x => f.algebraMap x)
      (fun R => zeroClass (baseMap (toStrictSemifree R).deg_eq_bot m))
      (zeroClass_base_eq_iff m) (surjective_zeroClass_base m) (algebraMap_zeroClass m) _ hc hsep₀
  · exact exists_stage_of_classes (Q := Q) (p := m + 1)
      (U := fun X : AlgebraModule.{u} k => X.module) c hg (fun f x => f.moduleMap x)
      (topClass m) (topClass_eq_iff m) (surjective_topClass m)
      (moduleMap_topClass m) _ hc hgen
  · exact exists_eq_later_of_classes (Q := Q) (p := m + 1)
      (U := fun X : AlgebraModule.{u} k => X.module) c hg (fun f x => f.moduleMap x)
      (topClass m) (topClass_eq_iff m) (surjective_topClass m)
      (moduleMap_topClass m) _ hc hsep

end Squares

end LanglandsSpectral

end
