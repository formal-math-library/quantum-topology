/-
Global cohomology of complexes of equivariant coherent sheaves as maps from the structure sheaf.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.MapIdentities
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Point
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProjectiveLine
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackIso
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.CoherentOperations
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformComposition
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear

/-!
# Global cohomology as maps from the structure sheaf

The maps from the structure sheaf, its weights raised by `m`, to a shift of a complex of sheaves are
the part of weight `m` of the cohomology of the complex, computed by the charts.  On a smooth
projective variety this cohomology has finite dimension.

## Main results

* `FurtherNotions.EquivariantSheaf.exists_linearEquiv_hom`
* `FurtherNotions.EquivariantSheaf.finite_hom`
* `FurtherNotions.EquivariantSheaf.finite_hom_of_isBoundedCoherent_point`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram FurtherTheory EquivariantSheaf

open FurtherNotions.CautisKamnitzer DerivedCategory

noncomputable section

namespace FurtherNotions.EquivariantSheaf

section Linear

universe w v v' u u'

variable (R : Type*) [Ring R] {E : Type u'} [Category.{v'} E] [Abelian E] {A : Type u}
  [Category.{v} A] [Abelian A] [CategoryTheory.Linear R E] [CategoryTheory.Linear R A]

/-- A linear functor of complexes induces a linear functor of derived categories. -/
theorem linear_descend [HasDerivedCategory E] [HasDerivedCategory A]
    (F : CochainComplex E ℤ ⥤ CochainComplex A ℤ) [CochainComplex.MapsQuasiIsos F] [F.Linear R] :
    (CochainComplex.descend F).Linear R :=
  (Localization.functor_linear_iff Q (HomologicalComplex.quasiIso E (ComplexShape.up ℤ)) R
    (F ⋙ Q) (CochainComplex.descend F)).1 inferInstance

/-- The cohomology of complexes is linear. -/
instance linear_homologyFunctor [HasDerivedCategory E] (n : ℤ) :
    (DerivedCategory.homologyFunctor E n).Linear R := by
  have : (HomologicalComplex.homologyFunctor E (ComplexShape.up ℤ) n).Linear R :=
    ⟨fun {K L} f r => ShortComplex.homologyMap_smul
      ((HomologicalComplex.shortComplexFunctor E (ComplexShape.up ℤ) n).map f) r⟩
  have : Localization.Lifting Q (HomologicalComplex.quasiIso E (ComplexShape.up ℤ))
      (HomologicalComplex.homologyFunctor E (ComplexShape.up ℤ) n)
      (DerivedCategory.homologyFunctor E n) := ⟨homologyFunctorFactors E n⟩
  exact (Localization.functor_linear_iff Q (HomologicalComplex.quasiIso E (ComplexShape.up ℤ)) R
    (HomologicalComplex.homologyFunctor E (ComplexShape.up ℤ) n) _).1 inferInstance

/-- The total complex of a linear functor to diagrams is linear. -/
theorem linear_totalOn {ι : Type w} [LinearOrder ι] (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive]
    {U : Finset (Finset ι)} (hU : AlternatingCech.IsUpperFamily U)
    (hΦ : ∀ {M N : E} (r : R) (f : M ⟶ N) (s : Finset ι),
      (Φ.map (r • f)).app s = r • (Φ.map f).app s) : (AlternatingCech.totalOn Φ hU).Linear R where
  map_smul {K L} f r := HomologicalComplex.hom_ext _ _ fun n =>
    AlternatingCech.hom_ext fun s _ q _ => by
      change AlternatingCech.mapObj U ((AlternatingCech.system Φ).map (r • f)) n ≫
          AlternatingCech.proj ((AlternatingCech.system Φ).obj L) U n s q =
        (r • AlternatingCech.mapObj U ((AlternatingCech.system Φ).map f) n) ≫
          AlternatingCech.proj ((AlternatingCech.system Φ).obj L) U n s q
      rw [CategoryTheory.Linear.smul_comp, AlternatingCech.mapObj_proj,
        AlternatingCech.mapObj_proj, ← CategoryTheory.Linear.comp_smul]
      exact congrArg _ (hΦ r (f.f q) s)

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]

/-- The bijections of an adjunction are linear if the right adjoint is. -/
def adjunctionLinear {F : C ⥤ D} {G : D ⥤ C} [G.Additive] [G.Linear R] (adj : F ⊣ G) (A : C)
    (B : D) : (F.obj A ⟶ B) ≃ₗ[R] (A ⟶ G.obj B) where
  toEquiv := adj.homEquiv A B
  map_add' f g := by simp [Adjunction.homEquiv_unit]
  map_smul' r f := by simp [Adjunction.homEquiv_unit]

/-- The bijections of a full and faithful functor are linear if the functor is. -/
def fullyFaithfulLinear (F : C ⥤ D) [F.Additive] [F.Linear R] [F.Full] [F.Faithful] (A B : C) :
    (A ⟶ B) ≃ₗ[R] (F.obj A ⟶ F.obj B) :=
  .ofBijective (F.mapLinearMap R) ⟨F.map_injective, F.map_surjective⟩

end Linear

/-! ### The structure sheaf -/

section Twist

open Linear.RightModule

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P} {Y : GradedRingDiagram Q}

/-- The function `1` as a section of a twist of the structure sheaf. -/
def twistedOne (U : P) (m : ℤ) : ((X.twist m).obj (unitSheaf X)).obj.obj (⟨U, m⟩ : X.Site) :=
  unitSection (⟨U, m - m⟩ : X.Site) ⟨1, by
    show (1 : X.ring U) ∈ X.piece U (m - m)
    rw [sub_self]; exact one_mem_piece U⟩

theorem unitValue_map_twistedOne (U : P) (hU : ∀ V, U ≤ V) (m : ℤ) {A : X.Site}
    (f : (⟨U, m⟩ : X.Site) ⟶ A) :
    unitValue ((Site.shiftWeight m).obj A) (((X.twist m).obj (unitSheaf X)).obj.map f
      (twistedOne U m)) = f.1 := by
  have h := unitValue_map ((Site.shiftWeight m).map f) (hU A.pos) (twistedOne U m)
  have h1 : X.res (hU A.pos) (unitValue ((Site.shiftWeight m).obj ⟨U, m⟩) (twistedOne U m)) = 1 :=
    map_one (X.res (hU A.pos))
  exact h.trans ((congrArg₂ (fun a b : X.ring A.pos => a * b) h1
    (Site.shiftWeight_map_coe m f)).trans (one_mul _))

theorem bijective_map_twistedOne (U : P) (hU : ∀ V, U ≤ V) (m : ℤ) (A : X.Site) :
    Function.Bijective fun f : (⟨U, m⟩ : X.Site) ⟶ A =>
      ((X.twist m).obj (unitSheaf X)).obj.map f (twistedOne U m) := by
  refine ⟨fun f g h => Subtype.ext ?_, fun y => ?_⟩
  · exact (unitValue_map_twistedOne U hU m f).symm.trans
      ((congrArg (unitValue ((Site.shiftWeight m).obj A)) h).trans
        (unitValue_map_twistedOne U hU m g))
  · exact ⟨Site.homMk (hU _) (unitValue_mem ((Site.shiftWeight m).obj A) y),
      unitValue_injective ((Site.shiftWeight m).obj A) (unitValue_map_twistedOne U hU m _)⟩

/-- On an affine variety the twists of the structure sheaf are free on one generator. -/
def corepTwistIso (U : P) (hU : ∀ V, U ≤ V) (m : ℤ) :
    corep ℂ (⟨U, m⟩ : X.Site) ≅ (X.twist m).obj (unitSheaf X) :=
  have : IsIso (corepDesc ((X.twist m).obj (unitSheaf X)) (twistedOne U m)) :=
    isIso_of_isIso_app _ fun A =>
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_map_twistedOne U hU m A)
  asIso (corepDesc ((X.twist m).obj (unitSheaf X)) (twistedOne U m))

/-- Maps from a free module on one generator are sections. -/
def sectionLinear (M : X.Modules) (A : X.Site) : (corep ℂ A ⟶ M) ≃ₗ[ℂ] M.obj.obj A where
  toFun f := f.hom.app A (𝟙 A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := corepDesc M
  left_inv := corepDesc_section
  right_inv := corepDesc_one M

variable (X) in
/-- A twist of the structure sheaf in degree zero. -/
abbrev twistUnit (m : ℤ) : DerivedCategory X.Modules :=
  (singleFunctor X.Modules 0).obj ((X.twist m).obj (unitSheaf X))

/-- Twists of the structure sheaf pull back to such. -/
def pullbackTwistUnitIso (φ : Map X Y) (m : ℤ) :
    (derivedPullback φ).obj (twistUnit Y m) ≅ twistUnit X m :=
  (derivedPullback φ).mapIso ((derivedTwistSingleIso Y m 0).symm.app _) ≪≫
    (derivedTwistPullbackIso φ m).app _ ≪≫ (X.derivedTwist m).mapIso (derivedPullbackUnitIso φ) ≪≫
    (derivedTwistSingleIso X m 0).app _

end Twist

/-! ### Complexes on a point -/

/-- On a point maps out of an object with cohomology in degree zero are those of the cohomology. -/
theorem bijective_homologyFunctor_map {S B : DerivedCategory point.Modules}
    (hS : ∀ i ≠ 0, IsZero ((DerivedCategory.homologyFunctor point.Modules i).obj S)) :
    Function.Bijective fun f : S ⟶ B =>
      (DerivedCategory.homologyFunctor point.Modules 0).map f := by
  have := DerivedCategory.splitMonoCategory_of_equivalence_graded pointEquivalence
  have := isEquivalence_gradedHomologyFunctor point.Modules
  refine ⟨fun f g h => (gradedHomologyFunctor point.Modules).map_injective (funext fun i => ?_),
    fun y => ?_⟩
  · by_cases hi : i = 0
    · subst hi
      exact h
    · exact (hS i hi).eq_of_src _ _
  · obtain ⟨f, hf⟩ := (gradedHomologyFunctor point.Modules).map_surjective (X := S) (Y := B)
      (Function.update (fun _ => 0) 0 y)
    exact ⟨f, (congrFun hf 0).trans (Function.update_self ..)⟩

/-- Maps from a module in degree zero on a point are those to the cohomology in degree zero. -/
theorem exists_linearEquiv_single (L : point.Modules) (B : DerivedCategory point.Modules) :
    Nonempty (((singleFunctor point.Modules 0).obj L ⟶ B) ≃ₗ[ℂ]
      (L ⟶ (DerivedCategory.homologyFunctor point.Modules 0).obj B)) := by
  let S := (singleFunctor point.Modules 0).obj L
  have hS (i : ℤ) (hi : i ≠ 0) : IsZero ((DerivedCategory.homologyFunctor point.Modules i).obj S) :=
    hi.lt_or_gt.elim (fun h => isZero_of_isGE S 0 i h) fun h => isZero_of_isLE S 0 i h
  let e : (DerivedCategory.homologyFunctor point.Modules 0).obj S ≅ L :=
    (nonempty_homology_singleFunctor_iso L 0 0).some ≪≫
      HomologicalComplex.singleObjHomologySelfIso _ 0 _
  exact ⟨LinearEquiv.ofBijective
    ((DerivedCategory.homologyFunctor point.Modules 0).mapLinearMap ℂ)
      (bijective_homologyFunctor_map hS) ≪≫ₗ Linear.homCongr ℂ e (Iso.refl _)⟩

/-- Maps between bounded coherent complexes on a point form a space of finite dimension. -/
theorem finite_hom_of_isBoundedCoherent_point {A B : DerivedCategory point.Modules}
    (hA : isBoundedCoherent point A) (hB : isBoundedCoherent point B) :
    Module.Finite ℂ (A ⟶ B) := by
  have := DerivedCategory.splitMonoCategory_of_equivalence_graded pointEquivalence
  have := isEquivalence_gradedHomologyFunctor point.Modules
  let H := DerivedCategory.homologyFunctor point.Modules
  obtain ⟨h, s, t, hs, ht⟩ := finite_of_isBoundedCoherent_point hA
  have h' := (finite_of_isBoundedCoherent_point hB).1
  let φ : (A ⟶ B) →ₗ[ℂ]
      ∀ p : s × t, pointWeightPiece A p.1 p.2 →ₗ[ℂ] pointWeightPiece B p.1 p.2 :=
    { toFun f p := (((H p.1).map f).hom.app (⟨PUnit.unit, p.2⟩ : point.Site)).hom
      map_add' f g := funext fun p => by rw [Functor.map_add]; rfl
      map_smul' r f := funext fun p => by rw [Functor.map_smul]; rfl }
  refine .of_injective φ ((injective_iff_map_eq_zero _).2 fun f hf =>
    (gradedHomologyFunctor point.Modules).map_injective (funext fun i =>
      Eq.trans (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun j => ?_)))
        ((H i).map_zero A B).symm))
  by_cases hi : i ∈ s
  · by_cases hj : j.wt ∈ t
    · exact ModuleCat.hom_ext (congrFun hf (⟨i, hi⟩, ⟨j.wt, hj⟩))
    · have := h i j.wt
      have : Subsingleton (pointWeightPiece A i j.wt) := Module.finrank_zero_iff.1 (ht i j.wt hj)
      exact (ModuleCat.isZero_of_subsingleton (pointWeightPiece A i j.wt)).eq_of_src _ _
  · exact ((evalAt j).map_isZero (hs i hi)).eq_of_src _ _

/-! ### Global cohomology -/

section Global

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  {V : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Q : Type} [Preorder Q]
  {Y : GradedRingDiagram Q}

instance : (derivedPushforwardSnd V Y).Linear ℂ :=
  have := linear_totalOn ℂ (sndSystem (X := V) (Y := Y) chartPos fun hS h => chartPos_mono hS h)
    (AlternatingCech.isUpperFamily_nonemptyFamily ι) fun _ _ _ => rfl
  linear_descend ℂ (pushforwardComplex V Y)

/-- Maps from a twist of the structure sheaf are classes in the cohomology of degree zero. -/
theorem exists_linearEquiv_prod (m : ℤ) (K : DerivedCategory (V.prod point).Modules) :
    Nonempty ((twistUnit (V.prod point) m ⟶ K) ≃ₗ[ℂ]
      ((DerivedCategory.homologyFunctor point.Modules 0).obj
        ((derivedPushforwardSnd V point).obj K)).obj.obj (⟨PUnit.unit, m⟩ : point.Site)) := by
  obtain ⟨e⟩ := exists_linearEquiv_single
    (Linear.RightModule.corep ℂ (⟨PUnit.unit, m⟩ : point.Site))
    ((derivedPushforwardSnd V point).obj K)
  exact ⟨Linear.homCongr ℂ (pullbackTwistUnitIso (Map.snd V point) m).symm (Iso.refl K) ≪≫ₗ
    adjunctionLinear ℂ (derivedPullbackSndAdjunction V point) _ _ ≪≫ₗ
    Linear.homCongr ℂ ((singleFunctor point.Modules 0).mapIso
      (corepTwistIso PUnit.unit (fun _ => le_rfl) m).symm) (Iso.refl _) ≪≫ₗ e ≪≫ₗ
    sectionLinear _ _⟩

/-- **Global cohomology as maps from the structure sheaf**, for objects that lie fully faithfully
among the complexes of modules. -/
theorem exists_linearEquiv_of_functor {C : Type*} [Category* C] [Preadditive C]
    [CategoryTheory.Linear ℂ C] [HasShift C ℤ] (F : C ⥤ DerivedCategory (V.prod point).Modules)
    [F.CommShift ℤ] [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful] {A : C} {m : ℤ}
    (i : F.obj A ≅ twistUnit (V.prod point) m) (L : C) (n : ℤ) :
    Nonempty ((A ⟶ L⟦n⟧) ≃ₗ[ℂ]
      pointWeightPiece ((derivedPushforwardSnd V point).obj (F.obj L)) n m) := by
  obtain ⟨e⟩ := exists_linearEquiv_prod m (F.obj (L⟦n⟧))
  let H := DerivedCategory.homologyFunctor point.Modules 0
  let s : H.obj ((derivedPushforwardSnd V point).obj (F.obj (L⟦n⟧))) ≅
      (DerivedCategory.homologyFunctor point.Modules n).obj
        ((derivedPushforwardSnd V point).obj (F.obj L)) :=
    H.mapIso ((derivedPushforwardSnd V point).mapIso ((F.commShiftIso n).app L) ≪≫
      ((derivedPushforwardSnd V point).commShiftIso n).app _) ≪≫
    (H.shiftIso n 0 n (add_zero n)).app _
  exact ⟨fullyFaithfulLinear ℂ F A _ ≪≫ₗ Linear.homCongr ℂ i (Iso.refl _) ≪≫ₗ e ≪≫ₗ
    ((evalAt (⟨PUnit.unit, m⟩ : point.Site)).mapIso s).toLinearEquiv⟩

end Global

/-! ### Products with a point -/

section Product

variable {P : Type} [Preorder P] (V : GradedRingDiagram P)

theorem bijective_app_fst (U : P × PUnit) : Function.Bijective ((Map.fst V point).app U) :=
  (Algebra.TensorProduct.rid ℂ ℂ (V.ring U.1)).symm.bijective

variable {V} in
/-- There is one map to a point. -/
theorem eq_toPoint (φ : Map V point) : φ = ProjectiveLine.toPoint V :=
  Map.ext_app rfl fun U => heq_of_eq (Subsingleton.elim (α := ℂ →ₐ[ℂ] V.ring U) _ _)

/-- The derived pullback to the product with a point is an equivalence. -/
instance isEquivalence_derivedPullback_fst :
    (derivedPullback (Map.fst V point)).IsEquivalence := by
  let ψ : Map V (V.prod point) := Map.lift (Map.id V) (ProjectiveLine.toPoint V)
  have h1 : ψ.comp (Map.fst V point) = Map.id V := Map.lift_fst _ _
  have h2 : (Map.fst V point).comp ψ = Map.id (V.prod point) := by
    rw [Map.comp_lift, Map.comp_id, eq_toPoint ((Map.fst V point).comp _),
      ← eq_toPoint (Map.snd V point), Map.lift_fst_snd]
  exact (CategoryTheory.Equivalence.mk (derivedPullback (Map.fst V point)) (derivedPullback ψ)
    (derivedPullbackCompIso _ _ ≪≫ eqToIso (congrArg derivedPullback h1) ≪≫
      derivedPullbackIdIso V).symm
    (derivedPullbackCompIso _ _ ≪≫ eqToIso (congrArg derivedPullback h2) ≪≫
      derivedPullbackIdIso _)).isEquivalence_functor

instance : (derivedPullback (Map.fst V point)).Linear ℂ :=
  have : (Linear.RightModule.restrict (k := ℂ)
    ((Map.fst V point).siteFunctor (bijective_app_fst V))).Linear ℂ := ⟨fun _ _ => rfl⟩
  Functor.linear_of_iso ℂ
    (derivedPullbackIsoRestrict (Map.fst V point) (bijective_app_fst V)).symm

end Product

/-! ### Complexes of coherent sheaves -/

section Coherent

section Inclusion

variable {P : Type} [Preorder P] (V : GradedRingDiagram P) [IsSmoothVariety V]

instance : (toModules V).Additive :=
  inferInstanceAs (DerivedCategory.Bounded.ι ⋙ (isCoherent V).ι.mapDerivedCategory).Additive

instance : (toModules V).Linear ℂ :=
  inferInstanceAs ((DerivedCategory.Bounded.ι ⋙ (isCoherent V).ι.mapDerivedCategory).Linear ℂ)

variable {V}

/-- A component of an isomorphism of composite functors. -/
def componentIso {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
    {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C} (α : F ⋙ G ≅ F' ⋙ G') {X : A} {Y : B}
    {Y' : B'} (i : Y ≅ F.obj X) (i' : F'.obj X ≅ Y') : G.obj Y ≅ G'.obj Y' :=
  G.mapIso i ≪≫ α.app X ≪≫ G'.mapIso i'

/-- A coherent sheaf in one degree as a complex of modules. -/
def toModulesSingleIso {K : BoundedDerived V} {F : Coh V} {n : ℤ} {M : V.Modules}
    (j : K.obj ≅ (singleFunctor (Coh V) n).obj F) (i : (isCoherent V).ι.obj F ≅ M) :
    (toModules V).obj K ≅ (singleFunctor V.Modules n).obj M :=
  let α : singleFunctor (Coh V) n ⋙ (isCoherent V).ι.mapDerivedCategory ≅
      (isCoherent V).ι ⋙ singleFunctor V.Modules n :=
    (isCoherent V).ι.mapDerivedCategorySingleFunctor n
  componentIso α j i

end Inclusion

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  {V : GradedRingDiagram {s : Finset ι // s.Nonempty}}

/-- The global cohomology of a complex, as a complex on a point. -/
abbrev globalSections [IsSmoothVariety V] (L : BoundedDerived V) : DerivedCategory point.Modules :=
  (derivedPushforwardSnd V point).obj ((toModules V ⋙ derivedPullback (Map.fst V point)).obj L)

/-- **Global cohomology as maps in `D(X)`.** -/
theorem exists_linearEquiv_hom [IsSmoothVariety V] {A : BoundedDerived V} {m : ℤ}
    (i : (toModules V).obj A ≅ twistUnit V m) (L : BoundedDerived V) (n : ℤ) :
    Nonempty ((A ⟶ L⟦n⟧) ≃ₗ[ℂ] pointWeightPiece (globalSections L) n m) :=
  exists_linearEquiv_of_functor (toModules V ⋙ derivedPullback (Map.fst V point))
    ((derivedPullback (Map.fst V point)).mapIso i ≪≫ pullbackTwistUnitIso _ m) L n

/-- **On a smooth projective variety the cohomology of a complex is finite dimensional.** -/
theorem finite_hom [IsSmoothProjective V] {A : ℤ → BoundedDerived V}
    (i : ∀ m, (toModules V).obj (A m) ≅ twistUnit V m) (L : BoundedDerived V) :
    (∀ m n : ℤ, Module.Finite ℂ (A m ⟶ L⟦n⟧)) ∧
      {p : ℤ × ℤ | Nontrivial (A p.1 ⟶ L⟦p.2⟧)}.Finite := by
  obtain ⟨h, s, t, hs, ht⟩ := finite_of_isBoundedCoherent_point (A := globalSections L)
    (isBoundedCoherent_derivedPushforwardSnd
      (isBoundedCoherent_derivedPullback (Map.fst V point) (isBoundedCoherent_toModules L)))
  have e (m n : ℤ) := (exists_linearEquiv_hom (i m) L n).some
  refine ⟨fun m n => have := h n m; .equiv (e m n).symm,
    (t ×ˢ s).finite_toSet.subset fun p hp => ?_⟩
  have hp' : Nontrivial (pointWeightPiece (globalSections L) p.2 p.1) :=
    (e p.1 p.2).toEquiv.nontrivial_congr.1 hp
  have := h p.2 p.1
  refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨by_contra fun h' => ?_, by_contra fun h' => ?_⟩)
  · exact not_subsingleton_iff_nontrivial.2 hp' (Module.finrank_zero_iff.1 (ht p.2 p.1 h'))
  · exact not_subsingleton_iff_nontrivial.2 hp' (ModuleCat.subsingleton_of_isZero
      ((evalAt (⟨PUnit.unit, p.1⟩ : point.Site)).map_isZero (hs p.2 h')))

end Coherent

end FurtherNotions.EquivariantSheaf

end
