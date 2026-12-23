import Canon.Lemmas.LanglandsSatake.Fibre.BottomInstance
import Canon.Lemmas.LanglandsSatake.Fibre.GraphDeterminant
import Canon.Lemmas.LanglandsSatake.Fibre.SumClass
import Canon.Lemmas.LanglandsSatake.Fibre.CommutesWithCup
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws
import Canon.Lemmas.LanglandsSatake.StableSystem.DescendIso
import Canon.Lemmas.LanglandsStatement.Satake.ClassCupMap

/-!
# The determinant classes of the windows

The class of the determinant line pulled back along a map to a lattice ambient, read on the inverse
image of the functions of a base, is natural for inverse images.  On the windows, with the lattice
of a graph, it pulls back along the composition of graphs to the sum of the classes of the factors,
and composition with it is, on bottom classes, the cup product with the determinant class.  These
are the classes by which cup product is a derivation of the monoidal structure on cohomology.

## Main definitions

* `LanglandsSatake.pointDeterminantClass`: the class on the functions of a base.

## Main results

* `LanglandsSatake.gradedPre_gradedMap_pointDeterminantClass`: naturality.
* `LanglandsSatake.pointDeterminantClass_graphComp`: the classes of two factors add.
* `LanglandsSatake.exists_bottomClasses_cupMap`: cup product on bottom classes.
-/

noncomputable section

universe w v u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped DirectSum

namespace LanglandsSatake

section Descent

universe t v' u''

open CategoryTheory.StableSystemCat

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
  {k : Type t} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat.{t} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)} {η : ∀ n, H n ⟶ H n}
  {D : Type u''} [Category.{v'} D] {G : D ⥤ StableSystemCat R F} {K : D ⥤ ModuleCat.{t} k}

/-- A descended natural map is read at a level, in a functor equal to the composite. -/
theorem app_hom_of_heq_descendMap
    (hη : ∀ n, η n ≫ τ n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))
    (hK : K = G ⋙ descend (R := R) H τ) {t : K ⟶ K}
    (ht : HEq t (Functor.whiskerLeft G (descendMap (R := R) η hη))) (A : D) {n : ℕ}
    (hn : StableSystem.start (G.obj A) ≤ n)
    {l : (H n).obj (StableSystem.obj (G.obj A) n) →ₗ[k] K.obj A}
    (hl : HEq l (levelPrecomp H τ G A hn)) (x : (H n).obj (StableSystem.obj (G.obj A) n)) :
    (t.app A).hom (l x) = l (((η n).app _).hom x) := by
  subst hK
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hl
  exact descendMap_spreadGerm (R := R) η hη (G.obj A) hn x

end Descent

section Total

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- Precomposition on the sum of all degrees, in one degree. -/
theorem component_totalPrecomp {X₁ X : C} {j : ℕ} (e : Ext.{w} X₁ X j) (Y : C) (p : ℕ)
    (z : ⨁ p, Ext.{w} X Y p) :
    DirectSum.component k ℕ (fun p => Ext.{w} X₁ Y p) (j + p)
        (ExtExternal.totalPrecomp k e Y z) =
      e.comp (DirectSum.component k ℕ (fun p => Ext.{w} X Y p) p z) rfl := by
  rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component]
  exact ExtExternal.component_toModule_lof (Q := fun p => Ext.{w} X₁ Y p) (j + ·)
    (fun _ _ h => Nat.add_left_cancel h) (fun p => e.precompOfLinear k Y rfl) z p

/-- Precomposition on the sum of all degrees vanishes below the degree of the class. -/
theorem component_totalPrecomp_eq_zero {X₁ X : C} {j n : ℕ} (hn : n < j) (e : Ext.{w} X₁ X j)
    (Y : C) (z : ⨁ p, Ext.{w} X Y p) :
    DirectSum.component k ℕ (fun p => Ext.{w} X₁ Y p) n (ExtExternal.totalPrecomp k e Y z) = 0 := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of p a =>
    rw [← DirectSum.lof_eq_of k, ExtExternal.totalPrecomp_lof k e Y a rfl,
      DirectSum.component.of, dif_neg (by omega)]
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]

omit [Linear k C] in
/-- A class that agrees with another through an isomorphism agrees with it through a composite
with that isomorphism. -/
theorem mk₀_trans_symm_comp {A A' U : C} (e : A ≅ U) (e' : A' ≅ U) {j : ℕ}
    {c : Ext.{w} A' A' j} {c₀ : Ext.{w} U U j}
    (h : c.comp (Ext.mk₀ e'.hom) (add_zero j) = (Ext.mk₀ e'.hom).comp c₀ (zero_add j)) :
    (Ext.mk₀ (e ≪≫ e'.symm).hom).comp c (zero_add j) =
      ((Ext.mk₀ e.hom).comp (c₀.comp (Ext.mk₀ e.inv) (add_zero j)) (zero_add j)).comp
        (Ext.mk₀ (e ≪≫ e'.symm).hom) (add_zero j) := by
  have h' : c = (Ext.mk₀ e'.hom).comp (c₀.comp (Ext.mk₀ e'.inv) (add_zero j)) (zero_add j) := by
    rw [← Ext.comp_assoc_of_third_deg_zero, ← h, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
  rw [h', Iso.trans_hom, Iso.symm_hom]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc,
    Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]

omit [Linear k C] in
/-- Classes concentrated in one degree add. -/
theorem gradedSingle_add {X₁ X : C} {j : ℕ} (e e' : Ext.{w} X₁ X j) :
    gradedSingle (e + e') = gradedSingle e + gradedSingle e' := by
  funext n
  rw [Pi.add_apply]
  by_cases hn : j = n
  · subst hn
    simp only [gradedSingle_self]
  · simp only [gradedSingle, dif_neg hn, add_zero]

/-- **Precomposition with a class is composition with its image** on the classes moved by an exact
functor. -/
theorem mk₀_comp_mapExactFunctor_totalPrecomp {D : Type*} [Category D] [Abelian D] [HasExt.{w} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {A M : C}
    {T L : D} {j : ℕ} (c : Ext.{w} A A j) (e : Ext.{w} T T j) (κ : T ⟶ F.obj A)
    (θ : F.obj M ⟶ L)
    (hq : (Ext.mk₀ κ).comp (c.mapExactFunctor F) (zero_add j) = e.comp (Ext.mk₀ κ) (add_zero j))
    (z : ⨁ p, Ext.{w} A M p) (n : ℕ) :
    (Ext.mk₀ κ).comp (((DirectSum.component k ℕ (fun p => Ext.{w} A M p) n
        (ExtExternal.totalPrecomp k c M z)).mapExactFunctor F).comp (Ext.mk₀ θ) (add_zero n))
          (zero_add n) =
      gradedComp (gradedSingle e) (fun q => (Ext.mk₀ κ).comp
        (((DirectSum.component k ℕ (fun p => Ext.{w} A M p) q z).mapExactFunctor F).comp
          (Ext.mk₀ θ) (add_zero q)) (zero_add q)) n := by
  by_cases hn : n < j
  · rw [component_totalPrecomp_eq_zero hn, gradedSingle_gradedComp_eq_zero _ _ hn,
      Ext.mapExactFunctor_zero, Ext.zero_comp, Ext.comp_zero]
  obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
  rw [component_totalPrecomp, gradedSingle_gradedComp, Ext.mapExactFunctor_comp,
    Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc _ _ _ (zero_add j) rfl
      (show 0 + j + m = j + m by omega), hq, Ext.comp_assoc_of_second_deg_zero]

end Total

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {N a b c : ℕ} (j : Fin ρ.count)
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom]

/-- The class of the determinant line pulled back along `φ`, on the inverse image of the functions
of a base, as a family. -/
def pointDeterminantClass (p : X ⟶ Z) (φ : X ⟶ ρ.latticeAmbient N k) :
    ∀ n, Ext ((modulePullback p).obj (structureModule Z))
      ((modulePullback p).obj (structureModule Z)) n :=
  gradedSingle ((Ext.mk₀ (transferPullbackEvalIso p).hom).comp
    ((chernClass X (pulledDeterminantLine j φ) (hasFrames_pulledDeterminantLine j φ)).comp
      (Ext.mk₀ (transferPullbackEvalIso p).inv) (add_zero 2)) (zero_add 2))

omit [Smooth X.hom] in
/-- The classes have degree two. -/
theorem isEven_pointDeterminantClass (p : X ⟶ Z) (φ : X ⟶ ρ.latticeAmbient N k) :
    IsEven (pointDeterminantClass j p φ) := fun n hn => by
  rw [pointDeterminantClass, gradedSingle, dif_neg]
  rintro rfl
  exact absurd hn (by decide)

/-- **The classes pull back to the classes of the composites.** -/
theorem gradedPre_gradedMap_pointDeterminantClass [Smooth Y.hom] {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (hfg : f ≫ g = h)
    {γ : transferPullback h (structureModule Z) ⟶
      transferPullback f (transferPullback g (structureModule Z))}
    (hγ : IsPullbackComposition hfg (structureModule Z) γ)
    [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
    (φ : Y ⟶ ρ.latticeAmbient N k) :
    gradedPre γ (gradedMap (modulePullback f) (pointDeterminantClass j g φ)) =
      gradedPost (pointDeterminantClass j h (f ≫ φ)) γ :=
  gradedPre_gradedMap_gradedSingle (modulePullback f) _ _ γ (comp_mapExactFunctor_conj hfg hγ
    (mapExactFunctor_chernClass_pulledDeterminantLine_comp j f φ))

omit [Smooth X.hom] in
/-- The classes of graphs acting on lattices add. -/
theorem pointDeterminantClass_graphAct (p : X ⟶ Z) (g : X ⟶ graphAmbient ρ a b)
    (v : X ⟶ ρ.latticeAmbient a k) :
    pointDeterminantClass j p (prod.lift g v ≫ graphAct ρ a b) =
      pointDeterminantClass j p v + pointDeterminantClass j p (g ≫ graphLattice ρ a b) := by
  have e : prod.lift g (originMap ρ X a) ≫ graphAct ρ a b = g ≫ graphLattice ρ a b := by
    rw [graphLattice, ← Category.assoc, prod.comp_lift, comp_originMap, Category.comp_id]
  rw [← e, pointDeterminantClass, pointDeterminantClass, pointDeterminantClass,
    chernClass_pulledDeterminantLine_graphAct j g v, Ext.add_comp, Ext.comp_add, gradedSingle_add]

/-- **The class of a composite window is the sum of those of its two factors.** -/
theorem pointDeterminantClass_graphComp [Smooth (graphAmbient ρ b c ⨯ graphAmbient ρ a b).hom]
    (p : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ Z) :
    pointDeterminantClass j p (graphComp ρ a b c ≫ graphLattice ρ a c) =
      pointDeterminantClass j p (prod.fst ≫ graphLattice ρ b c) +
        pointDeterminantClass j p (prod.snd ≫ graphLattice ρ a b) := by
  have e : graphComp ρ a b c ≫ graphLattice ρ a c =
      prod.lift prod.fst (prod.snd ≫ graphLattice ρ a b) ≫ graphAct ρ b c := by
    rw [graphComp_lattice]
    congr 1
    ext1 <;> simp [prod.lift_fst, prod.lift_snd]
  rw [e, pointDeterminantClass_graphAct, add_comm]

variable [IsAlgClosed k]
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b)

omit [IsAlgClosed k] in
/-- The classes of a bottom window in one degree. -/
theorem windowClasses_apply
    {T : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (κ : T ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
    [PreservesFiniteLimits (modulePullback (graphLattice ρ 0 b))]
    [PreservesFiniteColimits (modulePullback (graphLattice ρ 0 b))]
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (hM : supportedModules ρ b M) (z : (totalPointPushforward (ρ.latticeAmbient b k)).obj M)
    (n : ℕ) :
    windowClasses ρ θ κ M hM z n = (Ext.mk₀ κ).comp
      (((DirectSum.component k ℕ (fun p => Ext (structureModule (ρ.latticeAmbient b k)) M p) n
          (classesEquiv (ρ.latticeAmbient b k) M z)).mapExactFunctor
            (modulePullback (graphLattice ρ 0 b))).comp
        (Ext.mk₀ ((θ b).hom.app ⟨M, hM⟩)) (add_zero n)) (zero_add n) :=
  rfl

omit [IsAlgClosed k] in
/-- **Cup product with the determinant class is composition with the class of the lattice of a
graph** on the classes of a bottom window. -/
theorem windowClasses_cup (p : graphAmbient ρ 0 b ⟶ Z)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (hM : supportedModules ρ b M)
    (z : (totalPointPushforward (ρ.latticeAmbient b k)).obj M) :
    windowClasses ρ θ (bottomKappa ρ b p).hom M hM
        (((pointPushforwardCup (ρ.latticeAmbient b k) (ρ.determinantClass j b)).app M).hom z) =
      gradedComp (pointDeterminantClass j p (graphLattice ρ 0 b))
        (windowClasses ρ θ (bottomKappa ρ b p).hom M hM z) := by
  have := (exact_modulePullback_graphLattice_zero ρ b).1
  have := (exact_modulePullback_graphLattice_zero ρ b).2.1
  have hq := mk₀_trans_symm_comp (transferPullbackEvalIso p)
    (transferPullbackEvalIso (graphLattice ρ 0 b))
    (mapExactFunctor_determinantClass_comp j (graphLattice ρ 0 b))
  funext n
  rw [windowClasses_apply, classesEquiv_cup]
  exact mk₀_comp_mapExactFunctor_totalPrecomp (modulePullback (graphLattice ρ 0 b))
    (ρ.determinantClass j b) _ (bottomKappa ρ b p).hom ((θ b).hom.app ⟨M, hM⟩) hq
    (classesEquiv (ρ.latticeAmbient b k) M z) n

variable {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']
  {P : HopfAlgebra.BorelTorus k H X'}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- Cup product is read at a level. -/
theorem classCupMap_cohomologyLevel {e : ℕ}
    {cl : ∀ n, Ext (structureModule (ρ.latticeAmbient n k))
      (structureModule (ρ.latticeAmbient n k)) e}
    (hc : ρ.CommutesWithCup γ cl) (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n)
    (x : (totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)) :
    ((ρ.classCupMap P hc).app A).hom (cohomologyLevel γ A hn x) =
      cohomologyLevel γ A hn (((pointPushforwardCup (ρ.latticeAmbient n k) (cl n)).app _).hom x) :=
  app_hom_of_heq_descendMap (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (η := fun n => pointPushforwardCup (ρ.latticeAmbient n k) (cl n)) hc
    (G := (ρ.IsSatakeSystem P).ι) (cohomology_eq_comp P ρ γ) (t := ρ.classCupMap P hc) HEq.rfl
    A hn (cohomologyLevel_heq P ρ γ A hn) x

/-- **Cup product with the determinant class on bottom classes** is composition with the class of
the lattice of a graph, from some level on. -/
theorem exists_bottomClasses_cupMap (A : ρ.SatakeCategory P) :
    ∃ n, ∀ b, n ≤ b → ∀ (p : graphAmbient ρ 0 b ⟶ Z) (x : (ρ.cohomology P γ).obj A),
      bottomClasses ρ θ (bottomKappa ρ b p).hom γ hγ A
          (((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass j γ)).app A).hom x) =
        gradedComp (pointDeterminantClass j p (graphLattice ρ 0 b))
          (bottomClasses ρ θ (bottomKappa ρ b p).hom γ hγ A x) := by
  obtain ⟨a, ha⟩ := A.property
  refine ⟨a + StableSystem.start A.obj, fun b hb p x => ?_⟩
  have hA : StableSystem.start A.obj ≤ b := by omega
  have hM := supportedModules_of_isSatakeModule ρ (ha b (by omega))
  obtain ⟨x, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hA).2 x
  rw [bottomClasses_cohomologyLevel ρ θ _ γ hγ A hA hM x]
  rw [cohomologyCupMap_eq]
  refine Eq.trans (congrArg _ (classCupMap_cohomologyLevel γ
    (ρ.commutesWithCup_determinantClass j γ) A hA x)) ?_
  exact (bottomClasses_cohomologyLevel ρ θ _ γ hγ A hA hM _).trans
    (windowClasses_cup j θ p _ hM x)

end LanglandsSatake

end
