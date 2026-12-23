import Canon.Lemmas.LanglandsSatake.Convolution.LiftDelta
import Canon.Lemmas.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.LanglandsSatake.Convolution.LevelZeroProduct
import Canon.Lemmas.LanglandsSatake.Convolution.LiftRetraction
import Canon.Lemmas.LanglandsSatake.Convolution.WindowLinkInstance
import Canon.Lemmas.LanglandsSatake.ExternalProduct.PointPushforward
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeRealisation

/-!
# The product with delta on the right

Composing a graph with the graph of level zero over the base point gives the lattice of the graph.
So the lift of `Y` times the lift of delta is the direct image of the lift of `Y` along that
section, and its lowest direct image along the composition of graphs is, pulled back to the graphs
of level zero, that of the lift along the lattice, which is `Y`, naturally.  So a natural universal
product with delta on the right is the inclusion of windows.

## Main results

* `LanglandsSatake.nonempty_member_delta_iso`: the members of delta.
* `LanglandsSatake.baseSection_graphComp_graphLattice`: the composite of the section.
* `LanglandsSatake.nonempty_homology_graphComp_delta_iso`: the lowest direct image.
* `LanglandsSatake.nonempty_windowProduct_delta_iso`: the delta move on the right.
-/

universe u v' u'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory
open LanglandsStatement (MatrixRealisation)

noncomputable section

namespace LanglandsSatake

attribute [local instance] smooth_ambientPair smooth_graph_prod_lattice smooth_graph_prod_graph
  MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt smooth_rationalPoint

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {a b : ℕ}

omit [IsAlgClosed k] [CharZero k] in
/-- The base is isomorphic to the rational point. -/
theorem isIso_rationalPoint_hom :
    IsIso (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom := by
  change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  infer_instance

omit [IsAlgClosed k] [CharZero k] in
/-- The points of the loops in the windows are closed. -/
theorem isClosedImmersion_loopPoint_one (n : ℕ) :
    IsClosedImmersion (ρ.loopPoint (K := k) n 1).left := by
  have := isIso_rationalPoint_hom (k := k)
  have : IsClosedImmersion ((ρ.loopPoint (K := k) n 1).left ≫ (ρ.latticeAmbient n k).hom) := by
    rw [Over.w]; infer_instance
  exact IsClosedImmersion.of_comp _ (ρ.latticeAmbient n k).hom

/-- The members of a delta system of level zero are the point modules at the base points. -/
theorem nonempty_member_delta_iso {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) {A : ρ.SatakeCategory P}
    (hA : satakeLevel ρ P A = 0) (hδ : IsDeltaAtBasePoint ρ P A) (n : ℕ) :
    Nonempty (StableSystem.obj A.obj n ≅ (pushforwardDModule (ρ.loopPoint (K := k) n 1)).obj
      (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) := by
  obtain ⟨n₀, h₀⟩ := hδ
  have hstart : StableSystem.start A.obj ≤ n :=
    (hasSatakeLevel_satakeLevel ρ P A).1.trans (hA.trans_le (Nat.zero_le n))
  suffices ∀ j, n₀ ≤ n + j → Nonempty (StableSystem.obj A.obj n ≅
      (pushforwardDModule (ρ.loopPoint (K := k) n 1)).obj
        (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) from
    this n₀ (Nat.le_add_left _ _)
  intro j
  induction j generalizing n with
  | zero => exact fun hn => h₀ n hn
  | succ j ih =>
    intro hn
    obtain ⟨e⟩ := ih (n + 1) (hstart.trans (Nat.le_succ n)) (by omega)
    have := isClosedImmersion_loopPoint_one ρ n
    have := ρ.isClosedImmersion_ambientInclusion n k
    obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso (ρ.loopPoint (K := k) n 1)
      (ρ.ambientInclusion n k)
    rw [ρ.loopPoint_ambientInclusion n (isBounded_one ρ n)] at c
    let F := pushforwardDModule (ρ.ambientInclusion n k)
    have : F.Faithful := ⟨fun {M N} _ _ h => (bijective_map_pushforwardDModule _ M N).1 h⟩
    have : F.Full := ⟨fun {M N} f => (bijective_map_pushforwardDModule _ M N).2 f⟩
    exact ⟨F.preimageIso (A.obj.iso n hstart ≪≫ e ≪≫ (c.app _).symm)⟩

omit [IsAlgClosed k] [CharZero k] in
/-- **Composing with the graph over the base point gives the lattice.** -/
theorem baseSection_graphComp_graphLattice
    [IsIso (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom]
    (e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ graphAmbient ρ 0 a)
    (he : e ≫ graphLattice ρ 0 a = ρ.loopPoint a 1) :
    baseSection (X := graphAmbient ρ a b) e ≫ graphComp ρ 0 a b ≫ graphLattice ρ 0 b =
      graphLattice ρ a b := by
  rw [graphComp_lattice, prod.lift_map_assoc, Category.comp_id, Category.assoc, he, graphLattice]
  congr 2
  exact congrArg (· ≫ ρ.loopPoint a 1) (Over.OverMorphism.ext (by simp [toBaseHom]))

variable {C : Type u'} [Category.{v'} C]
  (F : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))

/-- A product with a constant second factor is, on a full subcategory, what its second factor
gives there. -/
def constProductIso {C' M N W L : Type*} [Category C'] [Category M] [Category N] [Category W]
    [Category L] {P : ObjectProperty M} (G : C' ⥤ M) (hG : ∀ x, P (G.obj x)) {E : M ⥤ N ⥤ W}
    (H : L ⥤ N) {D : L} {D' : N} (d : H.obj D ≅ D') {S : M ⥤ W}
    (p : P.ι ⋙ E.flip.obj D' ≅ P.ι ⋙ S) :
    Functor.prod' G ((Functor.const C').obj D ⋙ H) ⋙ Functor.uncurry.obj E ≅
      G ⋙ S :=
  (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp :
      Functor.prod' G ((Functor.const C').obj D ⋙ H) ⋙ Functor.uncurry.obj E ≅
        (P.lift G hG ⋙ P.ι) ⋙ E.flip.obj (H.obj D)) ≪≫
    Functor.isoWhiskerLeft _ (E.flip.mapIso d) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ p ≪≫ (Functor.associator _ _ _).symm

/-- A functor through a factorisation of its source, rewritten there. -/
def composeThroughIso {C' B M M' A A₁ A₂ A₃ N₁ N₂ : Type*} [Category C'] [Category B]
    [Category M] [Category M'] [Category A] [Category A₁] [Category A₂] [Category A₃]
    [Category N₁] [Category N₂] {Y : C' ⥤ M} {Φ : C' ⥤ B} {G : B ⥤ M'} {V : M' ⥤ M}
    {t : M' ⥤ M'} {s : M ⥤ A} {φ : A ⥤ A₁} {s' : M' ⥤ A₂} {ψ : A₂ ⥤ A₁} {h : A₁ ⥤ N₁}
    {φ' : A₂ ⥤ A₃} {h' : A₃ ⥤ N₂} {p : N₂ ⥤ N₁} (u : Y ≅ (Φ ⋙ G) ⋙ V)
    (c : (V ⋙ s) ⋙ φ ≅ s' ⋙ ψ) (i : t ≅ 𝟭 M')
    (q : ((Φ ⋙ G) ⋙ t) ⋙ s' ⋙ ψ ⋙ h ≅ ((Φ ⋙ G) ⋙ s' ⋙ φ' ⋙ h') ⋙ p) :
    Y ⋙ s ⋙ φ ⋙ h ≅ (Φ ⋙ G ⋙ s' ⋙ φ' ⋙ h') ⋙ p :=
  Functor.isoWhiskerRight u (s ⋙ φ ⋙ h) ≪≫
    Functor.isoWhiskerLeft (Φ ⋙ G) (Functor.isoWhiskerRight c h) ≪≫
      Functor.isoWhiskerRight
        ((Functor.rightUnitor (Φ ⋙ G)).symm ≪≫ Functor.isoWhiskerLeft _ i.symm)
        (s' ⋙ ψ ⋙ h) ≪≫ q

/-- **The lowest direct image of the product with delta.** -/
theorem nonempty_homology_graphComp_delta_iso (hF : ∀ x, IsHolonomicDModule (F.obj x))
    (D : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)))
    (hD : Nonempty (D ≅ (pushforwardDModule (ρ.loopPoint (K := k) a 1)).obj
      (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj))
    (n : ℤ) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty (liftLiftTimes ρ F ((Functor.const C).obj D) ⋙ singleFunctor _ 0 ⋙
        directImage (graphComp ρ 0 a b) ⋙ homologyFunctor _ n ≅
      (F ⋙ graphLift ρ a b ⋙ singleFunctor _ 0 ⋙ directImage (graphLattice ρ a b) ⋙
        homologyFunctor _ n) ⋙ modulePullback (graphLattice ρ 0 b)) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  let pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  have := isIso_rationalPoint_hom (k := k)
  let T : SmoothVariety k := ⟨pt, smoothSeparated_baseOver k⟩
  let G : SmoothVariety k := ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩
  let Z : SmoothVariety k := ⟨graphAmbient ρ 0 a, smoothSeparated_graphAmbient ρ 0 a⟩
  let B : SmoothVariety k := ⟨graphAmbient ρ 0 b, smoothSeparated_graphAmbient ρ 0 b⟩
  have := smooth_graphAmbient ρ a b
  have := smooth_graphAmbient ρ 0 a
  have := smooth_graphAmbient ρ 0 b
  have := isIso_graphLattice_zero ρ a
  have := isIso_levelZeroHom ρ b
  have := isClosedImmersion_loopPoint_one ρ a
  let e : pt ⟶ graphAmbient ρ 0 a := ρ.loopPoint a 1 ≫ inv (graphLattice ρ 0 a)
  have he : e ≫ graphLattice ρ 0 a = ρ.loopPoint a 1 := by simp [e]
  have : IsIso (inv (graphLattice ρ 0 a)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (inv (graphLattice ρ 0 a))))
  have : IsClosedImmersion e.left :=
    inferInstanceAs (IsClosedImmersion ((ρ.loopPoint a 1).left ≫ (inv (graphLattice ρ 0 a)).left))
  let eV : T ⟶ Z := ObjectProperty.homMk e
  have : IsIso T.obj.hom := isIso_rationalPoint_hom (k := k)
  have : IsClosedImmersion (toSchemeHom eV) := ‹IsClosedImmersion e.left›
  let s := baseSection (X := graphAmbient ρ a b) e
  have : IsClosedImmersion s.left := isClosedImmersion_baseSection (X := G) eV
  let μ := graphComp ρ 0 a b
  have hL : ∀ x, IsHolonomicDModule ((graphLift ρ a b).obj (F.obj x)) := fun x =>
    isHolonomicDModule_graphLift ρ (hF x)
  obtain ⟨dl⟩ := hD
  obtain ⟨de⟩ := nonempty_graphLift_zero_delta_iso ρ a e he
  obtain ⟨pp⟩ := nonempty_externalProduct_basePoint_iso (R := pt) (smoothSeparated_graphAmbient ρ a b)
    (smoothSeparated_graphAmbient ρ 0 a) (smoothSeparated_baseOver k) e
  let d : (graphLift ρ 0 a).obj D ≅ (pushforwardDModule e).obj (structureModule pt) :=
    (graphLift ρ 0 a).mapIso dl ≪≫ de
  let u : liftLiftTimes ρ F ((Functor.const C).obj D) ≅
      (F ⋙ graphLift ρ a b) ⋙ pushforwardDModule s :=
    constProductIso (F ⋙ graphLift ρ a b) hL (graphLift ρ 0 a) d pp
  obtain ⟨es⟩ := nonempty_directImage_single_iso s
  obtain ⟨cc₀⟩ := nonempty_directImage_comp_iso s μ
  let cc := singleIsoOfMinus 0 cc₀
  let g : G ⟶ B := ObjectProperty.homMk (s ≫ μ)
  let f : G ⟶ ambientVariety ρ b := ObjectProperty.homMk (graphLattice ρ a b)
  have hgf : g ≫ levelZeroHom ρ b = 𝟙 G ≫ f := ObjectProperty.hom_ext _
    ((Category.assoc _ _ _).trans
      ((baseSection_graphComp_graphLattice ρ e he).trans (Category.id_comp _).symm))
  obtain ⟨q⟩ := nonempty_lowest_push_square_iso (P := holonomicPreservation) (S := G)
    (F ⋙ graphLift ρ a b) hL (𝟙 G) (levelZeroHom ρ b) f g hgf n
  exact ⟨composeThroughIso u (Functor.isoWhiskerRight es.symm (directImage μ) ≪≫ cc)
    (sheafTensorTransferIdIso (graphAmbient ρ a b)) q⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}

include hG in
/-- **The delta move on the right.** A natural universal product of the windows `(a, b)` with the
member of delta is the inclusion of windows. -/
theorem nonempty_windowProduct_delta_iso (hab : a ≤ b) {one : ρ.SatakeCategory P}
    (hone : satakeLevel ρ P one = 0) (hδ : IsDeltaAtBasePoint ρ P one)
    (T : (windowModules ρ P a b).FullSubcategory ⥤ (windowModules ρ P 0 b).FullSubcategory)
    (ψ : ∀ Y n, Abelian.Ext
      ((modulePullback (graphComp ρ 0 a b)).obj ((moduleWindowLift ρ P 0 b).obj (T.obj Y)))
      ((liftLiftTimes ρ (windowModules ρ P a b).ι
        ((Functor.const _).obj (StableSystem.obj one.obj a))).obj Y) n)
    (huniv : ∀ Y Z, Set.BijOn
      (fun f : Z ⟶ T.obj Y => gradedPre
        ((modulePullback (graphComp ρ 0 a b)).map ((moduleWindowLift ρ P 0 b).map f)) (ψ Y))
      Set.univ (codimensionClasses (graphComp ρ 0 a b) (jetsDimension k H (2 * a))
        ((moduleWindowLift ρ P 0 b).obj Z) ((liftLiftTimes ρ (windowModules ρ P a b).ι
          ((Functor.const _).obj (StableSystem.obj one.obj a))).obj Y) : Set _))
    (hnat : ∀ {Y Y' : (windowModules ρ P a b).FullSubcategory} (g : Y ⟶ Y'), gradedPre
        ((modulePullback (graphComp ρ 0 a b)).map ((moduleWindowLift ρ P 0 b).map (T.map g)))
        (ψ Y') = gradedPost (ψ Y) ((liftLiftTimes ρ (windowModules ρ P a b).ι
          ((Functor.const _).obj (StableSystem.obj one.obj a))).map g)) :
    Nonempty (T ≅ windowModulesInclusion ρ P a b) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have : Algebra.Smooth k H := hG.1
  have := smooth_graphAmbient ρ 0 b
  have := smooth_graphAmbient ρ a b
  have := smooth_graphAmbient ρ 0 a
  have := smooth_graphComp ρ 0 a b
  have := quasiCompact_graphAmbient ρ a b
  have := quasiCompact_graphAmbient ρ 0 a
  have := compactSpace_prod (graphAmbient ρ a b) (graphAmbient ρ 0 a)
  let D : (windowModules ρ P 0 a).FullSubcategory :=
    ⟨StableSystem.obj one.obj a,
      windowModules_member (Nat.zero_le a) (hone.trans_le (Nat.zero_le _))⟩
  let GB : (windowModules ρ P a b).FullSubcategory ⥤ (windowModules ρ P 0 a).FullSubcategory :=
    (Functor.const _).obj D
  let N := liftLiftTimes ρ (windowModules ρ P a b).ι
    ((Functor.const (windowModules ρ P a b).FullSubcategory).obj (StableSystem.obj one.obj a))
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      (affineJetScheme k H (2 * a)).hom := smoothOfRelativeDimension_jets hG (2 * a)
  have hb := bounds_push_liftLiftTimes ρ (𝟭 _ ⋙ (windowModules ρ P a b).ι)
    (GB ⋙ (windowModules ρ P 0 a).ι) hG P
    (J := ⟨affineJetScheme k H (2 * a), haveI := JetAlgebra.smooth k H (2 * a)
      smoothSeparated_baseOver (JetAlgebra k H (2 * a))⟩)
    (isHolonomicDModule_liftTimes (𝟭 _) GB) (hasPairCharts_liftTimes hG hab (𝟭 _) GB)
    (fun x => (GB.obj x).property.2.1.isZeroOn_compl)
  obtain ⟨r⟩ := nonempty_comp_graphLift_zero_iso ρ (windowModules ρ P a b).ι
    fun Y => (windowModules_le_zero ρ P a b _ Y.property).2.1.isZeroOn_compl
  obtain ⟨m⟩ := nonempty_homology_graphComp_delta_iso ρ (windowModules ρ P a b).ι
    (fun Y => Y.property.1.1) _ (nonempty_member_delta_iso ρ P hone hδ a)
    (-(jetsDimension k H (2 * a) : ℤ))
  obtain ⟨ret⟩ : Nonempty ((windowModules ρ P a b).ι ⋙ graphLift ρ a b ⋙ singleFunctor _ 0 ⋙
      directImage (graphLattice ρ a b) ⋙ homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ)) ≅
        (windowModules ρ P a b).ι) := by
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le hab
    exact nonempty_retraction_graphLift hG P ρ a N' (Q := windowModules ρ P a (a + N'))
      fun Y hY => ⟨hY.1.1, (VanishesOffLevel.mono hY.2.1
        (Nat.add_sub_cancel_left a N').le).isZeroOn_boundedPoints_compl⟩
  let v : (windowModules ρ P a b).ι ⋙ graphLift ρ 0 b ≅
      N ⋙ singleFunctor _ 0 ⋙ directImage (graphComp ρ 0 a b) ⋙
        homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ)) :=
    r ≪≫ Functor.isoWhiskerRight ret.symm _ ≪≫ m.symm
  obtain ⟨ψ', -, hbij, hnat'⟩ := exists_natural_universal_codimensionClasses
    (graphComp ρ 0 a b) (jetsDimension k H (2 * a)) N ((windowModules ρ P a b).ι ⋙ graphLift ρ 0 b)
    (fun x => (hb x).1) (fun x => (hb x).2) v
  let T' := windowModulesInclusion ρ P a b
  let L := moduleWindowLift ρ P 0 b ⋙ modulePullback (graphComp ρ 0 a b)
  let K : ∀ (Y : (windowModules ρ P a b).FullSubcategory)
      (Z : (windowModules ρ P 0 b).FullSubcategory),
      Set (∀ n, Abelian.Ext (L.obj Z) (N.obj Y) n) := fun Y Z =>
    SetLike.coe (codimensionClasses (graphComp ρ 0 a b) (jetsDimension k H (2 * a))
      ((moduleWindowLift ρ P 0 b).obj Z) (N.obj Y))
  have huniv' : ∀ Y Z, Set.BijOn (fun f : Z ⟶ T'.obj Y => gradedPre (L.map f) (ψ' Y))
      Set.univ (K Y Z) := fun Y Z => by
    have hl := bijective_graphLift_zero_map ρ b Z.2.2.1.isZeroOn_compl
      (T'.obj Y).2.2.1.isZeroOn_compl
    refine (hbij Y _).comp (f := fun f : Z ⟶ T'.obj Y => (graphLift ρ 0 b).map f.hom)
      ⟨fun _ _ => trivial, fun f _ g _ h => InducedCategory.hom_ext (hl.1 h), fun g _ => ?_⟩
    obtain ⟨f, hf⟩ := hl.2 g
    exact ⟨ObjectProperty.homMk f, trivial, hf⟩
  exact nonempty_iso_of_universal_families (F := L) K (T := T) (T' := T') ψ ψ' huniv huniv'
    hnat hnat'

end LanglandsSatake

end
