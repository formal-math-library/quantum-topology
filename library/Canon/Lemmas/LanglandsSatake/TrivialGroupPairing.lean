/-
Classes on the windows of the trivial group.
-/
import Canon.Lemmas.LanglandsSatake.Convolution.AssociatedOfComparisons
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLevelZero
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AssociativityComparisons
import Canon.Lemmas.LanglandsSatake.Fibre.ComparisonUnique
import Canon.Lemmas.LanglandsStatement.TrivialGroupSystem

/-!
# Classes on the windows of the trivial group

For the trivial group the graph ambients between windows `a ≤ b` are points, the lift to them is
the inverse image, and so `μ^* L M ≅ L M ⊠ L O` for every module `M`.  Split epimorphisms on one
bracketing of a threefold product and zero on the inner factor of the other are not associated.

## Main results

* `LanglandsSatake.TrivialGroup.nonempty_iso_graphLift`
* `LanglandsSatake.TrivialGroup.nonempty_iso_lift_pair`
* `LanglandsSatake.not_isAssociatedPairings_of_isSplitEpi`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement TopologicalSpace Opposite

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_prod

section Graded

variable {C D E : Type*} [Category* C] [Abelian C] [HasExt.{u} C] [Category* D] [Abelian D]
  [HasExt.{u} D] [Category* E] [Abelian E] [HasExt.{u} E]

/-- Composites with the zero family, moved, are zero. -/
theorem gradedPre_comp_map_zero (T : D ⥤ C) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (F : E ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {X Y : E} {Z : D} (z : ∀ i, Abelian.Ext Z (F.obj X) i) {A B : C}
    (p : A ⟶ T.obj Z) (a : T.obj (F.obj Y) ⟶ B) :
    gradedPre p (gradedPost (gradedMap T
      (gradedComp z (gradedMap F (fun n => (0 : Abelian.Ext X Y n))))) a) = fun _ => 0 :=
  funext fun n => by simp [gradedPre, gradedPost, gradedMap, gradedComp]

/-- A map whose family of classes vanishes is zero. -/
theorem eq_zero_of_gradedOf {X Y : C} {f : X ⟶ Y}
    (h : gradedOf f = fun n => (0 : Abelian.Ext X Y n)) : f = 0 :=
  (Abelian.Ext.mk₀_bijective _ _).1 ((congrFun h 0).trans (Abelian.Ext.mk₀_zero _ _).symm)

omit [Abelian C] [HasExt.{u} C] [Abelian D] [HasExt.{u} D] [Abelian E] [HasExt.{u} E] in
/-- A twofold product of isomorphic objects vanishes with the product. -/
private theorem isZero_obj_of_iso (F : C ⥤ E ⥤ D) {A A' : C} {B B' : E} (e₁ : A ≅ A')
    (e₂ : B ≅ B')
    (h : IsZero ((F.obj A).obj B)) : IsZero ((F.obj A').obj B') :=
  IsZero.of_iso h ((F.mapIso e₁).app B ≪≫ (F.obj A').mapIso e₂).symm

omit [Abelian C] [HasExt.{u} C] [Abelian D] [HasExt.{u} D] [Abelian E] [HasExt.{u} E] in
/-- A threefold product of isomorphic objects vanishes with the product. -/
private theorem isZero_obj_obj_of_iso {D' E' : Type*} [Category* D'] [Category* E']
    (G : D ⥤ E' ⥤ D')
    (F : C ⥤ E ⥤ D) {A A' : C} {B B' : E} {Z Z' : E'} (e₁ : A ≅ A') (e₂ : B ≅ B') (e₃ : Z ≅ Z')
    (h : IsZero ((G.obj ((F.obj A).obj B)).obj Z)) :
    IsZero ((G.obj ((F.obj A').obj B')).obj Z') :=
  IsZero.of_iso h ((G.mapIso ((F.mapIso e₁).app B ≪≫ (F.obj A').mapIso e₂)).app Z ≪≫
    (G.obj ((F.obj A').obj B')).mapIso e₃).symm

end Graded

section SplitEpi

variable {k : Type u} [Field k] [CharZero k] {P Q R U V W : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom] [Smooth U.hom] [Smooth V.hom] [Smooth W.hom]
  {μPQ : P ⨯ Q ⟶ U} {μUR : U ⨯ R ⟶ W} {μQR : Q ⨯ R ⟶ V} {μPV : P ⨯ V ⟶ W}
  {hμ : (prod.associator P Q R).hom ≫ prod.map (𝟙 P) μQR ≫ μPV =
    prod.map μPQ (𝟙 R) ≫ μUR}
  {MP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {MQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {MR : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {MU : SheafOfModules.{u} (differentialOperatorSheaf U)}
  {MV : SheafOfModules.{u} (differentialOperatorSheaf V)}
  {MW MW' : SheafOfModules.{u} (differentialOperatorSheaf W)}

/-- Where the inner factor of one bracketing is zero, association kills the other composite. -/
private theorem exists_comp_eq_zero
    {ext : ∀ X Y : Over (Spec (CommRingCat.of k)),
      SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
          SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}
    [∀ X Y (M : SheafOfModules.{u} (differentialOperatorSheaf X)), ((ext X Y).obj M).Additive]
    [∀ X Y (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
      ((ext X Y).flip.obj N).Additive]
    {pair : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
      (M : SheafOfModules.{u} (differentialOperatorSheaf X))
      (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
        DModulePairing (prod.fst : X ⨯ Y ⟶ X) prod.snd M N (((ext X Y).obj M).obj N)}
    {x : ∀ i, Abelian.Ext ((modulePullback μPQ).obj MU) (((ext P Q).obj MP).obj MQ) i}
    {y : ∀ i, Abelian.Ext ((modulePullback μUR).obj MW) (((ext U R).obj MU).obj MR) i}
    {y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((ext P V).obj MP).obj MV) i}
    {α : MW ⟶ MW'}
    (h : IsAssociatedPairings ext pair μPQ μUR μQR μPV hμ x y
      (fun _ => (0 : Abelian.Ext ((modulePullback μQR).obj MV) (((ext Q R).obj MQ).obj MR) _))
      y' α) :
    ∃ (_ : PreservesFiniteLimits ((ext (P ⨯ Q) R).flip.obj MR))
      (_ : PreservesFiniteColimits ((ext (P ⨯ Q) R).flip.obj MR))
      (_ : PreservesFiniteLimits (modulePullback (prod.map μPQ (𝟙 R))))
      (_ : PreservesFiniteColimits (modulePullback (prod.map μPQ (𝟙 R))))
      (θ : (modulePullback (prod.map μPQ (𝟙 R))).obj (((ext U R).obj MU).obj MR) ⟶
        ((ext (P ⨯ Q) R).flip.obj MR).obj ((modulePullback μPQ).obj MU))
      (γ : (modulePullback (prod.map μPQ (𝟙 R) ≫ μUR)).obj MW ⟶
        (modulePullback (prod.map μPQ (𝟙 R))).obj ((modulePullback μUR).obj MW)),
      IsPairingPullback (prod.map μPQ (𝟙 R)) (pair U R MU MR)
        (pair (P ⨯ Q) R ((modulePullback μPQ).obj MU) MR)
        (b := 𝟙 R) (fun _ => transferUnitOn μPQ MU le_rfl)
        (fun _ => restrictDSection MR (le_of_eq rfl)) θ ∧
      IsPullbackComposition (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW γ ∧
      gradedComp (gradedPre γ (gradedPost (gradedMap (modulePullback (prod.map μPQ (𝟙 R))) y) θ))
          (gradedMap ((ext (P ⨯ Q) R).flip.obj MR) x) = fun _ => 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, θ, θ', γ, γ', γT, a, hθ, -, hγ, -, -, -, e⟩ := h
  exact ⟨‹_›, ‹_›, ‹_›, ‹_›, θ, γ, hθ, hγ, e.trans (gradedPre_comp_map_zero _ _ _ _ _)⟩

/-- Split epimorphisms for one bracketing, with non-zero target, are not associated with zero on
the inner factor of the other. -/
theorem not_isAssociatedPairings_of_isSplitEpi
    (x : (modulePullback μPQ).obj MU ⟶ ((externalProduct P Q).obj MP).obj MQ) [IsSplitEpi x]
    (y : (modulePullback μUR).obj MW ⟶ ((externalProduct U R).obj MU).obj MR) [IsSplitEpi y]
    (hne : ¬ IsZero
      (((externalProduct (P ⨯ Q) R).obj (((externalProduct P Q).obj MP).obj MQ)).obj MR))
    (y' : ∀ i, Abelian.Ext ((modulePullback μPV).obj MW') (((externalProduct P V).obj MP).obj MV) i)
    (α : MW ⟶ MW') :
    ¬ IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) μPQ μUR μQR μPV hμ
      (gradedOf x) (gradedOf y)
      (fun _ => (0 : Abelian.Ext ((modulePullback μQR).obj MV)
        (((externalProduct Q R).obj MQ).obj MR) _)) y' α := by
  intro h
  obtain ⟨_, _, _, _, θ, γ, hθ, hγ, e⟩ := exists_comp_eq_zero h
  obtain ⟨γ₀, _, hγ₀⟩ := exists_isPullbackComposition
    (rfl : prod.map μPQ (𝟙 R) ≫ μUR = _) MW
  obtain rfl := hγ.eq hγ₀
  obtain ⟨θ₀, hθ₀⟩ := exists_pairingPullbackIso μPQ (𝟙 R) MU MR
  have hθ' := hθ₀.comp_externalProduct_map (u' := fun _ => transferUnitOn μPQ MU le_rfl)
    (v' := fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O))
    (𝟙 _) ((transferPullbackIdIso R).hom.app MR) (fun _ _ => rfl)
    (fun O n =>
      (transferPullbackIdIso_apply MR O n).trans (restrictDSection_self MR _ n).symm ▸ rfl)
  obtain rfl := IsPairingPullback.eq (prod.map_fst μPQ (𝟙 R)).symm (prod.map_snd μPQ (𝟙 R)).symm
    (isGeneratedBy_externalPairing U R MU MR) hθ hθ'
  have h := eq_zero_of_gradedOf ((gradedComp_gradedOf_moved _ _ y x γ _).symm.trans
    e)
  exact hne (IsZero.of_epi_eq_zero _ h)

end SplitEpi

namespace TrivialGroup

open LanglandsStatement.TrivialGroup

variable {k : Type u} [Field k]

attribute [local instance] MatrixRealisation.smooth_latticeAmbient isIso_pointAmbient_hom
  smooth_graphAmbient

/-- Maps to a space isomorphic to the base agree. -/
theorem hom_eq {X Y : Over (Spec (CommRingCat.of k))} [IsIso Y.hom] (f g : X ⟶ Y) : f = g :=
  Over.OverMorphism.ext ((cancel_mono Y.hom).1 ((Over.w f).trans (Over.w g).symm))

/-- The graph ambient of windows `a ≤ b` is a point. -/
theorem isIso_graphAmbient_hom {a b : ℕ} (hab : a ≤ b) :
    IsIso (graphAmbient (pointRealisation k) a b).hom := by
  obtain ⟨N, rfl⟩ : ∃ N, b = a + N := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
  let p := graphPoint (pointRealisation k) a N (1 : LoopGroup k k k) (isBounded_one _ _)
  have hfac : ∀ j, IsIso (graphFactor k ((pointRealisation k).Slots j a)
      ((pointRealisation k).Slots j (a + N))).hom := fun j => by
    have : IsEmpty ((pointRealisation k).Slots j a ⊕ (pointRealisation k).Slots j (a + N)) :=
      ⟨fun s => s.elim (fun q => q.down.1.elim0) fun q => q.down.1.elim0⟩
    have := isIso_latticeFactor_hom_of_isEmpty k
      ((pointRealisation k).Slots j a ⊕ (pointRealisation k).Slots j (a + N))
    have := RationalPoint.subsingleton
      (latticeFactor k ((pointRealisation k).Slots j a ⊕ (pointRealisation k).Slots j (a + N)))
    let O := graphOpens k ((pointRealisation k).Slots j a) ((pointRealisation k).Slots j (a + N))
    have hO : O = ⊤ := top_le_iff.1 fun z _ => by
      obtain ⟨y⟩ : Nonempty (graphFactor k ((pointRealisation k).Slots j a)
          ((pointRealisation k).Slots j (a + N))).left :=
        ⟨(p ≫ Pi.π _ j).left.base (IsLocalRing.closedPoint k)⟩
      exact Subsingleton.elim (O.ι.base y) z ▸ y.2
    have : IsIso O.ι := hO ▸ (Scheme.topIso _).isIso_hom
    exact inferInstanceAs (IsIso (O.ι ≫ _))
  let T := graphAmbient (pointRealisation k) a (a + N)
  have ht : IsTerminal T := IsTerminal.ofUniqueHom
    (fun Y => Pi.lift fun j =>
      haveI := hfac j; Over.homMk (Y.hom ≫ inv (graphFactor k _ _).hom) (by simp))
    fun Y m => Pi.hom_ext _ _ fun j => haveI := hfac j; hom_eq _ _
  let e := ht.uniqueUpToIso (Over.mkIdTerminal (X := Spec (CommRingCat.of k)))
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  exact Over.w e.hom ▸ inferInstanceAs (IsIso (e.hom.left ≫ 𝟙 _))

/-- A product of two points is a point. -/
theorem isIso_prod_hom (X Y : Over (Spec (CommRingCat.of k))) [IsIso X.hom] [IsIso Y.hom] :
    IsIso (X ⨯ Y).hom := by
  have : IsIso (prod.fst : X ⨯ Y ⟶ X) :=
    ⟨prod.lift (𝟙 X) (Over.homMk (X.hom ≫ inv Y.hom) (by simp)),
    prod.hom_ext (hom_eq _ _) (hom_eq _ _), hom_eq _ _⟩
  have : IsIso (prod.fst : X ⨯ Y ⟶ X).left := inferInstanceAs (IsIso ((Over.forget _).map prod.fst))
  exact Over.w (prod.fst : X ⨯ Y ⟶ X) ▸ inferInstance

variable [CharZero k] [IsAlgClosed k]

omit [CharZero k] [IsAlgClosed k] in
/-- The lift to the graphs between windows `a ≤ b` is the inverse image. -/
theorem nonempty_iso_graphLift {a b : ℕ} (hab : a ≤ b)
    (M : SheafOfModules.{u} (differentialOperatorSheaf ((pointRealisation k).latticeAmbient b k))) :
    Nonempty ((graphLift (pointRealisation k) a b).obj M ≅
      (modulePullback (graphLattice (pointRealisation k) a b)).obj M) := by
  let ρ := pointRealisation k
  have := isIso_graphAmbient_hom (k := k) hab
  let q := graphLattice ρ a b
  have : IsIso q.left := IsIso.of_isIso_fac_right (Over.w q)
  let R := differentialOperatorSheaf (graphAmbient ρ a b)
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  let := HasDerivedCategory.standard (SheafOfModules.{u} R)
  let Z := graphLocus ρ a b
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing Z.compl R))
  have hZ : Z.compl = ⊥ := by
    obtain ⟨N, rfl⟩ : ∃ N, b = a + N := ⟨b - a, (Nat.add_sub_cancel' hab).symm⟩
    have := RationalPoint.subsingleton (graphAmbient ρ a (a + N))
    refine le_bot_iff.1 fun z hz => hz ?_
    rw [show Z = graphLocus ρ a (a + N) from rfl, coe_graphLocus, loopGraphLocus,
      Subsingleton.elim z ((graphPoint ρ a N 1 (isBounded_one ρ N)).left.base
        (IsLocalRing.closedPoint k))]
    exact subset_closure ⟨⟨1, isBounded_one ρ N⟩, rfl⟩
  have hbot : IsZeroOn M ⊥ := fun O hO => by
    obtain rfl := le_bot_iff.1 hO
    exact AddCommGrpCat.subsingleton_of_isZero
      (TopCat.Sheaf.isTerminalOfEqEmpty (F := ⟨M.val.presheaf, M.isSheaf⟩) rfl).isZero
  let e := (shriekPullbackOpenIso q).app ((DerivedCategory.singleFunctor _ 0).obj M) ≪≫
    ((restrictDModules q).mapDerivedCategorySingleFunctor 0).app M
  have hF : supportOutside Z.compl R
      ((shriekPullback q).obj ((DerivedCategory.singleFunctor _ 0).obj M)) :=
    IsZero.of_iso ((DerivedCategory.singleFunctor _ 0).map_isZero
        (isZero_restrictModules_restrictDModules q hbot (U := Z.compl) (hZ.trans_le bot_le)))
      ((restrictModules Z.compl R).mapDerivedCategory.mapIso e ≪≫
        ((restrictModules Z.compl R).mapDerivedCategorySingleFunctor 0).app _)
  have := isIso_derivedSupportedSectionsι_app hF
  have hd : -(jetsDimension k k (2 * a) : ℤ) = 0 := by
    simp [jetsDimension, Module.finrank_zero_of_subsingleton]
  exact ⟨eqToIso (congrArg (fun i : ℤ => (DerivedCategory.homologyFunctor _ i).obj
      ((derivedSupportedSections Z R).obj
        ((shriekPullback q).obj ((DerivedCategory.singleFunctor _ 0).obj M)))) hd) ≪≫
    (DerivedCategory.homologyFunctor _ 0).mapIso
      (asIso ((derivedSupportedSectionsι Z R).app _) ≪≫ e) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _ ≪≫
    ((sheafTensorTransferIso q).symm).app M⟩

/-- The lift of the functions is the functions. -/
theorem nonempty_iso_graphLift_functions {a b : ℕ} (hab : a ≤ b) :
    Nonempty ((graphLift (pointRealisation k) a b).obj
      (StableSystem.obj (unitObject k).obj b) ≅
        structureModule (graphAmbient (pointRealisation k) a b)) := by
  obtain ⟨e⟩ := nonempty_iso_graphLift hab
    (structureModule ((pointRealisation k).latticeAmbient b k))
  exact ⟨e ≪≫ transferPullbackEvalIso _⟩

/-- The inverse image of a lift along the composition is its product with the lifted functions. -/
theorem nonempty_iso_lift_pair {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (M : SheafOfModules.{u} (differentialOperatorSheaf ((pointRealisation k).latticeAmbient c k))) :
    Nonempty ((modulePullback (graphComp (pointRealisation k) a b c)).obj
        ((graphLift (pointRealisation k) a c).obj M) ≅
      ((externalProduct (graphAmbient (pointRealisation k) b c)
          (graphAmbient (pointRealisation k) a b)).obj
        ((graphLift (pointRealisation k) b c).obj M)).obj
          ((graphLift (pointRealisation k) a b).obj (StableSystem.obj (unitObject k).obj b))) := by
  let ρ := pointRealisation k
  let F := externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)
  obtain ⟨e₁⟩ := nonempty_iso_graphLift (hab.trans hbc) M
  obtain ⟨e₂⟩ := nonempty_iso_graphLift hbc M
  obtain ⟨e₃⟩ := nonempty_iso_graphLift_functions (k := k) hab
  exact ⟨(modulePullback (graphComp ρ a b c)).mapIso e₁ ≪≫
    (transferPullbackCompIso (graphComp ρ a b c) (graphLattice ρ a c)).app M ≪≫
    eqToIso (congrArg (fun f => transferPullback f M) (hom_eq _ _)) ≪≫
    ((transferPullbackCompIso prod.fst (graphLattice ρ b c)).app M).symm ≪≫
    (externalProductStructureIso (graphAmbient ρ b c) (graphAmbient ρ a b) _).symm ≪≫
    (F.flip.obj (structureModule _)).mapIso e₂.symm ≪≫
    (F.obj _).mapIso e₃.symm⟩

/-- Lifts of the functions on two composable windows have a non-zero product. -/
theorem not_isZero_pair {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    let ρ := pointRealisation k
    let L : ∀ i j, SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ i j)) := fun i j =>
      (graphLift ρ i j).obj (StableSystem.obj (unitObject k).obj j)
    ¬ IsZero (((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj (L b c)).obj
      (L a b)) := by
  change ¬ IsZero (((externalProduct (graphAmbient (pointRealisation k) b c)
    (graphAmbient (pointRealisation k) a b)).obj
      ((graphLift (pointRealisation k) b c).obj (StableSystem.obj (unitObject k).obj c))).obj
        ((graphLift (pointRealisation k) a b).obj (StableSystem.obj (unitObject k).obj b)))
  intro hz
  obtain ⟨e₁⟩ := nonempty_iso_graphLift_functions (k := k) hbc
  obtain ⟨e₂⟩ := nonempty_iso_graphLift_functions (k := k) hab
  have := isIso_graphAmbient_hom (k := k) hab
  have := isIso_graphAmbient_hom (k := k) hbc
  have := isIso_prod_hom (graphAmbient (pointRealisation k) b c)
    (graphAmbient (pointRealisation k) a b)
  have : Nonempty (graphAmbient (pointRealisation k) b c ⨯
      graphAmbient (pointRealisation k) a b).left :=
    ⟨(inv (graphAmbient (pointRealisation k) b c ⨯ graphAmbient (pointRealisation k) a b).hom).base
      (IsLocalRing.closedPoint k)⟩
  exact structureModule_id_add_id_ne_zero _
    ((isZero_obj_of_iso _ e₁ e₂ hz).of_iso
      (externalProductStructureIso (graphAmbient (pointRealisation k) b c)
        (graphAmbient (pointRealisation k) a b) _ ≪≫ transferPullbackEvalIso _).symm
          |>.eq_of_src _ _)

/-- Lifts of the functions on three composable windows have a non-zero product. -/
theorem not_isZero_triple {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e) :
    let ρ := pointRealisation k
    let L : ∀ i j, SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ i j)) := fun i j =>
      (graphLift ρ i j).obj (StableSystem.obj (unitObject k).obj j)
    ¬ IsZero (((externalProduct (graphAmbient ρ c e ⨯ graphAmbient ρ b c) (graphAmbient ρ a b)).obj
      (((externalProduct (graphAmbient ρ c e) (graphAmbient ρ b c)).obj (L c e)).obj (L b c))).obj
        (L a b)) := by
  change ¬ IsZero
    (((externalProduct
      (graphAmbient (pointRealisation k) c e ⨯ graphAmbient (pointRealisation k) b c)
      (graphAmbient (pointRealisation k) a b)).obj
      (((externalProduct (graphAmbient (pointRealisation k) c e)
        (graphAmbient (pointRealisation k) b c)).obj
        ((graphLift (pointRealisation k) c e).obj (StableSystem.obj (unitObject k).obj e))).obj
          ((graphLift (pointRealisation k) b c).obj (StableSystem.obj (unitObject k).obj c)))).obj
        ((graphLift (pointRealisation k) a b).obj (StableSystem.obj (unitObject k).obj b)))
  intro hz
  obtain ⟨e₁⟩ := nonempty_iso_graphLift_functions (k := k) hce
  obtain ⟨e₂⟩ := nonempty_iso_graphLift_functions (k := k) hbc
  obtain ⟨e₃⟩ := nonempty_iso_graphLift_functions (k := k) hab
  have := isIso_graphAmbient_hom (k := k) hab
  have := isIso_graphAmbient_hom (k := k) hbc
  have := isIso_graphAmbient_hom (k := k) hce
  have := isIso_prod_hom (graphAmbient (pointRealisation k) c e)
    (graphAmbient (pointRealisation k) b c)
  have := isIso_prod_hom
    (graphAmbient (pointRealisation k) c e ⨯ graphAmbient (pointRealisation k) b c)
    (graphAmbient (pointRealisation k) a b)
  have : Nonempty ((graphAmbient (pointRealisation k) c e ⨯
      graphAmbient (pointRealisation k) b c) ⨯ graphAmbient (pointRealisation k) a b).left :=
    ⟨(inv ((graphAmbient (pointRealisation k) c e ⨯ graphAmbient (pointRealisation k) b c) ⨯
      graphAmbient (pointRealisation k) a b).hom).base
      (IsLocalRing.closedPoint k)⟩
  refine add_self_ne_zero_of_structureModule (graphAmbient (pointRealisation k) c e)
    (graphAmbient (pointRealisation k) b c)
    (graphAmbient (pointRealisation k) a b) (𝟙 _) ?_
  exact (isZero_obj_obj_of_iso _ _ e₁ e₂ e₃ hz).eq_of_src _ _

end TrivialGroup

end LanglandsSatake

end
