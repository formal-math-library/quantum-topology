import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeSheaves
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.IdempotentLift
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.PullbackLocalization

/-!
# Total homology of modules over all simplicial algebras

The modules over all simplicial algebras are the localisation of the tuples with one position, so
total homology is a functor on their homotopy category.  Base change along a surjective map of
algebras is onto on total homology if each element of the kernel is killed by a scalar that is one
in the target.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.isLocalizationAt_singleUnit`
* `DerivedGeometry.SimplicialModuleTuple.familyHomology k`, with `familyHomologyIso`.
* `DerivedGeometry.SimplicialModuleTuple.surjective_familyHomology_map`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.RelativeLocalization CobordismGeneral.Localisation
open SimplicialDifferential DerivedGeometry.Koszul
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.SimplicialModuleTuple

variable (k : Type u) [CommRing k]

/-- Simplicial algebras with one position. -/
abbrev onePosition : SimplicialObject (CommAlgCat.{u} k) ⥤
    SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1} :=
  CategoryTheory.Prod.sectL _ (FinPtd.of.{u + 1} 1)

/-- The tuples with one position, over all simplicial algebras. -/
abbrev SingleTuple : Type (u + 1) :=
  (strictPullback (base k) (onePosition k)).FullSubcategory

variable {k}

/-- The only position. -/
def singlePosition (X : SingleTuple k) : Fin (X.obj.left.obj.obj (op ⦋0⦌)).index.card :=
  Fin.cast (congrArg (fun z => z.2.card) X.2.choose).symm (0 : Fin 1)

/-- A map takes the only position to the only position. -/
theorem fibre_singlePosition {X Y : SingleTuple k} (f : X ⟶ Y) :
    fibre (f.hom.left.hom.app (op ⦋0⦌)).indexHom (singlePosition Y) = {singlePosition X} := by
  have key : ∀ {i j : FinPtd.{u + 1}} (h : i = j) (g : i ⟶ j) (_ : g = eqToHom h)
      (a : Fin i.card), g a = some (Fin.cast (congrArg FinPtd.card h) a) := by
    rintro i _ rfl g rfl a
    rfl
  have hf := Functor.congr_hom (congrArg (· ⋙ CategoryTheory.Prod.snd _ _)
    (strictPullback_fst (base k) (onePosition k))) f
  have hf' : (toPositions k).map f.hom.left = eqToHom _ :=
    hf.trans ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
  ext a
  rw [mem_fibre, Finset.mem_singleton]
  refine (Eq.congr_left (key _ _ hf' a)).trans ?_
  refine Iff.trans ⟨fun e => (Option.some.inj e :), fun e => congrArg some e⟩ ?_
  exact ⟨fun e => Fin.ext (Fin.ext_iff.1 e :), fun e => Fin.ext (Fin.ext_iff.1 e :)⟩

/-- The total homology of the tuples with one position. -/
def singleHomology : SingleTuple k ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (X.obj.left.TotalHomology (singlePosition X))
  map {X Y} f := AddCommGrpCat.ofHom (homologyHom f.hom.left (fibre_singlePosition f))
  map_id X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun v => ?_)
    induction v using QuotientAddGroup.induction_on with
    | H x =>
      exact congrArg QuotientAddGroup.mk (Subtype.ext (DFinsupp.ext fun p =>
        (totalHom_apply _ _ x.1 p).trans (levelHom_id (fibre_singlePosition (𝟙 X)) _ _)))
  map_comp {X Y Z} f g := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun v => ?_)
    induction v using QuotientAddGroup.induction_on with
    | H x =>
      exact congrArg QuotientAddGroup.mk (Subtype.ext (DFunLike.congr_fun
        (totalHomAt_comp f.hom.left g.hom.left (fibre_singlePosition f) (fibre_singlePosition g)
          (fibre_singlePosition (f ≫ g))) x.1))

/-- Total homology inverts the total quasi-isomorphisms over a fixed algebra. -/
theorem isInvertedBy_singleHomology :
    (strictClass (onePosition k) (verticalQuasiIso k)).IsInvertedBy (singleHomology (k := k)) :=
  fun _ _ f hf => (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_homologyHom f.hom.left (fibre_singlePosition f)
      ((isTotalQuasiIso_iff_isHomologyEquiv f.hom.left).1 hf.2.2 |>.2 _ _ _))

variable (k) in
/-- The part of the family of modules with one position, over all simplicial algebras. -/
abbrev singleFamily : SSet.{u + 1} :=
  pullback (simplicialModuleFamilyProj k) (lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))

variable (k) in
/-- The inclusion of one position, on nerves. -/
theorem nerveMap_onePosition_comp :
    nerveMap (onePosition k) ≫ nerveBase k = lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  refine (comp_lift _ _ _).trans ?_
  congr 1

variable (k) in
/-- The tuples with one position, in the family. -/
def singleUnit : nerve (SingleTuple k) ⟶ singleFamily k :=
  pullback.lift (nerveMap ((strictPullback (base k) (onePosition k)).ι ⋙ Comma.fst _ _) ≫
      relativeLocalization.unit (proj k) (quasiIsoEdges k))
    (nerveMap ((strictPullback (base k) (onePosition k)).ι ⋙ Comma.snd _ _)) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) unit_comp_proj).trans ?_)
      rw [← nerveMap_base_comp, ← nerveMap_onePosition_comp, ← Category.assoc, ← Category.assoc]
      exact congrArg (nerveMap · ≫ nerveBase k) (strictPullback_fst _ (onePosition k)))

variable (k) in
/-- The modules over all simplicial algebras are the localisation of the tuples. -/
theorem isLocalizationAt_singleUnit :
    IsLocalizationAt (nerveEdges (strictClass (onePosition k) (verticalQuasiIso k)))
      (singleUnit k) := by
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  have : Quasicategory ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗
      NFin.{u + 1}) := quasicategory_of_iso (asIso (nerveBase k))
  have : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).1
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  have : Quasicategory (relativeLocalization (proj k) (quasiIsoEdges k)) :=
    inferInstanceAs (Quasicategory (simplicialModuleFamily k))
  have hL : IsLocalizationAt (nerveEdges (verticalQuasiIso k))
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)) :=
    (funext fun x => propext (nerveEdges_verticalQuasiIso_iff k x) :
      nerveEdges (verticalQuasiIso k) = verticalClass (proj k) (quasiIsoEdges k)) ▸
        isLocalizationAt_relativeLocalization_unit _ _
  have hLq : relativeLocalization.unit (proj k) (quasiIsoEdges k) ≫
      simplicialModuleFamilyProj k ≫ inv (nerveBase k) = nerveMap (base k) := by
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ inv (nerveBase k)) (unit_comp_proj (k := k)))).trans ?_
    rw [← nerveMap_base_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have sq : IsPullback (pullback.fst (simplicialModuleFamilyProj k)
      (lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))) (pullback.snd _ _)
        (simplicialModuleFamilyProj k ≫ inv (nerveBase k)) (nerveMap (onePosition k)) :=
    (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso (nerveBase k)).symm (by simp) (by simp) (by simp)
      (by rw [← nerveMap_onePosition_comp]; simp)
  exact isLocalizationAt_of_isPullback (fun X {i} f => X.exists_isStronglyCocartesian f)
    (isStableVertical_verticalQuasiIso k) hLq hL (onePosition k) sq (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)

variable (k) in
/-- Total homology factors through the homotopy category of the modules over all simplicial
algebras. -/
theorem exists_familyHomology :
    ∃ R : ((truncation 2).obj (singleFamily k)).HomotopyCategory ⥤ AddCommGrpCat.{u},
      Nonempty (mapHomotopyCategory ((truncation 2).map (singleUnit k)) ⋙ R ≅
        indexFunctor (nerveMap (singleHomology (k := k)))) := by
  obtain ⟨g, hg⟩ := exists_extension (isLocalizationAt_singleUnit k) inferInstance
    (nerveMap (singleHomology (k := k))) fun e he => by
      obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      have := isInvertedBy_singleHomology f he
      rw [nerveMap_app_mk₁]
      exact isInvertibleEdge_nerve_mk₁ _
  obtain ⟨η⟩ := (areNaturallyEquivalent_of_natEquiv hg).nonempty_iso_hoFunctor
  refine ⟨indexFunctor g, ⟨eqToIso ?_ ≪≫ Functor.isoWhiskerRight η
    (indexFunctor (𝟙 (nerve AddCommGrpCat.{u}))) ≪≫ eqToIso ?_⟩⟩
  · exact (mapHomotopyCategory_comp_indexFunctor _ _).trans
      ((mapHomotopyCategory_comp_indexFunctor (𝟙 _) (singleUnit k ≫ g)).trans
        (congrArg indexFunctor (Category.comp_id _))).symm
  · exact (mapHomotopyCategory_comp_indexFunctor (𝟙 _) (nerveMap singleHomology)).trans
      (congrArg indexFunctor (Category.comp_id _))

variable (k) in
/-- The functor from tuples with one position to the homotopy category of the family. -/
abbrev singleHo : ((truncation 2).obj (nerve (SingleTuple k))).HomotopyCategory ⥤
    ((truncation 2).obj (singleFamily k)).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map (singleUnit k))

variable (k) in
/-- The total homology of modules over simplicial algebras. -/
def familyHomology :
    ((truncation 2).obj (singleFamily k)).HomotopyCategory ⥤ AddCommGrpCat.{u} :=
  (exists_familyHomology k).choose

/-- The total homology of a tuple with one position in the family is its total homology. -/
def familyHomologyIso (X : SingleTuple k) :
    (familyHomology k).obj ((singleHo k).obj (HomotopyCategory.mk (nerveEquiv.symm X))) ≅
      singleHomology.obj X :=
  (exists_familyHomology k).choose_spec.some.app _

/-- The comparison is natural. -/
theorem familyHomologyIso_naturality {X Y : SingleTuple k} (f : X ⟶ Y) :
    (familyHomology k).map ((singleHo k).map
      (HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)) ≫ (familyHomologyIso Y).hom =
        (familyHomologyIso X).hom ≫ singleHomology.map f :=
  ((exists_familyHomology k).choose_spec.some.hom.naturality
    (HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)).trans
      (congrArg ((familyHomologyIso X).hom ≫ ·) (indexFunctor_nerveMap_map singleHomology f))

variable (k) in
/-- The algebra of a module in the family. -/
abbrev singleAlgebra : singleFamily k ⟶ nerve (SimplicialObject (CommAlgCat.{u} k)) :=
  pullback.snd _ _

/-- The image of a map of tuples with one position in the family. -/
theorem singleUnit_fst_app {X Y : SingleTuple k} (h : X ⟶ Y) :
    (pullback.fst (simplicialModuleFamilyProj k) _).app _
        ((nerve.edgeMk h).map (singleUnit k)).edge =
      (relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ h.hom.left) := by
  have e : singleUnit k ≫ pullback.fst _ _ = _ := pullback.lift_fst _ _ _
  refine (NatTrans.comp_app_apply (singleUnit k) (pullback.fst _ _) (op ⦋1⦌)
    (nerve.edgeMk h).edge).symm.trans ?_
  rw [e]
  refine (NatTrans.comp_app_apply _ _ _ _).trans (congrArg ((relativeLocalization.unit
    (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)) ?_)
  exact nerveMap_app_mk₁ (F := (strictPullback (base k) (onePosition k)).ι ⋙ Comma.fst _ _) h

/-- The algebra of a map of tuples with one position. -/
theorem singleUnit_snd_app {X Y : SingleTuple k} (h : X ⟶ Y) :
    (singleAlgebra k).app _ ((nerve.edgeMk h).map (singleUnit k)).edge =
      ComposableArrows.mk₁ h.hom.right := by
  have e : singleUnit k ≫ singleAlgebra k = _ := pullback.lift_snd _ _ _
  refine (NatTrans.comp_app_apply (singleUnit k) (singleAlgebra k) (op ⦋1⦌)
    (nerve.edgeMk h).edge).symm.trans ?_
  rw [e]
  exact nerveMap_app_mk₁ (F := (strictPullback (base k) (onePosition k)).ι ⋙ Comma.snd _ _) h

/-- CoCartesian maps of tuples give coCartesian edges. -/
theorem isCoCartesianEdge_singleUnit {X Y : SingleTuple k} (h : X ⟶ Y)
    (hh : (base k).IsStronglyCocartesian ((base k).map h.hom.left) h.hom.left) :
    IsCoCartesianEdge (singleAlgebra k) ((nerve.edgeMk h).map (singleUnit k)).edge :=
  IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _)
    ((singleUnit_fst_app h).symm ▸ isCoCartesianEdge_unit_app _ hh)

variable (k) in
/-- The modules over all simplicial algebras form a quasicategory. -/
theorem quasicategory_singleFamily : Quasicategory (singleFamily k) := by
  have : InnerFibration (simplicialModuleFamilyProj k) :=
    (isCoCartesianFibration_of_isStableVertical k (isStableVertical_verticalQuasiIso k)).1
  have : InnerFibration (singleAlgebra k) :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback _ _) this
  exact quasicategory_of_innerFibration (singleAlgebra k)

/-- A surjective map of simplicial algebras such that every element of its kernel is killed by a
scalar that is one in the target. -/
def IsScalarQuotient {A B : SimplicialObject (CommAlgCat.{u} k)} (φ : A ⟶ B) : Prop :=
  (∀ n, Function.Surjective (φ.app n).hom) ∧ ∀ n r, (φ.app n).hom r = 0 →
    ∃ c : k, (∀ m, algebraMap k (B.obj m) c = 1) ∧ algebraMap k (A.obj n) c * r = 0

/-- Such maps stay so after an isomorphism. -/
theorem IsScalarQuotient.iso_comp {A' A B : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B}
    (h : IsScalarQuotient φ) (ψ : A' ⟶ A) [IsIso ψ] : IsScalarQuotient (ψ ≫ φ) := by
  have hψ : ∀ n, Function.Bijective (ψ.app n).hom := fun n =>
    (ConcreteCategory.isIso_iff_bijective (ψ.app n)).1 inferInstance
  refine ⟨fun n => (h.1 n).comp (hψ n).2, fun n r hr => ?_⟩
  obtain ⟨c, hc, hc'⟩ := h.2 n _ hr
  refine ⟨c, hc, (hψ n).1 ?_⟩
  rw [map_mul, AlgHom.commutes, map_zero]
  exact hc'

/-- A strongly coCartesian morphism is so over every morphism that it lifts. -/
theorem isStronglyCocartesian_of_lifts {𝒳 𝒮 : Type*} [Category 𝒳] [Category 𝒮] (p : 𝒳 ⥤ 𝒮)
    {R S R' S' : 𝒮} {x y : 𝒳} (f : R ⟶ S) (f' : R' ⟶ S') (φ : x ⟶ y)
    [h : p.IsStronglyCocartesian f φ] [p.IsHomLift f' φ] : p.IsStronglyCocartesian f' φ := by
  obtain rfl := IsHomLift.domain_eq p f φ
  obtain rfl := IsHomLift.codomain_eq p f φ
  obtain rfl := IsHomLift.domain_eq p f' φ
  obtain rfl := IsHomLift.codomain_eq p f' φ
  obtain rfl := IsHomLift.eq_of_isHomLift p f φ
  obtain rfl := IsHomLift.eq_of_isHomLift p f' φ
  exact h

/-- **Base change along such a map is onto on total homology.** -/
theorem surjective_familyHomology_map {a b : (singleFamily k) _⦋0⦌} (e : Edge a b)
    (he : IsCoCartesianEdge (singleAlgebra k) e.edge)
    (hφ : IsScalarQuotient (arrowBelow (singleAlgebra k) e)) :
    Function.Surjective ((familyHomology k).map (HomotopyCategory.homMk e.toTruncated)).hom := by
  have := quasicategory_singleFamily k
  obtain ⟨x, i, hi⟩ := exists_isInvertibleEdge_of_isLocalizationAt
    (isLocalizationAt_singleUnit k) a
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  let J := indexFunctor (singleAlgebra k)
  let I := HomotopyCategory.homMk i.toTruncated
  let V := HomotopyCategory.homMk e.toTruncated
  have hI : IsIso I := (isInvertibleEdge_iff_isIso_homMk i).1 ((isInvertibleEdge_iff_edge i).1 hi)
  have hX : X.obj.right =
      J.obj (HomotopyCategory.mk ((singleUnit k).app _ (nerveEquiv.symm X))) := by
    have e : singleUnit k ≫ singleAlgebra k = _ := pullback.lift_snd _ _ _
    exact congrArg (fun g : nerve (SingleTuple k) ⟶ nerve (SimplicialObject (CommAlgCat.{u} k)) =>
      nerveEquiv (g.app (op ⦋0⦌) (nerveEquiv.symm X))) e.symm
  let ψ : X.obj.right ⟶ J.obj (HomotopyCategory.mk a) := eqToHom hX ≫ J.map I
  let φ : J.obj (HomotopyCategory.mk a) ⟶ J.obj (HomotopyCategory.mk b) := J.map V
  let f : (base k).obj X.obj.left ⟶ (onePosition k).obj (J.obj (HomotopyCategory.mk b)) :=
    X.obj.hom ≫ (onePosition k).map (ψ ≫ φ)
  obtain ⟨Y, ε, hε⟩ := X.obj.left.exists_isStronglyCocartesian f
  have hY := IsHomLift.codomain_eq (base k) f ε
  let X' : SingleTuple k := ⟨⟨Y, J.obj (HomotopyCategory.mk b), eqToHom hY⟩, hY, rfl⟩
  let h : X ⟶ X' := ObjectProperty.homMk
    { left := ε
      right := ψ ≫ φ
      w := by
        change (base k).map ε ≫ eqToHom hY = f
        rw [IsHomLift.fac' (base k) f ε]
        simp }
  have hs : Function.Surjective (homologyHom h.hom.left (fibre_singlePosition h)) := by
    have : IsIso ψ := inferInstanceAs (IsIso (eqToHom hX ≫ J.map I))
    have hr : IsIso X.obj.hom := by
      obtain ⟨hp, hp'⟩ := X.2
      rw [hp']
      infer_instance
    have hφ' : IsScalarQuotient φ :=
      (congrArg IsScalarQuotient (indexFunctor_map (singleAlgebra k) e)).mpr hφ
    have hf : IsScalarQuotient f.1 :=
      @IsScalarQuotient.iso_comp _ _ _ _ _ _ (hφ'.iso_comp ψ) X.obj.hom.1
        (Functor.map_isIso (CategoryTheory.Prod.fst _ _) X.obj.hom)
    exact surjective_homologyHom_of_isStronglyCocartesian ε (fibre_singlePosition h) f hf.1 hf.2
  let u := HomotopyCategory.homMk ((nerve.edgeMk h).map (singleUnit k)).toTruncated
  have hu : J.IsStronglyCocartesian (ψ ≫ φ) u :=
    (isCoCartesianEdge_singleUnit h (@isStronglyCocartesian_of_lifts _ _ _ _ (base k) _ _ _ _ _ _ f
      ((base k).map ε) ε hε (IsHomLift.map (base k) ε))).isStronglyCocartesian_homMk _
        (singleUnit_snd_app h)
  have hV : J.IsStronglyCocartesian φ V := he.isStronglyCocartesian_homMk φ
    ((mk₁_arrowBelow _ e).symm.trans (congrArg ComposableArrows.mk₁ (indexFunctor_map _ e).symm))
  have hψ : J.IsHomLift ψ I := inferInstanceAs (J.IsHomLift (eqToHom hX ≫ J.map I) I)
  have hIV : J.IsStronglyCocartesian (ψ ≫ φ) (I ≫ V) := inferInstance
  let j := Functor.IsStronglyCocartesian.codomainIsoOfBaseIso J (g := Iso.refl _)
    (Category.comp_id (ψ ≫ φ)).symm u (I ≫ V)
  have hj : u ≫ j.hom = I ≫ V :=
    Functor.IsStronglyCocartesian.fac J (ψ ≫ φ) u (Category.comp_id (ψ ≫ φ)).symm (I ≫ V)
  have hR := congrArg (familyHomology k).map hj
  rw [Functor.map_comp, Functor.map_comp] at hR
  have : Epi (singleHomology.map h) := (AddCommGrpCat.epi_iff_surjective _).2 hs
  have hu' : (familyHomology k).map u =
      (familyHomologyIso X).hom ≫ singleHomology.map h ≫ (familyHomologyIso X').inv := by
    rw [← reassoc_of% familyHomologyIso_naturality h, Iso.hom_inv_id, Category.comp_id]
    exact congrArg (familyHomology k).map (Truncated.mapHomotopyCategory_homMk _ _).symm
  refine (AddCommGrpCat.epi_iff_surjective _).1 ?_
  rw [show (familyHomology k).map V = inv ((familyHomology k).map I) ≫
    (familyHomology k).map u ≫ (familyHomology k).map j.hom from
      (IsIso.eq_inv_comp _).2 hR.symm, hu']
  have hi₁ : Epi (inv ((familyHomology k).map I)) := inferInstance
  have hi₂ : Epi ((familyHomology k).map j.hom) := inferInstance
  have hi₃ : Epi (singleHomology.map h ≫ (familyHomologyIso X').inv) := epi_comp _ _
  have hi₄ := @epi_comp _ _ _ _ _ (familyHomologyIso X).hom inferInstance _ hi₃
  exact @epi_comp _ _ _ _ _ _ hi₁ _ (@epi_comp _ _ _ _ _ _ hi₄ _ hi₂)

end DerivedGeometry.SimplicialModuleTuple

end
