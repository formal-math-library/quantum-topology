import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FlatAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Exact
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenImmersionAdjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDirectImage
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Canon.Lemmas.LanglandsSatake.Fibre.AdjunctTransfer
import Canon.Lemmas.LanglandsSatake.DerivedCategory.RightAdjointDegreeZero
import Canon.Lemmas.LanglandsSatake.Fibre.RetractionClass
import Canon.Lemmas.LanglandsSatake.Fibre.SignedClasses
import Canon.Lemmas.LanglandsSatake.FibreDescentDirectImage
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.LanglandsSatake.PullbackComparison

/-!
# Classes moved at the generic fibre are pulled back

In the setting of a generic fibre, `π γ = ι h` with `π` smooth and `h` the projection from the
product with a connected smooth affine variety of dimension `d`, let `j : U ⟶ S` be open and closed
with `π j` of relative dimension `D`. The unit of `h^*` gives maps from `(π j)^* ι_*` to
`j^* γ_* h^*` of degree `D - d` natural on holonomic complexes, so commuting with all classes up
to sign. So every class of that degree `n` moves the image of a class `y` of `N` of degree `m`
along `(π j)^* ι_*` to `(-1)^(n m)` times one fixed class followed by the image of `y` and an
endomorphism independent of `m` along `γ_* h^*`, restricted to `U`.

## Main results

* `LanglandsSatake.nonempty_pushDerived_iso`
* `LanglandsSatake.map_comp_eq_signed_of_adjunct`
* `LanglandsSatake.exists_genericTransfer_eq`
-/

universe w u t t' v v' u₁ u₂

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison ClassicalLanglands.SixOperations DerivedCategory
  CategoryTheory.Abelian

noncomputable section

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt DerivedCategory.kInjectiveDerivedCommShift

section Adjunct

variable {B : Type u₁} [Category.{v} B] [Abelian B] [HasDerivedCategory.{t} B]
  {B' : Type u₂} [Category.{v'} B'] [Abelian B'] [HasDerivedCategory.{t'} B']
  (H₀ : B ⥤ B') [H₀.Additive] [PreservesFiniteLimits H₀] [PreservesFiniteColimits H₀]

/-- An exact functor reaching all endomorphisms of the value at a module reaches them in degree
zero of the derived categories. -/
theorem exists_mapDerivedCategory_map_eq (M : B)
    (h₀ : Function.Surjective (H₀.map : (M ⟶ M) → _))
    (v : H₀.mapDerivedCategory.obj ((singleFunctor B 0).obj M) ⟶
      H₀.mapDerivedCategory.obj ((singleFunctor B 0).obj M)) :
    ∃ g, H₀.mapDerivedCategory.map g = v := by
  let c := (H₀.mapDerivedCategorySingleFunctor 0).app M
  obtain ⟨v₀, hv₀⟩ := (singleFunctor B' 0).map_surjective (c.inv ≫ v ≫ c.hom)
  obtain ⟨g₀, rfl⟩ := h₀ v₀
  refine ⟨(singleFunctor B 0).map g₀, (cancel_mono c.hom).1 ?_⟩
  have hn := (H₀.mapDerivedCategorySingleFunctor 0).hom.naturality g₀
  dsimp [c] at hn hv₀ ⊢
  rw [hn, hv₀, Iso.hom_inv_id_app_assoc]

/-- The value of an exact functor at a module in degree zero is in degrees at least zero. -/
theorem isGE_mapDerived_single (M : B) :
    (H₀.mapDerivedCategory.obj ((singleFunctor B 0).obj M)).IsGE 0 :=
  have : ((singleFunctor B' 0).obj (H₀.obj M)).IsGE 0 := inferInstance
  TStructure.t.isGE_of_iso (show (singleFunctor B' 0).obj (H₀.obj M) ≅ _ from
    ((H₀.mapDerivedCategorySingleFunctor 0).app M).symm) 0

/-- Shifting down raises the lower bound of the values of an exact functor. -/
theorem isGE_mapDerived_shift {X : DerivedCategory B} {i : ℤ}
    (hX : (H₀.mapDerivedCategory.obj X).IsGE i) :
    (H₀.mapDerivedCategory.obj (X⟦(-1 : ℤ)⟧)).IsGE (i + 1) :=
  have : ((H₀.mapDerivedCategory.obj X)⟦(-1 : ℤ)⟧).IsGE (i + 1) :=
    TStructure.t.isGE_shift (H₀.mapDerivedCategory.obj X) i (-1) (i + 1) (by omega)
  TStructure.t.isGE_of_iso (show (H₀.mapDerivedCategory.obj X)⟦(-1 : ℤ)⟧ ≅ _ from
    ((H₀.mapDerivedCategory.commShiftIso (-1 : ℤ)).app X).symm) (i + 1)

variable {DA DC : Type*} [Category DA] [Category DC] [Preadditive DA] [Preadditive DC]
  [HasZeroObject DA] [HasZeroObject DC] [HasShift DA ℤ] [HasShift DC ℤ]
  [∀ a : ℤ, (shiftFunctor DA a).Additive] [∀ a : ℤ, (shiftFunctor DC a).Additive]
  [Pretriangulated DA] [Pretriangulated DC]
  (G : DerivedCategory B ⥤ DA) [G.CommShift ℤ] [G.IsTriangulated]
  (F : DA ⥤ DC) [F.CommShift ℤ] [F.IsTriangulated]
  (Z : DerivedCategory B' ⥤ DC) [Z.CommShift ℤ] [Z.IsTriangulated]
  {R : DerivedCategory B' ⥤ DerivedCategory B} (adjH : H₀.mapDerivedCategory ⊣ R)
  {R' : DC ⥤ DA} (adjF : F ⊣ R')
  {PB : ObjectProperty (DerivedCategory B)} [PB.IsTriangulated] [PB.IsClosedUnderIsomorphisms]
  {PB' : ObjectProperty (DerivedCategory B')} [PB'.IsTriangulated] [PB'.IsClosedUnderIsomorphisms]
  {n : ℤ}
  (hp : ∀ X, PB' X → ∃ p : G.obj (R.obj X) ⟶ R'.obj ((Z.obj X)⟦n⟧), IsSplitEpi p)
  (hfull : ∀ X Y, PB X → PB' Y → ∀ a : G.obj X ⟶ G.obj (R.obj Y), ∃ u, G.map u = a)
  (α : ∀ X, (PB ⊓ PB'.inverseImage H₀.mapDerivedCategory) X →
    ShiftedHom ((G ⋙ F).obj X) ((H₀.mapDerivedCategory ⋙ Z).obj X) n)
  (hnat : ∀ {X Y} (hX : (PB ⊓ PB'.inverseImage H₀.mapDerivedCategory) X) hY (f : X ⟶ Y),
    (G ⋙ F).map f ≫ α Y hY = α X hX ≫ ((H₀.mapDerivedCategory ⋙ Z).map f)⟦n⟧' )

include adjH adjF hp hfull hnat in
/-- **Maps natural from a unit commute with classes up to a sign.** For an exact `H₀` the adjuncts
land among maps from lower to higher degrees, so natural maps from the unit of its adjunction
commute with classes of every degree between modules up to sign. -/
theorem map_comp_eq_signed_of_adjunct {O N : B}
    (hO : (PB ⊓ PB'.inverseImage H₀.mapDerivedCategory) ((singleFunctor B 0).obj O))
    (hN : (PB ⊓ PB'.inverseImage H₀.mapDerivedCategory) ((singleFunctor B 0).obj N)) (m : ℕ)
    (y : ShiftedHom ((singleFunctor B 0).obj O) ((singleFunctor B 0).obj N) (m : ℤ)) {l : ℤ}
    (hl : n + m = l) (hl' : (m : ℤ) + n = l) :
    (y.map (G ⋙ F)).comp (α _ hN) hl =
      (n * m).negOnePow • (α _ hO).comp (y.map (H₀.mapDerivedCategory ⋙ Z)) hl' := by
  let Q := PB ⊓ PB'.inverseImage H₀.mapDerivedCategory
  have hQs : ∀ X, Q X → ∀ a : ℤ, Q (X⟦a⟧) := fun X hX a =>
    ⟨PB.le_shift a _ hX.1, PB'.prop_of_iso ((H₀.mapDerivedCategory.commShiftIso a).app X).symm
      (PB'.le_shift a _ hX.2)⟩
  have hzero : ∀ {i j : ℤ} {X Y : DerivedCategory B},
      (Q X ∧ (H₀.mapDerivedCategory.obj X).IsGE i) → (Q Y ∧ Y.IsLE j) → j ≤ i →
      ∀ x : ((G ⋙ F).obj Y)⟦(1 : ℤ)⟧ ⟶ ((H₀.mapDerivedCategory ⋙ Z).obj X)⟦n⟧, x = 0 := by
    intro i j X Y ⟨hX, hXi⟩ ⟨hY, hYj⟩ hij x
    obtain ⟨p, hp'⟩ := hp _ hX.2
    refine (cancel_epi (((G ⋙ F).commShiftIso (1 : ℤ)).app Y).hom).1
      (Eq.trans ?_ comp_zero.symm)
    refine eq_zero_of_isSplitEpi_adjunct adjF p (fun a => ?_) _
    obtain ⟨u, rfl⟩ := hfull _ _ (PB.le_shift (1 : ℤ) _ hY.1) hX.2 a
    have := TStructure.t.isLE_shift Y j 1 (j - 1) (by omega)
    have := Adjunction.isLE_mapDerivedCategory_obj (F := H₀) (Y⟦(1 : ℤ)⟧) (j - 1)
    have hu : u = 0 := (adjH.homEquiv _ _).symm.injective
      ((TStructure.t.zero _ (j - 1) i (by omega)).trans
        (TStructure.t.zero _ (j - 1) i (by omega)).symm)
    rw [hu, Functor.map_zero]
  refine map_comp_eq_negOnePow_smul_comp (G ⋙ F) (H₀.mapDerivedCategory ⋙ Z) α hnat
    (fun T hT h₁ h₃ => ⟨PB.ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1,
      PB'.ext_of_isTriangulatedClosed₂ _ (H₀.mapDerivedCategory.map_distinguished T hT) h₁.2 h₃.2⟩)
    (fun i X => Q X ∧ (H₀.mapDerivedCategory.obj X).IsGE i) (fun j Y => Q Y ∧ Y.IsLE j)
    (fun h => h.1) (fun h => h.1)
    (fun {i X} ⟨hX, hXi⟩ => ⟨hQs _ hX (-1), isGE_mapDerived_shift H₀ hXi⟩)
    (fun {j Y} a ⟨hY, hYj⟩ => ⟨hQs _ hY (a : ℤ),
      TStructure.t.isLE_shift Y j (a : ℤ) (j - a) (by omega)⟩)
    hzero (i := 0) (j := 0) ⟨hO, isGE_mapDerived_single H₀ O⟩ ⟨hN, inferInstance⟩
    (fun hm => by omega) y hl hl'

end Adjunct

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {S T S₀ T₀ U : SmoothVariety k} (π : S ⟶ T) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T) (h : S₀ ⟶ T₀)
  (hcomm : γ ≫ π = h ≫ ι) [IsClosedImmersion (toSchemeHom γ)] [IsClosedImmersion (toSchemeHom ι)]
  (j : U ⟶ S) [IsOpenImmersion (toSchemeHom j)] [IsClosedImmersion (toSchemeHom j)]
  [Smooth S.obj.hom] [Smooth T.obj.hom] [Smooth S₀.obj.hom] [Smooth T₀.obj.hom] [Smooth U.obj.hom]
  {D d n : ℕ} [SmoothOfRelativeDimension D (j ≫ π).hom.left]
  [SmoothOfRelativeDimension d h.hom.left] (hn : n + d = D)
  [PreservesFiniteLimits (pushforwardDModule γ.hom)]
  [PreservesFiniteColimits (pushforwardDModule γ.hom)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [PreservesFiniteLimits (pushforwardDModule γ.hom ⋙ restrictDModules j.hom)]
  [PreservesFiniteColimits (pushforwardDModule γ.hom ⋙ restrictDModules j.hom)]

omit [IsAlgClosed k] in
/-- On holonomic complexes the direct image along a closed immersion is the derived functor of the
pushforward of modules. -/
theorem nonempty_pushDerived_iso (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k}
    (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
    [PreservesFiniteLimits (pushforwardDModule g.hom)]
    [PreservesFiniteColimits (pushforwardDModule g.hom)] :
    Nonempty ((holonomicComplexes X.obj).ι ⋙ (pushforwardDModule g.hom).mapDerivedCategory ≅
      P.holPush g ⋙ (holonomicComplexes Y.obj).ι) := by
  have := X.property.1
  have := Y.property.1
  have : IsClosedImmersion g.hom.left := ‹IsClosedImmersion (toSchemeHom g)›
  have hf : Topology.IsClosedEmbedding g.hom.left.base := (toSchemeHom g).isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g.hom
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  exact ⟨restrictLiftIso (fun _ h => h.1.2) (directImageIsoEmbeddingImage g.hom hf hflat).symm
    fun M => P.push g _ M.property⟩

variable [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf U.obj))).IsLeftAdjoint]
  [(Qh (C := SheafOfModules.{u} (differentialOperatorSheaf S₀.obj))).IsLeftAdjoint]

omit [IsAlgClosed k] in
/-- On holonomic complexes the derived functor of the restriction to an open is the inverse
image. -/
theorem nonempty_restrictDerived_iso (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k}
    (g : X ⟶ Y) [IsOpenImmersion (toSchemeHom g)] :
    Nonempty ((holonomicComplexes Y.obj).ι ⋙ (restrictDModules g.hom).mapDerivedCategory ≅
      P.holPull g ⋙ (holonomicComplexes X.obj).ι) := by
  have := X.property.1
  have := Y.property.1
  have := X.property.2.2
  have : IsOpenImmersion g.hom.left := ‹IsOpenImmersion (toSchemeHom g)›
  exact ⟨Functor.isoWhiskerLeft _ (shriekPullbackOpenIso g.hom).symm⟩

set_option maxHeartbeats 400000 in
include I hcomm hn in
/-- **The direct image of the generic fibre, on holonomic complexes**, maps onto that of its part
on `U`. -/
theorem exists_kInjectiveDerived_pushDerived_map :
    ∃ τ : (holonomicComplexes S₀.obj).ι ⋙ kInjectiveDerived (transferBimodule h.hom).sheafHom ⋙
        (pushforwardDModule ι.hom).mapDerivedCategory ⟶
      (holonomicComplexes S₀.obj).ι ⋙
        (pushforwardDModule γ.hom ⋙ restrictDModules j.hom).mapDerivedCategory ⋙
        shiftFunctor _ (n : ℤ) ⋙ kInjectiveDerived (transferBimodule (j ≫ π).hom).sheafHom,
      ∀ X, IsSplitEpi (τ.app X) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf U.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf S₀.obj)
  have : Smooth (j ≫ π).hom.left := SmoothOfRelativeDimension.smooth D _
  have : Smooth h.hom.left := SmoothOfRelativeDimension.smooth d _
  have : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  have eγ := (nonempty_pushDerived_iso P γ).some
  have ej := (nonempty_restrictDerived_iso P j).some
  have eι := (nonempty_pushDerived_iso P ι).some
  have epπ := (nonempty_minus_derivedSheafHom_iso_directImage (j ≫ π).hom D).some
  have eph := (nonempty_minus_derivedSheafHom_iso_directImage h.hom d).some
  have c₁ := (I.nonempty_pushComp γ π).some
  have c₂ := (I.nonempty_pushComp h ι).some
  have c₃ := (I.nonempty_pushComp j π).some
  obtain ⟨adjc, hadjc⟩ := I.closedAdj j ‹_›
  obtain ⟨c, hc⟩ := exists_insert_unit (P.holOpenAdjunction j)
    (fun X => isSplitEpi_unit_app (P.holOpenAdjunction j) adjc X)
    (c₂ ≪≫ eqToIso (congrArg P.holPush hcomm.symm) ≪≫ c₁.symm) c₃
  exact exists_shifted_comp_map (p₂ := P.holPush (j ≫ π)) (p₃ := P.holPush h)
    (n : ℤ) (-(d : ℤ)) (d : ℤ) (D : ℤ) (by omega) (by omega)
    (compLiftIso (Functor.mapDerivedComp (pushforwardDModule γ.hom) (restrictDModules j.hom))
      eγ ej) eι
    (restrictLiftIso (fun _ h => h.1.2) epπ fun M => P.push (j ≫ π) _ M.property)
    (restrictLiftIso (fun _ h => h.1.2) eph fun M => P.push h _ M.property)
    c hc

variable {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : S₀.obj.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback (toSchemeHom h) q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  [PreservesFiniteLimits (modulePullback (j ≫ π).hom)]
  [PreservesFiniteColimits (modulePullback (j ≫ π).hom)]
  [PreservesFiniteLimits (modulePullback h.hom)] [PreservesFiniteColimits (modulePullback h.hom)]
  {O N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  (hO : IsHolonomicDModule O) (hN : IsHolonomicDModule N)

set_option maxHeartbeats 400000 in
include I hcomm hn ε q hq hO hN in
/-- **Classes moved at the generic fibre.** One class `b` serves all, and for each class `φ` of
degree `n = D - d` one endomorphism `g` serves the classes `y` of every degree `m`: following
`(π j)^* ι_* y` by `φ` is `(-1) ^ (n m)` times `b` followed by `j^* γ_* h^*` of `y` and `g`. -/
theorem exists_genericTransfer_eq :
    ∃ b : Ext ((modulePullback (j ≫ π).hom).obj ((pushforwardDModule ι.hom).obj O))
        ((pushforwardDModule γ.hom ⋙ restrictDModules j.hom).obj ((modulePullback h.hom).obj O)) n,
      ∀ φ : Ext ((modulePullback (j ≫ π).hom).obj ((pushforwardDModule ι.hom).obj N))
        ((pushforwardDModule γ.hom ⋙ restrictDModules j.hom).obj ((modulePullback h.hom).obj N)) n,
      ∃ g : N ⟶ N, ∀ (m : ℕ) (y : Ext O N m) (l : ℕ) (hl : m + n = l),
        ((y.mapExactFunctor (pushforwardDModule ι.hom)).mapExactFunctor
          (modulePullback (j ≫ π).hom)).comp φ hl =
        ((-1 : ℤ) ^ (n * m)) • b.comp (((y.comp (Ext.mk₀ g) (add_zero m)).mapExactFunctor
          (modulePullback h.hom)).mapExactFunctor
            (pushforwardDModule γ.hom ⋙ restrictDModules j.hom))
            (show n + m = l by omega) := by
  obtain ⟨τ, hτ⟩ := exists_kInjectiveDerived_pushDerived_map I π γ ι h hcomm j hn
  let C₀ := SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)
  let H := (modulePullback h.hom).mapDerivedCategory
  let Gι := (pushforwardDModule ι.hom).mapDerivedCategory
  let Gγ := (pushforwardDModule γ.hom ⋙ restrictDModules j.hom).mapDerivedCategory
  let Rh := kInjectiveDerived (transferBimodule h.hom).sheafHom
  have : Smooth h.hom.left := SmoothOfRelativeDimension.smooth d _
  let adjh : H ⊣ Rh := RelativeBimodule.derivedSheafTensorAdjunction
  let adjπ : (modulePullback (j ≫ π).hom).mapDerivedCategory ⊣
      kInjectiveDerived (transferBimodule (j ≫ π).hom).sheafHom :=
    RelativeBimodule.derivedSheafTensorAdjunction
  -- holonomic complexes with holonomic inverse image
  let Q : ObjectProperty (DerivedCategory C₀) :=
    holonomicComplexes T₀.obj ⊓ (holonomicComplexes S₀.obj).inverseImage H
  have hQ : ∀ {M : C₀}, IsHolonomicDModule M → Q ((singleFunctor C₀ 0).obj M) := fun {M} hM =>
    ⟨holonomicComplexes_single _ hM, (holonomicComplexes _).prop_of_iso
      (((modulePullback h.hom).mapDerivedCategorySingleFunctor 0).app M).symm
      (holonomicComplexes_single _ (isHolonomicDModule_transferPullback h.hom hM))⟩
  have hQ₀ := hQ hO
  have hQ₁ := hQ hN
  obtain ⟨β, hnat, hβ⟩ := exists_natural_adjunct adjh (G := Gι) adjπ
    (Z := Gγ ⋙ shiftFunctor _ (n : ℤ)) (Q := Q) (restrictCompNatTrans (fun X => X.property.2) τ)
    fun X => hτ ⟨H.obj X.obj, X.property.2⟩
  obtain ⟨adjι, hι⟩ := I.closedAdj ι ‹_›
  have hfι : (P.holPush ι).Full := adjι.fullyFaithfulLOfIsIsoUnit.full
  obtain ⟨eι⟩ := nonempty_pushDerived_iso P ι
  obtain ⟨eph⟩ := nonempty_minus_derivedSheafHom_iso_directImage h.hom d
  have hR : ∀ Y, holonomicComplexes S₀.obj Y → holonomicComplexes T₀.obj (Rh.obj Y) := fun Y hY =>
    (holonomicComplexes _).prop_of_iso ((shiftFunctor _ (-(d : ℤ))).mapIso
        ((restrictLiftIso (fun _ h => h.1.2) eph fun M => P.push h _ M.property).app ⟨Y, hY⟩).symm
        ≪≫ (shiftFunctorCompIsoId _ (d : ℤ) (-(d : ℤ)) (by omega)).app _)
      ((holonomicComplexes _).le_shift _ _ (P.push h _ hY))
  have hsign := fun (m : ℕ) y (l : ℤ) hl hl' => map_comp_eq_signed_of_adjunct (modulePullback h.hom)
    Gι (modulePullback (j ≫ π).hom).mapDerivedCategory Gγ adjh adjπ
    (PB := holonomicComplexes T₀.obj) (PB' := holonomicComplexes S₀.obj) (n := (n : ℤ))
    (fun X hX => ⟨τ.app ⟨X, hX⟩, hτ ⟨X, hX⟩⟩)
    (fun X Y hX hY => exists_map_eq_of_restrictIso eι hX (hR Y hY))
    (fun X hX => β ⟨X, hX⟩) (fun {X Y} hX hY f => hnat (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) f)
    (O := O) (N := N) hQ₀ hQ₁ m y (l := l) hl hl'
  exact exists_mapExactFunctor_comp_eq_of_signed (pushforwardDModule ι.hom)
    (modulePullback (j ≫ π).hom) (modulePullback h.hom)
    (pushforwardDModule γ.hom ⋙ restrictDModules j.hom) (β ⟨_, hQ₀⟩) (β ⟨_, hQ₁⟩) hsign
    (fun f => hβ ⟨_, hQ₁⟩ (exists_map_eq_of_restrictIso eι hQ₁.1 (hR _ hQ₁.2))
      (exists_mapDerivedCategory_map_eq _ N
        (bijective_map_transferPullback h.hom d ε q hq N hN.1.1).2) f)

end LanglandsSatake

end
