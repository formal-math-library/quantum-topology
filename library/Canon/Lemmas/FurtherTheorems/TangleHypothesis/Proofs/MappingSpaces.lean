import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Evaluation
import Canon.CobordismLurie.FunctorCategory.Proofs.GlobularSource
import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeMapping
import Canon.Lemmas.FoundationalLemmas.Joyal.Isofibration
import Canon.TangleGeneral.Local.Proofs.PointedTensor

/-!
# Mapping spaces of diagrams of simplicial sets

The space of maps between diagrams of simplicial sets on a small category, its restrictions and its
compositions; exponentials of diagrams; and diagrams that are injectively fibrant.  Maps into an
injectively fibrant diagram are the coherent transformations, so they do not distinguish levelwise
equivalent sources.

## Main results

* `FurtherTheorems.TangleHypothesis.diagramExpIso_precomp`, `diagramExpIso_postcomp`
* `FurtherTheorems.TangleHypothesis.isInjectivelyFibrant_diagramExp`, `isInjectivelyFibrant_comp`,
  `isInjectivelyFibrant_of_adjunction`, `isInjectivelyFibrant_injectiveReplacement`
* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_precomp_of_levelwise`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace FurtherTheorems.TangleHypothesis

open Canon HigherFusion.Condensation MonoidalClosed HigherCat.Bridge
open CobordismLurie.FunctorCategory (mapsToCoherent isWeakEquivalence_mapsToCoherent)

section WeakEquivalence

variable {A B C : SSet.{0}} {f : A ⟶ B} {g : B ⟶ C}

/-- Weak equivalences compose. -/
theorem canon_isWeakEquivalence_comp (hf : IsWeakEquivalence f) (hg : IsWeakEquivalence g) :
    IsWeakEquivalence (f ≫ g) :=
  (isWeakEquivalence_iff _).2
    (((isWeakEquivalence_iff f).1 hf).comp ((isWeakEquivalence_iff g).1 hg))

/-- A weak equivalence after a map may be removed. -/
theorem canon_isWeakEquivalence_comp_iff_left (hg : IsWeakEquivalence g) :
    IsWeakEquivalence (f ≫ g) ↔ IsWeakEquivalence f :=
  ⟨fun h => (isWeakEquivalence_iff f).2 (((isWeakEquivalence_iff g).1 hg).of_comp_right
    ((isWeakEquivalence_iff _).1 h)), fun h => canon_isWeakEquivalence_comp h hg⟩

/-- A weak equivalence before a map may be removed. -/
theorem canon_isWeakEquivalence_comp_iff_right (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (f ≫ g) ↔ IsWeakEquivalence g :=
  ⟨fun h => (isWeakEquivalence_iff g).2 (((isWeakEquivalence_iff f).1 hf).of_comp_left
    ((isWeakEquivalence_iff _).1 h)), canon_isWeakEquivalence_comp hf⟩

/-- Isomorphisms are weak equivalences. -/
theorem canon_isWeakEquivalence_of_isIso (f : A ⟶ B) [IsIso f] : IsWeakEquivalence f :=
  (isWeakEquivalence_iff f).2 (HigherCat.isWeakEquivalence_of_isIso f)

/-- Weak equivalences are bijective on components. -/
theorem canon_bijective_mapπ₀ (hf : IsWeakEquivalence f) : Function.Bijective (SSet.mapπ₀ f) :=
  ((isWeakEquivalence_iff f).1 hf).bijective_mapπ₀

end WeakEquivalence

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {J : Type} [SmallCategory J] {X X' Y Y' Z : J ⥤ SSet.{0}}

section Maps

/-- Restriction along a composite. -/
theorem precomp_comp {X'' : J ⥤ SSet.{0}} (f : X ⟶ X') (g : X' ⟶ X'') (Z : J ⥤ SSet.{0}) :
    mapSpace.precomp (f ≫ g) Z = mapSpace.precomp g Z ≫ mapSpace.precomp f Z := by
  ext l φ
  refine NatTrans.ext (funext fun j => ?_)
  change (f.app j ≫ g.app j) ▷ _ ≫ _ = f.app j ▷ _ ≫ g.app j ▷ _ ≫ _
  rw [comp_whiskerRight, Category.assoc]

/-- Restriction along the identity. -/
theorem precomp_id (X Z : J ⥤ SSet.{0}) : mapSpace.precomp (𝟙 X) Z = 𝟙 _ := by
  ext l φ
  refine NatTrans.ext (funext fun j => ?_)
  change 𝟙 (X.obj j) ▷ _ ≫ _ = _
  rw [id_whiskerRight, Category.id_comp]
  rfl

/-- Isomorphic diagrams have isomorphic spaces of maps. -/
def mapSpaceIso (e : X ≅ Y) (Z : J ⥤ SSet.{0}) : mapSpace X Z ≅ mapSpace Y Z where
  hom := mapSpace.precomp e.inv Z
  inv := mapSpace.precomp e.hom Z
  hom_inv_id := by rw [← precomp_comp, e.hom_inv_id, precomp_id]
  inv_hom_id := by rw [← precomp_comp, e.inv_hom_id, precomp_id]

/-- Restriction along an isomorphism is a weak equivalence. -/
theorem isWeakEquivalence_precomp_hom (e : X ≅ Y) (Z : J ⥤ SSet.{0}) :
    IsWeakEquivalence (mapSpace.precomp e.hom Z) :=
  canon_isWeakEquivalence_of_isIso (mapSpaceIso e Z).inv

/-- The vertices of a mapping space are the maps of diagrams. -/
theorem ofHom_surjective (x : (mapSpace X Y) _⦋0⦌) : ∃ f : X ⟶ Y, mapSpace.ofHom f = x := by
  let s : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  refine ⟨TangleGeneral.Local.insertAt X s ≫ x, NatTrans.ext (funext fun j => ?_)⟩
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg
    (· ≫ NatTrans.app (F := X ⋙ tensorRight Δ[0]) (G := Y) x j) ?_) (Category.id_comp _))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp [TangleGeneral.Local.insertAt]

/-- A map of diagrams is determined by its vertex. -/
theorem ofHom_injective {f g : X ⟶ Y} (h : mapSpace.ofHom f = mapSpace.ofHom g) : f = g := by
  let s : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  refine NatTrans.ext (funext fun j => ?_)
  have := congrArg (lift (𝟙 _) (SSet.const s) ≫ ·) (NatTrans.congr_app h j)
  simpa [mapSpace.ofHom] using this

/-- Restriction on vertices. -/
theorem precomp_ofHom (f : X ⟶ Y) (u : Y ⟶ Z) :
    (mapSpace.precomp f Z).app (op ⦋0⦌) (mapSpace.ofHom u) = mapSpace.ofHom (f ≫ u) :=
  NatTrans.ext (funext fun _ => whiskerRight_fst_assoc _ _ _)

/-- Maps out of a corepresented diagram are evaluated at its index: composition. -/
theorem postcomp_evalCorep (j : J) (g : Y ⟶ Y') :
    mapSpace.postcomp (mapSpace.corep j) g ≫ (mapSpace.evalCorep j Y').hom =
      (mapSpace.evalCorep j Y).hom ≫ g.app j := rfl

/-- Maps out of a corepresented diagram are evaluated at its index: restriction. -/
theorem precomp_corepMap {j j' : J} (a : j ⟶ j') (Y : J ⥤ SSet.{0}) :
    mapSpace.precomp (mapSpace.corepMap a) Y ≫ (mapSpace.evalCorep j' Y).hom =
      (mapSpace.evalCorep j Y).hom ≫ Y.map a := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun α => ?_
  let β : mapSpace.corep j ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ Y := α
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality a) l)
    ((𝟙 j, mapSpace.idSimplex l) :
      ((mapSpace.corep j).obj j).obj l × (SSet.stdSimplex.obj l.unop).obj l)
  refine Eq.trans ?_ h
  exact congrArg (fun f : j ⟶ j' => (β.app j').app l ((f, mapSpace.idSimplex l) :
    ((mapSpace.corep j).obj j').obj l × (SSet.stdSimplex.obj l.unop).obj l))
      ((Category.comp_id a).trans (Category.id_comp a).symm)

/-- Restriction into an exponential is restriction of products. -/
theorem diagramExpIso_precomp (f : X ⟶ X') (W Z : J ⥤ SSet.{0}) :
    mapSpace.precomp f (diagramExp W Z) ≫ (mapSpace.diagramExpIso W X Z).hom =
      (mapSpace.diagramExpIso W X' Z).hom ≫ mapSpace.precomp (W ◁ f) Z := by
  have key (K : SSet.{0}) (φ : X' ⋙ tensorRight K ⟶ diagramExp W Z) :
      (mapSpace.tensorAssocIso W X K).hom ≫ uncurry (Functor.whiskerRight f (tensorRight K) ≫ φ) =
        Functor.whiskerRight (W ◁ f) (tensorRight K) ≫
          (mapSpace.tensorAssocIso W X' K).hom ≫ uncurry φ := by
    rw [uncurry_natural_left, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ uncurry φ) (NatTrans.ext (funext fun _ =>
      (associator_naturality_middle _ _ _).symm))
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun φ => key _ φ

/-- Restriction of the exponent is restriction of products. -/
theorem diagramExpIso_postcomp (m : X ⟶ Y) (W Z : J ⥤ SSet.{0}) :
    mapSpace.postcomp W ((pre m).app Z) ≫ (mapSpace.diagramExpIso X W Z).hom =
      (mapSpace.diagramExpIso Y W Z).hom ≫ mapSpace.precomp (m ▷ W) Z := by
  have key (K : SSet.{0}) (φ : W ⋙ tensorRight K ⟶ diagramExp Y Z) :
      (mapSpace.tensorAssocIso X W K).hom ≫ uncurry (φ ≫ (pre m).app Z) =
        Functor.whiskerRight (m ▷ W) (tensorRight K) ≫
          (mapSpace.tensorAssocIso Y W K).hom ≫ uncurry φ := by
    rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq, ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ uncurry φ) (NatTrans.ext (funext fun _ =>
      (associator_naturality_left _ _ _).symm))
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun φ => key _ φ

/-- Restriction into an exponential is a weak equivalence when restriction of products is. -/
theorem isWeakEquivalence_precomp_diagramExp_iff (f : X ⟶ X') (W Z : J ⥤ SSet.{0}) :
    IsWeakEquivalence (mapSpace.precomp f (diagramExp W Z)) ↔
      IsWeakEquivalence (mapSpace.precomp (W ◁ f) Z) := by
  rw [← canon_isWeakEquivalence_comp_iff_left
      (canon_isWeakEquivalence_of_isIso (mapSpace.diagramExpIso W X Z).hom), diagramExpIso_precomp,
    canon_isWeakEquivalence_comp_iff_right
      (canon_isWeakEquivalence_of_isIso (mapSpace.diagramExpIso W X' Z).hom)]

end Maps

section Fibrant

/-- The maps into an injectively fibrant diagram form a Kan complex. -/
theorem kanComplex_mapSpace (X : J ⥤ SSet.{0}) (hY : IsInjectivelyFibrant Y) :
    SSet.KanComplex (mapSpace X Y) := by
  have h : IsInjectiveFibration (𝟙 Y) := fun _ _ _ _ _ => inferInstance
  have := fibration_relativeRestriction h (𝟙 X)
  have := kanComplex_pullback_relativeRestriction h hY (𝟙 X)
  exact isFibrant_of_fibration (relativeRestriction (𝟙 Y) (𝟙 X))

/-- The values of an injectively fibrant diagram are Kan complexes. -/
theorem kanComplex_obj (hY : IsInjectivelyFibrant Y) (j : J) : SSet.KanComplex (Y.obj j) :=
  have := kanComplex_mapSpace (mapSpace.corep j) hY
  isFibrant_of_fibration (mapSpace.evalCorep j Y).inv

/-- There is one map out of the empty diagram, so composition in the target is an isomorphism. -/
theorem isIso_postcomp_initial (p : Y ⟶ Y') :
    IsIso (mapSpace.postcomp (⊥_ (J ⥤ SSet.{0})) p) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro l
  let t : (⊥_ (J ⥤ SSet.{0})) ⋙ tensorRight (SSet.stdSimplex.obj l.unop) ⟶ ⊥_ _ :=
    { app := fun j => fst _ _
      naturality := fun _ _ _ => whiskerRight_fst _ _ }
  have : IsIso t := strict_initial initialIsInitial t
  have h := initialIsInitial.ofIso (asIso t).symm
  exact (isIso_iff_bijective _).2 ⟨fun _ _ _ => h.hom_ext _ _, fun _ => ⟨h.to _, h.hom_ext _ _⟩⟩

/-- Composition with an injective fibration is a Kan fibration of mapping spaces. -/
theorem fibration_postcomp {p : Y ⟶ Y'} (hp : IsInjectiveFibration p) (X : J ⥤ SSet.{0}) :
    Fibration (mapSpace.postcomp X p) := by
  have := fibration_relativeRestriction hp (initial.to X)
  have := isIso_postcomp_initial p
  rw [← relativeRestriction_fst p (initial.to X)]
  infer_instance

/-- Restriction along a monomorphism is a Kan fibration of maps into an injectively fibrant
diagram. -/
theorem fibration_precomp_of_mono (i : X ⟶ X') [Mono i] (hY : IsInjectivelyFibrant Y) :
    Fibration (mapSpace.precomp i Y) := by
  have := fibration_relativeRestriction (p := toUnit Y) (fun A B j hj hw => ⟨fun {u v} sq => by
    obtain ⟨w, hw⟩ := hY j hj hw u
    exact ⟨⟨w, hw, toUnit_unique _ _⟩⟩⟩) i
  have : IsIso (mapSpace.precomp i (𝟙_ (J ⥤ SSet.{0}))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun l => (isIso_iff_bijective _).2 ⟨fun _ _ _ => toUnit_unique _ _,
      fun _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  rw [← relativeRestriction_snd (toUnit Y) i]
  infer_instance

/-- Products with a diagram keep monomorphisms. -/
theorem mono_whiskerLeft_diagram (W : J ⥤ SSet.{0}) (i : X ⟶ Y) [Mono i] : Mono (W ◁ i) :=
  have (j : J) : Mono ((W ◁ i).app j) :=
    FoundationalLemmas.Joyal.mono_whiskerLeft (s := i.app j) _
  NatTrans.mono_of_mono_app _

/-- Exponentials of injectively fibrant diagrams are injectively fibrant. -/
theorem isInjectivelyFibrant_diagramExp (W : J ⥤ SSet.{0}) (hZ : IsInjectivelyFibrant Z) :
    IsInjectivelyFibrant (diagramExp W Z) := fun A B i _ hi u => by
  obtain ⟨v, hv⟩ := hZ (W ◁ i) (mono_whiskerLeft_diagram W i) (fun j => (isWeakEquivalence_iff _).2
    (((isWeakEquivalence_iff _).1 (hi j)).tensor_left (W.obj j))) (uncurry u)
  exact ⟨curry v, by rw [← curry_natural_left, hv, curry_uncurry]⟩

/-- A right adjoint of a restriction keeps injectively fibrant diagrams. -/
theorem isInjectivelyFibrant_of_adjunction {I : Type} [SmallCategory I] {F : I ⥤ J}
    {G : (I ⥤ SSet.{0}) ⥤ (J ⥤ SSet.{0})}
    (adj : (Functor.whiskeringLeft I J SSet.{0}).obj F ⊣ G) {A : I ⥤ SSet.{0}}
    (hA : IsInjectivelyFibrant A) : IsInjectivelyFibrant (G.obj A) := fun B B' i _ hi u => by
  have (k : I) : Mono ((Functor.whiskerLeft F i).app k) := inferInstanceAs (Mono (i.app (F.obj k)))
  obtain ⟨v, hv⟩ := hA (Functor.whiskerLeft F i) (NatTrans.mono_of_mono_app _)
    (fun k => hi (F.obj k)) ((adj.homEquiv _ _).symm u)
  refine ⟨adj.homEquiv _ _ v, (adj.homEquiv_naturality_left i v).symm.trans ?_⟩
  exact (congrArg (adj.homEquiv B A) hv).trans (Equiv.apply_symm_apply _ u)

/-- Let `T` come with a functor `R` back and with a functor `H` to sets, such that an element of
`H d` gives a map from `T (R d)` to `d`, the identity for one element of `H (T k)`.  Then maps into
the restriction along `T` spread over all indices, so that it keeps injectively fibrant diagrams. -/
theorem isInjectivelyFibrant_comp {D K : Type} [SmallCategory D] [SmallCategory K] {T : K ⥤ D}
    {R : D ⥤ K} (H : D ⥤ Type) (a : ∀ {d}, H.obj d → (T.obj (R.obj d) ⟶ d))
    (ha : ∀ {d d'} (f : d ⟶ d') (x : H.obj d), T.map (R.map f) ≫ a (H.map f x) = a x ≫ f)
    (e : 𝟭 K ⟶ T ⋙ R) (s : ∀ k, H.obj (T.obj k))
    (hs : ∀ {k k'} (f : k ⟶ k'), H.map (T.map f) (s k) = s k')
    (h : ∀ k, T.map (e.app k) ≫ a (s k) = 𝟙 _) {Y : D ⥤ SSet.{0}} (hY : IsInjectivelyFibrant Y) :
    IsInjectivelyFibrant (T ⋙ Y) := fun A B i _ hi u => by
  let H' : D ⥤ SSet.{0} := H ⋙ Functor.const _
  let i₁ := Functor.whiskerLeft R i
  have (d : D) : Mono (i₁.app d) := inferInstanceAs (Mono (i.app (R.obj d)))
  have : Mono i₁ := NatTrans.mono_of_mono_app _
  have key {d d' : D} (f : d ⟶ d') (x : H.obj d) :
      A.map (R.map f) ≫ u.app (R.obj d') ≫ Y.map (a (H.map f x)) =
        (u.app (R.obj d) ≫ Y.map (a x)) ≫ Y.map f := by
    rw [Category.assoc, ← Y.map_comp, ← ha, Y.map_comp, NatTrans.naturality_assoc]
    rfl
  let u₁ : H' ⊗ (R ⋙ A) ⟶ Y :=
    { app := fun d =>
        { app := fun l => ↾fun x => (u.app (R.obj d) ≫ Y.map (a x.1)).app l x.2
          naturality := fun l m f => by
            ext x
            exact NatTrans.naturality_apply (u.app (R.obj d) ≫ Y.map (a x.1)) f x.2 }
      naturality := fun d d' f => by
        ext l x
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (key f x.1) l) x.2 }
  obtain ⟨v, hv⟩ := hY (H' ◁ i₁) (mono_whiskerLeft_diagram _ _)
    (fun d => (isWeakEquivalence_iff _).2
      (((isWeakEquivalence_iff _).1 (hi (R.obj d))).tensor_left (H'.obj d))) u₁
  let t : T ⋙ R ⋙ B ⟶ T ⋙ (H' ⊗ (R ⋙ B)) :=
    { app := fun k =>
        { app := fun l => ↾fun b => ((s k, b) : H.obj (T.obj k) × (B.obj (R.obj (T.obj k))).obj l)
          naturality := fun _ _ _ => rfl }
      naturality := fun k k' f => by
        ext l b
        exact _root_.Prod.ext (hs f).symm rfl }
  refine ⟨Functor.whiskerRight e B ≫ t ≫ Functor.whiskerLeft T v, ?_⟩
  ext k l x
  have hu : A.map (e.app k) ≫ u.app (R.obj (T.obj k)) ≫ Y.map (a (s k)) = u.app k := by
    refine (NatTrans.naturality_assoc u (e.app k) _).trans ?_
    exact (congrArg (u.app k ≫ ·) ((Y.map_comp _ _).symm.trans ((congrArg Y.map (h k)).trans
      (Y.map_id _)))).trans (Category.comp_id _)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hu l) x)
  refine (congrArg (fun b => (v.app (T.obj k)).app l
    ((s k, b) : H.obj (T.obj k) × (B.obj (R.obj (T.obj k))).obj l))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality (e.app k)).symm l) x)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv (T.obj k)) l)
    ((s k, (A.map (e.app k)).app l x) : H.obj (T.obj k) × (A.obj (R.obj (T.obj k))).obj l)

/-- A slice of an injectively fibrant diagram on a product is injectively fibrant. -/
theorem isInjectivelyFibrant_sectR {D K : Type} [SmallCategory D] [SmallCategory K]
    {Y : D × K ⥤ SSet.{0}} (hY : IsInjectivelyFibrant Y) (d : D) :
    IsInjectivelyFibrant (Prod.sectR d K ⋙ Y) :=
  isInjectivelyFibrant_comp (T := Prod.sectR d K) (R := CategoryTheory.Prod.snd D K)
    (CategoryTheory.Prod.fst D K ⋙ coyoneda.obj (op d)) (fun {e} g => (g, 𝟙 e.2))
    (fun _ _ => _root_.Prod.ext (Category.id_comp _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) (𝟙 _) (fun _ => 𝟙 d)
    (fun _ => Category.id_comp (𝟙 d))
    (fun _ => _root_.Prod.ext (Category.id_comp _) (Category.id_comp _)) hY

/-- Maps as coherent transformations commute with restriction. -/
theorem mapsToCoherent_comp_precomp (α : X ⟶ X') (Y : J ⥤ SSet.{0}) :
    mapsToCoherent X' Y ≫ HigherCat.coherentNat.precomp α Y =
      mapSpace.precomp α Y ≫ mapsToCoherent X Y := by
  rw [mapsToCoherent, mapsToCoherent, HigherCat.Bridge.precomp_eq, Category.assoc,
    Iso.inv_hom_id_assoc, ← Category.assoc, ← Category.assoc]
  rfl

/-- Restriction along a levelwise weak equivalence into an injectively fibrant diagram is a weak
equivalence. -/
theorem isWeakEquivalence_precomp_of_levelwise {f : X ⟶ X'} (hf : IsLevelwiseWeakEquivalence f)
    (hZ : IsInjectivelyFibrant Z) : IsWeakEquivalence (mapSpace.precomp f Z) := by
  rw [← canon_isWeakEquivalence_comp_iff_left (isWeakEquivalence_mapsToCoherent X hZ),
    ← mapsToCoherent_comp_precomp, canon_isWeakEquivalence_comp_iff_right
      (isWeakEquivalence_mapsToCoherent X' hZ), isWeakEquivalence_iff]
  exact isWeakEquivalence_precomp (fun j => (isWeakEquivalence_iff _).1 (hf j)) (kanComplex_obj hZ)

end Fibrant

section Replacement

/-- The cobar construction of a diagram of Kan complexes is injectively fibrant: strict maps into it
are coherent transformations, and these extend along trivial cofibrations. -/
theorem isInjectivelyFibrant_injectiveReplacement (hY : ∀ j, SSet.KanComplex (Y.obj j)) :
    IsInjectivelyFibrant (InjectiveReplacement.obj Y) := fun A B i _ hi u => by
  have := fibration_precomp i hY
  have := kanComplex_coherentNat A hY
  have := kanComplex_coherentNat B hY
  have := HigherCat.hasLiftingProperty_of_fibration_of_isWeakEquivalence
    (isWeakEquivalence_precomp (fun j => (isWeakEquivalence_iff _).1 (hi j)) hY) (initial.to Δ[0])
  have sq : CommSq (initial.to _) (initial.to Δ[0]) (HigherCat.coherentNat.precomp i Y)
      (SSet.yonedaEquiv.symm ((coherentNatIso A Y).inv.app (op ⦋0⦌) (mapSpace.ofHom u))) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨v, hv⟩ := ofHom_surjective
    ((coherentNatIso B Y).hom.app (op ⦋0⦌) (SSet.yonedaEquiv sq.lift))
  have h := congrArg SSet.yonedaEquiv sq.fac_right
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
  generalize SSet.yonedaEquiv sq.lift = b at h hv
  refine ⟨v, ofHom_injective ?_⟩
  rw [← precomp_ofHom, hv, ← NatTrans.comp_app_apply, ← precomp_coherentNatIso,
    NatTrans.comp_app_apply, h, ← NatTrans.comp_app_apply, Iso.inv_hom_id]
  rfl

/-- A diagram is a retract of its cobar construction at each level. -/
theorem unit_app_comp_counit (Y : J ⥤ SSet.{0}) (j : J) :
    (InjectiveReplacement.unit Y).app j ≫ InjectiveReplacement.counit Y j = 𝟙 _ := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun y => ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg Y.map
    (Category.id_comp (𝟙 j))).trans (Y.map_id j)) l) _).trans (SSet.yonedaEquiv.apply_symm_apply y)

/-- A diagram maps to its cobar construction by levelwise weak equivalences. -/
theorem isLevelwiseWeakEquivalence_unit (Y : J ⥤ SSet.{0}) :
    IsLevelwiseWeakEquivalence (InjectiveReplacement.unit Y) := fun j => by
  refine (canon_isWeakEquivalence_comp_iff_left
    (CobordismLow.DimensionOne.isWeakEquivalence_counit Y j)).1 ?_
  rw [unit_app_comp_counit]
  exact canon_isWeakEquivalence_of_isIso _

/-- A diagram maps to its cobar construction by a monomorphism. -/
theorem mono_unit (Y : J ⥤ SSet.{0}) : Mono (InjectiveReplacement.unit Y) :=
  have (j : J) : Mono ((InjectiveReplacement.unit Y).app j) :=
    mono_of_mono_fac (unit_app_comp_counit Y j)
  NatTrans.mono_of_mono_app _

end Replacement

end FurtherTheorems.TangleHypothesis
