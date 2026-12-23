import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre
import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.Laft.FibreProduct
import Canon.Lemmas.DerivedGeometry.Laft.FunctorDeRham
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineScheme
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.AffineScheme
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.FunctorPrestackLaft
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.LaftInvariance
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledScheme
import Canon.Lemmas.FurtherNotions.DerivedSchemes.ElementsParts

/-!
# Schemes with a map to an affine as derived schemes

Given a scheme `X` over an affine `L`, the points of a derived affine over `L` together with a lift
to `X` form a prestack.  It is a derived stack, with `X` underlying it when `L` underlies the
affine.  Open sections of `X ⟶ L` give affine opens; if finitely many cover `X`, the prestack is a
quasi-compact scheme, locally almost of finite type if the affine is.

## Main definitions and results

* `FurtherNotions.DerivedAlgebras.liftedSpec q p`: the points of the affine with a lift along `q`.
* `FurtherNotions.DerivedAlgebras.exists_isUnderlyingScheme_liftedSpec`
* `FurtherNotions.DerivedAlgebras.isQuasiCompactScheme_liftedSpec`,
  `FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_liftedSpec`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet InfinityCat AlgebraicGeometry DerivedGeometry

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable {k : Type u} [CommRing k]

/-- The nerves of the elements of a functor and of its version with large sets agree. -/
def elementsUlift (F : CommAlgCat.{u} k ⥤ Type u) :
    (nerve (F ⋙ uliftFunctor.{u + 1}).Elements : SSet.{u + 1}) ≅ nerve F.Elements where
  hom := nerveMap
    { obj x := ⟨x.1, x.2.down⟩
      map f := CategoryOfElements.homMk _ _ f.val (congrArg ULift.down f.2) }
  inv := nerveMap
    { obj x := ⟨x.1, ⟨x.2⟩⟩
      map f := CategoryOfElements.homMk _ _ f.val (ULift.ext _ _ f.2) }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The prestack of a functor is that of its elements. -/
theorem exists_elementsPrestack_iso (F : CommAlgCat.{u} k ⥤ Type u) :
    Nonempty ((elementsPrestack (F ⋙ uliftFunctor.{u + 1})).obj ≅ (functorPrestack F).obj) := by
  have h : IsPullback
      (pullback.snd (animatedAlgebras.piZero k)
        (nerveMap (CategoryOfElements.π (F ⋙ uliftFunctor.{u + 1}))) ≫ (elementsUlift F).hom)
      (pullback.fst (animatedAlgebras.piZero k)
        (nerveMap (CategoryOfElements.π (F ⋙ uliftFunctor.{u + 1}))))
      (ClassicalPrestack.ofFunctor F).pointsProjection (animatedAlgebras.piZero k) :=
    IsPullback.of_iso (IsPullback.of_hasPullback _ _).flip (Iso.refl _) (elementsUlift F)
      (Iso.refl _) (Iso.refl _) (Category.id_comp _).symm (by simp) rfl (by simp)
  exact ⟨Over.isoMk (h.isoIsPullback _ _ (isPullback_fibreProduct _ _))
    (IsPullback.isoIsPullback_hom_snd _ _ _ _)⟩

/-- The points on ordinary algebras are formed by base change. -/
theorem isPullback_classicalPointsMap {W W' : Over (animatedAlgebras k)} (f : W ⟶ W') :
    IsPullback
      ((fibreProduct W.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ fst _ _)
      (classicalPointsMap f) f.left
      ((fibreProduct W'.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ fst _ _) := by
  have key : ∀ {g : W.left ⟶ animatedAlgebras k} (_ : g = W.hom),
      IsPullback ((fibreProduct W.hom (animatedAlgebras.ofAlgebraFunctor k)).ι ≫ fst _ _)
        (classicalPointsMap f ≫ classicalPointsAlgebra W') g
        (animatedAlgebras.ofAlgebraFunctor k) := by
    rintro _ rfl
    exact isPullback_fibreProduct W.hom (animatedAlgebras.ofAlgebraFunctor k)
  exact IsPullback.of_bot (key (Over.w f)) rfl (isPullback_fibreProduct _ _)

/-- **A scheme underlies the prestack of its points over the components.** -/
theorem exists_isUnderlyingScheme_elementsPrestack (X : Over (Spec (CommRingCat.of k))) :
    ∃ e, IsUnderlyingScheme (elementsPrestack (largeSchemePoints X)).obj X e ∧ IsIso e := by
  obtain ⟨θ⟩ := exists_elementsPrestack_iso ((Scheme.schemePoints (CommRingCat.of k)).obj X)
  have : IsIso θ.hom.left := (Over.forget _).map_isIso θ.hom
  have hθ : IsIso (classicalPointsMap θ.hom) :=
    (isPullback_classicalPointsMap θ.hom).isIso_snd_of_isIso
  have : IsIso (classicalElements ((Scheme.schemePoints (CommRingCat.of k)).obj X)) :=
    Iso.isIso_hom _
  let e := classicalPointsMap θ.hom ≫
    classicalElements ((Scheme.schemePoints (CommRingCat.of k)).obj X)
  have he : IsIso e := inferInstance
  have : Quasicategory (classicalPoints (elementsPrestack (largeSchemePoints X)).obj).left :=
    quasicategory_of_iso (asIso e).symm
  exact ⟨e, ⟨(Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (classicalElements_π _)),
    isEquivalence_of_isIso e⟩, he⟩

/-- The points over the components of a scheme locally of finite presentation form a prestack
locally almost of finite type. -/
theorem isLocallyAlmostOfFiniteType_elementsPrestack (X : Over (Spec (CommRingCat.of k)))
    [LocallyOfFinitePresentation X.hom] :
    (elementsPrestack (largeSchemePoints X)).IsLocallyAlmostOfFiniteType := by
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj X
  have := preservesFilteredColimits_schemePoints X
  obtain ⟨θ⟩ := exists_elementsPrestack_iso F
  have : IsIso θ.hom.left := (Over.forget _).map_isIso θ.hom
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (elementsPrestack (largeSchemePoints X)).obj.left :=
    quasicategory_of_leftFibrations (elementsPrestack (largeSchemePoints X)).property
  have := quasicategory_of_leftFibrations (functorPrestack F).property
  exact isLocallyAlmostOfFiniteType_of_isEquivalence
    (ObjectProperty.homMk θ.hom : elementsPrestack (largeSchemePoints X) ⟶ functorPrestack F)
    (isEquivalence_of_isIso θ.hom.left) (isLocallyAlmostOfFiniteType_functorPrestack F)

/-! ### Lifts to a scheme of the points of an affine -/

section Lifted

variable {X L : Over (Spec (CommRingCat.of k))} (q : X ⟶ L)

/-- The map of points over the components given by a map of schemes. -/
abbrev pointsOverMap : (elementsPrestack (largeSchemePoints X)).obj ⟶
    (elementsPrestack (largeSchemePoints L)).obj :=
  elementsOverMap (animatedAlgebras.piZero k)
    (Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map q) uliftFunctor.{u + 1})

/-- Maps of points over the components are left fibrations. -/
theorem leftFibrations_pointsOverMap : SSet.leftFibrations (pointsOverMap q).left :=
  (isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp (Over.w (pointsOverMap q))
    (elementsPrestack (largeSchemePoints X)).property

variable {A : (animatedAlgebras k) _⦋0⦌}
  (p : (Prestack.Spec A).obj ⟶ (elementsPrestack (largeSchemePoints L)).obj)

/-- Points of an affine with values in the points of a scheme form a left fibration. -/
theorem leftFibrations_specToPoints : SSet.leftFibrations p.left :=
  (isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp (Over.w p)
    (Prestack.Spec A).property

/-- The points of `Spec A` with a lift to `X` of the point of `L` that they give. -/
def liftedSpec : Prestack k :=
  ⟨Over.mk (pullback.fst (pointsOverMap q).left p.left ≫
      (elementsPrestack (largeSchemePoints X)).proj),
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _
        (leftFibrations_specToPoints p)) (elementsPrestack (largeSchemePoints X)).property⟩

/-- The lifted points lie over those of the affine. -/
theorem snd_liftedSpec : pullback.snd (pointsOverMap q).left p.left ≫ (Prestack.Spec A).proj =
    (liftedSpec q p).proj :=
  (congrArg (_ ≫ ·) (Over.w p)).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) pullback.condition.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Over.w (pointsOverMap q))))))

/-- The lifted points form a derived stack. -/
theorem isDerivedStack_liftedSpec [Algebra ℚ k] : IsDerivedStack (liftedSpec q p).obj := by
  have hs : ∀ Y : Over (Spec (CommRingCat.of k)),
      IsDerivedStack (elementsPrestack (largeSchemePoints Y)).obj := fun Y =>
    isDerivedStack_nerveElements_schemePoints Y (areNaturallyEquivalent_refl _)
  have key : ∀ {h : (Prestack.Spec A).points ⟶ animatedAlgebras k}
      (_ : h = (Prestack.Spec A).proj), IsDerivedStack (Over.mk h) := by
    rintro _ rfl
    exact SatakeTheory.AnimatedEquivalence.isDerivedStack_spec A
  have h := isDerivedStack_pullback (pointsOverMap q) (leftFibrations_pointsOverMap q) (hs X)
    (hs L) p.left (leftFibrations_specToPoints p) (key (Over.w p))
  refine (congrArg (fun m => IsDerivedStack (Over.mk m)) ?_).mp h
  exact (congrArg (_ ≫ ·) (Over.w p)).trans (snd_liftedSpec q p)

/-- **The lifted points are locally almost of finite type** when the affine is and the schemes are
locally of finite presentation: they are a fibre product. -/
theorem isLocallyAlmostOfFiniteType_liftedSpec [LocallyOfFinitePresentation X.hom]
    [LocallyOfFinitePresentation L.hom] (hA : (Prestack.Spec A).IsLocallyAlmostOfFiniteType) :
    (liftedSpec q p).IsLocallyAlmostOfFiniteType := by
  let f : elementsPrestack (largeSchemePoints X) ⟶ elementsPrestack (largeSchemePoints L) :=
    ObjectProperty.homMk (pointsOverMap q)
  let g : Prestack.Spec A ⟶ elementsPrestack (largeSchemePoints L) := ObjectProperty.homMk p
  have sq := Prestack.fibreProduct.isPullback_of_discrete
    (isDiscreteLeftFibration_nerveElements _ _) f g
  let e := (IsPullback.of_hasPullback (pointsOverMap q).left p.left).isoIsPullback _ _ sq
  have he : e.hom ≫ (Prestack.fibreProduct f g).proj = (liftedSpec q p).proj := by
    have h := Over.w (Prestack.fibreProduct.fst f g).hom
    exact (congrArg (e.hom ≫ ·) h.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (IsPullback.isoIsPullback_hom_fst _ _ _ _)))
  have := animatedAlgebras.quasicategory k
  have : Quasicategory (pullback (pointsOverMap q).left p.left) :=
    quasicategory_of_leftFibrations (liftedSpec q p).property
  have := quasicategory_of_leftFibrations (Prestack.fibreProduct f g).property
  exact isLocallyAlmostOfFiniteType_of_isEquivalence
    (ObjectProperty.homMk (Over.homMk e.hom he) : liftedSpec q p ⟶ Prestack.fibreProduct f g)
    (isEquivalence_of_isIso e.hom) (Prestack.isLocallyAlmostOfFiniteType_fibreProduct f g
      (isLocallyAlmostOfFiniteType_elementsPrestack X) hA
      (isLocallyAlmostOfFiniteType_elementsPrestack L))

set_option maxHeartbeats 400000 in
/-- **The scheme of lifts underlies the prestack of lifts** when the given scheme underlies the
affine. -/
theorem exists_isUnderlyingScheme_liftedSpec (hp : IsEquivalence (classicalPointsMap p)) :
    ∃ e, IsUnderlyingScheme (liftedSpec q p).obj X e := by
  obtain ⟨e, he, -⟩ := exists_isUnderlyingScheme_elementsPrestack X
  let f : (liftedSpec q p).obj ⟶ (elementsPrestack (largeSchemePoints X)).obj :=
    Over.homMk (pullback.fst _ _) rfl
  let g : (liftedSpec q p).obj ⟶ (Prestack.Spec A).obj :=
    Over.homMk (pullback.snd _ _) (snd_liftedSpec q p)
  have sq : IsPullback (classicalPointsMap g) (classicalPointsMap f) (classicalPointsMap p)
      (classicalPointsMap (pointsOverMap q)) :=
    IsPullback.of_right ((isPullback_classicalPointsMap f).paste_horiz
      (IsPullback.of_hasPullback (pointsOverMap q).left p.left).flip)
      (congrArg classicalPointsMap (Over.OverMorphism.ext pullback.condition.symm :
        g ≫ p = f ≫ pointsOverMap q)) (isPullback_classicalPointsMap p)
  have hL : IsDiscreteLeftFibration
      (classicalPointsAlgebra (elementsPrestack (largeSchemePoints L)).obj) :=
    (isDiscreteLeftFibration_nerveElements _ _).of_isPullback (isPullback_fibreProduct _ _)
  have hf : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (classicalPointsMap f) :=
    MorphismProperty.of_isPullback sq (hL.rlp_monomorphisms_of_isEquivalence hL.leftFibrations rfl
      (ClosedSupport.leftFibrations_classicalPointsAlgebra _) hp)
  have := Prestack.quasicategory_classicalPoints (liftedSpec q p)
  have := Prestack.quasicategory_classicalPoints (elementsPrestack (largeSchemePoints X))
  refine ⟨classicalPointsMap f ≫ e, (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) he.1),
    (isEquivalence_of_trivialFibration _ fun n => hf _ (inferInstanceAs (Mono _))).comp he.2⟩

variable {q} {i : L ⟶ X} (hi : i ≫ q = 𝟙 L)

/-- Maps of points over the components compose. -/
theorem pointsOverMap_comp {Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X) (g : X ⟶ L) :
    pointsOverMap f ≫ pointsOverMap g = pointsOverMap (f ≫ g) := by
  rw [pointsOverMap, pointsOverMap, ← elementsOverMap_comp, ← Functor.whiskerRight_comp,
    ← Functor.map_comp]

include hi in
/-- A point of a scheme over `L` lies in an open section exactly when it is the one of its image. -/
theorem comp_section_eq_iff [IsOpenImmersion i.left] {T : Over (Spec (CommRingCat.of k))}
    (a : T ⟶ X) : a ≫ q ≫ i = a ↔ Set.range a.left ⊆ Set.range i.left := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h]
    rintro _ ⟨x, rfl⟩
    exact ⟨q.left (a.left x), rfl⟩
  · let l : T ⟶ L := Over.homMk (IsOpenImmersion.lift i.left a.left h) (by
      rw [← Over.w i, IsOpenImmersion.lift_fac_assoc, Over.w a])
    have hl : l ≫ i = a := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    rw [← hl, Category.assoc, reassoc_of% hi]

variable (q i) in
/-- The lifted points whose point of `X` lies in the image of a map. -/
def liftedOpen : Set ((liftedSpec q p).points _⦋0⦌) :=
  (pullback.fst (pointsOverMap q).left p.left).app _ ⁻¹'
    elementsIn (F := largeSchemePoints X) fun _ => {a | Set.range a.down.left ⊆ Set.range i.left}

/-- They form a Zariski open when the map is an open immersion. -/
theorem isZariskiOpen_liftedOpen [IsOpenImmersion i.left] :
    IsZariskiOpen (animatedAlgebras.piZero k) (liftedSpec q p).proj (liftedOpen q p i) := by
  refine IsZariskiOpen.preimage _ (isZariskiOpen_elementsIn (F := largeSchemePoints X) fun R a =>
    ⟨a.down.left ⁻¹ᵁ i.left.opensRange, fun S φ => ?_⟩) _
  have h : Set.range ((largeSchemePoints X).map φ a).down.left =
      a.down.left '' Set.range (PrimeSpectrum.comap φ.hom.toRingHom) :=
    Set.range_comp a.down.left (PrimeSpectrum.comap φ.hom.toRingHom)
  rw [Set.mem_ofPred_eq, h, Set.image_subset_iff]
  rfl

include hi in
/-- They are affine when the map is an open section. -/
theorem exists_isStronglyInitial_liftedOpen [IsOpenImmersion i.left] :
    ∃ (v : (liftedSpec q p).points _⦋0⦌) (hv : v ∈ (InfinityCat.fullSubcomplex _
      (liftedOpen q p i)).obj (op ⦋0⦌)), (liftedSpec q p).proj.app _ v = A ∧
        IsStronglyInitial (X := (InfinityCat.fullSubcomplex _ (liftedOpen q p i) :
          SSet.{u + 1})) ⟨v, hv⟩ := by
  let r := animatedAlgebras.piZero k
  let φ := (pointsOverMap q).left
  have hid : pointsOverMap i ≫ pointsOverMap q = 𝟙 _ := by
    rw [pointsOverMap_comp, hi, pointsOverMap, CategoryTheory.Functor.map_id,
      Functor.whiskerRight_id']
    exact elementsOverMap_id r (largeSchemePoints L)
  have hφ : (pointsOverMap i).left ≫ φ = 𝟙 _ := congrArg CommaMorphism.left hid
  let s : (Prestack.Spec A).points ⟶ (liftedSpec q p).points :=
    pullback.lift (p.left ≫ (pointsOverMap i).left) (𝟙 _)
      (by rw [Category.assoc, hφ, Category.comp_id, Category.id_comp])
  have hs : s ≫ pullback.snd φ p.left = 𝟙 _ := pullback.lift_snd _ _ _
  have hd : IsDiscreteLeftFibration (pullback.snd φ p.left) := by
    refine IsDiscreteLeftFibration.of_isPullback ?_ (IsPullback.of_hasPullback φ p.left)
    exact (isDiscreteLeftFibration_nerveElements r (largeSchemePoints L)).of_comp
      ((Over.w (pointsOverMap q)).symm ▸
        isDiscreteLeftFibration_nerveElements r (largeSchemePoints X))
  have hps : ∀ a, (pullback.snd φ p.left).app _ (s.app _ a) = a := fun a =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) a
  have hP : ∀ x, x ∈ liftedOpen q p i ↔ s.app _ ((pullback.snd φ p.left).app _ x) = x := by
    intro x
    let y := (pullback.fst φ p.left).app _ x
    have happ : ∀ {Y Z : Over (Spec (CommRingCat.of k))} (g : Y ⟶ Z)
        (z : (elementsPrestack (largeSchemePoints Y)).points _⦋0⦌),
        (pointsOverMap g).left.app _ z = elementsOverVertex r (largeSchemePoints Z)
          ((elementsPrestack (largeSchemePoints Y)).proj.app _ z)
            ⟨(elementAt z).down ≫ g⟩ := fun g z =>
      (congrArg _ (eq_elementsOverVertex z)).trans (elementsOverMap_mk r _ _ _)
    have hs₁ : s ≫ pullback.fst φ p.left = p.left ≫ (pointsOverMap i).left :=
      pullback.lift_fst _ _ _
    have h₁ : pullback.snd φ p.left ≫ s ≫ pullback.fst φ p.left =
        pullback.fst φ p.left ≫ (pointsOverMap (q ≫ i)).left := by
      rw [hs₁, ← pointsOverMap_comp, Over.comp_left]
      exact (pullback.condition_assoc (f := φ) (g := p.left) _).symm
    have h₂ : s.app _ ((pullback.snd φ p.left).app _ x) = x ↔
        (pointsOverMap (q ≫ i)).left.app _ y = y := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x
      refine ⟨fun e => h.symm.trans (congrArg ((pullback.fst φ p.left).app _) e), fun e => ?_⟩
      exact ArrowVertex.pullback_vertex_ext (h.trans e) (hps _)
    rw [h₂, happ]
    refine (comp_section_eq_iff hi _).symm.trans ⟨fun e => ?_, fun e => ?_⟩
    · refine Eq.trans ?_ (eq_elementsOverVertex y).symm
      exact congrArg _ (ULift.ext _ _ e)
    · exact congrArg ULift.down
        (elementsOverVertex_injective r _ _ (e.trans (eq_elementsOverVertex y)))
  have hv : s.app _ (Prestack.Spec.identityPoint A) ∈ liftedOpen q p i :=
    (hP _).2 (congrArg (s.app _) (hps _))
  refine ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hv, ?_,
    hd.isStronglyInitial_section hs (AffineOpenPoints.isStronglyInitial_identityPoint A) hP hv⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (snd_liftedSpec q p) (op ⦋0⦌))
    (s.app _ (Prestack.Spec.identityPoint A))
  exact h.symm.trans ((congrArg ((Prestack.Spec A).proj.app _) (hps _)).trans
    (Prestack.Spec.proj_identityPoint A))

end Lifted

/-- The spectrum of an ordinary algebra maps to the points of its scheme over the components. -/
theorem exists_specToPoints (B : CommAlgCat.{u} k) :
    ∃ p : (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ B))).obj ⟶ (elementsPrestack (largeSchemePoints
        ((algSpec (CommRingCat.of k)).obj (op B)))).obj, IsEquivalence (classicalPointsMap p) := by
  have := animatedAlgebras.quasicategory k
  let L := (algSpec (CommRingCat.of k)).obj (op B)
  let E := elementsPrestack (largeSchemePoints L)
  let A := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B)
  obtain ⟨e, he, _⟩ := exists_isUnderlyingScheme_elementsPrestack L
  let u := (inv e).app (op ⦋0⦌) (ComposableArrows.mk₀ (Functor.elementsMk _ B (𝟙 L)))
  have hu : IsStronglyInitial u :=
    (isStronglyInitial_app_iff_of_isIso (inv e) _).2 (isStronglyInitial_spectrumIdentity B)
  have hB : (classicalPointsAlgebra E.obj).app _ u = ComposableArrows.mk₀ B := by
    have h : inv e ≫ classicalPointsAlgebra _ = schemePointsProjection L :=
      (IsIso.inv_comp_eq e).2 he.1.symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans
      (ComposableArrows.ext₀ rfl)
  obtain ⟨f, hf, hfu⟩ := E.property.exists_map_of_isStronglyInitial (Prestack.Spec A).proj
    (AffineOpenPoints.isStronglyInitial_identityPoint A) u.1.1
      ((u.2.trans (congrArg _ hB)).trans (Prestack.Spec.proj_identityPoint A).symm)
  let w : (classicalPoints (Prestack.Spec A).obj).left _⦋0⦌ :=
    ⟨(Prestack.Spec.identityPoint A, ComposableArrows.mk₀ B), Prestack.Spec.proj_identityPoint A⟩
  let p : (Prestack.Spec A).obj ⟶ E.obj := Over.homMk f hf
  have hw : (classicalPointsMap p).app _ w = u := Subtype.ext (Prod.ext hfu hB.symm)
  exact ⟨p, SSet.leftFibrations.isEquivalence_of_isStronglyInitial
    (ClosedSupport.leftFibrations_classicalPointsAlgebra _)
    (ClosedSupport.leftFibrations_classicalPointsAlgebra _) _ rfl
    (isStronglyInitial_specPoint w rfl) ((congrArg IsStronglyInitial hw).mpr hu)⟩

section Cover

variable {X L : Over (Spec (CommRingCat.of k))} {q : X ⟶ L} {A : (animatedAlgebras k) _⦋0⦌}
  {p : (Prestack.Spec A).obj ⟶ (elementsPrestack (largeSchemePoints L)).obj}
  {ι : Type*} {i : ι → (L ⟶ X)}

/-- Lifted points over a field lie in one of the open parts when their images cover. -/
theorem exists_mem_liftedOpen (hcov : ∀ x : X.left, ∃ j, x ∈ Set.range (i j).left)
    (x : (liftedSpec q p).points _⦋0⦌)
    (hx : IsField (pointRing (animatedAlgebras.piZero k) (liftedSpec q p).proj x)) :
    ∃ j, x ∈ liftedOpen q p (i j) := by
  let y := (pullback.fst (pointsOverMap q).left p.left).app _ x
  let := hx.toField
  let R := pointRing (animatedAlgebras.piZero k) (liftedSpec q p).proj x
  let o : PrimeSpectrum R := ⊥
  have ho : ∀ z, z = o := fun z => Subsingleton.elim z o
  obtain ⟨j, hj⟩ := hcov ((elementAt y).down.left o)
  refine ⟨j, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact ho z ▸ hj

variable [∀ j, IsOpenImmersion (i j).left] (hi : ∀ j, i j ≫ q = 𝟙 L)
  (hcov : ∀ x : X.left, ∃ j, x ∈ Set.range (i j).left) [Algebra ℚ k]
include hi hcov

/-- **Finitely many open sections that cover make the lifted points a quasi-compact scheme.** -/
theorem isQuasiCompactScheme_liftedSpec [Finite ι] : (liftedSpec q p).IsQuasiCompactScheme := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨isDerivedStack_liftedSpec q p, n, fun j => liftedOpen q p (i (e.symm j)), fun j => ?_,
    fun x hx => ?_⟩
  · obtain ⟨v, hv, -, h⟩ := exists_isStronglyInitial_liftedOpen p (hi (e.symm j))
    exact ⟨isZariskiOpen_liftedOpen p, ⟨v, hv⟩, h⟩
  · obtain ⟨j, hj⟩ := exists_mem_liftedOpen hcov x hx
    exact ⟨e j, (congrArg (fun l => x ∈ liftedOpen q p (i l)) (e.symm_apply_apply j)).mpr hj⟩

end Cover

end FurtherNotions.DerivedAlgebras

end
