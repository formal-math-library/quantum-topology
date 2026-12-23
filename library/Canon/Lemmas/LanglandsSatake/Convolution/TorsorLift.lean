import Canon.Lemmas.LanglandsSatake.Convolution.HighestBound
import Canon.Lemmas.LanglandsSatake.Convolution.LiftUnique
import Canon.Lemmas.LanglandsSatake.Convolution.TorsorProduct

/-!
# Invariant modules on a torsor are lifts

Let `q : Z ⟶ B` be a map of smooth varieties and `E` a closed set of `Z` that is a torsor under a
smooth connected affine scheme over a closed set of `B`, locally a product.  A holonomic module on
`B` has a lift, the cohomology of its inverse image with support on `E` in the degree `-d`, for `d`
the dimension of the fibres.  The lift is undone by the lowest direct image, and every invariant
module on `E` is a lift, naturally.

## Main definitions

* `LanglandsSatake.IsClosedTorsor`: the closed set is a torsor.

## Main results

* `LanglandsSatake.IsClosedTorsor.nonempty_image_lift_iso`: the direct image undoes the lift.
* `LanglandsSatake.IsClosedTorsor.isGE_and_isLE_of_lift`: a complex is a module if its lift is one.
* `LanglandsSatake.IsClosedTorsor.nonempty_comp_sectionsLift_iso`: invariant modules are lifts.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

attribute [local instance] smooth_smoothVariety DerivedCategory.kInjectiveDerivedCommShift

section Torsor

variable {k : Type u} [Field k] {Z B X : SmoothVariety k}

/-- The closed set `E` of `Z` is, over the part of `B` off the open `W`, a torsor under the spectrum
of `K`: `f` is the projection from the product with it, two points of `E` over one point of `B` are
`f x` and `a x` for some `x`, and locally on `B` the set `E` is a product. -/
structure IsClosedTorsor (q : Z ⟶ B) (E : Closeds Z.obj.left.toTopCat) (W : B.obj.left.Opens)
    (K : Type u) [CommRing K] [Algebra k K] (f a : X ⟶ Z) : Prop where
  /-- The source of `f` and `a` is closed in the fibre square and contains the pairs of `E`. -/
  exists_cover : ∃ (T : SmoothVariety k) (p₂ p₁ : T ⟶ Z) (γ : X ⟶ T),
    IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q) ∧ γ ≫ p₁ = f ∧
      γ ≫ p₂ = a ∧ IsClosedImmersion (toSchemeHom γ) ∧
      ∀ p, toSchemeHom p₁ p ∈ E → toSchemeHom p₂ p ∈ E → p ∈ Set.range (toSchemeHom γ)
  /-- The action keeps `E`. -/
  mem_iff : ∀ x, toSchemeHom a x ∈ E ↔ toSchemeHom f x ∈ E
  /-- `f` is the projection from the product with the spectrum of `K`. -/
  exists_isPullback : ∃ r : X.obj.left ⟶ Spec (CommRingCat.of K),
    IsPullback (toSchemeHom f) r Z.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  /-- Locally on `B` the set `E` is a product. -/
  exists_chart : ∀ b ∉ W, ∃ U, b ∈ U ∧ HasProductChart q E W K U
  /-- The set `E` lies over the part off `W`. -/
  notMem : ∀ p ∈ E, toSchemeHom q p ∉ W

variable {q : Z ⟶ B} {E : Closeds Z.obj.left.toTopCat} {W : B.obj.left.Opens} {K : Type u}
  [CommRing K] [Algebra k K] {f a : X ⟶ Z}

/-- A torsor times a further factor. -/
theorem IsClosedTorsor.prod (h : IsClosedTorsor q E W K f a) (V : SmoothVariety k) :
    IsClosedTorsor (prodVarietyMap q V) (E.preimage (toSchemeHom (prodVarietyFst Z V)).continuous)
      (toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ W) K (prodVarietyMap f V) (prodVarietyMap a V) := by
  have hmap {X Y Y' : SmoothVariety k} (g : X ⟶ Y) (g' : Y ⟶ Y') :
      prodVarietyMap g V ≫ prodVarietyMap g' V = prodVarietyMap (g ≫ g') V :=
    ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (congrArg _ (Category.comp_id _)))
  refine ⟨?_, fun x => ?_, ?_, fun b hb => ?_, fun p hp h' => ?_⟩
  · obtain ⟨T, p₂, p₁, γ, hT, rfl, rfl, _, hcover⟩ := h.exists_cover
    refine ⟨_, _, _, prodVarietyMap γ V, isPullback_prodVarietyMap hT V, hmap γ p₁, hmap γ p₂,
      isClosedImmersion_prodVarietyMap γ V, fun p h₁ h₂ => mem_range_prodVarietyMap γ V
        (hcover _ ?_ ?_)⟩
    · exact (prodVarietyFst_prodVarietyMap_apply p₁ V p).symm ▸ h₁
    · exact (prodVarietyFst_prodVarietyMap_apply p₂ V p).symm ▸ h₂
  · refine Iff.trans ?_ ((h.mem_iff (toSchemeHom (prodVarietyFst X V) x)).trans ?_)
    · exact iff_of_eq (congrArg (· ∈ E) (prodVarietyFst_prodVarietyMap_apply a V x))
    · exact iff_of_eq (congrArg (· ∈ E) (prodVarietyFst_prodVarietyMap_apply f V x).symm)
  · obtain ⟨r, hr⟩ := h.exists_isPullback
    refine ⟨toSchemeHom (prodVarietyFst X V) ≫ r, ?_⟩
    have h' := (isPullback_prodVarietyFst X Z V f).flip.paste_vert hr
    rwa [Over.w (prodVarietyFst Z V).hom] at h'
  · obtain ⟨U, hbU, hU⟩ := h.exists_chart _ hb
    exact ⟨_, hbU, hU.prod V⟩
  · exact h.notMem _ hp (prodVarietyFst_prodVarietyMap_apply q V p ▸ h')

/-- The projection of a torsor is smooth. -/
theorem IsClosedTorsor.smoothOfRelativeDimension_projection (h : IsClosedTorsor q E W K f a) {d : ℕ}
    (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    SmoothOfRelativeDimension d (toSchemeHom f) := by
  obtain ⟨r, hr⟩ := h.exists_isPullback
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
  exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hr.flip hd

end Torsor

section Lift

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Z B X : SmoothVariety k}
  {q : Z ⟶ B} {E : Closeds Z.obj.left.toTopCat} {W : B.obj.left.Opens} {K : Type u}
  [CommRing K] [Algebra k K] {f a : X ⟶ Z} (h : IsClosedTorsor q E W K f a)
  [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k) {d : ℕ}
  (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))

/-- The holonomic modules that vanish on `W`. -/
def modulesOff (W : B.obj.left.Opens) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) :=
  fun A => IsHolonomicDModule A ∧ IsZeroOn A W

omit [IsAlgClosed k] in
/-- They are closed under isomorphisms. -/
instance : (modulesOff W).IsClosedUnderIsomorphisms :=
  ⟨fun e h => ⟨IsHolonomicDModule.prop_of_iso e h.1, h.2.of_iso e⟩⟩

omit [IsAlgClosed k] in
/-- A zero module is one of them. -/
theorem modulesOff_of_isZero {A : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hA : IsZero A) : modulesOff W A :=
  ⟨isHolonomicDModule_of_isZero B hA, fun V _ => subsingleton_of_forall_eq 0 fun s =>
    congrArg (fun φ : A ⟶ A => (φ.val.app (Opposite.op V)).hom s) (hA.eq_of_src (𝟙 A) 0)⟩

namespace IsClosedTorsor

include I h ε hd in
/-- **The direct image undoes the lift to a torsor**, naturally. -/
theorem nonempty_image_lift_iso :
    Nonempty ((modulesOff W).ι ⋙ sectionsLift E d q ⋙ singleFunctor _ 0 ⋙ directImage q.hom ⋙
        homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) (-(d : ℤ)) ≅
      (modulesOff W).ι) := by
  have := h.smoothOfRelativeDimension_projection hd
  have := Z.property.1
  obtain ⟨T, p₂, p₁, γ, hT, hf, ha, _, hcover⟩ := h.exists_cover
  obtain ⟨r, hr⟩ := h.exists_isPullback
  have hsq : a ≫ q = f ≫ q := by
    rw [← ha, ← hf, Category.assoc, Category.assoc]
    exact congrArg (γ ≫ ·) (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hT.w))
  obtain ⟨ex⟩ := nonempty_supportedExchange_hol I (U := E.compl) hT hf ha hsq
    (Opens.ext (Set.ext fun x => not_congr (h.mem_iff x))) fun p => by
      by_cases hp : p ∈ toSchemeHom p₁ ⁻¹ᵁ E.compl ⊔ toSchemeHom p₂ ⁻¹ᵁ E.compl
      · exact Or.inl hp
      · exact Or.inr (hcover p (not_not.1 fun h => hp (.inl h)) (not_not.1 fun h => hp (.inr h)))
  have hlift := hasSmoothLifts_of_productCharts hd h.exists_chart h.notMem
  refine nonempty_retraction_of_exchange I E _ rfl d q f (modulesOff W)
    (fun A hA => modulesOff_of_isZero hA) (fun A hA => hA.1)
    (fun A hA i hi => hlift.isZero_homology I hA.1 hA.2 hi)
    (bijective_sectionsLift_map_of_productCharts I ε hd h.exists_chart h.notMem)
    (fun K hK i => ⟨((P.holPush q).obj K).property.2 i, ?_⟩) ⟨ex⟩
    (nonempty_lowest_directImage_transferPullback_iso f.hom d ε _ hr)
  refine isZeroOn_homology_directImage I _ K (I.operations.vanishesOn_mono ?_ hK) i
  exact fun p hp hp' => h.notMem _ hp' hp

omit [IsDomain K] [Algebra.Smooth k K] in
include I h in
/-- The cohomology of the direct image of a module on a torsor vanishes on `W`. -/
theorem modulesOff_homology_directImage
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (hM : IsHolonomicDModule M)
    (hM₀ : IsZeroOn M E.compl) (i : ℤ) :
    modulesOff W ((homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) i).obj
      ((directImage q.hom).obj ((singleFunctor _ 0).obj M))) := by
  let M₀ : Hol.{w} Z := ⟨_, holonomicComplexes_single _ hM⟩
  refine ⟨((P.holPush q).obj M₀).property.2 i, isZeroOn_homology_directImage I _ M₀
    (I.operations.vanishesOn_mono ?_
      ((vanishesOn_single_iff I E.compl M₀ hM.1.1 (Iso.refl _)).2 hM₀)) i⟩
  exact fun p hp hp' => h.notMem _ hp' hp

include I h ε hd in
/-- **A complex whose lift to a torsor is in degree `-d`** is in degree zero. -/
theorem isGE_and_isLE_of_lift {X₀ : Hol.{w} B}
    (hX : ∀ i, modulesOff W ((homologyFunctor _ i).obj X₀.obj))
    (hge : ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
      ((shriekPullback q.hom).obj X₀.obj)).IsGE (-(d : ℤ)))
    (hle : ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
      ((shriekPullback q.hom).obj X₀.obj)).IsLE (-(d : ℤ))) :
    X₀.obj.IsGE 0 ∧ X₀.obj.IsLE 0 := by
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z.obj)
  have hlift := hasSmoothLifts_of_productCharts hd h.exists_chart h.notMem
  have hfull := fun {A A'} => bijective_sectionsLift_map_of_productCharts I ε hd h.exists_chart
    h.notMem (A := A) (A' := A')
  have hrefl (A) (hA : modulesOff W A) (h₀ : IsZero ((sectionsLift E d q).obj A)) : IsZero A :=
    (IsZero.iff_id_eq_zero _).2 ((hfull hA hA).1 (h₀.eq_of_src _ _))
  obtain ⟨⟨⟨a₀, ha₀⟩, b₀, hb₀⟩, -⟩ := X₀.property
  exact ⟨isGE_of_isGE_obj (supportedShriekPullback E q) (modulesOff W) (e := -(d : ℤ))
      (fun A hA => (isGE_iff _ _).2 fun i hi => hlift.isZero_homology I hA.1 hA.2 hi.ne)
      (fun A hA => modulesOff_of_isZero hA) hrefl X₀.obj (a := a₀) (b := b₀) hX 0
      (by rw [zero_add]; exact hge),
    isLE_of_isLE_obj (supportedShriekPullback E q) (modulesOff W) (e := -(d : ℤ))
      (fun A hA => (isLE_iff _ _).2 fun i hi => hlift.isZero_homology I hA.1 hA.2 hi.ne')
      hrefl X₀.obj (a := a₀) (b := b₀) hX 0 (by rw [zero_add]; exact hle)⟩

section Invariant

variable {M : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (hM : IsHolonomicDModule M)
  (hM₀ : IsZeroOn M E.compl)
  (hinv : Nonempty ((shriekPullback a.hom).obj ((singleFunctor _ 0).obj M) ≅
    (shriekPullback f.hom).obj ((singleFunctor _ 0).obj M)))

include I h ε hd hM hM₀ hinv in
/-- **The direct image of an invariant module** on a torsor is in degrees at least `-d`. -/
theorem isGE_image_invariant :
    ((directImage q.hom).obj ((singleFunctor _ 0).obj M)).IsGE (-(d : ℤ)) := by
  have := h.smoothOfRelativeDimension_projection hd
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z.obj)
  obtain ⟨T, p₂, p₁, γ, hT, hf, ha, _, hcover⟩ := h.exists_cover
  let M₀ : Hol.{w} Z := ⟨_, holonomicComplexes_single _ hM⟩
  obtain ⟨e⟩ := nonempty_supportedSections_pull_push_torsor_iso I E hT hf ha hcover (M := M₀)
    ((vanishesOn_single_iff I E.compl M₀ hM.1.1 (Iso.refl _)).2 hM₀)
    (hinv.map fun i => (holonomicComplexes _).fullyFaithfulι.preimageIso i)
  obtain ⟨s⟩ := nonempty_singleFunctor_shriekPullback_iso f d 0 (-(d : ℤ)) (by omega)
  have hlift := hasSmoothLifts_of_productCharts hd h.exists_chart h.notMem
  have hfull := fun {A A'} => bijective_sectionsLift_map_of_productCharts I ε hd h.exists_chart
    h.notMem (A := A) (A' := A')
  obtain ⟨⟨⟨a₀, ha₀⟩, b₀, hb₀⟩, -⟩ := ((P.holPush q).obj M₀).property
  refine isGE_of_isGE_obj (supportedShriekPullback E q) (modulesOff W) (e := -(d : ℤ))
    (fun A hA => (isGE_iff _ _).2 fun i hi => hlift.isZero_homology I hA.1 hA.2 hi.ne)
    (fun A hA => modulesOff_of_isZero hA)
    (fun A hA h => (IsZero.iff_id_eq_zero _).2 ((hfull hA hA).1 (h.eq_of_src _ _)))
    ((P.holPush q).obj M₀).obj (a := a₀) (b := b₀)
    (h.modulesOff_homology_directImage I hM hM₀) _ ((isGE_iff _ _).2 fun i hi => ?_)
  have := isGE_directImage_single f.hom d ((transferBimodule f.hom).sheafTensorOnSheaves.obj M)
  obtain ⟨t⟩ := nonempty_single_homology_iso (directImage f.hom) (-(d : ℤ)) i (i + d) (by omega)
  exact (isZero_of_isGE ((directImage f.hom).obj ((singleFunctor _ 0).obj _)) (-(d : ℤ)) (i + d)
    (by omega)).of_iso ((homologyFunctor _ i).mapIso (e ≪≫ (directImage f.hom).mapIso (s.app M)) ≪≫
      t.app _)

include I h ε hd hM hM₀ hinv in
/-- **An invariant module on a torsor is the lift** of the lowest cohomology of its direct image. -/
theorem nonempty_sectionsLift_iso :
    Nonempty ((sectionsLift E d q).obj ((homologyFunctor
      (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) (-(d : ℤ))).obj
        ((directImage q.hom).obj ((singleFunctor _ 0).obj M))) ≅ M) := by
  have := h.smoothOfRelativeDimension_projection hd
  obtain ⟨T, p₂, p₁, γ, hT, hf, ha, _, hcover⟩ := h.exists_cover
  obtain ⟨r, hr⟩ := h.exists_isPullback
  have hlift := hasSmoothLifts_of_productCharts hd h.exists_chart h.notMem
  obtain ⟨e⟩ := nonempty_supportedSections_pull_lowest_push_iso I E hT hf ha hcover d (modulesOff W)
    (fun A hA => modulesOff_of_isZero hA) (fun A hA i hi => hlift.isZero_homology I hA.1 hA.2 hi)
    hM hM₀ hinv ((nonempty_lowest_directImage_transferPullback_iso f.hom d ε _ hr).map fun e =>
      e.app ⟨M, hM.1.1⟩) (h.isGE_image_invariant I ε hd hM hM₀ hinv)
    (h.modulesOff_homology_directImage I hM hM₀)
  exact ⟨(homologyFunctor _ _).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso _ _).app M⟩

end Invariant

section Natural

variable {C : Type*} [Category* C] (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z.obj))
  (hΦ : ∀ c, IsHolonomicDModule (Φ.obj c)) (hΦ₀ : ∀ c, IsZeroOn (Φ.obj c) E.compl)
  (hinv : ∀ c, Nonempty ((shriekPullback a.hom).obj ((singleFunctor _ 0).obj (Φ.obj c)) ≅
    (shriekPullback f.hom).obj ((singleFunctor _ 0).obj (Φ.obj c))))

include I h ε hd hΦ hΦ₀ hinv in
/-- **Invariant modules on a torsor are lifts**, naturally. -/
theorem nonempty_comp_sectionsLift_iso :
    Nonempty ((Φ ⋙ singleFunctor _ 0 ⋙ directImage q.hom ⋙ homologyFunctor
      (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) (-(d : ℤ))) ⋙ sectionsLift E d q ≅
        Φ) := by
  let L := (modulesOff W).ι ⋙ sectionsLift E d q
  have hff : ∀ A A' : (modulesOff W).FullSubcategory,
      Function.Bijective fun g : A ⟶ A' => L.map g := fun A A' =>
    (bijective_sectionsLift_map_of_productCharts I ε hd h.exists_chart h.notMem A.property
      A'.property).comp InducedCategory.homEquiv.bijective
  have : L.Faithful := ⟨fun {A A'} _ _ h => (hff A A').1 h⟩
  have : L.Full := ⟨fun {A A'} g => (hff A A').2 g⟩
  let D := singleFunctor _ 0 ⋙ directImage q.hom ⋙
    homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) (-(d : ℤ))
  have hmem : ∀ c, L.essImage (Φ.obj c) := fun c =>
    ⟨⟨_, h.modulesOff_homology_directImage I (hΦ c) (hΦ₀ c) _⟩,
      h.nonempty_sectionsLift_iso I ε hd (hΦ c) (hΦ₀ c) (hinv c)⟩
  obtain ⟨e⟩ := h.nonempty_image_lift_iso I ε hd
  let l := Functor.essImage.liftFunctorCompIso Φ L hmem
  let G := Functor.essImage.liftFunctor Φ L hmem
  let i : Φ ⋙ D ≅ G ⋙ (modulesOff W).ι := Functor.isoWhiskerRight l.symm D ≪≫
    Functor.associator G L D ≪≫ Functor.isoWhiskerLeft G e
  exact ⟨Functor.isoWhiskerRight i (sectionsLift E d q) ≪≫ Functor.associator _ _ _ ≪≫ l⟩

end Natural

end IsClosedTorsor

end Lift

end LanglandsSatake
