import Canon.Lemmas.LanglandsSatake.Convolution.ProductImageInvariance
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothLifts
import Canon.Lemmas.LanglandsSatake.Convolution.TorsorDescent
import Canon.Lemmas.LanglandsSatake.Fibre.PairFamilyConstant
import Canon.Lemmas.LanglandsSatake.FibreDescentDirectImage

/-!
# Descent along a torsor with a further factor

Let `q : Z ⟶ B` be a torsor under a group `J` over a closed set `E` of `Z`, with action `a`, and let
`V` be a further variety. A holonomic module on `Z × V` that is supported on `E × V` and invariant
under `a × V` is the inverse image along `q × V`, with support, of the lowest cohomology of its
direct image. The same holds for a module `N` on `Z × Y` and the map `π = s ≫ (q × V)`, where
`s : Z × Y ⟶ Z × V` is a closed immersion over `Z`: the direct image of `N` along `s` is invariant
when `N` is invariant up to an automorphism of `Z × J × Y` over `Z × J`.

## Main results

* `LanglandsSatake.nonempty_pull_push_iso_of_shear`: invariance of the direct image along `s`.
* `LanglandsSatake.nonempty_supportedSections_pull_lowest_push_prod_iso`: descent along `q × V`.
* `LanglandsSatake.nonempty_supportedSections_pull_lowest_push_shear_iso`: descent along `π`.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

attribute [local instance] smooth_smoothVariety smooth_prodObj quasiCompact_prodObj
  smooth_prodObj₂ quasiCompact_prodObj₂

section Square

variable {k : Type u} [Field k] {Z W Y V : SmoothVariety k}

/-- The first projection after a map of the first factor, at a point. -/
theorem prodVarietyFst_prodVarietyMap_apply (g : W ⟶ Z) (V : SmoothVariety k)
    (x : (prodVariety W V).obj.left) :
    toSchemeHom (prodVarietyFst Z V) (toSchemeHom (prodVarietyMap g V) x) =
      toSchemeHom g (toSchemeHom (prodVarietyFst W V) x) :=
  congrArg (fun g => toSchemeHom g x) (show prodVarietyMap g V ≫ prodVarietyFst Z V =
    prodVarietyFst W V ≫ g from ObjectProperty.hom_ext _ (prod.map_fst _ _))

/-- A map of products over `Z` and a base change of it form a cartesian square. -/
theorem isPullback_of_prodVarietyFst {s : prodVariety Z Y ⟶ prodVariety Z V}
    (hs : s ≫ prodVarietyFst Z V = prodVarietyFst Z Y) {g : W ⟶ Z}
    {s' : prodVariety W Y ⟶ prodVariety W V} (hs' : s' ≫ prodVarietyFst W V = prodVarietyFst W Y)
    {t : prodVariety W Y ⟶ prodVariety Z Y} (hsq : s' ≫ prodVarietyMap g V = t ≫ s)
    (ht : IsPullback (toSchemeHom t) (toSchemeHom (prodVarietyFst W Y))
      (toSchemeHom (prodVarietyFst Z Y)) (toSchemeHom g)) :
    IsPullback (toSchemeHom t) (toSchemeHom s') (toSchemeHom s)
      (toSchemeHom (prodVarietyMap g V)) := by
  have e : toSchemeHom s' ≫ toSchemeHom (prodVarietyFst W V) = toSchemeHom (prodVarietyFst W Y) :=
    congrArg toSchemeHom hs'
  have e' : toSchemeHom s ≫ toSchemeHom (prodVarietyFst Z V) = toSchemeHom (prodVarietyFst Z Y) :=
    congrArg toSchemeHom hs
  refine IsPullback.of_bot ?_ (congrArg toSchemeHom hsq).symm
    (isPullback_prodVarietyFst W Z V g).flip
  rwa [e, e']

/-- The base changes of a map over `Z` along two maps that differ by a shear are one map. -/
theorem exists_hom_of_shear {s : prodVariety Z Y ⟶ prodVariety Z V}
    (hs : s ≫ prodVarietyFst Z V = prodVarietyFst Z Y) {a f : W ⟶ Z}
    {θ : prodVariety W Y ⟶ prodVariety W Y} (hθ : θ ≫ prodVarietyFst W Y = prodVarietyFst W Y)
    (h : prodVarietyMap a Y ≫ s ≫ prodVarietySnd Z V =
      θ ≫ prodVarietyMap f Y ≫ s ≫ prodVarietySnd Z V) :
    ∃ s' : prodVariety W Y ⟶ prodVariety W V, s' ≫ prodVarietyFst W V = prodVarietyFst W Y ∧
      s' ≫ prodVarietyMap a V = prodVarietyMap a Y ≫ s ∧
      s' ≫ prodVarietyMap f V = (θ ≫ prodVarietyMap f Y) ≫ s := by
  have hfst {X X' U : SmoothVariety k} (g : X ⟶ X') :
      prodVarietyMap g U ≫ prodVarietyFst X' U = prodVarietyFst X U ≫ g :=
    ObjectProperty.hom_ext _ (prod.map_fst _ _)
  have hsnd {X X' U : SmoothVariety k} (g : X ⟶ X') :
      prodVarietyMap g U ≫ prodVarietySnd X' U = prodVarietySnd X U :=
    ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))
  obtain ⟨s', hs', hs'a⟩ := exists_hom_of_isPullback (isPullback_prodVarietyFst W Z V a)
    (prodVarietyFst W Y) (prodVarietyMap a Y ≫ s) (by rw [Category.assoc, hs, hfst])
  refine ⟨s', hs', hs'a, ObjectProperty.hom_ext _ (Limits.prod.hom_ext ?_ ?_)⟩
  · exact congrArg (·.hom) (show (s' ≫ prodVarietyMap f V) ≫ prodVarietyFst Z V =
      ((θ ≫ prodVarietyMap f Y) ≫ s) ≫ prodVarietyFst Z V by
        rw [Category.assoc, hfst, ← Category.assoc, hs', Category.assoc, hs, Category.assoc, hfst,
          ← Category.assoc, hθ])
  · refine congrArg (·.hom) (show (s' ≫ prodVarietyMap f V) ≫ prodVarietySnd Z V =
      ((θ ≫ prodVarietyMap f Y) ≫ s) ≫ prodVarietySnd Z V from ?_)
    rw [Category.assoc, hsnd, ← hsnd a, ← Category.assoc, hs'a, Category.assoc, h, Category.assoc,
      Category.assoc]

variable {T B : SmoothVariety k} {q : Z ⟶ B} {p₂ p₁ : T ⟶ Z} {γ : W ⟶ T} {f a : W ⟶ Z}
  {E : Closeds Z.obj.left.toTopCat}

/-- **The image of a map over a torsor is saturated** when the map is invariant up to a shear. -/
theorem mem_range_of_shear
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q))
    (hf : γ ≫ p₁ = f) (ha : γ ≫ p₂ = a)
    (hcover : ∀ p, toSchemeHom p₁ p ∈ E → toSchemeHom p₂ p ∈ E → p ∈ Set.range (toSchemeHom γ))
    {s : prodVariety Z Y ⟶ prodVariety Z V} (hs : s ≫ prodVarietyFst Z V = prodVarietyFst Z Y)
    {θ : prodVariety W Y ⟶ prodVariety W Y} (hθ : θ ≫ prodVarietyFst W Y = prodVarietyFst W Y)
    (hθs : prodVarietyMap a Y ≫ s ≫ prodVarietySnd Z V =
      θ ≫ prodVarietyMap f Y ≫ s ≫ prodVarietySnd Z V) {z z' : (prodVariety Z V).obj.left}
    (hz : toSchemeHom (prodVarietyFst Z V) z ∈ E) (hz' : toSchemeHom (prodVarietyFst Z V) z' ∈ E)
    (hq : toSchemeHom (prodVarietyMap q V) z = toSchemeHom (prodVarietyMap q V) z')
    (hmem : z' ∈ Set.range (toSchemeHom s)) : z ∈ Set.range (toSchemeHom s) := by
  have hmap {X X' X'' : SmoothVariety k} (g : X ⟶ X') (g' : X' ⟶ X'')
      (x : (prodVariety X V).obj.left) :
      toSchemeHom (prodVarietyMap g' V) (toSchemeHom (prodVarietyMap g V) x) =
        toSchemeHom (prodVarietyMap (g ≫ g') V) x :=
    congrArg (fun g => toSchemeHom g x) (show prodVarietyMap g V ≫ prodVarietyMap g' V =
      prodVarietyMap (g ≫ g') V from
        ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (congrArg _ (Category.comp_id _))))
  obtain ⟨t, rfl, rfl⟩ := Scheme.exists_preimage_of_isPullback (isPullback_prodVarietyMap h V) z' z
    hq.symm
  rw [prodVarietyFst_prodVarietyMap_apply] at hz hz'
  obtain ⟨w, rfl⟩ := mem_range_prodVarietyMap γ V (hcover _ hz hz')
  obtain ⟨v₀, hv₀⟩ := hmem
  obtain ⟨s', hs', hs'a, hs'f⟩ := exists_hom_of_shear hs hθ hθs
  rw [hmap, ha] at hv₀
  obtain ⟨v, -, rfl⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_of_prodVarietyFst hs hs' hs'a (isPullback_prodVarietyFst W Z Y a).flip) v₀ w hv₀
  rw [hmap, hf]
  exact ⟨toSchemeHom (θ ≫ prodVarietyMap f Y) v, (congrArg (fun g => toSchemeHom g v) hs'f).symm⟩

end Square

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {Z W Y V : SmoothVariety k}

include I in
/-- **The direct image along a map over `Z` is invariant** when the module is, up to a shear. -/
theorem nonempty_pull_push_iso_of_shear {s : prodVariety Z Y ⟶ prodVariety Z V}
    (hs : s ≫ prodVarietyFst Z V = prodVarietyFst Z Y) {a f : W ⟶ Z}
    (θ : prodVariety W Y ≅ prodVariety W Y) (hθ : θ.hom ≫ prodVarietyFst W Y = prodVarietyFst W Y)
    (h : prodVarietyMap a Y ≫ s ≫ prodVarietySnd Z V =
      θ.hom ≫ prodVarietyMap f Y ≫ s ≫ prodVarietySnd Z V) {N : Hol.{w} (prodVariety Z Y)}
    (hN : Nonempty ((P.holPull (prodVarietyMap a Y)).obj N ≅
      (P.holPull (θ.hom ≫ prodVarietyMap f Y)).obj N)) :
    Nonempty ((P.holPull (prodVarietyMap a V)).obj ((P.holPush s).obj N) ≅
      (P.holPull (prodVarietyMap f V)).obj ((P.holPush s).obj N)) := by
  obtain ⟨s', hs', hs'a, hs'f⟩ := exists_hom_of_shear hs hθ h
  have hta := isPullback_of_prodVarietyFst hs hs' hs'a (isPullback_prodVarietyFst W Z Y a).flip
  have htf := isPullback_of_prodVarietyFst hs hs' hs'f (by
    have : IsIso (toSchemeHom θ.hom) :=
      (((ObjectProperty.ι _) ⋙ Over.forget _).mapIso θ).isIso_hom
    have hsq : IsPullback (toSchemeHom θ.hom) (toSchemeHom (prodVarietyFst W Y))
        (toSchemeHom (prodVarietyFst W Y)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨(congrArg toSchemeHom hθ).trans (Category.comp_id _).symm⟩
    have := hsq.paste_horiz (isPullback_prodVarietyFst W Z Y f).flip
    rwa [Category.id_comp] at this)
  obtain ⟨ba⟩ := I.operations.baseChange _ _ _ _ hta
  obtain ⟨bf⟩ := I.operations.baseChange _ _ _ _ htf
  obtain ⟨e⟩ := hN
  exact ⟨ba.app N ≪≫ (P.holPush s').mapIso e ≪≫ (bf.app N).symm⟩

variable {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  {d : ℕ} (hd : SmoothOfRelativeDimension d (parameterVariety k K).obj.hom)
  {B T : SmoothVariety k} {q : Z ⟶ B} {p₂ p₁ : T ⟶ Z}
  {γ : prodVariety Z (parameterVariety k K) ⟶ T} {a : prodVariety Z (parameterVariety k K) ⟶ Z}
  (E : Closeds Z.obj.left.toTopCat) (W : B.obj.left.Opens)

include I ε hd in
/-- **Descent along a torsor with a further factor.** A module `M` on `Z × V` that is supported on
`E × V`, is invariant under the action `a × V` and has its direct image in degrees at least `-d` is,
in degree `-d`, the inverse image with support of the lowest cohomology of its direct image. -/
theorem nonempty_supportedSections_pull_lowest_push_prod_iso
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q))
    (hf : γ ≫ p₁ = prodVarietyFst _ _) (ha : γ ≫ p₂ = a) [IsClosedImmersion (toSchemeHom γ)]
    (hcover : ∀ p, toSchemeHom p₁ p ∈ E → toSchemeHom p₂ p ∈ E → p ∈ Set.range (toSchemeHom γ))
    (hlift : HasSmoothLifts q E W d) (hEW : ∀ p ∈ E, toSchemeHom q p ∉ W)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (prodVariety Z V).obj)}
    (hM : haveI := (prodVariety Z V).property.1; IsHolonomicDModule M)
    (hM₀ : IsZeroOn M (toSchemeHom (prodVarietyFst Z V) ⁻¹ᵁ E.compl))
    (hinv : Nonempty ((shriekPullback (prodVarietyMap a V).hom).obj ((singleFunctor _ 0).obj M) ≅
      (shriekPullback (prodVarietyMap (prodVarietyFst Z (parameterVariety k K)) V).hom).obj
        ((singleFunctor _ 0).obj M)))
    (hlow : ((directImage (prodVarietyMap q V).hom).obj ((singleFunctor _ 0).obj M)).IsGE
      (-(d : ℤ))) :
    Nonempty ((derivedSupportedSections
        (E.preimage (toSchemeHom (prodVarietyFst Z V)).continuous)
          (differentialOperatorSheaf (prodVariety Z V).obj)).obj
        ((shriekPullback (prodVarietyMap q V).hom).obj ((singleFunctor _ 0).obj ((homologyFunctor
          (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety B V).obj)) (-(d : ℤ))).obj
            ((directImage (prodVarietyMap q V).hom).obj ((singleFunctor _ 0).obj M))))) ≅
      (singleFunctor _ (-(d : ℤ))).obj M) := by
  let J := parameterVariety k K
  let f := prodVarietyMap (prodVarietyFst Z J) V
  have := (prodVariety B V).property.1
  have := (prodVariety Z V).property.1
  have hmap {X Y Y' : SmoothVariety k} (g : X ⟶ Y) (g' : Y ⟶ Y') :
      prodVarietyMap g V ≫ prodVarietyMap g' V = prodVarietyMap (g ≫ g') V :=
    ObjectProperty.hom_ext _ ((prod.map_map _ _ _ _).trans (congrArg _ (Category.comp_id _)))
  have hsq {X Y : SmoothVariety k} (g : X ⟶ Y) (x : (prodVariety X V).obj.left) :
      toSchemeHom (prodVarietyFst Y V) (toSchemeHom (prodVarietyMap g V) x) =
        toSchemeHom g (toSchemeHom (prodVarietyFst X V) x) :=
    congrArg (fun g => toSchemeHom g x) (show prodVarietyMap g V ≫ prodVarietyFst Y V =
      prodVarietyFst X V ≫ g from ObjectProperty.hom_ext _ (prod.map_fst _ _))
  have := isClosedImmersion_prodVarietyMap γ V
  have hJ : IsPullback (toSchemeHom f)
      (toSchemeHom (prodVarietyFst (prodVariety Z J) V ≫ prodVarietySnd Z J))
      (prodVariety Z V).obj.hom J.obj.hom := by
    have h := (isPullback_prodVarietyFst (prodVariety Z J) Z V (prodVarietyFst Z J)).flip.paste_vert
      (isPullback_prod_left Z.obj J.obj)
    rwa [Over.w (prodVarietyFst Z V).hom] at h
  have hfd : SmoothOfRelativeDimension d (toSchemeHom f) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hJ.flip hd
  let Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety B V).obj)) :=
    fun A => IsHolonomicDModule A ∧ IsZeroOn A (toSchemeHom (prodVarietyFst B V) ⁻¹ᵁ W)
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e h => ⟨IsHolonomicDModule.prop_of_iso e h.1, h.2.of_iso e⟩⟩
  let M₀ : Hol.{w} (prodVariety Z V) := ⟨_, holonomicComplexes_single _ hM⟩
  let E' : Closeds (prodVariety Z V).obj.left.toTopCat :=
    E.preimage (toSchemeHom (prodVarietyFst Z V)).continuous
  have hdesc := nonempty_lowest_directImage_transferPullback_iso f.hom d ε _ hJ
  refine nonempty_supportedSections_pull_lowest_push_iso I E'
    (isPullback_prodVarietyMap h V) ((hmap γ p₁).trans (congrArg (prodVarietyMap · V) hf))
    ((hmap γ p₂).trans (congrArg (prodVarietyMap · V) ha)) (fun p h₁ h₂ => ?_) d Q
    (fun A hA => ⟨isHolonomicDModule_of_isZero (X := prodVariety B V) hA, fun V _ => ?_⟩)
    (fun A hA i hi => (hlift.prod V).isZero_homology I hA.1 hA.2 hi) hM hM₀ hinv
    (hdesc.map fun e => e.app ⟨M, hM.1.1⟩) hlow fun i => ⟨((P.holPush _).obj M₀).property.2 i, ?_⟩
  · refine mem_range_prodVarietyMap γ V (hcover _ ?_ ?_)
    · rw [← hsq]
      exact h₁
    · rw [← hsq]
      exact h₂
  · exact subsingleton_of_forall_eq 0 fun s =>
      congrArg (fun φ : A ⟶ A => (φ.val.app (Opposite.op V)).hom s) (hA.eq_of_src (𝟙 A) 0)
  · refine isZeroOn_homology_directImage I _ M₀ (I.operations.vanishesOn_mono ?_
      ((vanishesOn_single_iff I _ M₀ hM.1.1 (Iso.refl _)).2 hM₀)) i
    intro p hp hp'
    refine hEW _ hp' ?_
    rw [← hsq]
    exact hp

include I ε hd in
/-- **Descent along a torsor from a closed subvariety.** Let `s` be a closed immersion over `Z` that
carries the action `a × Y` to the automorphism `θ`. A module `N` on `Z × Y` that is supported over
`E`, has one inverse image along the two and has its direct image along `π = s ≫ (q × V)` in degrees
at least `-d` is, in degree `-d`, the inverse image with support of the lowest cohomology of this
direct image. -/
theorem nonempty_supportedSections_pull_lowest_push_shear_iso
    (h : IsPullback (toSchemeHom p₂) (toSchemeHom p₁) (toSchemeHom q) (toSchemeHom q))
    (hf : γ ≫ p₁ = prodVarietyFst _ _) (ha : γ ≫ p₂ = a) [IsClosedImmersion (toSchemeHom γ)]
    (hcover : ∀ p, toSchemeHom p₁ p ∈ E → toSchemeHom p₂ p ∈ E → p ∈ Set.range (toSchemeHom γ))
    (hlift : HasSmoothLifts q E W d) (hEW : ∀ p ∈ E, toSchemeHom q p ∉ W)
    {s : prodVariety Z Y ⟶ prodVariety Z V} [IsClosedImmersion (toSchemeHom s)]
    (hs : s ≫ prodVarietyFst Z V = prodVarietyFst Z Y)
    {π : prodVariety Z Y ⟶ prodVariety B V} (hπ : s ≫ prodVarietyMap q V = π)
    (θ : prodVariety (prodVariety Z (parameterVariety k K)) Y ≅
      prodVariety (prodVariety Z (parameterVariety k K)) Y)
    (hθ : θ.hom ≫ prodVarietyFst _ Y = prodVarietyFst _ Y)
    (hθs : prodVarietyMap a Y ≫ s ≫ prodVarietySnd Z V =
      θ.hom ≫ prodVarietyMap (prodVarietyFst _ _) Y ≫ s ≫ prodVarietySnd Z V)
    {N : SheafOfModules.{u} (differentialOperatorSheaf (prodVariety Z Y).obj)}
    (hN : IsHolonomicDModule N)
    (hN₀ : IsZeroOn N (toSchemeHom (prodVarietyFst Z Y) ⁻¹ᵁ E.compl))
    (hinv : Nonempty ((P.holPull (prodVarietyMap a Y)).obj ⟨_, holonomicComplexes_single _ hN⟩ ≅
      (P.holPull (θ.hom ≫ prodVarietyMap (prodVarietyFst _ _) Y)).obj
        ⟨_, holonomicComplexes_single _ hN⟩))
    (hlow : ((directImage π.hom).obj ((singleFunctor _ 0).obj N)).IsGE (-(d : ℤ))) :
    Nonempty ((derivedSupportedSections
        (E.preimage (toSchemeHom (prodVarietyFst Z Y)).continuous)
          (differentialOperatorSheaf (prodVariety Z Y).obj)).obj
        ((shriekPullback π.hom).obj ((singleFunctor _ 0).obj ((homologyFunctor
          (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety B V).obj)) (-(d : ℤ))).obj
            ((directImage π.hom).obj ((singleFunctor _ 0).obj N))))) ≅
      (singleFunctor _ (-(d : ℤ))).obj N) := by
  subst hπ
  have : IsClosedImmersion s.hom.left := ‹IsClosedImmersion (toSchemeHom s)›
  let M := (pushforwardDModule s.hom).obj N
  have hM : IsHolonomicDModule M := isHolonomicDModule_pushforward s hN
  let N₀ : Hol.{w} (prodVariety Z Y) := ⟨_, holonomicComplexes_single _ hN⟩
  let M₀ : Hol.{w} (prodVariety Z V) := ⟨_, holonomicComplexes_single _ hM⟩
  obtain ⟨t⟩ := nonempty_directImage_singleObj_iso s.hom N
  let t₀ : (P.holPush s).obj N₀ ≅ M₀ := (holonomicComplexes _).fullyFaithfulι.preimageIso t
  obtain ⟨c⟩ := I.operations.pushComp s (prodVarietyMap q V)
  let u : (directImage (prodVarietyMap q V).hom).obj ((singleFunctor _ 0).obj M) ≅
      (directImage (s ≫ prodVarietyMap q V).hom).obj ((singleFunctor _ 0).obj N) :=
    (holonomicComplexes _).ι.mapIso ((P.holPush (prodVarietyMap q V)).mapIso t₀.symm ≪≫ c.app N₀)
  have hsE (p) : toSchemeHom (prodVarietyFst Z V) (toSchemeHom s p) =
      toSchemeHom (prodVarietyFst Z Y) p := congrArg (fun g => toSchemeHom g p) hs
  obtain ⟨i⟩ := nonempty_pull_push_iso_of_shear I hs θ hθ hθs hinv
  obtain ⟨e⟩ := nonempty_supportedSections_pull_lowest_push_prod_iso I ε hd E W h hf ha hcover hlift
    hEW hM ((isZeroOn_pushforwardDModule_iff s.hom N).2 fun U hU => hN₀ U fun p hp => by
      have h' : toSchemeHom (prodVarietyFst Z V) (toSchemeHom s p) ∈ E.compl := hU hp
      rw [hsE] at h'
      exact h')
    ⟨(holonomicComplexes _).ι.mapIso ((P.holPull _).mapIso t₀.symm ≪≫ i ≪≫
      (P.holPull _).mapIso t₀)⟩
    ((isGE_iff _ _).2 fun j hj =>
      ((isGE_iff _ _).1 hlow j hj).of_iso ((homologyFunctor _ j).mapIso u))
  refine nonempty_supportedSections_pull_closed_comp_iso I _ s _ (fun p => ?_) _
    (holonomicComplexes_single _ (((P.holPush (s ≫ prodVarietyMap q V)).obj N₀).property.2 _))
    ⟨(derivedSupportedSections _ _).mapIso ((shriekPullback _).mapIso ((singleFunctor _ 0).mapIso
      ((homologyFunctor _ _).mapIso u.symm))) ≪≫ e⟩ hN ⟨t⟩
  show toSchemeHom (prodVarietyFst Z Y) p ∈ E ↔
    toSchemeHom (prodVarietyFst Z V) (toSchemeHom s p) ∈ E
  rw [hsE]

end LanglandsSatake
end
