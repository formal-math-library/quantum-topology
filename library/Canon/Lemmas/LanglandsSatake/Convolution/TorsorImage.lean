import Canon.Lemmas.LanglandsSatake.Convolution.ImageCohomology
import Canon.Lemmas.LanglandsSatake.Convolution.TorsorLift

/-!
# Direct images of modules descended along a torsor

Let `q : Z ⟶ B` and `q' : Z' ⟶ B'` be torsors over closed sets and let `z : Z ⟶ Z'` lie over
`b : B ⟶ B'`, the square being cartesian.  Invariant modules on `Z` descend to `B`, by the lowest
direct image.  If their direct images along `z` are modules, so are those of the descended modules
along `b`, and descent commutes with the direct images, naturally.

The same holds for modules on a product `Z × Y` that are put on `Z × V` by a closed immersion over
`Z`, a shear, when they are invariant up to an automorphism of the acting factor.

## Main definitions

* `LanglandsSatake.mapSndVariety`: the product of a variety with a map.

## Main results

* `LanglandsSatake.nonempty_directImage_descent_iso`: descent and direct images.
* `LanglandsSatake.nonempty_directImage_shear_descent_iso`: the same up to a shear.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

section Conjugate

variable {C HB HZ HB' HZ' DB DZ DB' DZ' : Type*} [Category* C] [Category* HB] [Category* HZ]
  [Category* HB'] [Category* HZ'] [Category* DB] [Category* DZ] [Category* DB'] [Category* DZ']
  {τ : C ⥤ HB} {pb : HB ⥤ HB'} {pl' : HB' ⥤ HZ'} {S' : HZ' ⥤ HZ'} {pl : HB ⥤ HZ} {S : HZ ⥤ HZ}
  {pz : HZ ⥤ HZ'} {ιB' : HB' ⥤ DB'} {ιZ : HZ ⥤ DZ} {ιZ' : HZ' ⥤ DZ'} {dz : DZ ⥤ DZ'}
  {sq' : DB' ⥤ DZ'} {Γ' : DZ' ⥤ DZ'} {K : C ⥤ DZ}

/-- A base change of functors read on the ambient categories. -/
private def baseChangeConjugateIso (ex : pb ⋙ pl' ⋙ S' ≅ pl ⋙ S ⋙ pz)
    (h₁ : pl' ⋙ ιZ' ≅ ιB' ⋙ sq') (h₂ : S' ⋙ ιZ' ≅ ιZ' ⋙ Γ') (h₃ : pz ⋙ ιZ' ≅ ιZ ⋙ dz)
    (e : (τ ⋙ pl ⋙ S) ⋙ ιZ ≅ K) :
    ((τ ⋙ pb) ⋙ ιB') ⋙ sq' ⋙ Γ' ≅ K ⋙ dz :=
  (Functor.isoWhiskerLeft (τ ⋙ pb) (Functor.isoWhiskerRight h₁.symm Γ') ≪≫
    Functor.isoWhiskerLeft (τ ⋙ pb ⋙ pl') h₂.symm) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft τ ex) ιZ' ≪≫
    Functor.isoWhiskerLeft (τ ⋙ pl ⋙ S) h₃ ≪≫ Functor.isoWhiskerRight e dz

/-- A functor whose lift is `N`, read through a functor that undoes the lift. -/
private def retractConjugateIso {MB FB MZ DB DZ : Type*} [Category* MB] [Category* FB]
    [Category* MZ] [Category* DB] [Category* DZ] {R : C ⥤ DB} {H₀ : DB ⥤ MB} {s₀ : MB ⥤ DB}
    {sq : DB ⥤ DZ} {Γ : DZ ⥤ DZ} {H : DZ ⥤ MZ} {D : MZ ⥤ MB} {ι : FB ⥤ MB} {S : C ⥤ FB} {N : C ⥤ MZ}
    (hS : S ⋙ ι ≅ R ⋙ H₀) (e₀ : R ≅ R ⋙ H₀ ⋙ s₀) (u : (R ⋙ sq ⋙ Γ) ⋙ H ≅ N)
    (ret : ι ⋙ (s₀ ⋙ sq ⋙ Γ ⋙ H) ⋙ D ≅ ι) : R ⋙ H₀ ≅ N ⋙ D :=
  hS.symm ≪≫ (Functor.isoWhiskerLeft S ret).symm ≪≫
    Functor.isoWhiskerRight hS ((s₀ ⋙ sq ⋙ Γ ⋙ H) ⋙ D) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight e₀.symm (sq ⋙ Γ ⋙ H) ≪≫ u) D

/-- A natural isomorphism read through isomorphisms of its source and of a functor in its target. -/
private def shearConjugateIso {C A A' A₁ B D D' D₁ D₂ E : Type*} [Category* C] [Category* A]
    [Category* A'] [Category* A₁] [Category* B] [Category* D] [Category* D'] [Category* D₁]
    [Category* D₂] [Category* E] {T₀ T : C ⥤ A} {G : A ⥤ E} {N : C ⥤ A₁} {s₁ : A₁ ⥤ D₁}
    {z : D₁ ⥤ D} {H₀ : D ⥤ B} {M : C ⥤ A'} {S : A' ⥤ B} {s₀ : B ⥤ D} {u : D ⥤ D'} {H : D' ⥤ E}
    {s₂ : A' ⥤ D₂} {r : D₂ ⥤ D'} (t : T₀ ≅ T)
    (l : T₀ ⋙ G ≅ (N ⋙ s₁ ⋙ z ⋙ H₀) ⋙ s₀ ⋙ u ⋙ H) (m : N ⋙ s₁ ⋙ z ≅ (M ⋙ S) ⋙ s₀)
    (h : s₀ ⋙ H₀ ≅ 𝟭 B) (e : (M ⋙ S) ⋙ s₀ ⋙ u ≅ M ⋙ s₂ ⋙ r) : T ⋙ G ≅ M ⋙ s₂ ⋙ r ⋙ H :=
  Functor.isoWhiskerRight t.symm G ≪≫ l ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight m H₀ ≪≫ Functor.isoWhiskerLeft (M ⋙ S) h)
      (s₀ ⋙ u ⋙ H) ≪≫ Functor.isoWhiskerRight e H

end Conjugate

section Square

variable {k : Type u} [Field k]

/-- The identity times a map. -/
def mapSndVariety (Z : SmoothVariety k) {V V' : SmoothVariety k} (v : V ⟶ V') :
    prodVariety Z V ⟶ prodVariety Z V' :=
  ObjectProperty.homMk (prod.map (𝟙 _) v.hom)

/-- Maps of the two factors form a cartesian square. -/
theorem isPullback_mapSndVariety {Z B V V' : SmoothVariety k} (q : Z ⟶ B) (v : V ⟶ V') :
    IsPullback (toSchemeHom (mapSndVariety Z v)) (toSchemeHom (prodVarietyMap q V))
      (toSchemeHom (prodVarietyMap q V')) (toSchemeHom (mapSndVariety B v)) := by
  have h (Z : SmoothVariety k) :
      mapSndVariety Z v ≫ prodVarietyFst Z V' = prodVarietyFst Z V :=
    ObjectProperty.hom_ext _ ((prod.map_fst _ _).trans (Category.comp_id _))
  refine IsPullback.of_right ?_ ?_ (isPullback_prodVarietyFst Z B V' q)
  · have e (Z : SmoothVariety k) : toSchemeHom (mapSndVariety Z v) ≫
        toSchemeHom (prodVarietyFst Z V') = toSchemeHom (prodVarietyFst Z V) :=
      congrArg toSchemeHom (h Z)
    rw [e, e]
    exact isPullback_prodVarietyFst Z B V q
  · refine congrArg toSchemeHom (show mapSndVariety Z v ≫ prodVarietyMap q V' =
      prodVarietyMap q V ≫ mapSndVariety B v from ObjectProperty.hom_ext _ ?_)
    exact (prod.map_map _ _ _ _).trans (((congrArg₂ prod.map (Category.id_comp _)
      (Category.comp_id _)).trans (congrArg₂ prod.map (Category.comp_id _)
        (Category.id_comp _)).symm).trans (prod.map_map _ _ _ _).symm)

end Square

attribute [local instance] smooth_smoothVariety smooth_prodObj quasiCompact_prodObj
  DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

section Exchange

variable {Z B Z' B' : SmoothVariety k} {q : Z ⟶ B} {q' : Z' ⟶ B'} {z : Z ⟶ Z'} {b : B ⟶ B'}
  {E : Closeds Z.obj.left.toTopCat} {E' : Closeds Z'.obj.left.toTopCat}

include I in
/-- **Base change with supports**: the sections with support on `E'` of `q'^! b_*` are `z_*` of the
sections of `q^!` with support on the preimage `E`. -/
theorem nonempty_supportedBaseChange
    (hsq : IsPullback (toSchemeHom z) (toSchemeHom q) (toSchemeHom q') (toSchemeHom b))
    (hE : ∀ x, x ∈ E ↔ toSchemeHom z x ∈ E') :
    Nonempty (P.holPush b ⋙ P.holPull q' ⋙ supportFunctor I.operations E'.compl ≅
      P.holPull q ⋙ supportFunctor I.operations E.compl ⋙ P.holPush z) := by
  obtain ⟨e⟩ := I.operations.baseChange _ _ _ _ hsq.flip
  have hU : E.compl = toSchemeHom z ⁻¹ᵁ E'.compl := Opens.ext (Set.ext fun x => not_congr (hE x))
  rw [hU]
  exact ⟨Functor.isoWhiskerRight e (supportFunctor I.operations E'.compl) ≪≫
    Functor.isoWhiskerLeft (P.holPull q) (supportPushIso I.operations z E'.compl).symm⟩

end Exchange

section Image

variable {Z B X Z' B' X' : SmoothVariety k} {q : Z ⟶ B} {q' : Z' ⟶ B'} {z : Z ⟶ Z'} {b : B ⟶ B'}
  {E : Closeds Z.obj.left.toTopCat} {E' : Closeds Z'.obj.left.toTopCat} {W : B.obj.left.Opens}
  {W' : B'.obj.left.Opens} {K : Type u} [CommRing K] [Algebra k K] {f a : X ⟶ Z} {f' a' : X' ⟶ Z'}
  (h : IsClosedTorsor q E W K f a) (h' : IsClosedTorsor q' E' W' K f' a')
  [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k) {d : ℕ}
  (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  (hsq : IsPullback (toSchemeHom z) (toSchemeHom q) (toSchemeHom q') (toSchemeHom b))
  (hE : ∀ x, x ∈ E ↔ toSchemeHom z x ∈ E') (hW : toSchemeHom b ⁻¹ᵁ W' ≤ W)
  {C : Type*} [Category* C] (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z.obj))
  (hΦ : ∀ c, IsHolonomicDModule (Φ.obj c)) (hΦ₀ : ∀ c, IsZeroOn (Φ.obj c) E.compl)
  (hinv : ∀ c, Nonempty ((shriekPullback a.hom).obj ((singleFunctor _ 0).obj (Φ.obj c)) ≅
    (shriekPullback f.hom).obj ((singleFunctor _ 0).obj (Φ.obj c))))
  (hge : ∀ c, ((directImage z.hom).obj ((singleFunctor _ 0).obj (Φ.obj c))).IsGE 0)
  (hle : ∀ c, ((directImage z.hom).obj ((singleFunctor _ 0).obj (Φ.obj c))).IsLE 0)

set_option maxHeartbeats 2000000 in
-- the functors between categories of complexes are compared by unfolding
include I h h' ε hd hsq hE hW hΦ hΦ₀ hinv hge hle in
/-- **Direct images of descended modules.** -/
theorem nonempty_directImage_descent_iso :
    let T := Φ ⋙ singleFunctor _ 0 ⋙ directImage q.hom ⋙
      homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf B.obj)) (-(d : ℤ))
    (∀ c, ((directImage b.hom).obj ((singleFunctor _ 0).obj (T.obj c))).IsGE 0 ∧
      ((directImage b.hom).obj ((singleFunctor _ 0).obj (T.obj c))).IsLE 0) ∧
    Nonempty (T ⋙ singleFunctor _ 0 ⋙ directImage b.hom ⋙
        homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf B'.obj)) 0 ≅
      (Φ ⋙ singleFunctor _ 0 ⋙ directImage z.hom ⋙
        homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf Z'.obj)) 0) ⋙
          singleFunctor _ 0 ⋙ directImage q'.hom ⋙ homologyFunctor
            (SheafOfModules.{u} (differentialOperatorSheaf B'.obj)) (-(d : ℤ))) := by
  intro T
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Z'.obj)
  have hT (c) : modulesOff W (T.obj c) := h.modulesOff_homology_directImage I (hΦ c) (hΦ₀ c) _
  let τ : C ⥤ Hol.{w} B := (holonomicComplexes B.obj).lift (T ⋙ singleFunctor _ 0) fun c =>
    holonomicComplexes_single B.obj (hT c).1
  let R : C ⥤ Hol.{w} B' := τ ⋙ P.holPush b
  obtain ⟨l⟩ := h.nonempty_comp_sectionsLift_iso I ε hd Φ hΦ hΦ₀ hinv
  have hlift := hasSmoothLifts_of_productCharts hd h.exists_chart h.notMem
  obtain ⟨ex⟩ := nonempty_supportedBaseChange I hsq hE
  obtain ⟨eS⟩ := nonempty_supportFunctor_iso I E E.compl rfl
  obtain ⟨eS'⟩ := nonempty_supportFunctor_iso I E' E'.compl rfl
  have h₁ : P.holPull q' ⋙ (holonomicComplexes Z'.obj).ι ≅
    (holonomicComplexes B'.obj).ι ⋙ shriekPullback q'.hom := ObjectProperty.liftCompιIso _ _ _
  have h₃ : P.holPush z ⋙ (holonomicComplexes Z'.obj).ι ≅
    (holonomicComplexes Z.obj).ι ⋙ directImage z.hom := ObjectProperty.liftCompιIso _ _ _
  have h₂ : P.holPull q ⋙ (holonomicComplexes Z.obj).ι ≅
    (holonomicComplexes B.obj).ι ⋙ shriekPullback q.hom := ObjectProperty.liftCompιIso _ _ _
  obtain ⟨eB⟩ : Nonempty ((T ⋙ singleFunctor _ 0) ⋙ shriekPullback q.hom ⋙
        derivedSupportedSections E (differentialOperatorSheaf Z.obj) ≅
      (T ⋙ sectionsLift E d q) ⋙ singleFunctor _ (-(d : ℤ))) :=
    nonempty_comp_iso_homology_single _ fun c i hi =>
      hlift.isZero_homology I (hT c).1 (hT c).2 hi
  let eβ := liftConjugateIso (G₀ := τ) (ιB := (holonomicComplexes B.obj).ι)
    (ObjectProperty.liftCompιIso _ _ _ : τ ⋙ (holonomicComplexes B.obj).ι ≅ T ⋙ singleFunctor _ 0)
    h₂ eS (eB ≪≫ Functor.isoWhiskerRight l (singleFunctor _ (-(d : ℤ))))
  -- the lift of the direct image is the direct image of the lift
  let r := baseChangeConjugateIso (ιB' := (holonomicComplexes B'.obj).ι) ex h₁ eS' h₃ eβ
  have hR (c) (i) : modulesOff W' ((homologyFunctor _ i).obj (R.obj c).obj) :=
    ⟨(R.obj c).property.2 i, isZeroOn_homology_directImage I b (τ.obj c)
      (I.operations.vanishesOn_mono hW
        ((vanishesOn_single_iff I W (τ.obj c) (hT c).1.1.1 (Iso.refl _)).2 (hT c).2)) i⟩
  have hz (i : ℤ) := nonempty_single_homology_iso (directImage z.hom) (-(d : ℤ)) i (i + d)
    (by omega)
  have hR₀ (c) : (R.obj c).obj.IsGE 0 ∧ (R.obj c).obj.IsLE 0 :=
    h'.isGE_and_isLE_of_lift I ε hd (hR c)
      ((isGE_iff _ _).2 fun i hi => (hz i).elim fun t => by
        have := hge c
        exact (isZero_of_isGE ((directImage z.hom).obj ((singleFunctor _ 0).obj (Φ.obj c))) 0
          (i + d) (by omega)).of_iso ((homologyFunctor _ i).mapIso (r.app c) ≪≫ t.app _))
      ((isLE_iff _ _).2 fun i hi => (hz i).elim fun t => by
        have := hle c
        exact (isZero_of_isLE ((directImage z.hom).obj ((singleFunctor _ 0).obj (Φ.obj c))) 0
          (i + d) (by omega)).of_iso ((homologyFunctor _ i).mapIso (r.app c) ≪≫ t.app _))
  refine ⟨hR₀, ?_⟩
  obtain ⟨e₀⟩ := nonempty_iso_lowest_single (R ⋙ (holonomicComplexes B'.obj).ι) 0
    (fun c => (hR₀ c).1) fun c => (hR₀ c).2
  obtain ⟨ret⟩ := h'.nonempty_image_lift_iso I ε hd
  obtain ⟨t⟩ := nonempty_single_homology_iso (directImage z.hom) (-(d : ℤ)) (-(d : ℤ)) 0 (by omega)
  exact ⟨retractConjugateIso (R := R ⋙ (holonomicComplexes B'.obj).ι) (s₀ := singleFunctor _ 0)
    (S := (modulesOff W').lift ((R ⋙ (holonomicComplexes B'.obj).ι) ⋙ homologyFunctor _ 0)
      fun c => hR c 0) (ObjectProperty.liftCompιIso _ _ _) e₀
    (Functor.isoWhiskerRight r (homologyFunctor _ (-(d : ℤ))) ≪≫ Functor.isoWhiskerLeft Φ t) ret⟩

end Image

section Closed

variable {S T Y : SmoothVariety k} (s : S ⟶ T) [IsClosedImmersion (toSchemeHom s)] (p : T ⟶ Y)
  {C : Type*} [Category* C] (Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj))
  (hΦ : ∀ c, IsHolonomicDModule (Φ.obj c))

omit [IsAlgClosed k] in
include I hΦ in
/-- The direct image of modules pushed forward along a closed immersion, naturally. -/
theorem nonempty_pushforward_push_iso :
    Nonempty ((Φ ⋙ (transferBimoduleLeft s.hom).embeddingImage) ⋙ singleFunctor _ 0 ⋙
        directImage p.hom ≅ Φ ⋙ singleFunctor _ 0 ⋙ directImage (s ≫ p).hom) := by
  have : IsClosedImmersion s.hom.left := ‹IsClosedImmersion (toSchemeHom s)›
  obtain ⟨e⟩ := nonempty_singleFunctor_directImage_closedImmersion_iso s.hom 0
  obtain ⟨c⟩ := nonempty_single_push_comp_iso I s p Φ hΦ
  exact ⟨Functor.isoWhiskerLeft Φ (Functor.isoWhiskerRight e.symm (directImage p.hom)) ≪≫ c⟩

end Closed

section Shear

variable {Z B X Y V Y' V' : SmoothVariety k} {q : Z ⟶ B} {E : Closeds Z.obj.left.toTopCat}
  {W : B.obj.left.Opens} {K : Type u} [CommRing K] [Algebra k K] {f a : X ⟶ Z}
  (h : IsClosedTorsor q E W K f a) [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k) {d : ℕ}
  (hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {s : prodVariety Z Y ⟶ prodVariety Z V} [IsClosedImmersion (toSchemeHom s)]
  {s' : prodVariety Z Y' ⟶ prodVariety Z V'} [IsClosedImmersion (toSchemeHom s')]
  (hs : s ≫ prodVarietyFst Z V = prodVarietyFst Z Y) {y : Y ⟶ Y'} {v : V ⟶ V'}
  (hy : s ≫ mapSndVariety Z v = mapSndVariety Z y ≫ s')
  (θ : prodVariety X Y ≅ prodVariety X Y) (hθ : θ.hom ≫ prodVarietyFst X Y = prodVarietyFst X Y)
  (hθs : prodVarietyMap a Y ≫ s ≫ prodVarietySnd Z V =
    θ.hom ≫ prodVarietyMap f Y ≫ s ≫ prodVarietySnd Z V)
  {C : Type*} [Category* C]
  (N : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (prodVariety Z Y).obj))
  (hN : ∀ c, IsHolonomicDModule (N.obj c))
  (hN₀ : ∀ c, IsZeroOn (N.obj c) (toSchemeHom (prodVarietyFst Z Y) ⁻¹ᵁ E.compl))
  (hinv : ∀ c, Nonempty ((P.holPull (prodVarietyMap a Y)).obj
      ⟨_, holonomicComplexes_single _ (hN c)⟩ ≅
    (P.holPull (θ.hom ≫ prodVarietyMap f Y)).obj ⟨_, holonomicComplexes_single _ (hN c)⟩))
  (h₀ : ∀ c, HasModuleImage (mapSndVariety Z y).hom (N.obj c))

omit [IsAlgClosed k] in
include I hy hN h₀ in
/-- The direct image along `v` of the modules pushed forward along the shear. -/
theorem nonempty_push_shear_iso :
    Nonempty ((N ⋙ (transferBimoduleLeft s.hom).embeddingImage) ⋙ singleFunctor _ 0 ⋙
        directImage (mapSndVariety Z v).hom ≅
      ((N ⋙ singleFunctor _ 0 ⋙ directImage (mapSndVariety Z y).hom ⋙ homologyFunctor _ 0) ⋙
        (transferBimoduleLeft s'.hom).embeddingImage) ⋙ singleFunctor _ 0) := by
  have : IsClosedImmersion s.hom.left := ‹IsClosedImmersion (toSchemeHom s)›
  have : IsClosedImmersion s'.hom.left := ‹IsClosedImmersion (toSchemeHom s')›
  let M := N ⋙ singleFunctor _ 0 ⋙ directImage (mapSndVariety Z y).hom
  obtain ⟨e₁⟩ := nonempty_pushforward_push_iso I s (mapSndVariety Z v) N hN
  rw [hy] at e₁
  obtain ⟨e₂⟩ := nonempty_single_push_comp_iso I (mapSndVariety Z y) s' N hN
  obtain ⟨e₃⟩ := nonempty_iso_lowest_single M 0 (fun c => (h₀ c).1) fun c => (h₀ c).2
  obtain ⟨e₄⟩ := nonempty_singleFunctor_directImage_closedImmersion_iso s'.hom 0
  exact ⟨e₁ ≪≫ e₂.symm ≪≫ Functor.isoWhiskerRight e₃ (directImage s'.hom) ≪≫
    Functor.isoWhiskerLeft (M ⋙ homologyFunctor _ 0) e₄⟩

include I hs hθ hθs hinv in
/-- The modules pushed forward along the shear are invariant. -/
theorem nonempty_shriekPullback_pushforward_shear_iso (c : C) :
    Nonempty ((shriekPullback (prodVarietyMap a V).hom).obj ((singleFunctor _ 0).obj
        ((transferBimoduleLeft s.hom).embeddingImage.obj (N.obj c))) ≅
      (shriekPullback (prodVarietyMap f V).hom).obj ((singleFunctor _ 0).obj
        ((transferBimoduleLeft s.hom).embeddingImage.obj (N.obj c)))) := by
  have : IsClosedImmersion s.hom.left := ‹IsClosedImmersion (toSchemeHom s)›
  obtain ⟨t⟩ := nonempty_directImage_singleObj_iso s.hom (N.obj c)
  let t₀ : (P.holPush s).obj ⟨_, holonomicComplexes_single _ (hN c)⟩ ≅
      ⟨_, holonomicComplexes_single _ (isHolonomicDModule_pushforward s (hN c))⟩ :=
    (holonomicComplexes _).fullyFaithfulι.preimageIso t
  obtain ⟨i⟩ := nonempty_pull_push_iso_of_shear I hs θ hθ hθs (hinv c)
  exact ⟨(holonomicComplexes _).ι.mapIso ((P.holPull _).mapIso t₀.symm ≪≫ i ≪≫
    (P.holPull _).mapIso t₀)⟩

set_option maxHeartbeats 400000 in
-- the same, with two closed immersions
include I h ε hd hs hy hθ hθs hN hN₀ hinv h₀ in
private theorem nonempty_directImage_shear_descent_iso_aux :
    let T := N ⋙ singleFunctor _ 0 ⋙ directImage (s ≫ prodVarietyMap q V).hom ⋙ homologyFunctor
      (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety B V).obj)) (-(d : ℤ))
    (∀ c, ((directImage (mapSndVariety B v).hom).obj ((singleFunctor _ 0).obj (T.obj c))).IsGE 0 ∧
      ((directImage (mapSndVariety B v).hom).obj ((singleFunctor _ 0).obj (T.obj c))).IsLE 0) ∧
    Nonempty (T ⋙ singleFunctor _ 0 ⋙ directImage (mapSndVariety B v).hom ⋙
        homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety B V').obj)) 0 ≅
      (N ⋙ singleFunctor _ 0 ⋙ directImage (mapSndVariety Z y).hom ⋙
        homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety Z Y').obj)) 0) ⋙
          singleFunctor _ 0 ⋙ directImage (s' ≫ prodVarietyMap q V').hom ⋙
            homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety B V').obj))
              (-(d : ℤ))) := by
  intro T
  have : IsClosedImmersion s.hom.left := ‹IsClosedImmersion (toSchemeHom s)›
  have : IsClosedImmersion s'.hom.left := ‹IsClosedImmersion (toSchemeHom s')›
  let σ := (transferBimoduleLeft s.hom).embeddingImage
  let σ' := (transferBimoduleLeft s'.hom).embeddingImage
  let M := N ⋙ singleFunctor _ 0 ⋙ directImage (mapSndVariety Z y).hom ⋙ homologyFunctor _ 0
  obtain ⟨e⟩ := nonempty_pushforward_push_iso I s (prodVarietyMap q V) N hN
  have hz {V V' : SmoothVariety k} (Z : SmoothVariety k) (v : V ⟶ V')
      (p : (prodVariety Z V).obj.left) :
      toSchemeHom (prodVarietyFst Z V') (toSchemeHom (mapSndVariety Z v) p) =
        toSchemeHom (prodVarietyFst Z V) p :=
    congrArg (fun g => toSchemeHom g p) (show mapSndVariety Z v ≫ prodVarietyFst Z V' =
      prodVarietyFst Z V from
        ObjectProperty.hom_ext _ ((prod.map_fst _ _).trans (Category.comp_id _)))
  obtain ⟨m⟩ := nonempty_push_shear_iso I hy N hN h₀
  have hσ (c) : ((singleFunctor _ 0).obj (σ'.obj (M.obj c))).IsGE 0 ∧
    ((singleFunctor _ 0).obj (σ'.obj (M.obj c))).IsLE 0 := ⟨inferInstance, inferInstance⟩
  obtain ⟨key₁, ⟨key₂⟩⟩ := nonempty_directImage_descent_iso I (h.prod V) (h.prod V') ε hd
    (isPullback_mapSndVariety q v)
    (fun x => iff_of_eq (congrArg (· ∈ E) (hz Z v x).symm))
    (fun x hx => by
      have hx' : toSchemeHom (prodVarietyFst B V') (toSchemeHom (mapSndVariety B v) x) ∈ W := hx
      rw [hz] at hx'
      exact hx') (N ⋙ σ)
    (fun c => isHolonomicDModule_pushforward s (hN c))
    (fun c => (isZeroOn_pushforwardDModule_iff s.hom (N.obj c)).2 fun U hU => hN₀ c U fun p hp => by
      have h' : toSchemeHom (prodVarietyFst Z V) (toSchemeHom s p) ∈ E.compl := hU hp
      have hsE : toSchemeHom (prodVarietyFst Z V) (toSchemeHom s p) =
        toSchemeHom (prodVarietyFst Z Y) p := congrArg (fun g => toSchemeHom g p) hs
      rwa [hsE] at h')
    (fun c => nonempty_shriekPullback_pushforward_shear_iso I hs θ hθ hθs N hN hinv c)
    (fun c => @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ (m.app c).symm 0
      (hσ c).1)
    (fun c => @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ (m.app c).symm 0
      (hσ c).2)
  let t : (N ⋙ σ) ⋙ singleFunctor _ 0 ⋙ directImage (prodVarietyMap q V).hom ⋙
    homologyFunctor _ (-(d : ℤ)) ≅ T := Functor.isoWhiskerRight e (homologyFunctor _ (-(d : ℤ)))
  obtain ⟨e'⟩ := nonempty_pushforward_push_iso I s' (prodVarietyMap q V') M
    fun c => ((P.holPush (mapSndVariety Z y)).obj
      ⟨_, holonomicComplexes_single _ (hN c)⟩).property.2 0
  refine ⟨fun c => ?_, ⟨shearConjugateIso t key₂ m (singleFunctorCompHomologyFunctorIso _ 0) e'⟩⟩
  let i := (directImage (mapSndVariety B v).hom).mapIso ((singleFunctor _ 0).mapIso (t.app c))
  exact ⟨@Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ i 0 (key₁ c).1,
    @Triangulated.TStructure.isLE_of_iso _ _ _ _ _ _ _ TStructure.t _ _ i 0 (key₁ c).2⟩

include I h ε hd hs hy hθ hθs hN hN₀ hinv h₀ in
/-- **Direct images of descended modules, up to a shear.** -/
theorem nonempty_directImage_shear_descent_iso {π : prodVariety Z Y ⟶ prodVariety B V}
    (hπ : s ≫ prodVarietyMap q V = π) {π' : prodVariety Z Y' ⟶ prodVariety B V'}
    (hπ' : s' ≫ prodVarietyMap q V' = π') :
    (∀ c, HasModuleImage (mapSndVariety B v).hom
      ((imageCohomology π.hom (-(d : ℤ))).obj (N.obj c))) ∧
    Nonempty (N ⋙ imageCohomology π.hom (-(d : ℤ)) ⋙ imageCohomology (mapSndVariety B v).hom 0 ≅
      N ⋙ imageCohomology (mapSndVariety Z y).hom 0 ⋙ imageCohomology π'.hom (-(d : ℤ))) := by
  subst hπ hπ'
  exact nonempty_directImage_shear_descent_iso_aux I h ε hd hs hy θ hθ hθs N hN hN₀ hinv h₀

end Shear

end LanglandsSatake
