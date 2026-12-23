import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualLinear
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualSetting
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Comparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.RestrictedIsoSupported
import Canon.Lemmas.ClassicalLanglands.SixOperations.SupportDualitySheaf
import Canon.Lemmas.LanglandsSatake.ClosedDual.Congr
import Canon.Lemmas.LanglandsSatake.ClosedDual.Homology

/-!
# The cohomology of homomorphisms into the inverse image of the duality resolution

For a closed immersion `g : X ⟶ Y`, on the part where `X` has dimension `m` and `Y` dimension `n`
the complex `Hom(D_{Y←X}, g⁻¹I_Y)` has cohomology only in degree `-m`, equal there to
`D_{X→Y} ⊗ (D_Y ⊗ ω⁻¹)` with both actions. Each step is made over an arbitrary pair of spaces and
lifted functor before it is applied to `g`.

## Main results

* `LanglandsSatake.isZero_sectionsSupportedIn_homology_embeddingDualityResolution`: the vanishing,
  as in `ClassicalLanglands.isZero_sectionsSupportedIn_homology_embeddingDualityResolution`.
* `LanglandsSatake.nonempty_iso_sectionsSupportedIn_homology_embeddingDualityResolution`: the
  identification, as in the lemma of that name in `ClassicalLanglands`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement ClassicalLanglands

namespace LanglandsSatake

open RelativeBimodule SixOperations SixOperations.SheafRightQuotient

attribute [local instance] sectionsAlgebra operatorsRing
attribute [local instance 10000] ClassicalLanglands.instAdditiveSheafOfModulesOpensCarrierSheafHom
  CategoryTheory.instHasWeakSheafifyOfHasSheafify

/-- An object equal to a zero object under other names of the category is zero. -/
theorem isZero_of_heq {C C' : Type (u + 1)} {iC : Category.{u} C} {iC' : Category.{u} C'} {A : C}
    {B : C'} (h : IsZero A) (hC : C = C') (hi : HEq iC iC') (hAB : HEq A B) : IsZero B := by
  subst hC; cases hi; cases hAB; exact h

section Lift

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {φ : R ⟶ E}
  {Θ : SheafOfModules.{u} R ⥤ SheafOfModules.{u} A} [Θ.Additive]
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] [HasDerivedCategory.{w'} (SheafOfModules.{u} A)]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint] {D : Opens X}

/-- A map of complexes which is a quasi-isomorphism after one inverted on `D` by a derived functor
is inverted there too. -/
theorem isIso_map_singleToFirst_of_comp {a j : ℤ} {W : SheafOfModules.{u} E} (j₀ : W ⟶ I.X a)
    (hj₀ : ∀ b, a + 1 = b → j₀ ≫ I.d a b = 0) {K₀ : CochainComplex (SheafOfModules.{u} R) ℤ}
    (ι : (HomologicalComplex.single _ (ComplexShape.up ℤ) a).obj
      ((SheafOfModules.restrictScalars φ).obj W) ⟶ K₀)
    (r : K₀ ⟶ ((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    (hs : ι.f a ≫ r.f a = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a _).hom ≫
      (SheafOfModules.restrictScalars φ).map j₀)
    (hr : IsIso (DerivedCategory.Q.map r))
    (h₁ : IsIso ((restrictModules D A).map ((DerivedCategory.homologyFunctor _ j).map
      ((DerivedCategory.kInjectiveDerived Θ).map (DerivedCategory.Q.map ι))))) :
    IsIso ((restrictModules D A).map ((DerivedCategory.homologyFunctor _ j).map
      ((DerivedCategory.kInjectiveDerived Θ).map
        (DerivedCategory.Q.map (IsTensorPair.singleToFirst φ I j₀ hj₀))))) := by
  let Φ := DerivedCategory.Q ⋙ DerivedCategory.kInjectiveDerived Θ ⋙
    DerivedCategory.homologyFunctor _ j ⋙ restrictModules D A
  have hs' : IsTensorPair.singleToFirst φ I j₀ hj₀ = ι ≫ r :=
    HomologicalComplex.from_single_hom_ext
      ((HomologicalComplex.mkHomFromSingle_f _ _).trans hs.symm)
  have h₂ : IsIso (Φ.map r) := Functor.map_isIso (DerivedCategory.kInjectiveDerived Θ ⋙
    DerivedCategory.homologyFunctor _ j ⋙ restrictModules D A) (DerivedCategory.Q.map r)
  change IsIso (Φ.map (IsTensorPair.singleToFirst φ I j₀ hj₀))
  rw [hs', Φ.map_comp]
  exact IsIso.comp_isIso' h₁ h₂

variable [CochainComplex.IsKInjective
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)]
  {E' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {φ' : A ⟶ E'}
  {L : SheafOfModules.{u} E ⥤ SheafOfModules.{u} E'} [L.Additive]
  (eL : L ⋙ SheafOfModules.restrictScalars φ' ≅ SheafOfModules.restrictScalars φ ⋙ Θ)

include eL in
/-- The cohomology on `D` of a lift at a K-injective complex vanishes with that of the derived
functor at a complex quasi-isomorphic to it. -/
theorem isZero_sectionsSupportedIn_homology_lift {K₀ : CochainComplex (SheafOfModules.{u} R) ℤ}
    (r : K₀ ⟶ ((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    (hr : IsIso (DerivedCategory.Q.map r)) {j : ℤ} {J : CochainComplex (SheafOfModules.{u} E') ℤ}
    (hJ : J = (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    (h₀ : IsZero ((restrictModules D A).obj ((DerivedCategory.homologyFunctor _ j).obj
      ((DerivedCategory.kInjectiveDerived Θ).obj (DerivedCategory.Q.obj K₀))))) :
    IsZero (sectionsSupportedIn (J.homology j) D) := by
  subst hJ
  have hζ := IsTensorPair.isIso_homologyToDerived_app (Θ := Θ)
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) j
  have h₁ : IsZero ((restrictModules D A).obj ((SheafOfModules.restrictScalars φ').obj
      (((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology j))) :=
    h₀.of_iso ((restrictModules D A).mapIso (IsTensorPair.firstHomologyIso eL I j ≪≫
        @asIso _ _ _ _ _ hζ) ≪≫
      ((DerivedCategory.kInjectiveDerived Θ ⋙ DerivedCategory.homologyFunctor _ j ⋙
        restrictModules D A).mapIso (@asIso _ _ _ _ (DerivedCategory.Q.map r) hr)).symm)
  refine (IsZero.iff_id_eq_zero _).2 ?_
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
  exact ((IsZero.iff_id_eq_zero _).1 (isZero_sectionsSupportedIn_of_isZero_restrictModules
    le_rfl h₁) |> congrArg fun F => F.val.app W s :)

variable {K : Type u} [CommRing K] {α : CentralConstants K R} {γ : CentralConstants K A}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj A.obj}
  (hT : T.HasConstants (α.pullback f) γ)
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {φ₀ π₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {π : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ π₀) (hφ : φ.hom = φ₀ ≫ toE) (hπ : π.hom = π₀ ≫ toE)
  {G : SheafOfModules.{u} R ⥤ SheafOfModules.{u} A} (hG : IsLocalAlong f G)
  {M : SheafOfModules.{u} (pairSheaf γ (α.pullback f))} {a j : ℤ}
  {K₁ : CochainComplex (SheafOfModules.{u} E) ℤ}
  (eM : (SheafOfModules.restrictScalars (pairFirst γ (α.pullback f))).obj M ≅
    G.obj ((SheafOfModules.restrictScalars φ).obj (K₁.X a)))
  (heM : ∀ {U : Opens X} {V : Opens Y} (hU : U ≤ (Opens.map f).obj V) (p : R.obj.obj (op V))
    (x : M.val.obj (op U)), eM.hom.val.app (op U)
      ((pairSecond γ (α.pullback f)).hom.app (op U) (toGerms hU p) • x) =
      (h.moduleAction hφ hπ (K₁.X a)).mapEnd hG hU p (eM.hom.val.app (op U) x))
  (ν : G ⋙ restrictModules D A ≅ DerivedCategory.singleFunctor (SheafOfModules.{u} R) a ⋙
    DerivedCategory.kInjectiveDerived T.embeddingRestriction ⋙
      DerivedCategory.homologyFunctor _ j ⋙ restrictModules D A)

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
include heM ν in
/-- Let `T` be presented by pullbacks on an open `D`, let `K₁` have zero differential and live near
`D` in degree `a` alone, and let `ρ` map it quasi-isomorphically to the K-injective `I` for the
first action. A comparison on `D` of a local functor with the derived restriction identifies there
a lift of that functor with the cohomology of `Hom(T, f⁻¹-)` at `I`, with both actions. -/
theorem nonempty_iso_sectionsSupportedIn_homology_biRestriction {d : ℕ}
    (hD : IsPresentedByPullbacks T D d) (hd : ∀ i l, K₁.d i l = 0)
    (hK : ∀ i, i ≠ a → ∀ x ∈ D, IsZero ((SheafOfModules.stalkAb R (f x)).obj
      ((((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        K₁).X i)))
    (ρ : K₁ ⟶ I) (hr : IsIso (DerivedCategory.Q.map
      (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map ρ)))
    {J : CochainComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f))) ℤ}
    (hJ : J = ((biRestriction hT h hφ hπ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :
    Nonempty (sectionsSupportedIn M D ≅ sectionsSupportedIn (J.homology j) D) := by
  suffices H : ∀ J' : HomologicalComplex (SheafOfModules.{u} (pairSheaf γ (α.pullback f)))
      (ComplexShape.up ℤ), J' = ((biRestriction hT h hφ hπ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I →
      Nonempty (sectionsSupportedIn M D ≅ sectionsSupportedIn (J'.homology j) D) from H J hJ
  clear! J
  intro J hJ
  subst hJ
  let K₀ := ((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁
  have hd₀ : ∀ i l, K₀.d i l = 0 := fun i l =>
    (congrArg (SheafOfModules.restrictScalars φ).map (hd i l)).trans (Functor.map_zero _ _ _)
  let ι : (CochainComplex.singleFunctor _ a).obj (K₀.X a) ⟶ K₀ :=
    HomologicalComplex.mkHomFromSingle (𝟙 _) fun b _ => (Category.id_comp _).trans (hd₀ a b)
  have hf : ι.f a = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) a (K₀.X a)).hom :=
    (HomologicalComplex.mkHomFromSingle_f _ _).trans (Category.comp_id _)
  have : IsIso (ι.f a) := hf ▸ Iso.isIso_hom _
  have hj₀ : ∀ b, a + 1 = b → ρ.f a ≫ I.d a b = 0 := fun b _ =>
    (ρ.comm a b).trans ((congrArg (· ≫ ρ.f b) (hd a b)).trans zero_comp)
  have hg := isIso_map_singleToFirst_of_comp (Θ := T.embeddingRestriction) (D := D) (j := j) I
    (ρ.f a) hj₀ ι
    (((SheafOfModules.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map ρ)
    (eq_whisker hf _) hr (by
      refine isIso_map₃_congr (isIso_map_homology hD ι hK j)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl)
  obtain ⟨χ, hχ⟩ := IsTensorPair.exists_iso_restrict_homology
    (φ' := pairFirst γ (α.pullback f)) (π' := pairSecond γ (α.pullback f))
    (fun U a s => pairFirst_mul_pairSecond γ (α.pullback f) (op U) a s)
    (fun {_ _} h => toGerms h) (fun _ _ _ => Subtype.ext (funext fun _ => rfl))
    (fun {U} s x hx => by
      obtain ⟨U', V, r, hx', i, hU', hr⟩ := s.2 x hx
      exact ⟨U', i, V, hU', r, hx', Subtype.ext (funext fun w => hr w.1 w.2)⟩)
    h hφ hπ (isLocalAlong_embeddingRestriction T) (biRestrictionIso hT h hφ hπ)
    (fun N _ _ hU r x => biRestrictionIso_smul hT h hφ hπ N hU r x)
    I hG eM heM ν (ρ.f a) hj₀ hg
  exact (isTensorPair_pairPresheaf γ
    (α.pullback f)).nonempty_sectionsSupportedIn_iso_of_restrictModules
      (toE := toPairSheaf γ (α.pullback f)) (φ := pairFirst γ (α.pullback f))
      (π := pairSecond γ (α.pullback f)) rfl rfl D χ hχ

end Lift

section Smul

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {T : RelativeBimodule f A.obj R.obj}
  {hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf} {K : Type u} [CommRing K]
  {α : CentralConstants K R} {γ : CentralConstants K A}
  (hc : (T.overInverseImage hT).HasConstants γ (α.pullback f))
  {Q : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} {E : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {φ₀ ψ₀ : R.obj ⟶ Q} {toE : Q ⟶ E.obj} {φ ψ : R ⟶ E}
  [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE]
  (h : IsTensorPair α.toRingHom α.toRingHom φ₀ ψ₀) (hφ : φ.hom = φ₀ ≫ toE) (hψ : ψ.hom = ψ₀ ≫ toE)

omit [Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) toE]
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) toE] in
/-- The lift of `T ⊗ -` takes the carried-along action to that action. -/
theorem liftTensorIso_smul (W : SheafOfModules.{u} E) {U : Opens X} {V : Opens Y}
    (hU : U ≤ (Opens.map f).obj V) (r : R.obj.obj (op V))
    (x : ((T.liftTensor hc h hφ hψ).obj W).val.obj (op U)) :
    ((T.liftTensorIso hc h hφ hψ).hom.app W).val.app (op U)
        ((pairSecond γ (α.pullback f)).hom.app (op U) (toGerms hU r) • x) =
      (h.symm.moduleAction hψ hφ W).mapEnd T.isLocalAlong_sheafTensorOnSheaves_along hU r
        (((T.liftTensorIso hc h hφ hψ).hom.app W).val.app (op U) x) := by
  refine ((isTensorPair_pairPresheaf γ (α.pullback f)).liftModule_smul_right
    ((h.symm.moduleAction hψ hφ W).pullback T.isLocalAlong_sheafTensorOnSheaves_along)
    ((h.symm.hasConstants_moduleAction hψ hφ W).pullback T.isLocalAlong_sheafTensorOnSheaves_along
      (T.preserved_sheafTensorOnSheaves hc))
    (toE := toPairSheaf γ (α.pullback f))
    (π := pairSecond γ (α.pullback f)) rfl U (toGerms hU r) x).trans ?_
  exact (h.symm.moduleAction hψ hφ W).pullback_act_toGerms
    T.isLocalAlong_sheafTensorOnSheaves_along hU r x

end Smul

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y) [IsClosedImmersion g.left] (p : ℕ × ℕ)

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]

/-- The vanishing, computed in given derived categories. -/
theorem isZero_sectionsSupportedIn_homology_embeddingDualityResolution_aux {j : ℤ}
    (hj : j ≠ -(p.1 : ℤ)) :
    IsZero (sectionsSupportedIn ((embeddingDualityResolution g).homology j)
      (dimensionPairLocus g p)) := by
  have := isKInjective_firstFactor Y (dualityResolution Y)
  have := preservesHomology_restrictScalars (firstFactor Y)
  let ι : (CochainComplex.singleFunctor _ (-(p.2 : ℤ))).obj
      ((firstDualityComplex Y).X (-(p.2 : ℤ))) ⟶ firstDualityComplex Y :=
    HomologicalComplex.mkHomFromSingle (𝟙 _) fun _ _ => (Category.id_comp _).trans
      ((SheafOfModules.restrictScalars (firstFactor Y)).map_zero _ _)
  have hι : ι.f (-(p.2 : ℤ)) = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) _ _).hom :=
    (HomologicalComplex.mkHomFromSingle_f _ _).trans (Category.comp_id _)
  have : IsIso (ι.f (-(p.2 : ℤ))) := hι ▸ Iso.isIso_hom _
  have h₀ := LanglandsSatake.isZero_homology_firstDualityComplex g
    (isPresentedByPullbacks_transferBimoduleLeft g p) ι (functionSetting_isSheaf g)
    (fun η _ hI => nonempty_isoOn_topBimodule_of_isClosedImmersion g p η hI) hj
  exact isZero_sectionsSupportedIn_homology_lift (L := transferBiRestriction g)
    (dualityResolution Y)
    (biRestrictionIso (hasConstants_transferBimoduleLeft g) (isTensorPair_biOperators Y)
      (φ := firstFactor Y) (π := secondFactor Y) (toE := toBiOperatorSheaf Y) rfl rfl)
    (((SheafOfModules.restrictScalars (firstFactor Y)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (dualityResolutionι Y)) inferInstance
    (J := embeddingDualityResolution g)
    (eq_of_heq (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl))
    (isZero_of_heq h₀ rfl HEq.rfl (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl
      (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl))))

/-- The identification, computed in given derived categories. -/
theorem nonempty_iso_sectionsSupportedIn_homology_embeddingDualityResolution_aux
    (hL : dimensionPairLocus g p ≠ ⊥) :
    Nonempty (sectionsSupportedIn ((transferFirstTensor g).obj
        ((dualityComplex Y).X (-(p.2 : ℤ)))) (dimensionPairLocus g p) ≅
      sectionsSupportedIn ((embeddingDualityResolution g).homology (-(p.1 : ℤ)))
        (dimensionPairLocus g p)) := by
  have := isKInjective_firstFactor Y (dualityResolution Y)
  obtain ⟨ν⟩ := LanglandsSatake.nonempty_transferTensor_iso_homology g
    (isPresentedByPullbacks_transferBimoduleLeft g p)
    (functionSetting_isSheaf g)
    (fun η _ hI => nonempty_isoOn_topBimodule_of_isClosedImmersion g p η hI) hL
  have := preservesHomology_restrictScalars (firstFactor Y)
  exact nonempty_iso_sectionsSupportedIn_homology_biRestriction (dualityResolution Y)
    (hasConstants_transferBimoduleLeft g) (isTensorPair_biOperators Y) (φ := firstFactor Y)
    (π := secondFactor Y) (toE := toBiOperatorSheaf Y) rfl rfl
    (transferBimodule g).isLocalAlong_sheafTensorOnSheaves_along (K₁ := dualityComplex Y)
    (((transferBimodule g).liftTensorIso (hasConstants_transferBimodule g) (φ := secondFactor Y)
      (ψ := firstFactor Y) (toE := toBiOperatorSheaf Y) (isTensorPair_biOperators Y).symm rfl
      rfl).app _)
    (fun hU r x => liftTensorIso_smul (hasConstants_transferBimodule g) (φ := secondFactor Y)
      (ψ := firstFactor Y) (toE := toBiOperatorSheaf Y) (isTensorPair_biOperators Y).symm rfl rfl _
      hU r x)
    ν (isPresentedByPullbacks_transferBimoduleLeft g p) (fun _ _ => rfl)
    (fun _ hj _ hx => isZero_stalkAb_firstDualityComplex hx.2 hj) (dualityResolutionι Y)
    inferInstance (eq_of_heq (obj_heq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl))

end Derived

/-- On a part the cohomology of `Hom(D_{Y←X}, g⁻¹I_Y)` is in the degree of minus the dimension
of `X`. -/
theorem isZero_sectionsSupportedIn_homology_embeddingDualityResolution {j : ℤ}
    (hj : j ≠ -(p.1 : ℤ)) :
    IsZero (sectionsSupportedIn ((embeddingDualityResolution g).homology j)
      (dimensionPairLocus g p)) :=
  letI := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  letI := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  haveI := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  isZero_sectionsSupportedIn_homology_embeddingDualityResolution_aux g p hj

/-- **On a part the cohomology of `Hom(D_{Y←X}, g⁻¹I_Y)`** is the tensor product of `D_{X→Y}`
with the term of `D_Y ⊗ ω⁻¹[dim Y]`, with both actions. -/
theorem nonempty_iso_sectionsSupportedIn_homology_embeddingDualityResolution :
    Nonempty (sectionsSupportedIn ((transferFirstTensor g).obj
        ((dualityComplex Y).X (-(p.2 : ℤ)))) (dimensionPairLocus g p) ≅
      sectionsSupportedIn ((embeddingDualityResolution g).homology (-(p.1 : ℤ)))
        (dimensionPairLocus g p)) := by
  let D := dimensionPairLocus g p
  let γ := operatorConstants X
  let α := operatorConstants Y
  by_cases hL : D = ⊥
  · have hz : ∀ M : SheafOfModules.{u} (pairSheaf γ (α.pullback g.left.base)),
        IsZero (sectionsSupportedIn M D) := fun M =>
      isZero_sectionsSupportedIn_of_isZero_restrictModules le_rfl
        (isZero_restrictModules_of_stalks fun x hx => absurd (hL.le hx) id)
    exact ⟨(hz _).iso (hz _)⟩
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf Y)
  exact nonempty_iso_sectionsSupportedIn_homology_embeddingDualityResolution_aux g p hL

end LanglandsSatake

end
