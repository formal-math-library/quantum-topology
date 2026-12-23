import Canon.Lemmas.LanglandsSatake.Exact.DualityInvariance
import Canon.Lemmas.LanglandsSatake.Exact.InvariancePush
import Canon.Lemmas.LanglandsSatake.Exact.LocusTranslation
import Canon.Lemmas.LanglandsSatake.Exact.PairEquivariance
import Canon.Lemmas.LanglandsSatake.Exact.SupportedPullback
import Canon.Lemmas.LanglandsSatake.HolonomicOperations

/-!
# The lift to graphs is invariant under jets on the left

If a module on a window is equivariant for the jets, its lift to the graphs of loops has one
inverse image along the translation by the jets on the left and along the projection.

## Main results

* `LanglandsSatake.nonempty_transferPullback_homology_supportedSections_iso`
* `LanglandsSatake.nonempty_transferPullback_graphLift_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

section General

omit [CharZero k] [IsAlgClosed k] in
/-- An isomorphism of inverse images, the data being written in two ways. -/
private theorem nonempty_transferPullback_iso_of_heq {Z Z' Y Y' : Over (Spec (CommRingCat.of k))}
    {f₁ f₂ : Z' ⟶ Z} {N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (h : Nonempty (transferPullback f₁ N ≅ transferPullback f₂ N)) {g₁ g₂ : Y' ⟶ Y}
    {L : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hZ : Z = Y) (hZ' : Z' = Y')
    (h₁ : HEq f₁ g₁) (h₂ : HEq f₂ g₂) (hN : HEq N L) :
    Nonempty (transferPullback g₁ L ≅ transferPullback g₂ L) := by
  subst hZ hZ'
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq hN
  exact h

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

omit [IsAlgClosed k] in
/-- The cohomology of the sections with support of an extraordinary inverse image as the value of a
functor of modules, the data being written in two ways. -/
private theorem homology_supportedSections_heq {V B : SmoothVariety k} (q : V ⟶ B)
    (E : Closeds V.obj.left.toTopCat) {M : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    {M₀ : Hol.{w} B} (hM : M₀.obj = (DerivedCategory.singleFunctor _ 0).obj M) (n : ℤ)
    {Z Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth Z.hom] [QuasiCompact Z.hom]
    {r : Z ⟶ Y} {F : Closeds Z.left.toTopCat}
    {G : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hG : G = DerivedCategory.singleFunctor _ 0 ⋙ shriekPullback r ⋙
      derivedSupportedSections F _ ⋙ DerivedCategory.homologyFunctor _ n)
    {L : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hZ : V.obj = Z) (hY : B.obj = Y)
    (hr : HEq q.hom r) (hE : HEq E F) (hL : HEq M L) :
    HEq ((DerivedCategory.homologyFunctor _ n).obj
      ((derivedSupportedSections E (differentialOperatorSheaf V.obj)).obj
        ((P.holPull q).obj M₀).obj)) (G.obj L) := by
  subst hZ hY hG
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq hE
  obtain rfl := eq_of_heq hL
  exact heq_of_eq (congrArg (fun K => (DerivedCategory.homologyFunctor _ n).obj
    ((derivedSupportedSections E _).obj ((shriekPullback q.hom).obj K))) hM)

include I in
/-- **Invariance of sections with support.** If the preimages of `E` along `g₁` and `g₂`, smooth of
one relative dimension, agree and so do the extraordinary inverse images of `N`, the cohomology of
the sections of `N` with support on `E` has one inverse image along them. -/
theorem nonempty_transferPullback_homology_supportedSections_iso {Z' Z : SmoothVariety k}
    (g₁ g₂ : Z' ⟶ Z) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom g₁)]
    [SmoothOfRelativeDimension d (toSchemeHom g₂)] (E : Closeds Z.obj.left.toTopCat)
    (hE : ∀ p, toSchemeHom g₁ p ∈ E ↔ toSchemeHom g₂ p ∈ E)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hN : holonomicComplexes Z.obj N)
    (e : Nonempty ((shriekPullback g₁.hom).obj N ≅ (shriekPullback g₂.hom).obj N)) (n : ℤ) :
    Nonempty (transferPullback g₁.hom ((DerivedCategory.homologyFunctor _ n).obj
        ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj N)) ≅
      transferPullback g₂.hom ((DerivedCategory.homologyFunctor _ n).obj
        ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj N))) := by
  have := Z.property.1
  have := Z'.property.1
  have := Z'.property.2.2
  have : SmoothOfRelativeDimension d g₁.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom g₁)›
  have : SmoothOfRelativeDimension d g₂.hom.left := ‹SmoothOfRelativeDimension d (toSchemeHom g₂)›
  have : Smooth (toSchemeHom g₁) := SmoothOfRelativeDimension.smooth d _
  have : Smooth (toSchemeHom g₂) := SmoothOfRelativeDimension.smooth d _
  let E' : Closeds Z'.obj.left.toTopCat :=
    ⟨(fun x => toSchemeHom g₁ x) ⁻¹' SetLike.coe E,
      E.isClosed.preimage (toSchemeHom g₁).continuous⟩
  obtain ⟨a₁⟩ := nonempty_shriekPullback_supportedSections_iso P I g₁ E E' (fun _ => Iff.rfl) hN
  obtain ⟨a₂⟩ := nonempty_shriekPullback_supportedSections_iso P I g₂ E E' hE hN
  obtain ⟨e⟩ := e
  have hA := holonomicComplexes_derivedSupportedSections E hN
  obtain ⟨b₁⟩ := nonempty_homology_derivedInverseImage_iso g₁ hA n
  obtain ⟨b₂⟩ := nonempty_homology_derivedInverseImage_iso g₂ hA n
  let γ := (shiftFunctor _ (d : ℤ)).preimageIso
    (((shriekPullbackSmoothIso g₁.hom d).app _).symm ≪≫ a₁ ≪≫
      (derivedSupportedSections E' (differentialOperatorSheaf Z'.obj)).mapIso e ≪≫ a₂.symm ≪≫
        (shriekPullbackSmoothIso g₂.hom d).app _)
  exact ⟨b₁.symm ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso γ ≪≫ b₂⟩

end General

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {a b : ℕ}

section Dimension

variable {K : Type u} [CommRing K] [Algebra k K]
  {C C' : ∀ j, Matrix (ρ.Slots j b) (ρ.Slots j b) K} (hC : ∀ j, ∃ D, C j * D = 1)

omit [CharZero k] [IsAlgClosed k] in
/-- Translations of graphs by inverse families, with the parameter kept, cancel. -/
theorem lift_translation_cancel (hC' : ∀ j, ∃ D, C' j * D = 1) (h : ∀ j, C j * C' j = 1) :
    prod.lift (prod.lift (prod.snd ≫ translationGraph ρ C hC) prod.fst ≫ graphComp ρ a b b)
        (prod.snd : graphAmbient ρ a b ⨯ baseOver k K ⟶ _) ≫
      prod.lift (prod.lift (prod.snd ≫ translationGraph ρ C' hC') prod.fst ≫ graphComp ρ a b b)
        prod.snd = 𝟙 _ := by
  rw [prod.comp_lift, prod.lift_snd, prod.comp_lift_assoc, prod.lift_snd_assoc, prod.lift_fst,
    lift_graphComp_cancel ρ a b hC hC' h prod.snd prod.fst, prod.lift_fst_snd]

omit [CharZero k] [IsAlgClosed k] in
/-- The projection and the translation of graphs by a family have the relative dimension of the
algebra. -/
theorem smoothOfRelativeDimension_translation {d : ℕ}
    (hd : SmoothOfRelativeDimension d (baseOver k K).hom) :
    SmoothOfRelativeDimension d (prod.fst : graphAmbient ρ a b ⨯ baseOver k K ⟶ _).left ∧
      SmoothOfRelativeDimension d (prod.lift (prod.snd ≫ translationGraph ρ C hC) prod.fst ≫
        graphComp ρ a b b : graphAmbient ρ a b ⨯ baseOver k K ⟶ _).left := by
  have hf : SmoothOfRelativeDimension d
      (prod.fst : graphAmbient ρ a b ⨯ baseOver k K ⟶ _).left := by
    rw [← Over.prodLeftIsoPullback_hom_fst]
    have h₁ : SmoothOfRelativeDimension d
        (pullback.fst (graphAmbient ρ a b).hom (baseOver k K).hom) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
        (IsPullback.of_hasPullback _ _).flip hd
    have h₂ : SmoothOfRelativeDimension (0 + d)
        ((Over.prodLeftIsoPullback (graphAmbient ρ a b) (baseOver k K)).hom ≫
          pullback.fst (graphAmbient ρ a b).hom (baseOver k K).hom) := inferInstance
    rwa [zero_add] at h₂
  refine ⟨hf, ?_⟩
  choose D hD using id hC
  have hD' : ∀ j, D j * C j = 1 := fun j => mul_eq_one_comm.1 (hD j)
  have hDi : ∀ j, ∃ E, D j * E = 1 := fun j => ⟨_, hD' j⟩
  let θ := prod.lift (prod.lift (prod.snd ≫ translationGraph ρ C hC) prod.fst ≫ graphComp ρ a b b)
    (prod.snd : graphAmbient ρ a b ⨯ baseOver k K ⟶ _)
  have : IsIso θ := ⟨_, lift_translation_cancel ρ hC hDi hD,
    lift_translation_cancel ρ hDi hC hD'⟩
  have : IsIso θ.left := inferInstanceAs (IsIso ((Over.forget _).map θ))
  have h₃ : SmoothOfRelativeDimension (0 + d)
      (θ.left ≫ (prod.fst : graphAmbient ρ a b ⨯ baseOver k K ⟶ _).left) := inferInstance
  rw [zero_add, ← Over.comp_left, prod.lift_fst] at h₃
  exact h₃

end Dimension

variable [Algebra.Smooth k H]

/-- **The lift of an equivariant module is invariant under jets on the left.** -/
theorem nonempty_transferPullback_graphLift_iso {d : ℕ}
    (hd : SmoothOfRelativeDimension d (affineJetScheme k H (2 * b)).hom) (hab : a ≤ b)
    (hZ : smoothSeparated k (graphAmbient ρ a b))
    (hB : smoothSeparated k (ρ.latticeAmbient b k))
    (hJ : smoothSeparated k (affineJetScheme k H (2 * b)))
    (hS : smoothSeparated k (familySource ρ (JetAlgebra k H (2 * b)) b))
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : haveI := hB.1; IsHolonomicDModule M)
    (h : IsInvariantAlong (ρ.ambientAction b) (ρ.ambientProjection b (JetAlgebra k H (2 * b))) M) :
    Nonempty (transferPullback
        (prod.fst : graphAmbient ρ a b ⨯ affineJetScheme k H (2 * b) ⟶ _)
        ((graphLift ρ a b).obj M) ≅
      transferPullback (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b :
          graphAmbient ρ a b ⨯ affineJetScheme k H (2 * b) ⟶ _)
        ((graphLift ρ a b).obj M)) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  have := hB.1
  have := hS.1
  have := hS.2.2
  let K := JetAlgebra k H (2 * b)
  let Z : SmoothVariety k := ⟨graphAmbient ρ a b, hZ⟩
  let B : SmoothVariety k := ⟨ρ.latticeAmbient b k, hB⟩
  let Z' : SmoothVariety k := ⟨_, smoothSeparated_prod hZ hJ⟩
  let S : SmoothVariety k := ⟨familySource ρ K b, hS⟩
  have := Z'.property.1
  have := Z'.property.2.2
  let q : Z ⟶ B := ObjectProperty.homMk (graphLattice ρ a b)
  obtain ⟨hf, hl⟩ := smoothOfRelativeDimension_translation ρ (a := a)
    (fun j => ρ.jetMatrix_rightInverse j b) (C := fun j => ρ.jetMatrix j b) hd
  let g₁ : Z' ⟶ Z := ObjectProperty.homMk prod.fst
  let g₂ : Z' ⟶ Z :=
    ObjectProperty.homMk (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b)
  have : SmoothOfRelativeDimension d (toSchemeHom g₁) := hf
  have : SmoothOfRelativeDimension d (toSchemeHom g₂) := hl
  -- the two maps to the window factor through the source of the action
  let Φ := prod.lift (ρ.ambientProjection b K) (familyParameter ρ K b)
  have : IsIso Φ := isIso_familySource_lift ρ K b
  let Ψ : ρ.latticeAmbient b k ⨯ parameterSpace (k := k) K ⟶ familySource ρ K b := inv Φ
  let e : Z' ⟶ S := ObjectProperty.homMk (prod.map (graphLattice ρ a b) (𝟙 _) ≫ Ψ)
  let a₁ : S ⟶ B := ObjectProperty.homMk (ρ.ambientProjection b K)
  let a₂ : S ⟶ B := ObjectProperty.homMk (ρ.ambientAction b)
  have h₁ : e ≫ a₁ = g₁ ≫ q := by
    refine ObjectProperty.hom_ext _ ?_
    show (prod.map _ _ ≫ inv Φ) ≫ ρ.ambientProjection b K = prod.fst ≫ graphLattice ρ a b
    rw [Category.assoc, show inv Φ ≫ ρ.ambientProjection b K = prod.fst from
      (IsIso.inv_comp_eq Φ).2 (prod.lift_fst _ _).symm]
    exact prod.map_fst _ _
  have h₂ : e ≫ a₂ = g₂ ≫ q := by
    refine ObjectProperty.hom_ext _ ?_
    show (prod.map _ _ ≫ inv Φ) ≫ ρ.ambientAction b =
      (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b) ≫ graphLattice ρ a b
    rw [Category.assoc, show ρ.ambientAction b = ρ.familyAction b (fun j => ρ.jetMatrix j b)
        (fun j => ρ.jetMatrix_rightInverse j b) from rfl, inv_familySource_lift_familyAction,
      Category.assoc, graphComp_lattice, prod.lift_map_assoc, prod.comp_lift_assoc,
      Category.comp_id]
    erw [prod.map_snd_assoc, prod.map_fst, Category.id_comp]
    rfl
  -- the inverse images of the module to the source of the action
  have hd' : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))) := hd
  have : SmoothOfRelativeDimension d a₁.hom.left :=
    smoothOfRelativeDimension_projection ρ b K hd'
  have : SmoothOfRelativeDimension d a₂.hom.left :=
    smoothOfRelativeDimension_familyAction ρ b hd' (fun j => ρ.jetMatrix j b) _
  have : Smooth a₁.hom.left := SmoothOfRelativeDimension.smooth d _
  have : Smooth a₂.hom.left := SmoothOfRelativeDimension.smooth d _
  obtain ⟨L, φ, ψ, hφ, hψ⟩ := h
  obtain ⟨i₂⟩ := nonempty_iso_of_isUniversal hφ (isUniversal_transferUnit a₂.hom hM.1.1)
  obtain ⟨i₁⟩ := nonempty_iso_of_isUniversal hψ (isUniversal_transferUnit a₁.hom hM.1.1)
  obtain ⟨j₁⟩ := nonempty_derivedInverseImage_single_iso a₁.hom M
  obtain ⟨j₂⟩ := nonempty_derivedInverseImage_single_iso a₂.hom M
  let M₀ : Hol.{u + 1} B := ⟨_, holonomicComplexes_of_module hM⟩
  let ε : (hP.holPull a₁).obj M₀ ≅ (hP.holPull a₂).obj M₀ :=
    (holonomicComplexes S.obj).ι.preimageIso ((shriekPullbackSmoothIso a₁.hom d).app _ ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso (j₁ ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso (i₁.symm ≪≫ i₂) ≪≫ j₂.symm) ≪≫
      ((shriekPullbackSmoothIso a₂.hom d).app _).symm)
  obtain ⟨c₁⟩ := I.operations.pullComp g₁ q
  obtain ⟨c₂⟩ := I.operations.pullComp g₂ q
  obtain ⟨d₁⟩ := I.operations.pullComp e a₁
  obtain ⟨d₂⟩ := I.operations.pullComp e a₂
  have hpull : Nonempty ((shriekPullback g₁.hom).obj ((shriekPullback q.hom).obj M₀.obj) ≅
      (shriekPullback g₂.hom).obj ((shriekPullback q.hom).obj M₀.obj)) :=
    ⟨(holonomicComplexes Z'.obj).ι.mapIso (c₁.app M₀ ≪≫
      eqToIso (congrArg (fun f => (hP.holPull f).obj M₀) h₁.symm) ≪≫ (d₁.app M₀).symm ≪≫
      (hP.holPull e).mapIso ε ≪≫ d₂.app M₀ ≪≫
      eqToIso (congrArg (fun f => (hP.holPull f).obj M₀) h₂) ≪≫ (c₂.app M₀).symm)⟩
  have key := nonempty_transferPullback_homology_supportedSections_iso I g₁ g₂ d (graphLocus ρ a b)
    (fun p => (leftTranslation_preimage_graphLocus ρ hab p).symm)
    ((hP.holPull q).obj M₀).property hpull (-(jetsDimension k H (2 * a) : ℤ))
  exact nonempty_transferPullback_iso_of_heq key rfl rfl HEq.rfl HEq.rfl
    (homology_supportedSections_heq q (graphLocus ρ a b) (M₀ := M₀) rfl _ (G := graphLift ρ a b)
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl)

end LanglandsSatake

end
