import Canon.LanglandsStatement.Satake.Category
import Canon.Lemmas.LanglandsSatake.Exact.CostalkPoints
import Canon.Lemmas.LanglandsSatake.Exact.PairDegreeZero
import Canon.Lemmas.LanglandsSatake.Exact.PairSquares
import Canon.Lemmas.LanglandsSatake.Exact.SupportPush

/-!
# The direct image of twisted pairs is an object of the Satake category

A holonomic complex on pairs of lattices with costalks at the twisted pairs alone vanishes over the
opens of the second ambient missing finitely many Schubert varieties, so its direct image is
supported on them. When it and its dual have the profile and it is invariant along the diagonal
action by jets, its direct image is a Satake module in degree zero.

## Main results

* `LanglandsSatake.vanishesOn_of_isZero_costalk`
* `LanglandsSatake.exists_finset_isZeroOn_push_pairSnd`
* `LanglandsSatake.exists_isSatakeModule_push_pairSnd`, and the form
  `LanglandsSatake.exists_isSatakeModule_push_pairSnd_of_isInvariantAlong` for a module.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace Opposite DerivedGeometry
open ClassicalLanglands ClassicalLanglands.ProperComparison
open LanglandsStatement (MatrixRealisation)

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q)

include I in
/-- A holonomic complex vanishes on an open whose rational points have zero costalks. -/
theorem vanishesOn_of_isZero_costalk {Y : SmoothVariety k} (W : Y.obj.left.Opens) (K : Hol.{w} Y)
    (h : ∀ x : point ⟶ Y, pointImage x ∈ W → IsZero ((Q.holPull x).obj K)) :
    I.operations.vanishesOn Y W K :=
  isZero_of_isZero_pull Q fun x => by
    obtain ⟨e⟩ := Q.nonempty_holPullComp x (openInclusion Y W)
    exact (h _ (pointImage_comp_openInclusion x)).of_iso (e.app K)

omit [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
/-- In a cartesian square of schemes over a base the map above a smooth one is smooth. -/
theorem smooth_left_of_isPullback {A B C D : Over (Spec (CommRingCat.of k))} {a : A ⟶ B}
    {f : A ⟶ C} {g : B ⟶ D} {b : C ⟶ D} (h : IsPullback a f g b) (hb : Smooth b.left) :
    Smooth a.left :=
  MorphismProperty.of_isPullback (P := @Smooth.{u}) (h.map (Over.forget _)).flip hb

omit [IsAlgClosed k] in
/-- An invariant module, in degree zero, has one derived inverse image along the two smooth maps. -/
theorem nonempty_derivedInverseImage_iso_of_isInvariantAlong {X Z : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Z.hom] (a p : Z ⟶ X) [Smooth a.left] [Smooth p.left]
    {E : SheafOfModules.{u} (differentialOperatorSheaf X)} (hE : isQuasicoherentDModule X E)
    {A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (e : A ≅ (DerivedCategory.singleFunctor _ 0).obj E) (h : IsInvariantAlong a p E) :
    Nonempty ((derivedInverseImage a).obj A ≅ (derivedInverseImage p).obj A) := by
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := h
  obtain ⟨ea⟩ := nonempty_iso_of_isUniversal hφ (isUniversal_transferUnit a hE)
  obtain ⟨ep⟩ := nonempty_iso_of_isUniversal hψ (isUniversal_transferUnit p hE)
  obtain ⟨u⟩ := nonempty_derivedInverseImage_single_iso a E
  obtain ⟨v⟩ := nonempty_derivedInverseImage_single_iso p E
  exact ⟨(derivedInverseImage a).mapIso e ≪≫ u ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (ea.symm ≪≫ ep) ≪≫ v.symm ≪≫
    (derivedInverseImage p).mapIso e.symm⟩

omit [IsAlgClosed k] in
/-- The direct image of a complex does not see how the smooth varieties are spelled. -/
theorem nonempty_push_iso_congr {X₁ X₂ Y₁ Y₂ : SmoothVariety k} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (hf : HEq f₁ f₂) {K₁ : Hol.{w} X₁} {K₂ : Hol.{w} X₂}
    (hK : HEq K₁ K₂) {C₁ : SheafOfModules.{u} (differentialOperatorSheaf Y₁.obj)}
    {C₂ : SheafOfModules.{u} (differentialOperatorSheaf Y₂.obj)} (hC : HEq C₁ C₂)
    (e : ((Q.holPush f₁).obj K₁).obj ≅ (DerivedCategory.singleFunctor _ 0).obj C₁) :
    Nonempty (((Q.holPush f₂).obj K₂).obj ≅ (DerivedCategory.singleFunctor _ 0).obj C₂) := by
  subst hX hY; cases hf; cases hK; cases hC
  exact ⟨e⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {M M' : ℕ} {S : Finset ((X →+ ℤ) × (X →+ ℤ))}
  {K : Hol.{w} (ambientPair ρ M M')}
include hG I

/-- **The support of the direct image of twisted pairs**: a module which is the direct image
vanishes off finitely many Schubert varieties, the same for all complexes of these levels. -/
theorem exists_finset_isZeroOn_push_pairSnd (hK : HasPairCostalks ρ P Q S K)
    {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient M' k))}
    (hC : isQuasicoherentDModule (ρ.latticeAmbient M' k) C)
    (e : ((Q.holPush (pairSnd ρ M M')).obj K).obj ≅ (DerivedCategory.singleFunctor _ 0).obj C) :
    ∃ T : Finset (X →+ ℤ), ∀ V : (ρ.latticeAmbient M' k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient M' k).left) (⋃ l ∈ T, ρ.schubertVariety P M' l) →
        IsZeroOn C V := by
  refine ⟨(finite_strata P hG ρ (M := M')).toFinset, fun V hV =>
    isZeroOn_of_iso_push I (pairSnd ρ M M') K hC e (vanishesOn_of_isZero_costalk I _ K fun x hx =>
      (hK x).resolve_right fun ⟨p, _, hpx, _⟩ => ?_)⟩
  obtain ⟨γ, hγ, he⟩ := exists_eq_loopClosedPoint_of_mem_pairPoints ρ P hpx
  obtain ⟨ν, _, hν, hbd, -, hmem, -, -⟩ := exists_stratum P hG ρ hγ
  refine Set.disjoint_left.1 hV hx (Set.mem_iUnion₂.2 ⟨ν, ?_, ?_⟩)
  · exact (finite_strata P hG ρ (M := M')).mem_toFinset.2 ⟨hν, hbd⟩
  · exact subset_closure ⟨γ, ⟨hγ, hmem⟩, he.symm⟩

/-- **The direct image of twisted pairs is a Satake module.** If a complex on pairs and its dual
have the costalks of twisted pairs and the complex is invariant along the diagonal action by the
jets, its direct image by the second projection is a module of the Satake category in degree
zero. -/
theorem exists_isSatakeModule_push_pairSnd (hS : ∀ p ∈ S, P.IsDominant p.1 ∧ P.IsDominant p.2)
    (hK : HasPairCostalks ρ P Q S K)
    (hK' : HasPairCostalks ρ P Q S ((Q.holDual _).obj (op K)))
    (α : ρ.latticeAmbient M k ⨯ familySource ρ (JetAlgebra k H (2 * M')) M' ⟶
      ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k)
    (hα : IsPullback α prod.snd prod.snd (ρ.ambientAction M'))
    (hinv : Nonempty ((derivedInverseImage α).obj K.obj ≅
      (derivedInverseImage (prod.map (𝟙 _)
        (ρ.ambientProjection M' (JetAlgebra k H (2 * M'))))).obj K.obj)) :
    ∃ C, ρ.IsSatakeModule P M' C ∧
      Nonempty (((Q.holPush (pairSnd ρ M M')).obj K).obj ≅
        (DerivedCategory.singleFunctor _ 0).obj C) := by
  obtain ⟨C, hC, ⟨e⟩⟩ := exists_iso_single_push_pairSnd P hG ρ hS hK hK'
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨d, hJ⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * M')
  let J := JetAlgebra k H (2 * M')
  have := JetAlgebra.smooth k H (2 * M')
  have hsep : smoothSeparated k (familySource ρ J M') := by
    have := ρ.isProper_latticeAmbient M' J
    exact ⟨ρ.smooth_latticeAmbient_jets M', inferInstanceAs (IsSeparated
      ((ρ.latticeAmbient M' J).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k J)))),
      inferInstanceAs (QuasiCompact
        ((ρ.latticeAmbient M' J).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k J))))⟩
  have ha : smoothSeparated k (ρ.latticeAmbient M k) := (ambientVariety ρ M).property
  have hb : smoothSeparated k (ρ.latticeAmbient M' k) := (ambientVariety ρ M').property
  obtain ⟨e'⟩ := nonempty_push_iso_congr (Q := Q) (X₁ := ambientPair ρ M M')
    (Y₁ := ambientVariety ρ M') (f₁ := pairSnd ρ M M') (K₁ := K) (C₁ := C)
    (X₂ := ⟨_, smoothSeparated_prod ha hb⟩) (Y₂ := ⟨_, hb⟩) rfl rfl
    (f₂ := ObjectProperty.homMk prod.snd)
    HEq.rfl (K₂ := K) HEq.rfl (C₂ := C) HEq.rfl e
  exact ⟨C, ⟨hC, exists_finset_isZeroOn_push_pairSnd I P hG ρ hK hC.1.1 e,
    isInvariantAlong_familyAction_of_push ρ M M' J I hJ ha
      hb hsep (fun j => ρ.jetMatrix j M')
      (fun j => ρ.jetMatrix_rightInverse j M') α hα K hinv hC.1.1 e'⟩, ⟨e⟩⟩

/-- The direct image of twisted pairs is a Satake module, for a complex on pairs that is a module
invariant along the diagonal action and the projection. -/
theorem exists_isSatakeModule_push_pairSnd_of_isInvariantAlong
    (hS : ∀ p ∈ S, P.IsDominant p.1 ∧ P.IsDominant p.2) (hK : HasPairCostalks ρ P Q S K)
    (hK' : HasPairCostalks ρ P Q S ((Q.holDual _).obj (op K)))
    (α : ρ.latticeAmbient M k ⨯ familySource ρ (JetAlgebra k H (2 * M')) M' ⟶
      ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k)
    (hα : IsPullback α prod.snd prod.snd (ρ.ambientAction M'))
    {E : SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient M k ⨯ ρ.latticeAmbient M' k))}
    (hE : IsHolonomicDModule E) (eE : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj E)
    (hinv : IsInvariantAlong α
      (prod.map (𝟙 _) (ρ.ambientProjection M' (JetAlgebra k H (2 * M')))) E) :
    ∃ C, ρ.IsSatakeModule P M' C ∧
      Nonempty (((Q.holPush (pairSnd ρ M M')).obj K).obj ≅
        (DerivedCategory.singleFunctor _ 0).obj C) := by
  have := hG.1
  let π := prod.map (𝟙 (ρ.latticeAmbient M k))
    (ρ.ambientProjection M' (JetAlgebra k H (2 * M')))
  have := smooth_ambientPair ρ M M'
  have := ρ.smooth_ambientAction M'
  have := ρ.smooth_ambientProjection M'
  have : Smooth α.left := smooth_left_of_isPullback hα inferInstance
  have : Smooth π.left := smooth_left_of_isPullback
    (isPullback_prod_map_id _ (ρ.ambientProjection M' (JetAlgebra k H (2 * M')))) inferInstance
  have : Smooth (ρ.latticeAmbient M k ⨯ familySource ρ (JetAlgebra k H (2 * M')) M').hom := by
    rw [← Over.w α]
    infer_instance
  exact exists_isSatakeModule_push_pairSnd I P hG ρ hS hK hK' α hα
    (nonempty_derivedInverseImage_iso_of_isInvariantAlong α π hE.1.1 eE hinv)

end LanglandsSatake

end
