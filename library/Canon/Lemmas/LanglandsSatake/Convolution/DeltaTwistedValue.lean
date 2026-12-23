import Canon.Lemmas.LanglandsSatake.Convolution.DeltaMoveRight
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDeltaJets
import Canon.Lemmas.LanglandsSatake.Convolution.LowestTwoStep
import Canon.Lemmas.LanglandsSatake.DirectImageComposition
import Canon.Lemmas.LanglandsSatake.DirectImageSmoothLowest
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AssociativityComparisons
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.LanglandsSatake.Graph.LoopValues

/-!
# The twisted product of two delta modules

The lift of the delta module times the delta module lives on the jets, which the pairing of graphs
contracts to the pair of base points. So the cohomology of its direct image in degree minus the
dimension of the jets is the non-zero module of functions of the jets horizontal over the point,
pushed forward to the pair.

## Main results

* `LanglandsSatake.not_isZero_homology_directImage_structureModule`
* `LanglandsSatake.exists_lowest_directImage_push_iso`: a direct image contracting to a point.
* `LanglandsSatake.jetsBaseSection_graphPair`: the jets go to the pair of base points.
* `LanglandsSatake.nonempty_deltaExternal_iso`: the lift of delta times delta.
* `LanglandsSatake.nonempty_deltaTwistedValue_iso`
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open AlgebraicGeometry (JetAlgebra ArcGroup LoopGroup)

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod
  smooth_rationalPoint zariskiTopologyPoints

/-- Along a map smooth of relative dimension `d` from a non-empty source the functions have
non-zero direct image in degree `-d`. -/
theorem not_isZero_homology_directImage_structureModule {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom]
    (h : 𝟙 (structureModule X) ≠ 0) (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    ¬ IsZero ((homologyFunctor _ (-(d : ℤ))).obj
      ((directImage f).obj ((singleFunctor _ 0).obj (structureModule X)))) := by
  intro hz
  obtain ⟨e⟩ := nonempty_lowest_directImage_iso f d
  let adj := (transferBimodule f).sheafTensorAdjunction
  have hz' : IsZero ((transferBimodule f).sheafHom.obj (structureModule X)) :=
    hz.of_iso (e.app (structureModule X)).symm
  have h0 : (transferPullbackEvalIso f).hom = 0 :=
    (adj.homEquiv _ _).injective (hz'.eq_of_tgt _ _)
  exact h (by rw [← (transferPullbackEvalIso f).inv_hom_id, h0, comp_zero])

/-- **A direct image which contracts to a closed point.** If `m ≫ π = c ≫ g` with `m`, `g` closed
and `c` smooth of relative dimension `d`, the direct image of `m_* O` by `π` has in degree `-d`
the image by `g` of that of `O` by `c`, which is not zero. -/
theorem exists_lowest_directImage_push_iso {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {J T S Y : SmoothVariety k} (m : J ⟶ S) (π : S ⟶ Y) (c : J ⟶ T) (g : T ⟶ Y)
    [IsClosedImmersion (toSchemeHom m)] [IsClosedImmersion (toSchemeHom g)]
    (h : m ≫ π = c ≫ g) (d : ℕ) (hc : SmoothOfRelativeDimension d c.hom.left)
    (hne : 𝟙 (structureModule J.obj) ≠ 0) :
    haveI := J.property.1
    haveI := T.property.1
    haveI := S.property.1
    haveI := Y.property.1
    letI := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf S.obj))
    letI := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))
    ∃ M, ¬ IsZero M ∧ Nonempty ((homologyFunctor _ (-(d : ℤ))).obj ((directImage π.hom).obj
      ((singleFunctor _ 0).obj ((pushforwardDModule m.hom).obj (structureModule J.obj)))) ≅
        (pushforwardDModule g.hom).obj M) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := Q)
  have := J.property.1
  have := T.property.1
  have := S.property.1
  have := Y.property.1
  have : IsClosedImmersion m.hom.left := ‹IsClosedImmersion (toSchemeHom m)›
  have : IsClosedImmersion g.hom.left := ‹IsClosedImmersion (toSchemeHom g)›
  obtain ⟨e₁⟩ := nonempty_directImage_singleObj_iso m.hom (structureModule J.obj)
  obtain ⟨e₂⟩ := nonempty_directImage_comp_iso m.hom π.hom
  let Φ := (Functor.const (Discrete PUnit.{1})).obj (structureModule J.obj)
  obtain ⟨e₃⟩ := nonempty_lowest_push_comp_iso I c g Φ
    (fun _ => isHolonomicDModule_structureModule) (-(d : ℤ))
    (fun _ => isGE_directImage_single c.hom d _) fun _ n _ => by
      obtain ⟨z⟩ := nonempty_directImage_singleObj_iso g.hom ((homologyFunctor _ n).obj
        ((directImage c.hom).obj ((singleFunctor _ 0).obj (structureModule J.obj))))
      exact TStructure.t.isGE_of_iso z.symm 0
  let M := (homologyFunctor _ (-(d : ℤ))).obj
    ((directImage c.hom).obj ((singleFunctor _ 0).obj (structureModule J.obj)))
  obtain ⟨e₄⟩ := nonempty_directImage_singleObj_iso g.hom M
  refine ⟨M, not_isZero_homology_directImage_structureModule hne c.hom d, ⟨?_⟩⟩
  exact (homologyFunctor _ _).mapIso ((directImage _).mapIso e₁.symm ≪≫
      e₂.app ⟨(singleFunctor _ 0).obj (structureModule J.obj), ⟨0, inferInstance⟩⟩ ≪≫
      eqToIso (congrArg (fun f => (directImage f).obj
        ((singleFunctor _ 0).obj (structureModule J.obj))) (congrArg (·.hom) h))) ≪≫
    (e₃.app ⟨⟨⟩⟩).symm ≪≫ (homologyFunctor _ 0).mapIso e₄ ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (a : ℕ)
  [IsIso (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom]

/-- The jets of order `2a` beside the base point of the window of level `a`. -/
abbrev jetsBaseSection : affineJetScheme k H (2 * a) ⟶
    graphAmbient ρ a (a + 1) ⨯ ρ.latticeAmbient a k :=
  baseSection (ρ.loopPoint (K := k) a 1) ≫
    prod.map (jetEmbedding ρ a 1) (𝟙 (ρ.latticeAmbient a k))

include hG P in
/-- The jets go to the pair of base points. -/
theorem jetsBaseSection_graphPair :
    jetsBaseSection ρ a ≫ graphPair ρ a (a + 1) =
      toBaseHom ≫ prod.lift (ρ.loopPoint (K := k) (a + 1) 1) (ρ.loopPoint (a + 1) 1) := by
  have : Algebra.Smooth k H := hG.1
  have hb : (toBaseHom : affineJetScheme k H (2 * a) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) =
      Over.homMk (affineJetScheme k H (2 * a)).hom (by simp) :=
    Over.OverMorphism.ext ((cancel_mono
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom).1
        ((Over.w _).trans (Over.w _).symm))
  refine prod.hom_ext ?_ ?_
  · simp only [jetsBaseSection, graphPair, Category.assoc, prod.lift_fst, prod.lift_fst_assoc,
      prod.map_fst_assoc, Category.id_comp]
    rw [jetEmbedding_graphLattice ρ a 1 hG P, hb]
    rfl
  · simp only [jetsBaseSection, graphPair, Category.assoc, prod.lift_snd, prod.lift_map_assoc,
      Category.id_comp, Category.comp_id]
    have hdim := smoothOfRelativeDimension_jets hG (2 * a)
    have : Smooth (affineJetScheme k H (2 * a)).hom :=
      SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * a)) _
    have := isReduced_of_smooth (affineJetScheme k H (2 * a)).hom
    have := ρ.isProper_latticeAmbient (a + 1) k
    have : LocallyOfFiniteType (((prod.lift (jetEmbedding ρ a 1)
        (toBaseHom ≫ ρ.loopPoint (K := k) a 1)) ≫ graphAct ρ a (a + 1)).left ≫
        (ρ.latticeAmbient (a + 1) k).hom) := by rw [Over.w]; infer_instance
    refine Over.OverMorphism.ext (ext_of_apply_eq (ρ.latticeAmbient (a + 1) k).hom Set.univ
      isClosed_univ.isLocallyClosed dense_univ (fun x _ hx => ?_) ?_)
    · have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k
          (JetAlgebra k H (2 * a))))) :=
        inferInstanceAs (LocallyOfFiniteType (affineJetScheme k H (2 * a)).hom)
      obtain ⟨η, rfl⟩ := exists_arcJetPoint_eq hx
      have hη := isBounded_toLoopGroup_level ρ 1 η
      have h0 : arcJetPoint η (2 * a) ≫ toBaseHom =
          𝟙 (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) :=
        Over.OverMorphism.ext ((cancel_mono
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom).1
            ((Over.w _).trans (Over.w _).symm))
      have h1 : arcJetPoint η (2 * a) ≫ prod.lift (jetEmbedding ρ a 1)
          (toBaseHom ≫ ρ.loopPoint (K := k) a 1) ≫ graphAct ρ a (a + 1) =
          ρ.loopPoint (a + 1) (ArcGroup.toLoopGroup k H k η) := by
        rw [← Category.assoc, prod.comp_lift, arcJetPoint_jetEmbedding ρ a 1 η hη,
          reassoc_of% h0, graphPoint_loopPoint_graphAct ρ hη (isBounded_one ρ a), mul_one]
      refine (congrArg (fun f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
        ρ.latticeAmbient (a + 1) k => f.left (IsLocalRing.closedPoint k)) h1).trans ?_
      have h2 : arcJetPoint η (2 * a) ≫ toBaseHom ≫ ρ.loopPoint (K := k) (a + 1) 1 =
          ρ.loopPoint (a + 1) 1 := by rw [reassoc_of% h0]
      refine Eq.trans ?_ (congrArg (fun f : Over.mk (Spec.map (CommRingCat.ofHom
        (algebraMap k k))) ⟶ ρ.latticeAmbient (a + 1) k =>
          f.left (IsLocalRing.closedPoint k)) h2).symm
      exact (ρ.loopClosedPoint_eq_iff_class hG P (isBounded_toLoopGroup_level ρ (a + 1) η)
        (isBounded_one ρ (a + 1))).2
          (loopQuotientPoint_ground_eq_iff.2 ⟨η⁻¹, by rw [map_inv, mul_one]⟩)
    · rw [Over.w, Over.w]

omit [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  [IsIso (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom] in
/-- The pair of base points is closed. -/
theorem isClosedImmersion_basePointPair (n : ℕ) :
    IsClosedImmersion (prod.lift (ρ.loopPoint (K := k) n 1) (ρ.loopPoint n 1)).left := by
  let pr : ρ.latticeAmbient n k ⨯ ρ.latticeAmbient n k ⟶ _ := prod.fst
  have : IsClosedImmersion ((prod.lift (ρ.loopPoint (K := k) n 1) (ρ.loopPoint n 1)).left ≫
      pr.left) := by
    rw [← Over.comp_left, prod.lift_fst]
    exact isClosedImmersion_loopPoint_one ρ n
  have : IsSeparated pr.left := by
    have := isProper_ambientPair ρ n n
    have : IsSeparated (pr.left ≫ (ρ.latticeAmbient n k).hom) := by rw [Over.w]; infer_instance
    exact IsSeparated.of_comp pr.left (ρ.latticeAmbient n k).hom
  exact IsClosedImmersion.of_comp _ pr.left

include hG P in
/-- The lift of delta times delta is the image of the functions of the jets. -/
theorem nonempty_deltaExternal_iso [Smooth (affineJetScheme k H (2 * a)).hom] :
    haveI := smooth_graphAmbient ρ a (a + 1)
    IsClosedImmersion (jetsBaseSection ρ a).left ∧
    Nonempty (((externalProduct _ _).obj ((graphLift ρ a (a + 1)).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) (a + 1) 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj))).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) a 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) ≅
      (pushforwardDModule (jetsBaseSection ρ a)).obj
        (structureModule (affineJetScheme k H (2 * a)))) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := Q)
  have := smooth_graphAmbient ρ a (a + 1)
  let R := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  let T : SmoothVariety k := ⟨R, smoothSeparated_baseOver k⟩
  let J : SmoothVariety k := ⟨affineJetScheme k H (2 * a), ‹_›,
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let B := ambientVariety ρ a
  let i : J ⟶ graphVariety ρ a (a + 1) := ObjectProperty.homMk (jetEmbedding ρ a 1)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_jetEmbedding ρ a 1
  let e : R ⟶ ρ.latticeAmbient a k := ρ.loopPoint (K := k) a 1
  have : IsClosedImmersion e.left := isClosedImmersion_loopPoint_one ρ a
  let eV : T ⟶ B := ObjectProperty.homMk e
  have : IsClosedImmersion (toSchemeHom eV) := ‹IsClosedImmersion e.left›
  let s := baseSection (X := J.obj) e
  let mp := prodVarietyMap i B
  have : IsClosedImmersion mp.hom.left := isClosedImmersion_prodVarietyMap i B
  have : IsClosedImmersion s.left := isClosedImmersion_baseSection (X := J) eV
  have hm : IsClosedImmersion (jetsBaseSection ρ a).left :=
    inferInstanceAs (IsClosedImmersion (s.left ≫ mp.hom.left))
  have hδ : IsHolonomicDModule ((pushforwardDModule e).obj (structureModule R)) :=
    isHolonomicDModule_pushforward eV isHolonomicDModule_structureModule
  obtain ⟨eD⟩ := nonempty_graphLift_delta_iso hG P ρ a 1
  obtain ⟨eB⟩ := nonempty_externalProduct_pushforward_iso I i (Y := B)
    (isHolonomicDModule_structureModule (X := J.obj)) hδ
  obtain ⟨es⟩ := nonempty_externalProduct_basePoint_iso J.property B.property T.property e
  obtain ⟨ec⟩ := nonempty_pushforwardDModule_comp_iso s mp.hom
  exact ⟨hm, ⟨((externalProduct _ _).mapIso eD).app _ ≪≫ eB ≪≫
    (pushforwardDModule mp.hom).mapIso
      (es.app ⟨structureModule J.obj, isHolonomicDModule_structureModule⟩) ≪≫
    ec.app (structureModule J.obj)⟩⟩

include hG P in
/-- **The twisted product of two delta modules.** -/
theorem nonempty_deltaTwistedValue_iso :
    letI := HasDerivedCategory.standard (SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ a (a + 1) ⨯ ρ.latticeAmbient a k)))
    letI := HasDerivedCategory.standard (SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient (a + 1) k ⨯ ρ.latticeAmbient (a + 1) k)))
    ∃ M, ¬ IsZero M ∧ Nonempty ((homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))).obj
        ((directImage (graphPair ρ a (a + 1))).obj ((singleFunctor _ 0).obj
          (((externalProduct _ _).obj ((graphLift ρ a (a + 1)).obj
            ((pushforwardDModule (ρ.loopPoint (K := k) (a + 1) 1)).obj
              (DModule.structureSheaf
                (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj))).obj
            ((pushforwardDModule (ρ.loopPoint (K := k) a 1)).obj
              (DModule.structureSheaf
                (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)))) ≅
      (pushforwardDModule (prod.lift (ρ.loopPoint (K := k) (a + 1) 1)
        (ρ.loopPoint (a + 1) 1))).obj M) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k (JetAlgebra k H (2 * a)) := JetAlgebra.smooth k H (2 * a)
  let d := jetsDimension k H (2 * a)
  have hd : SmoothOfRelativeDimension d (affineJetScheme k H (2 * a)).hom :=
    smoothOfRelativeDimension_jets hG (2 * a)
  have : Smooth (affineJetScheme k H (2 * a)).hom := SmoothOfRelativeDimension.smooth d _
  let R := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  let T : SmoothVariety k := ⟨R, smoothSeparated_baseOver k⟩
  let J : SmoothVariety k := ⟨affineJetScheme k H (2 * a),
    smoothSeparated_baseOver (JetAlgebra k H (2 * a))⟩
  let B' := ambientVariety ρ (a + 1)
  let S := prodVariety (graphVariety ρ a (a + 1)) (ambientVariety ρ a)
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨hm, ⟨E⟩⟩ := nonempty_deltaExternal_iso ρ hG P a
  let g : T ⟶ prodVariety B' B' := ObjectProperty.homMk
    (prod.lift (ρ.loopPoint (K := k) (a + 1) 1) (ρ.loopPoint (a + 1) 1))
  have : IsClosedImmersion (toSchemeHom g) := isClosedImmersion_basePointPair ρ (a + 1)
  let c : J ⟶ T := ObjectProperty.homMk toBaseHom
  have hc : SmoothOfRelativeDimension d c.hom.left := by
    have : IsIso R.hom := ‹_›
    have := smoothOfRelativeDimension_isStableUnderBaseChange d
    have hq : IsPullback c.hom.left (𝟙 _) R.hom (affineJetScheme k H (2 * a)).hom :=
      IsPullback.of_vert_isIso ⟨(Over.w c.hom).trans (Category.id_comp _).symm⟩
    exact MorphismProperty.of_isPullback hq.flip hd
  let m : J ⟶ S := ObjectProperty.homMk (jetsBaseSection ρ a)
  have : IsClosedImmersion (toSchemeHom m) := hm
  let π : S ⟶ prodVariety B' B' := ObjectProperty.homMk (graphPair ρ a (a + 1))
  obtain ⟨M, hM, ⟨q⟩⟩ := exists_lowest_directImage_push_iso m π c g
    (ObjectProperty.hom_ext _ (jetsBaseSection_graphPair ρ hG P a)) d hc
    (by
      have : Nonempty J.obj.left :=
        ⟨(arcJetPoint (1 : ArcGroup k H k) (2 * a)).left (IsLocalRing.closedPoint k)⟩
      exact fun h => structureModule_id_add_id_ne_zero J.obj (by rw [h, add_zero]))
  exact ⟨M, hM, ⟨(homologyFunctor _ _).mapIso
    ((directImage _).mapIso ((singleFunctor _ 0).mapIso E)) ≪≫ q⟩⟩

end LanglandsSatake

end
