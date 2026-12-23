import Canon.Lemmas.LanglandsSatake.Convolution.DeltaMoveLeft
import Canon.Lemmas.LanglandsSatake.TrivialReductive
import Canon.Lemmas.LanglandsStatement.TrivialGroup

/-!
# The twisted product of the delta module for the trivial group

For the trivial group the jets are a point and act trivially, so the twisted exterior product of
the delta module with a module `B` on the window of level `a` is the direct image of `B` along
`y ↦ (Λ₀, y)` to the pairs of windows of level `a + 1`.

## Main results

* `LanglandsSatake.nonempty_directImage_pushforward_iso`: direct images of closed images compose.
* `LanglandsSatake.jetMatrix_eq_one`: the jets of the trivial group act trivially.
* `LanglandsSatake.nonempty_trivialTwistedValue_iso`: the twisted product of the delta module.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open AlgebraicGeometry (JetAlgebra ArcGroup)

namespace LanglandsSatake

/-- The direct image of a closed image, along a map closed on it, is the closed image. -/
theorem nonempty_directImage_pushforward_iso {k : Type u} [Field k] [CharZero k]
    {X Z Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom]
    (g : X ⟶ Z) (p : Z ⟶ Y) [IsClosedImmersion g.left] [IsClosedImmersion (g ≫ p).left]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    Nonempty ((directImage p).obj ((singleFunctor _ 0).obj ((pushforwardDModule g).obj M)) ≅
      (singleFunctor _ 0).obj ((pushforwardDModule (g ≫ p)).obj M)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  obtain ⟨eg⟩ := nonempty_directImage_single_iso g
  obtain ⟨eh⟩ := nonempty_directImage_single_iso (g ≫ p)
  obtain ⟨cc⟩ := nonempty_directImage_comp_iso g p
  have a : (directImage p).obj ((directImage g).obj ((singleFunctor _ 0).obj M)) ≅
      (directImage (g ≫ p)).obj ((singleFunctor _ 0).obj M) :=
    cc.app ⟨_, ⟨0, inferInstanceAs (((singleFunctor _ 0).obj M).IsLE 0)⟩⟩
  exact ⟨(directImage p).mapIso (eg.app M).symm ≪≫ a ≪≫ eh.app M⟩

/-- A square of closed maps with an isomorphism on one side turns a closed image into one. -/
theorem nonempty_homology_push_square_iso {k : Type u} [Field k] [CharZero k]
    {X Z Y W : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom]
    [Smooth W.hom] (m : X ⟶ Z) (p : Z ⟶ Y) (s : X ⟶ W) (g : W ⟶ Y) [IsIso s]
    [IsClosedImmersion m.left] [IsClosedImmersion g.left] (h : m ≫ p = s ≫ g)
    {B : SheafOfModules.{u} (differentialOperatorSheaf W)}
    {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (e : E ≅ (pushforwardDModule m).obj ((modulePullback s).obj B)) {n : ℤ} (hn : n = 0)
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    Nonempty ((homologyFunctor _ n).obj ((directImage p).obj ((singleFunctor _ 0).obj E)) ≅
      (pushforwardDModule g).obj B) := by
  have : IsIso s.left := inferInstanceAs (IsIso ((Over.forget _).map s))
  have hs : IsClosedImmersion s.left := inferInstance
  have hsg : IsClosedImmersion (s ≫ g).left :=
    @IsClosedImmersion.comp _ _ _ s.left g.left hs ‹_›
  have : IsClosedImmersion (m ≫ p).left := h ▸ hsg
  subst hn
  obtain ⟨d⟩ := nonempty_directImage_pushforward_iso m p ((modulePullback s).obj B)
  obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso s g
  obtain ⟨q⟩ := nonempty_pushforward_pullback_iso s B
  exact ⟨(homologyFunctor _ 0).mapIso ((directImage p).mapIso ((singleFunctor _ 0).mapIso e) ≪≫ d)
    ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app _ ≪≫
    eqToIso (congrArg (fun f => (pushforwardDModule f).obj ((modulePullback s).obj B)) h) ≪≫
    (c.app _).symm ≪≫ (pushforwardDModule g).mapIso q⟩

variable {k : Type u} [Field k] (ρ : MatrixRealisation k k)

/-- The coordinates of the jets of the trivial group are constants. -/
theorem coordinate_eq_algebraMap {m n : ℕ} (hn : n < m) (c : k) :
    JetAlgebra.coordinate (k := k) (m := m) c n =
      algebraMap k _ (if n = 0 then c else 0) := by
  have h : (c : k) = c • (1 : k) := (mul_one c).symm
  conv_lhs => rw [h]
  rw [JetAlgebra.coordinate_smul, JetAlgebra.coordinate_one hn]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The jets of the trivial group act by identity matrices. -/
theorem jetMatrix_eq_one (j : Fin ρ.count) (a : ℕ) : ρ.jetMatrix j a = 1 := by
  classical
  ext ⟨b, s'⟩ ⟨c, s⟩
  simp only [MatrixRealisation.jetMatrix, Matrix.of_apply, Matrix.one_apply]
  have := s.2
  have hc : ρ.coeff j c b = if c = b then 1 else 0 := by
    have h := (ρ.isComatrix j).2 c b
    rwa [CommSemiring.counit_apply] at h
  split_ifs with hle heq heq
  · obtain ⟨rfl, rfl⟩ : b = c ∧ s' = s := by simpa using heq
    rw [coordinate_eq_algebraMap (by omega), if_pos (Nat.sub_self _), hc, if_pos rfl, map_one]
  · rw [coordinate_eq_algebraMap (by omega)]
    split_ifs with h0
    · rw [hc, if_neg, map_zero]
      rintro rfl
      exact heq (by rw [show s' = s from Fin.ext (by rw [Fin.le_def] at hle; omega)])
    · rw [map_zero]
  · obtain ⟨rfl, rfl⟩ : b = c ∧ s' = s := by simpa using heq
    exact absurd le_rfl hle
  · rfl

/-- The action of the jets of the trivial group is the projection. -/
theorem ambientAction_eq_projection (a : ℕ) :
    ρ.ambientAction a = ρ.ambientProjection a (JetAlgebra k k (2 * a)) := by
  simp only [MatrixRealisation.ambientAction, MatrixRealisation.ambientProjection,
    jetMatrix_eq_one]
  rfl

/-- The jets of the trivial group are a point. -/
theorem isIso_affineJetScheme_hom (m : ℕ) : IsIso (affineJetScheme k k m).hom := by
  have hs : Function.Surjective (algebraMap k (JetAlgebra k k m)) := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨c, rfl⟩
    | add p q hp hq =>
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hp, hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨c, n, hn⟩ := i
      refine ⟨a * if n = 0 then c else 0, ?_⟩
      rw [map_mul, map_mul, ha, ← coordinate_eq_algebraMap hn, JetAlgebra.coordinate, jetSymbol,
        dif_pos hn]
  have : Nontrivial (JetAlgebra k k m) :=
    (ArcGroup.jetPoint (1 : ArcGroup k k k) m).toRingHom.domain_nontrivial
  have : IsIso (CommRingCat.ofHom (algebraMap k (JetAlgebra k k m))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨(algebraMap k _).injective, hs⟩
  exact inferInstanceAs (IsIso (Spec.map _))

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod
  smooth_rationalPoint

/-- The window of level `a` as the pairs `(Λ₀, y)` of windows of level `a + 1`. -/
abbrev trivialPairMap (a : ℕ) :
    ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (a + 1) k ⨯ ρ.latticeAmbient (a + 1) k :=
  prod.lift (originMap ρ _ (a + 1)) (ρ.ambientInclusion a k)

/-- The pairs `(Λ₀, y)` are a closed subvariety. -/
theorem isClosedImmersion_trivialPairMap (a : ℕ) :
    IsClosedImmersion (trivialPairMap ρ a).left := by
  have := ρ.isClosedImmersion_ambientInclusion a k
  let s : ρ.latticeAmbient (a + 1) k ⨯ ρ.latticeAmbient (a + 1) k ⟶ _ := prod.snd
  have hcomp : IsClosedImmersion (trivialPairMap ρ a ≫ s).left := by
    rwa [show trivialPairMap ρ a ≫ s = ρ.ambientInclusion a k from prod.lift_snd _ _]
  have : IsSeparated s.left := by
    have := isProper_ambientPair ρ (a + 1) (a + 1)
    have : IsSeparated (s.left ≫ (ρ.latticeAmbient (a + 1) k).hom) := by
      rw [Over.w]; infer_instance
    exact IsSeparated.of_comp s.left (ρ.latticeAmbient (a + 1) k).hom
  have : IsClosedImmersion ((trivialPairMap ρ a).left ≫ s.left) := hcomp
  exact IsClosedImmersion.of_comp (trivialPairMap ρ a).left s.left

variable [CharZero k] [IsAlgClosed k]

/-- The lift of the delta module times a module is the direct image from the jets. -/
theorem nonempty_jetsProduct_iso (a : ℕ)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B) [Smooth (affineJetScheme k k (2 * a)).hom]
    [IsClosedImmersion (prod.map (jetEmbedding ρ a 1) (𝟙 (ρ.latticeAmbient a k))).left] :
    haveI := smooth_graphAmbient ρ a (a + 1)
    Nonempty (((externalProduct _ _).obj ((graphLift ρ a (a + 1)).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) (a + 1) 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj))).obj B ≅
      (pushforwardDModule (prod.map (jetEmbedding ρ a 1) (𝟙 (ρ.latticeAmbient a k)))).obj
        ((modulePullback (prod.snd : affineJetScheme k k (2 * a) ⨯ ρ.latticeAmbient a k ⟶ _)).obj
          B)) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := Q)
  have := smooth_graphAmbient ρ a (a + 1)
  let J₀ : SmoothVariety k := ⟨affineJetScheme k k (2 * a), ‹_›,
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let i : J₀ ⟶ graphVariety ρ a (a + 1) := ObjectProperty.homMk (jetEmbedding ρ a 1)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_jetEmbedding ρ a 1
  obtain ⟨eD⟩ :=
    nonempty_graphLift_delta_iso (isReductive_field k) (TrivialGroup.borelTorus k) ρ a 1
  obtain ⟨eB⟩ := nonempty_externalProduct_pushforward_iso I i (Y := ambientVariety ρ a)
    (isHolonomicDModule_structureModule (X := J₀.obj)) hB
  let eU : ((externalProduct (affineJetScheme k k (2 * a)) (ρ.latticeAmbient a k)).obj
      (structureModule (affineJetScheme k k (2 * a)))).obj B ≅
      (modulePullback (prod.snd : _ ⨯ ρ.latticeAmbient a k ⟶ _)).obj B :=
    (tensorModules _).mapIso (Iso.prod (transferPullbackEvalIso _) (Iso.refl _)) ≪≫
      (tensorFunctorLeftUnit.app _).symm
  exact ⟨((externalProduct _ _).mapIso eD).app _ ≪≫ eB ≪≫
    (pushforwardDModule _).mapIso eU⟩

/-- **The twisted product of the delta module for the trivial group.** -/
theorem nonempty_trivialTwistedValue_iso (a : ℕ)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B) :
    letI := HasDerivedCategory.standard (SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ a (a + 1) ⨯ ρ.latticeAmbient a k)))
    letI := HasDerivedCategory.standard (SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient (a + 1) k ⨯ ρ.latticeAmbient (a + 1) k)))
    Nonempty ((homologyFunctor _ (-(jetsDimension k k (2 * a) : ℤ))).obj
        ((directImage (graphPair ρ a (a + 1))).obj ((singleFunctor _ 0).obj
          (((externalProduct _ _).obj ((graphLift ρ a (a + 1)).obj
            ((pushforwardDModule (ρ.loopPoint (K := k) (a + 1) 1)).obj
              (DModule.structureSheaf
                (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj))).obj B))) ≅
      (pushforwardDModule (trivialPairMap ρ a)).obj B) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have hG : HopfAlgebra.IsReductive k k := isReductive_field k
  have : ConnectedSpace (PrimeSpectrum k) := inferInstance
  have := smoothOfRelativeDimension_jets hG (2 * a)
  let J := affineJetScheme k k (2 * a)
  let T := ρ.latticeAmbient a k
  have : Smooth J.hom :=
    SmoothOfRelativeDimension.smooth (jetsDimension k k (2 * a)) _
  have hd : -(jetsDimension k k (2 * a) : ℤ) = 0 := by
    have : Module.finrank k Ω[k⁄k] = 0 := Module.finrank_zero_of_subsingleton
    simp [jetsDimension, this]
  have := isIso_affineJetScheme_hom (k := k) (2 * a)
  have := smooth_graphAmbient ρ a (a + 1)
  -- the geometry
  let s : J ⨯ T ⟶ T := prod.snd
  have : IsIso s :=
    ⟨prod.lift (Over.homMk (T.hom ≫ inv J.hom) (by simp)) (𝟙 T),
      prod.hom_ext (Over.OverMorphism.ext ((cancel_mono J.hom).1 (by rw [Over.w, Over.w])))
        (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]),
      prod.lift_snd _ _⟩
  have : IsIso s.left := isIso_over_left s
  let m : J ⨯ T ⟶ graphAmbient ρ a (a + 1) ⨯ T := prod.map (jetEmbedding ρ a 1) (𝟙 T)
  have hm : IsClosedImmersion m.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_prod_map_left (jetEmbedding ρ a 1) _ |>.map (Over.forget _))
      (isClosedImmersion_jetEmbedding ρ a 1)
  let Φ : _ ⟶ T ⨯ J := prod.lift (ρ.ambientProjection a (JetAlgebra k k (2 * a)))
    (jetParameter ρ a)
  have : IsIso Φ := isIso_familySource_lift ρ (JetAlgebra k k (2 * a)) a
  let t : J ⨯ T ⟶ T ⨯ J := prod.lift prod.snd prod.fst
  have hp : (t ≫ inv Φ) ≫ ρ.ambientProjection a (JetAlgebra k k (2 * a)) = s := by
    rw [Category.assoc, show inv Φ ≫ ρ.ambientProjection a _ = prod.fst from
      (IsIso.inv_comp_eq Φ).2 (prod.lift_fst _ _).symm]
    exact prod.lift_fst _ _
  have hq : (t ≫ inv Φ) ≫ jetParameter ρ a = prod.fst := by
    rw [Category.assoc, show inv Φ ≫ jetParameter ρ a = prod.snd from
      (IsIso.inv_comp_eq Φ).2 (prod.lift_snd _ _).symm]
    exact prod.lift_snd _ _
  have hact : m ≫ graphAct ρ a (a + 1) = s ≫ ρ.ambientInclusion a k := by
    have h0 := lift_jetEmbedding_act ρ a
    rw [ambientAction_eq_projection] at h0
    have e : prod.lift (((t ≫ inv Φ) ≫ jetParameter ρ a) ≫ jetEmbedding ρ a 1)
        ((t ≫ inv Φ) ≫ ρ.ambientProjection a (JetAlgebra k k (2 * a))) ≫ graphAct ρ a (a + 1) =
          ((t ≫ inv Φ) ≫ ρ.ambientProjection a (JetAlgebra k k (2 * a))) ≫
            ρ.ambientInclusion a k :=
      (congrArg (· ≫ graphAct ρ a (a + 1))
          ((congrArg (prod.lift · _) (Category.assoc _ _ _)).trans (prod.comp_lift _ _ _).symm)).trans
        (((Category.assoc _ _ _).trans (congrArg ((t ≫ inv Φ) ≫ ·) h0)).trans
          (Category.assoc _ _ _).symm)
    rw [hq, hp] at e
    refine Eq.trans ?_ e
    refine congrArg (· ≫ _) (prod.hom_ext ?_ ?_)
    · rw [prod.map_fst, prod.lift_fst]
    · rw [prod.map_snd, prod.lift_snd, Category.comp_id]
  have hlat : m ≫ prod.fst ≫ graphLattice ρ a (a + 1) = s ≫ originMap ρ T (a + 1) := by
    rw [prod.map_fst_assoc, jetEmbedding_graphLattice ρ a 1 hG (TrivialGroup.borelTorus k)]
    simp only [originMap, ← Category.assoc]
    refine congrArg (· ≫ _) (Over.OverMorphism.ext ?_)
    simp only [Over.comp_left, Over.homMk_left]
    rw [Over.w, Over.w]
  let g := trivialPairMap ρ a
  have : IsClosedImmersion g.left := isClosedImmersion_trivialPairMap ρ a
  have hpair : m ≫ graphPair ρ a (a + 1) = s ≫ g :=
    prod.hom_ext (by simpa [graphPair, g, prod.lift_fst] using hlat)
      (by simpa [graphPair, g, prod.lift_snd] using hact)
  -- the product as a direct image
  obtain ⟨E⟩ := nonempty_jetsProduct_iso ρ a hB
  exact nonempty_homology_push_square_iso _ _ s g hpair E hd

end LanglandsSatake

end
