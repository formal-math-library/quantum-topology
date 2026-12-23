import Canon.Lemmas.LanglandsSatake.Convolution.DeltaMoveLeft
import Canon.Lemmas.LanglandsSatake.Convolution.StepParts
import Canon.Lemmas.LanglandsSatake.Fibre.AmbientFundamentalClass
import Canon.Lemmas.LanglandsSatake.InvariantAlong.AmbientSubobjects

/-!
# The part of the step and its section at the unit

In the pairs of graphs of the windows `(c, c + 1)` and `(0, c)` those whose first graph has the
middle dimension form an open and closed part.  There the composition and the second projection
have one relative dimension each, which differ by the codimension of the inclusion of windows.
The unit of the jets gives a closed section: composed it is the inclusion, projected the identity,
and the product with the delta at this point is the direct image along it.

## Main definitions

* `LanglandsSatake.stepPart`, `LanglandsSatake.stepVariety`: the part.
* `LanglandsSatake.stepPoint`: the section at the unit.

## Main results

* `LanglandsSatake.smoothOfRelativeDimension_stepPart_graphComp`
* `LanglandsSatake.smoothOfRelativeDimension_stepPart_snd`
* `LanglandsSatake.nonempty_pointProduct_iso`
* `LanglandsSatake.exists_isFundamentalClass_stepCodimension`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement
open AlgebraicGeometry (ArcGroup JetAlgebra)

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (c : ℕ)

/-- The relative dimension of the composition on the part of the step. -/
def stepDimension : ℕ := ∑ j, ρ.size j * ρ.size j * (4 * c * c + 2 * c)

/-- The codimension of the inclusion of the windows of level `c`. -/
def stepCodimension : ℕ := ∑ j, ρ.size j * ρ.size j * (2 * c + 1)

theorem even_stepDimension : Even (stepDimension ρ c) :=
  ⟨∑ j, ρ.size j * ρ.size j * (2 * c * c + c), by
    rw [stepDimension, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring⟩

/-- The middle dimension is the sum of the relative dimension and the codimension. -/
theorem stepDimension_add_stepCodimension :
    stepDimension ρ c + stepCodimension ρ c =
      ∑ j, (ρ.size j * (2 * c + 1)) * (ρ.size j * (2 * c + 1)) := by
  rw [stepDimension, stepCodimension, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The codimension, in the slots. -/
theorem stepCodimension_eq :
    stepCodimension ρ c = ∑ j, ρ.size j * (Fintype.card (ρ.Slots j c) + ρ.size j) :=
  Finset.sum_congr rfl fun j _ => by
    simp only [Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
    ring

/-- The dimension of the jets is at most the relative dimension. -/
theorem jetsDimension_le_stepDimension : jetsDimension k H (2 * c) ≤ stepDimension ρ c := by
  refine (Nat.mul_le_mul_left _ (finrank_kaehlerDifferential_le ρ)).trans ?_
  rw [stepDimension, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm (2 * c)]
  refine Nat.mul_le_mul_left _ ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · exact le_add_left le_rfl

/-- The pairs whose first graph has the middle dimension. -/
def stepPart : (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c).left.Opens :=
  (prod.fst : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _).left ⁻¹ᵁ
    dimensionLocus (graphAmbient ρ c (c + 1)) (stepDimension ρ c + stepCodimension ρ c)

theorem isClosed_stepPart :
    IsClosed (stepPart ρ c : Set (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c).left) := by
  have := smooth_graphAmbient ρ c (c + 1)
  exact (Semipurity.isClosed_dimensionLocus _).preimage (Scheme.Hom.continuous _)

theorem stepPart_le_relativeDimensionPart_graphComp :
    stepPart ρ c ≤
      relativeDimensionPart (graphComp ρ 0 c (c + 1)) ((stepDimension ρ c : ℕ) : ℤ) := by
  intro x hx
  have e : stepDimension ρ c =
      ∑ j, ρ.size j * ρ.size j * (4 * c * c + 2 * 1 * (c - 0)) := by simp [stepDimension]
  rw [e]
  exact mem_relativeDimensionPart_of_middle ρ 0 c 1 c.zero_le
    (stepDimension_add_stepCodimension ρ c ▸ hx)

/-- The part lies in the locus of the classes of one codimension. -/
theorem stepPart_le_codimensionLocus :
    haveI := smooth_prod_hom (smooth_graphAmbient ρ c (c + 1)) (smooth_graphAmbient ρ 0 c)
    stepPart ρ c ≤ codimensionLocus (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
      (stepDimension ρ c - jetsDimension k H (2 * c)) := by
  have := smooth_prod_hom (smooth_graphAmbient ρ c (c + 1)) (smooth_graphAmbient ρ 0 c)
  rw [codimensionLocus_eq_relativeDimensionPart, ← Nat.cast_add,
    Nat.add_sub_cancel' (jetsDimension_le_stepDimension ρ c)]
  exact stepPart_le_relativeDimensionPart_graphComp ρ c

theorem stepPart_le_relativeDimensionPart_snd :
    stepPart ρ c ≤ relativeDimensionPart
      (prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _)
      ((stepDimension ρ c + stepCodimension ρ c : ℕ) : ℤ) := by
  intro x hx
  have := smooth_prod_hom (smooth_graphAmbient ρ c (c + 1)) (smooth_graphAmbient ρ 0 c)
  have := smooth_graphAmbient ρ 0 c
  obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := graphAmbient ρ 0 c)
    ((prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _).left x)
  rw [mem_relativeDimensionPart_iff _ (mem_dimensionLocus_prod hx hn) hn]
  push_cast
  ring

/-- A part inside a part of one relative dimension. -/
theorem smoothOfRelativeDimension_of_le_relativeDimensionPart {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] (f : X ⟶ Y) [Smooth f.left] {U : X.left.Opens} {D : ℕ}
    (h : U ≤ relativeDimensionPart f (D : ℤ)) :
    SmoothOfRelativeDimension D (U.ι ≫ f.left) := by
  have := smoothOfRelativeDimension_relativeDimensionPart f D
  have h0 := smoothOfRelativeDimension_comp (n := 0) (m := D) (X.left.homOfLE h)
    ((relativeDimensionPart f (D : ℤ)).ι ≫ f.left)
  rw [← Category.assoc, Scheme.homOfLE_ι, Nat.zero_add] at h0
  exact h0

theorem smoothOfRelativeDimension_stepPart_graphComp :
    SmoothOfRelativeDimension (stepDimension ρ c)
      ((stepPart ρ c).ι ≫ (graphComp ρ 0 c (c + 1)).left) := by
  have := smooth_prod_hom (smooth_graphAmbient ρ c (c + 1)) (smooth_graphAmbient ρ 0 c)
  have := smooth_graphComp ρ 0 c (c + 1)
  exact smoothOfRelativeDimension_of_le_relativeDimensionPart _
    (stepPart_le_relativeDimensionPart_graphComp ρ c)

theorem smoothOfRelativeDimension_stepPart_snd :
    SmoothOfRelativeDimension (stepDimension ρ c + stepCodimension ρ c)
      ((stepPart ρ c).ι ≫
        (prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _).left) := by
  have := smooth_prod_hom (smooth_graphAmbient ρ c (c + 1)) (smooth_graphAmbient ρ 0 c)
  have := smooth_graphAmbient ρ c (c + 1)
  have : Smooth (prod.snd : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _).left := by
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  exact smoothOfRelativeDimension_of_le_relativeDimensionPart _
    (stepPart_le_relativeDimensionPart_snd ρ c)

/-- The pairs of graphs of the windows `(c, c + 1)` and `(0, c)`, as a variety. -/
abbrev stepPairVariety : SmoothVariety k :=
  ⟨graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c,
    smoothSeparated_prod (smoothSeparated_graphAmbient ρ c (c + 1))
      (smoothSeparated_graphAmbient ρ 0 c)⟩

/-- The part of the step, as a variety. -/
abbrev stepVariety : SmoothVariety k := restrictOpen (stepPairVariety ρ c) (stepPart ρ c)

theorem range_jetsGraphPair_subset_stepPart :
    Set.range (jetsGraphPair ρ c).left ⊆
      (stepPart ρ c : Set (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c).left) := by
  rintro _ ⟨y, rfl⟩
  show (prod.fst : graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c ⟶ _).left
    ((jetsGraphPair ρ c).left y) ∈ dimensionLocus (graphAmbient ρ c (c + 1)) _
  rw [stepDimension_add_stepCodimension]
  refine Eq.subst (motive := fun z => z ∈ dimensionLocus _ _)
    (left_apply_congr (prod.map_fst (jetEmbedding ρ c 1) (𝟙 (graphAmbient ρ 0 c))) y).symm ?_
  exact mem_dimensionLocus_graphAmbient ρ c (c + 1) _ fun j =>
    mem_dimensionLocus_jetEmbedding ρ c 1 j _

/-- The unit of the jets. -/
def jetUnitPoint :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ affineJetScheme k H (2 * c) :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c)).toRingHom)) (by
      show Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * c)))) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
        (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c)).comp_algebraMap)

/-- The graph of the unit of the jets. -/
def stepBasePoint :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ graphAmbient ρ c (c + 1) :=
  jetUnitPoint c ≫ jetEmbedding ρ c 1

/-- The map to the point. -/
def pointMap (Y : Over (Spec (CommRingCat.of k))) :
    Y ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
  Over.homMk Y.hom (by
    show Y.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k)) = Y.hom
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact Category.comp_id _)

theorem point_hom_ext {Y : Over (Spec (CommRingCat.of k))}
    (f g : Y ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) : f = g := by
  have h : ∀ f : Y ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))), f.left = Y.hom :=
    fun f => by
      have := Over.w f
      simp only [Over.mk_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] at this
      exact (Category.comp_id _).symm.trans this
  exact Over.OverMorphism.ext ((h f).trans (h g).symm)

/-- **The section at the unit.** -/
def stepPoint : ρ.latticeAmbient c k ⟶ graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c :=
  ρ.jetSlice c (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c)) ≫
    jetsWindowMap ρ c ≫ jetsGraphPair ρ c

/-- At the unit the parameter is the unit. -/
theorem jetSlice_one_parameter :
    ρ.jetSlice c (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c)) ≫ jetParameter ρ c =
      pointMap _ ≫ jetUnitPoint c :=
  Over.OverMorphism.ext (ρ.ambientMap_hom c _ (fun _ => 1) fun _ => ⟨1, mul_one 1⟩)

theorem stepPoint_fst :
    stepPoint ρ c ≫ prod.fst = pointMap _ ≫ stepBasePoint ρ c := by
  rw [stepPoint, stepBasePoint, ← Category.assoc (pointMap _), ← jetSlice_one_parameter ρ c]
  simp only [Category.assoc, prod.map_fst, jetsWindowMap, prod.lift_fst_assoc]

theorem stepPoint_snd :
    haveI := isIso_graphLattice_zero ρ c
    stepPoint ρ c ≫ prod.snd = inv (graphLattice ρ 0 c) := by
  have := isIso_graphLattice_zero ρ c
  rw [stepPoint]
  simp only [Category.assoc, prod.map_snd, jetsWindowMap, Category.comp_id]
  rw [prod.lift_snd, ← Category.assoc]
  exact (congrArg (· ≫ _) (ρ.jetSlice_projection c _)).trans (Category.id_comp _)

theorem stepPoint_snd_lattice :
    stepPoint ρ c ≫ prod.snd ≫ graphLattice ρ 0 c = 𝟙 _ := by
  have := isIso_graphLattice_zero ρ c
  rw [← Category.assoc, stepPoint_snd, IsIso.inv_hom_id]

/-- The section composed is the inclusion of windows. -/
theorem stepPoint_graphComp_lattice :
    stepPoint ρ c ≫ graphComp ρ 0 c (c + 1) ≫ graphLattice ρ 0 (c + 1) =
      ρ.ambientInclusion c k := by
  rw [stepPoint, Category.assoc, jetsWindowMap_graphComp, ← Category.assoc,
    jetSlice_unitArc_action, Category.id_comp]

theorem stepPoint_graphComp :
    haveI := isIso_graphLattice_zero ρ (c + 1)
    stepPoint ρ c ≫ graphComp ρ 0 c (c + 1) =
      ρ.ambientInclusion c k ≫ inv (graphLattice ρ 0 (c + 1)) := by
  have := isIso_graphLattice_zero ρ (c + 1)
  rw [IsIso.eq_comp_inv, Category.assoc, stepPoint_graphComp_lattice]

theorem range_stepPoint_subset :
    Set.range (stepPoint ρ c).left ⊆
      (stepPart ρ c : Set (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c).left) := by
  rintro _ ⟨y, rfl⟩
  exact range_jetsGraphPair_subset_stepPart ρ c ⟨_, rfl⟩

theorem isClosedImmersion_stepPoint : IsClosedImmersion (stepPoint ρ c).left :=
  @IsClosedImmersion.comp _ _ _ _ _
    (ρ.isClosedImmersion_jetSlice c (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * c)))
    (isClosedImmersion_jetsWindowMap_pair ρ c)

/-- The section at the unit as a map of schemes into the part. -/
def stepPointLift : (ρ.latticeAmbient c k).left ⟶ (stepPart ρ c).toScheme :=
  IsOpenImmersion.lift (stepPart ρ c).ι (stepPoint ρ c).left
    ((range_stepPoint_subset ρ c).trans (stepPart ρ c).range_ι.ge)

theorem stepPointLift_ι : stepPointLift ρ c ≫ (stepPart ρ c).ι = (stepPoint ρ c).left :=
  IsOpenImmersion.lift_fac _ _ _

theorem stepPointLift_hom :
    stepPointLift ρ c ≫ (stepPart ρ c).ι ≫ (graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c).hom =
      (ρ.latticeAmbient c k).hom := by
  rw [← Category.assoc, stepPointLift_ι]
  exact Over.w _

/-- The section at the unit, into the part. -/
def stepSection : ambientVariety ρ c ⟶ stepVariety ρ c :=
  ObjectProperty.homMk (Over.homMk (stepPointLift ρ c) (stepPointLift_hom ρ c))

theorem stepSection_ι :
    (stepSection ρ c).hom ≫ (openInclusion (stepPairVariety ρ c) (stepPart ρ c)).hom =
      stepPoint ρ c :=
  Over.OverMorphism.ext (stepPointLift_ι ρ c)

theorem isClosedImmersion_stepSection : IsClosedImmersion (stepSection ρ c).hom.left := by
  have h : IsClosedImmersion (stepPointLift ρ c ≫ (stepPart ρ c).ι) :=
    (stepPointLift_ι ρ c).symm ▸ isClosedImmersion_stepPoint ρ c
  exact IsClosedImmersion.of_comp (stepPointLift ρ c) (stepPart ρ c).ι

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod
  smooth_graphAmbient SheafOfModules.hasExt smooth_rationalPoint

/-- The inclusion of windows has a fundamental class in the degree of the codimension. -/
theorem exists_isFundamentalClass_stepCodimension [CharZero k] [IsAlgClosed k]
    [PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion c k))]
    [PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion c k))] :
    ∃ γ : Abelian.Ext (structureModule (ρ.latticeAmbient (c + 1) k))
        ((pushforwardDModule (ρ.ambientInclusion c k)).obj
          (structureModule (ρ.latticeAmbient c k))) (stepCodimension ρ c),
      IsFundamentalClass γ := by
  have := ρ.isClosedImmersion_ambientInclusion c k
  exact exists_isFundamentalClass (ρ.ambientInclusion c k) (fun q => (stepCodimension_eq ρ c).symm ▸
    ρ.dimensionLocus_le_preimage_ambientInclusion c q)

/-- An isomorphism onto a direct image, along equations of the maps. -/
private theorem nonempty_iso_pushforward_congr [CharZero k]
    {V V' W W' : Over (Spec (CommRingCat.of k))}
    [Smooth V.hom] [Smooth V'.hom] [Smooth W.hom] [Smooth W'.hom]
    {f : V ⟶ W} {f' : V' ⟶ W'} {A : SheafOfModules.{u} (differentialOperatorSheaf W)}
    {A' : SheafOfModules.{u} (differentialOperatorSheaf W')}
    {M : SheafOfModules.{u} (differentialOperatorSheaf V)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf V')} (hV : V = V') (hW : W = W')
    (hf : HEq f f') (hA : HEq A A') (hM : HEq M M')
    (h : Nonempty (A ≅ (pushforwardDModule f).obj M)) :
    Nonempty (A' ≅ (pushforwardDModule f').obj M') := by
  subst hV hW
  cases hf
  cases hA
  cases hM
  exact h

/-- The external product on equal data. -/
private theorem heq_externalProduct {Y Y' Z Z' : Over (Spec (CommRingCat.of k))}
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf Y')}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Z')} (hY : Y = Y') (hZ : Z = Z')
    (hM : HEq M M') (hN : HEq N N') :
    HEq (((externalProduct Y Z).obj M).obj N) (((externalProduct Y' Z').obj M').obj N') := by
  subst hY hZ
  cases hM
  cases hN
  rfl

/-- The direct image on equal data. -/
private theorem heq_pushforwardDModule [CharZero k] {V V' W W' : Over (Spec (CommRingCat.of k))}
    [Smooth V.hom] [Smooth V'.hom] [Smooth W.hom] [Smooth W'.hom] {f : V ⟶ W} {f' : V' ⟶ W'}
    {M : SheafOfModules.{u} (differentialOperatorSheaf V)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf V')} (hV : V = V') (hW : W = W')
    (hf : HEq f f') (hM : HEq M M') :
    HEq ((pushforwardDModule f).obj M) ((pushforwardDModule f').obj M') := by
  subst hV hW
  cases hf
  cases hM
  rfl

/-- A closed immersion times a smooth variety, on the external product with a direct image. -/
private theorem nonempty_externalProduct_map_iso [IsAlgClosed k] [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {Q : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs Q)
    {T Y Z : Over (Spec (CommRingCat.of k))} (hT : smoothSeparated k T) (hY : smoothSeparated k Y)
    (hZ : smoothSeparated k Z) (i : T ⟶ Y) [IsClosedImmersion i.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} [Smooth T.hom] [Smooth Y.hom]
    [Smooth Z.hom] [Smooth (T ⨯ Z).hom] [Smooth (Y ⨯ Z).hom] (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) :
    Nonempty (((externalProduct Y Z).obj ((pushforwardDModule i).obj M)).obj N ≅
      (pushforwardDModule (prod.map i (𝟙 Z))).obj (((externalProduct T Z).obj M).obj N)) :=
  have : IsClosedImmersion (toSchemeHom (X := (⟨T, hT⟩ : SmoothVariety k))
      (Y := (⟨Y, hY⟩ : SmoothVariety k)) (ObjectProperty.homMk i)) := ‹IsClosedImmersion i.left›
  have h := nonempty_externalProduct_pushforward_iso I (X₀ := ⟨T, hT⟩) (X := ⟨Y, hY⟩)
    (Y := ⟨Z, hZ⟩) (ObjectProperty.homMk i) hM hN
  (fun hA hM => nonempty_iso_pushforward_congr rfl rfl HEq.rfl hA hM h)
    (heq_externalProduct (Y := (⟨Y, hY⟩ : SmoothVariety k).obj) (Y' := Y)
      (Z := (⟨Z, hZ⟩ : SmoothVariety k).obj) (Z' := Z) (N := N) (N' := N)
      (M := (pushforwardDModule (ObjectProperty.homMk i :
        (⟨T, hT⟩ : SmoothVariety k) ⟶ ⟨Y, hY⟩).hom).obj M)
      (M' := (pushforwardDModule i).obj M) rfl rfl
      (heq_pushforwardDModule (V := (⟨T, hT⟩ : SmoothVariety k).obj) (V' := T)
        (W := (⟨Y, hY⟩ : SmoothVariety k).obj) (W' := Y)
        (f := (ObjectProperty.homMk i : (⟨T, hT⟩ : SmoothVariety k) ⟶ ⟨Y, hY⟩).hom) (f' := i)
        rfl rfl HEq.rfl HEq.rfl) HEq.rfl)
    (heq_externalProduct rfl rfl HEq.rfl HEq.rfl)

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **The product with the delta at the unit is the direct image along the section.** -/
theorem nonempty_pointProduct_iso (hA : windowModules ρ P 0 c A) :
    Nonempty (((externalProduct _ _).obj ((pushforwardDModule (stepBasePoint ρ c)).obj
        (structureModule (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))))).obj
          ((graphLift ρ 0 c).obj A) ≅
      (pushforwardDModule (stepPoint ρ c)).obj A) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := Q)
  have := isIso_graphLattice_zero ρ c
  have := smooth_graphLattice ρ 0 c
  let T₀ : Over (Spec (CommRingCat.of k)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  let T : SmoothVariety k := ⟨T₀,
    smooth_rationalPoint, inferInstanceAs (IsSeparated (Spec.map _)),
    inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let i : T ⟶ graphVariety ρ c (c + 1) := ObjectProperty.homMk (stepBasePoint ρ c)
  have : IsClosedImmersion (toSchemeHom i) := by
    have : IsSeparated (graphAmbient ρ c (c + 1)).hom :=
      (smoothSeparated_graphAmbient ρ c (c + 1)).2.1
    have : IsClosedImmersion ((stepBasePoint ρ c).left ≫ (graphAmbient ρ c (c + 1)).hom) := by
      rw [Over.w]
      have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
        rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
        infer_instance
      exact inferInstanceAs (IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k))))
    exact IsClosedImmersion.of_comp (stepBasePoint ρ c).left (graphAmbient ρ c (c + 1)).hom
  let q₀ := graphLattice ρ 0 c
  let M := (modulePullback q₀).obj A
  have := smooth_prod_hom smooth_rationalPoint (smooth_graphAmbient ρ 0 c)
  have hM : IsHolonomicDModule M := isHolonomicDModule_transferPullback q₀ hA.1.1
  obtain ⟨l₀⟩ := nonempty_graphLift_zero_iso ρ c (fun B => IsZeroOn B
    ⟨(closure (ρ.loopClosedPoint c '' {g | ρ.IsBounded c g}))ᶜ, isClosed_closure.isOpen_compl⟩)
    fun _ h => h
  have : IsClosedImmersion (stepBasePoint ρ c).left := ‹IsClosedImmersion (toSchemeHom i)›
  obtain ⟨eB⟩ := nonempty_externalProduct_map_iso I (T := T₀)
    (Y := graphAmbient ρ c (c + 1)) (Z := graphAmbient ρ 0 c) T.property
    (smoothSeparated_graphAmbient ρ c (c + 1)) (smoothSeparated_graphAmbient ρ 0 c)
    (stepBasePoint ρ c)
    (isHolonomicDModule_structureModule (X := T₀)) hM
  have : Smooth (T₀ ⨯ graphAmbient ρ 0 c).hom :=
    smooth_prod_hom smooth_rationalPoint (smooth_graphAmbient ρ 0 c)
  let eU : ((externalProduct _ _).obj (structureModule T₀)).obj M ≅
      (modulePullback (prod.snd : T₀ ⨯ graphAmbient ρ 0 c ⟶ _)).obj M :=
    (tensorModules _).mapIso (Iso.prod (transferPullbackEvalIso _) (Iso.refl _)) ≪≫
      (tensorFunctorLeftUnit.app _).symm
  let N := (modulePullback (prod.snd : T₀ ⨯ graphAmbient ρ 0 c ⟶ _)).obj M
  let v : ρ.latticeAmbient c k ⟶ T₀ ⨯ graphAmbient ρ 0 c := prod.lift (pointMap _) (inv q₀)
  have : IsIso v := ⟨prod.snd ≫ q₀,
    by rw [prod.lift_snd_assoc, IsIso.inv_hom_id],
    prod.hom_ext (point_hom_ext _ _)
      (by rw [Category.assoc, prod.lift_snd, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp])⟩
  have : IsIso v.left := isIso_over_left v
  have hv : v ≫ prod.map (stepBasePoint ρ c) (𝟙 (graphAmbient ρ 0 c)) = stepPoint ρ c := by
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, stepPoint_fst]
    · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, stepPoint_snd]
  have : IsClosedImmersion v.left := inferInstance
  have : IsClosedImmersion (prod.map (stepBasePoint ρ c) (𝟙 (graphAmbient ρ 0 c))).left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_prod_map_left (stepBasePoint ρ c) _ |>.map (Over.forget _))
      ‹IsClosedImmersion (toSchemeHom i)›
  obtain ⟨eI⟩ := nonempty_pushforward_pullback_iso v N
  obtain ⟨eC⟩ := nonempty_pushforwardDModule_comp_iso v
    (prod.map (stepBasePoint ρ c) (𝟙 (graphAmbient ρ 0 c)))
  let ep : (modulePullback v).obj N ≅ A :=
    (modulePullback v).mapIso ((transferPullbackCompIso _ _).app A) ≪≫
      (transferPullbackCompIso _ _).app A ≪≫ (transferPullbackCongr (by
        rw [prod.lift_snd_assoc, IsIso.inv_hom_id])).app A ≪≫
      (sheafTensorTransferIdIso _).app A
  rw [← hv]
  exact ⟨((externalProduct _ _).obj _).mapIso (l₀.app ⟨A, hA.2.1.isZeroOn_compl⟩) ≪≫ eB ≪≫
    (pushforwardDModule (prod.map (stepBasePoint ρ c) (𝟙 (graphAmbient ρ 0 c)))).mapIso
      (eU ≪≫ eI.symm) ≪≫ eC.app _ ≪≫ (pushforwardDModule _).mapIso ep⟩

end LanglandsSatake

end
