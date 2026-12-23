import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.LanglandsSatake.Convolution.JetEmbedding
import Canon.Lemmas.LanglandsSatake.Convolution.LevelZeroProduct
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDeltaJets
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLevelZero
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.LanglandsSatake.Fibre.GenericFactor
import Canon.Lemmas.LanglandsSatake.Fibre.TensorLeftUnit
import Canon.Lemmas.LanglandsSatake.Convolution.ProductParts
import Canon.Lemmas.LanglandsSatake.Convolution.RepresentingClasses
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalComparison
import Canon.Lemmas.LanglandsSatake.Exact.PairEquivariance
import Canon.Lemmas.LanglandsSatake.Exact.SectionSquare
import Canon.Lemmas.LanglandsSatake.Fibre.NaturalInvarianceDerived

/-!
# The delta moved to the left of a product of windows

The product of the lift of delta on the windows `(b, b + 1)` with the lift of a module of the
windows `(0, b)` is the direct image from the jets times the window of level `b` of the inverse
image of the module along the action, and the composition of graphs is there the action followed
by the inclusion. So the lowest direct image is the lift of the module included in the window of
level `b + 1`, and that lift carries universal classes by codimension.

## Main definitions

* `LanglandsSatake.jetsWindowMap`, `LanglandsSatake.jetsGraphPair`: the jets times the window as
  pairs of graphs.

## Main results

* `LanglandsSatake.lift_jetEmbedding_act`: graphs of jets act as the action, then the inclusion.
* `LanglandsSatake.jetsWindowMap_graphComp`: so does the composition of graphs on those pairs.
* `LanglandsSatake.nonempty_deltaProductLeft_iso`
* `LanglandsSatake.exists_universal_deltaMoveLeft`
* `LanglandsSatake.nonempty_iso_pushforward_of_universal`: the step, for each module.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (ArcGroup JetAlgebra)

open scoped Matrix

namespace LanglandsSatake

section Geometry

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (b : ℕ)

/-- Rows of the identity matrix select entries. -/
theorem map_submatrix_one_mulVec {R A n : Type*} [CommRing R] [CommRing A] [Algebra R A] {m : Type*}
    [Fintype m] [DecidableEq m] (f : n → m) (η : m → A) :
    ((1 : Matrix m m R).submatrix f id).map (algebraMap R A) *ᵥ η = η ∘ f := by
  funext p
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite (algebraMap R A)]

/-- The graphs of jets followed by the inclusion of windows are the graphs of jets between the
two levels. -/
theorem lift_slotMatrix_jetGraph_compHom (j : Fin ρ.count) :
    prod.lift (toBaseOver (affineJetScheme k H (2 * b)) ≫
          matrixGraphHom (ρ.slotMatrix j b k) (ρ.slotMatrix_rightInverse j b k))
        (jetGraph ρ b ≫ graphProj ρ b b j) ≫
      compHom k (ρ.Slots j b) (ρ.Slots j b) (ρ.Slots j (b + 1)) =
      jetEmbedding ρ b 1 ≫ graphProj ρ b (b + 1) j := by
  classical
  let J := JetAlgebra k H (2 * b)
  refine Over.OverMorphism.ext ?_
  have := isOpenImmersion_graphFactorι k (ρ.Slots j b) (ρ.Slots j (b + 1))
  refine (cancel_mono (graphFactorι k (ρ.Slots j b) (ρ.Slots j (b + 1))).left).1 ?_
  have hs : IsPointOf (𝟙 _ ≫ ((toBaseOver (affineJetScheme k H (2 * b)) ≫
      matrixGraphHom (ρ.slotMatrix j b k) (ρ.slotMatrix_rightInverse j b k)) ≫
        graphFactorι k (ρ.Slots j b) (ρ.Slots j (b + 1))).left) _ :=
    (congrArg (IsPointOf · _) (by
      refine Eq.trans ?_ (Category.id_comp _).symm
      exact (Category.assoc _ _ _).symm)).mp
      (isPointOf_matrixGraphHom_map (k := k) (A := J) (ρ.slotMatrix j b k)
        (ρ.slotMatrix_rightInverse j b k))
  have hg : IsPointOf (𝟙 (Spec (CommRingCat.of J)) ≫ ((jetGraph ρ b ≫ graphProj ρ b b j) ≫
      graphFactorι k (ρ.Slots j b) (ρ.Slots j b)).left) _ :=
    (congrArg (IsPointOf · _) (by
      rw [Category.assoc]
      exact congrArg (· ≫ _) (Spec.map_id _))).mp (isPointOf_jetGraph (AlgHom.id k J) j)
  have hl := isPointOf_lift_compHom (X := affineJetScheme k H (2 * b)) hs hg
  have hr := (unitSlice ρ b 1).isPointOf_point (fun i => ρ.jetMatrix i b)
    (isUnit_det_jetMatrix ρ b) j
  refine (Category.id_comp _).symm.trans (Eq.trans ?_ (Category.id_comp _))
  refine IsPointOf.unique hl ?_
  refine (congrArg₂ IsPointOf ((Category.id_comp _).trans (Category.assoc _ _ _)) ?_).mpr hr
  have hS : ∀ (η : ρ.Slots j (b + 1) → J) x,
      ((ρ.slotMatrix j b k).map (algebraMap k J) *ᵥ η) x = η (ρ.slotInclusion j b x) :=
          fun η x => by
    simp [Matrix.mulVec, dotProduct, MatrixRealisation.slotMatrix, apply_ite (algebraMap k J)]
  have hi : ∀ p, slotInsertion ρ j b 1 (Sum.inl p) = ρ.slotInclusion j b (Sum.inl p) := fun p =>
    ULift.ext _ _ (Prod.ext rfl (Fin.ext rfl))
  have hu : ∀ p : Fin (ρ.size j) × Fin 1,
      slotInsertion ρ j b 1 (Sum.inr p) = ρ.slotInclusion j b (Sum.inr p.1) := fun p =>
    ULift.ext _ _ (Prod.ext rfl (Fin.ext (by
      simp [slotInsertion, MatrixRealisation.slotInclusion])))
  have hD : ∀ (η : ρ.Slots j (b + 1) → J),
      ((unitSlice ρ b 1).image j).map (algebraMap k J) *ᵥ η =
          ((ρ.slotMatrix j b k).map (algebraMap k J)).toRows₁ *ᵥ η ∧
        (((unitSlice ρ b 1).upper j).map (algebraMap k J) *ᵥ η = 0 ↔
          ((ρ.slotMatrix j b k).map (algebraMap k J)).toRows₂ *ᵥ η = 0) := fun η => by
    refine ⟨funext fun p => ?_, ?_⟩
    · refine (congrFun (map_submatrix_one_mulVec (slotInsertion ρ j b 1 ∘ Sum.inl) η) p).trans
        (Eq.trans ?_ (hS η (Sum.inl p)).symm)
      exact congrArg η (hi p)
    · have h1 : ∀ x, (((unitSlice ρ b 1).upper j).map (algebraMap k J) *ᵥ η) x =
          (((ρ.slotMatrix j b k).map (algebraMap k J)).toRows₂ *ᵥ η)
            (finProdFinEquiv.symm x).1 := fun x =>
        (congrFun (map_submatrix_one_mulVec
          (slotInsertion ρ j b 1 ∘ Sum.inr ∘ finProdFinEquiv.symm) η) x).trans
              ((congrArg η (hu _)).trans (hS η (Sum.inr _)).symm)
      rw [funext_iff, funext_iff]
      exact ⟨fun h c => by
          have e := (h1 (finProdFinEquiv (c, 0))).symm.trans (h _)
          rw [Equiv.symm_apply_apply] at e
          exact e,
        fun h x => (h1 x).trans (h _)⟩
  ext z
  rw [← Sum.elim_comp_inl_inr z, mem_relationComp, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    SliceData.blocks, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    ← Sum.elim_zero_zero, Sum.elim_eq_iff, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add,
    ← Matrix.mulVec_mulVec, (hD _).1, (hD _).2]
  have hN' : ∀ {G : Matrix (ρ.Slots j b ⊕ Fin (ρ.size j)) (ρ.Slots j (b + 1)) J}
      {D : Matrix (ρ.Slots j (b + 1)) (ρ.Slots j b ⊕ Fin (ρ.size j)) J} (h : G * D = 1) β γ,
      Sum.elim (-β) γ ∈ LinearMap.ker (matrixGraph G D h).matrix.mulVecLin ↔
        β = G.toRows₁ *ᵥ γ ∧ G.toRows₂ *ᵥ γ = 0 := fun {G D} h β γ => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    show Matrix.fromCols (Matrix.fromRows 1 0) G *ᵥ _ = 0 ↔ _
    conv_lhs => rw [← Matrix.fromRows_toRows G, Matrix.fromCols_mulVec_sumElim,
      Matrix.fromRows_mulVec, Matrix.fromRows_mulVec]
    simp [funext_iff, Sum.forall, neg_add_eq_zero]
  constructor
  · rintro ⟨β, h₁, h₂⟩
    obtain ⟨rfl, h₃⟩ := (hN' _ _ _).1 h₂
    exact ⟨mem_ker_fromCols_one.1 h₁, h₃⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, mem_ker_fromCols_one.2 h₁, (hN' _ _ _).2 ⟨rfl, h₂⟩⟩

/-- The graphs of jets between the two levels act as the action followed by the inclusion. -/
theorem lift_jetEmbedding_act :
    prod.lift (familyParameter ρ (JetAlgebra k H (2 * b)) b ≫ jetEmbedding ρ b 1)
        (ρ.ambientProjection b (JetAlgebra k H (2 * b))) ≫ graphAct ρ b (b + 1) =
      ρ.ambientAction b ≫ ρ.ambientInclusion b k := by
  let J := JetAlgebra k H (2 * b)
  let p : familySource ρ J b ⟶ affineJetScheme k H (2 * b) := familyParameter ρ J b
  have hact : ρ.ambientAction b =
      prod.lift (p ≫ jetGraph ρ b) (ρ.ambientProjection b J) ≫ graphAct ρ b b :=
    (lift_translationGraph_act ρ (fun j => ρ.jetMatrix j b)
      fun j => ρ.jetMatrix_rightInverse j b).symm
  refine latticeAmbient_hom_ext ρ fun j => ?_
  rw [hact, Category.assoc, Category.assoc, Category.assoc,
    show ρ.ambientInclusion b k ≫ latticeProj ρ (b + 1) j =
      latticeProj ρ b j ≫ ρ.factorInclusion j b k from Pi.map_π _ j,
    factorInclusion_eq_constantAct, graphAct_proj, graphAct_proj_assoc, prod.lift_map_assoc,
    prod.lift_map_assoc]
  set s := matrixGraphHom (k := k) (ρ.slotMatrix j b k) (ρ.slotMatrix_rightInverse j b k)
  set v := ρ.ambientProjection b J ≫ latticeProj ρ b j
  set t := jetGraph ρ b ≫ graphProj ρ b b j
  have e := congrArg
    (prod.lift (prod.lift (toBaseOver (familySource ρ J b) ≫ s) (p ≫ t)) v ≫ ·)
    (compHom_imageHom (K := k) (ι := ρ.Slots j b) (κ := ρ.Slots j b) (ν := ρ.Slots j (b + 1)))
  simp only [prod.lift_map_assoc, Category.comp_id] at e
  rw [← Category.assoc _ (Limits.prod.associator _ _ _).hom, lift_associator_hom,
    prod.lift_map_assoc, Category.comp_id, ← comp_toBaseOver p, Category.assoc, ← prod.comp_lift,
    Category.assoc] at e
  have hl := lift_slotMatrix_jetGraph_compHom ρ b j
  calc prod.lift ((p ≫ jetEmbedding ρ b 1) ≫ graphProj ρ b (b + 1) j) v ≫ imageHom k _ _
      = prod.lift (p ≫ prod.lift (toBaseOver (affineJetScheme k H (2 * b)) ≫ s) t ≫ compHom k _ _ _)
          v ≫
          imageHom k _ _ := by rw [hl]; exact congrArg (prod.lift · v ≫ _) (Category.assoc _ _ _)
    _ = _ := e
    _ = _ := by
      rw [constantAct, prod.comp_lift_assoc, prod.comp_lift_assoc, Category.comp_id,
        ← Category.assoc _ (toBaseOver _), comp_toBaseOver, ← Category.assoc _ (toBaseOver _),
        comp_toBaseOver, Category.assoc p]
      exact congrArg (prod.lift · _ ≫ _)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) (comp_toBaseOver _))).symm

end Geometry

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod
  smooth_graphAmbient SheafOfModules.hasExt LanglandsSatake.smooth_rationalPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) (b : ℕ)

omit [IsAlgClosed k] [CharZero k] in
/-- An isomorphism over the base is one of schemes. -/
theorem isIso_over_left {Y Z : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Z) [IsIso f] :
    IsIso f.left :=
  ⟨⟨(inv f).left, congrArg Over.Hom.left (IsIso.hom_inv_id f),
    congrArg Over.Hom.left (IsIso.inv_hom_id f)⟩⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- `γ_* O ⊠ N` is the direct image along `γ × 1` of the inverse image of `N`. -/
theorem nonempty_externalProduct_pushforward_structureModule_iso {X₀ X Y : SmoothVariety k}
    [Smooth X₀.obj.hom] [Smooth X.obj.hom] [Smooth Y.obj.hom]
    [Smooth (X₀.obj ⨯ Y.obj).hom] [Smooth (X.obj ⨯ Y.obj).hom]
    (γ : X₀ ⟶ X) [IsClosedImmersion (toSchemeHom γ)]
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)} (hN : IsHolonomicDModule N) :
    Nonempty (((externalProduct X.obj Y.obj).obj
        ((pushforwardDModule γ.hom).obj (structureModule X₀.obj))).obj N ≅
      (pushforwardDModule (prod.map γ.hom (𝟙 Y.obj))).obj
        ((modulePullback (prod.snd : X₀.obj ⨯ Y.obj ⟶ Y.obj)).obj N)) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have Q : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := Q)
  obtain ⟨eB⟩ := nonempty_externalProduct_pushforward_iso I γ (Y := Y)
    (isHolonomicDModule_structureModule (X := X₀.obj)) hN
  exact ⟨eB ≪≫ (pushforwardDModule (prod.map γ.hom (𝟙 Y.obj))).mapIso
    ((tensorModules _).mapIso (Iso.prod (transferPullbackEvalIso _) (Iso.refl _)) ≪≫
      (tensorFunctorLeftUnit.app _).symm)⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- `γ_* O ⊠ N` as a direct image, for spaces over the base. -/
private theorem nonempty_externalProduct_pushforward_over {X₀ X Y : Over (Spec (CommRingCat.of k))}
    (hX₀ : smoothSeparated k X₀) (hX : smoothSeparated k X) (hY : smoothSeparated k Y)
    [Smooth X₀.hom] [Smooth X.hom] [Smooth Y.hom] [Smooth (X₀ ⨯ Y).hom] [Smooth (X ⨯ Y).hom]
    (γ : X₀ ⟶ X) [IsClosedImmersion γ.left]
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hN : IsHolonomicDModule N) :
    Nonempty (((externalProduct X Y).obj ((pushforwardDModule γ).obj (structureModule X₀))).obj N ≅
      (pushforwardDModule (prod.map γ (𝟙 Y))).obj
        ((modulePullback (prod.snd : X₀ ⨯ Y ⟶ Y)).obj N)) := by
  obtain ⟨X₀, rfl⟩ : ∃ S' : SmoothVariety k, S'.obj = X₀ := ⟨⟨X₀, hX₀⟩, rfl⟩
  obtain ⟨X, rfl⟩ : ∃ S' : SmoothVariety k, S'.obj = X := ⟨⟨X, hX⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ S' : SmoothVariety k, S'.obj = Y := ⟨⟨Y, hY⟩, rfl⟩
  obtain ⟨γ, rfl⟩ : ∃ γ' : X₀ ⟶ X, γ'.hom = γ := ⟨ObjectProperty.homMk γ, rfl⟩
  have : IsClosedImmersion (toSchemeHom γ) := ‹IsClosedImmersion γ.hom.left›
  exact nonempty_externalProduct_pushforward_structureModule_iso γ hN

set_option maxHeartbeats 400000 in
omit [ConnectedSpace (PrimeSpectrum H)] in
/-- Universality at the generic fibre, for spaces over the base. -/
theorem exists_universal_classes_of_push_factor_over {S T S₀ T₀ : Over (Spec (CommRingCat.of k))}
    (hS : smoothSeparated k S) (hT : smoothSeparated k T) (hS₀ : smoothSeparated k S₀)
    (hT₀ : smoothSeparated k T₀) [iS : Smooth S.hom] [iT : Smooth T.hom] [iS₀ : Smooth S₀.hom]
    [iT₀ : Smooth T₀.hom]
    (π : S ⟶ T) [Smooth π.left] [CompactSpace S.left] (γ : S₀ ⟶ S) [IsClosedImmersion γ.left]
    (ι : T₀ ⟶ T) [IsClosedImmersion ι.left] (h : S₀ ⟶ T₀) (hcomm : γ ≫ π = h ≫ ι) (d : ℕ)
    [SmoothOfRelativeDimension d h.left] {K : Type u} [CommRing K] [Algebra k K]
    [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k) (q : S₀.left ⟶ Spec (CommRingCat.of K))
    (hq : IsPullback h.left q T₀.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    {N : SheafOfModules.{u} (differentialOperatorSheaf T₀)} (hN : IsHolonomicDModule N)
    {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S)}
    (eK : K₀ ≅ (pushforwardDModule γ).obj ((modulePullback h).obj N))
    {V : SheafOfModules.{u} (differentialOperatorSheaf T)}
    (eV : V ≅ (pushforwardDModule ι).obj N) :
    ∃ ψ ∈ codimensionClasses π d V K₀, ∀ W,
      Set.BijOn (fun g : W ⟶ V => gradedPre ((modulePullback π).map g) ψ) Set.univ
        (codimensionClasses π d W K₀ : Set _) := by
  obtain ⟨S, rfl⟩ : ∃ S' : SmoothVariety k, S'.obj = S := ⟨⟨S, hS⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T' : SmoothVariety k, T'.obj = T := ⟨⟨T, hT⟩, rfl⟩
  obtain ⟨S₀, rfl⟩ : ∃ S' : SmoothVariety k, S'.obj = S₀ := ⟨⟨S₀, hS₀⟩, rfl⟩
  obtain ⟨T₀, rfl⟩ : ∃ T' : SmoothVariety k, T'.obj = T₀ := ⟨⟨T₀, hT₀⟩, rfl⟩
  obtain ⟨π, rfl⟩ : ∃ π' : S ⟶ T, π'.hom = π := ⟨ObjectProperty.homMk π, rfl⟩
  obtain ⟨γ, rfl⟩ : ∃ γ' : S₀ ⟶ S, γ'.hom = γ := ⟨ObjectProperty.homMk γ, rfl⟩
  obtain ⟨ι, rfl⟩ : ∃ ι' : T₀ ⟶ T, ι'.hom = ι := ⟨ObjectProperty.homMk ι, rfl⟩
  obtain ⟨h, rfl⟩ : ∃ h' : S₀ ⟶ T₀, h'.hom = h := ⟨ObjectProperty.homMk h, rfl⟩
  obtain rfl : iS = S.property.1 := rfl
  obtain rfl : iT = T.property.1 := rfl
  obtain rfl : iS₀ = S₀.property.1 := rfl
  obtain rfl : iT₀ = T₀.property.1 := rfl
  have : IsClosedImmersion (toSchemeHom γ) := ‹IsClosedImmersion γ.hom.left›
  have : IsClosedImmersion (toSchemeHom ι) := ‹IsClosedImmersion ι.hom.left›
  have : SmoothOfRelativeDimension d (toSchemeHom h) := ‹SmoothOfRelativeDimension d h.hom.left›
  exact exists_universal_classes_of_push_factor π γ ι h (ObjectProperty.hom_ext _ hcomm) d ε q hq
    hN eK eV

/-- The projection of the jets times the window of level `b` to the jets. -/
def jetParameter : familySource ρ (JetAlgebra k H (2 * b)) b ⟶ affineJetScheme k H (2 * b) :=
  familyParameter ρ (JetAlgebra k H (2 * b)) b

/-- The jets times the window of level `b`, as the jets times the graphs of level zero. -/
abbrev jetsWindowMap : familySource ρ (JetAlgebra k H (2 * b)) b ⟶
    affineJetScheme k H (2 * b) ⨯ graphAmbient ρ 0 b :=
  haveI := isIso_graphLattice_zero ρ b
  prod.lift (jetParameter ρ b)
    (ρ.ambientProjection b (JetAlgebra k H (2 * b)) ≫ inv (graphLattice ρ 0 b))

/-- The graphs of the jets beside the graphs of level zero. -/
abbrev jetsGraphPair : affineJetScheme k H (2 * b) ⨯ graphAmbient ρ 0 b ⟶
    graphAmbient ρ b (b + 1) ⨯ graphAmbient ρ 0 b :=
  prod.map (jetEmbedding ρ b 1) (𝟙 (graphAmbient ρ 0 b))

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem isClosedImmersion_jetsGraphPair : IsClosedImmersion (jetsGraphPair ρ b).left :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_prod_map_left (jetEmbedding ρ b 1) _ |>.map (Over.forget _))
    (isClosedImmersion_jetEmbedding ρ b 1)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem isIso_jetsWindowMap : IsIso (jetsWindowMap ρ b) := by
  have := isIso_graphLattice_zero ρ b
  let q := graphLattice ρ 0 b
  let J := affineJetScheme k H (2 * b)
  let pr : familySource ρ (JetAlgebra k H (2 * b)) b ⟶ ρ.latticeAmbient b k :=
    ρ.ambientProjection b _
  let param : familySource ρ (JetAlgebra k H (2 * b)) b ⟶ J := jetParameter ρ b
  have : IsIso (prod.lift pr param) := isIso_familySource_lift ρ _ b
  let s : ρ.latticeAmbient b k ⨯ J ⟶ J ⨯ graphAmbient ρ 0 b :=
    prod.lift prod.snd (prod.fst ≫ inv q)
  have : IsIso s := ⟨prod.lift (prod.snd ≫ q) prod.fst,
    prod.hom_ext
      (by simp [s, prod.lift_fst, prod.lift_snd_assoc])
      (by simp [s, prod.lift_fst, prod.lift_snd_assoc]),
    prod.hom_ext
      (by simp [s, prod.lift_snd, prod.lift_fst_assoc])
      (by simp [s, prod.lift_snd, prod.lift_fst_assoc])⟩
  have h : jetsWindowMap ρ b = prod.lift pr param ≫ s := by
    refine prod.hom_ext ?_ ?_ <;>
      simp [jetsWindowMap, s, pr, param, q, J, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]
  rw [h]
  infer_instance

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem isClosedImmersion_jetsWindowMap_pair :
    IsClosedImmersion (jetsWindowMap ρ b ≫ jetsGraphPair ρ b).left := by
  have := isIso_jetsWindowMap ρ b
  have : IsIso (jetsWindowMap ρ b).left :=
    isIso_over_left (jetsWindowMap ρ b)
  have := isClosedImmersion_jetsGraphPair ρ b
  have hw : IsClosedImmersion (jetsWindowMap ρ b).left := inferInstance
  exact @IsClosedImmersion.comp _ _ _ (jetsWindowMap ρ b).left (jetsGraphPair ρ b).left hw ‹_›

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- There the composition of graphs is the action, then the inclusion. -/
theorem jetsWindowMap_graphComp :
    (jetsWindowMap ρ b ≫ jetsGraphPair ρ b) ≫ graphComp ρ 0 b (b + 1) ≫
        graphLattice ρ 0 (b + 1) = ρ.ambientAction b ≫ ρ.ambientInclusion b k := by
  have := isIso_graphLattice_zero ρ b
  rw [graphComp_lattice, Category.assoc, prod.map_map_assoc, Category.comp_id, Category.id_comp,
    jetsWindowMap, prod.lift_map_assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact lift_jetEmbedding_act ρ b

variable {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}

/-- The lift of delta on the windows `(b, b + 1)` times the lift of a module. -/
abbrev deltaProductLeft (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b (b + 1) ⨯ graphAmbient ρ 0 b))
        :=
  ((externalProduct _ _).obj ((graphLift ρ b (b + 1)).obj
    ((pushforwardDModule (ρ.loopPoint (K := k) (b + 1) 1)).obj
      (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj))).obj
        ((graphLift ρ 0 b).obj A)

include hG in
/-- **The product is the direct image of the inverse image along the action.** -/
theorem nonempty_deltaProductLeft_iso [Algebra.Smooth k (JetAlgebra k H (2 * b))]
    (hA : windowModules ρ P 0 b A) :
    haveI := (smoothSeparated_familySource ρ (JetAlgebra k H (2 * b)) b).1
    Nonempty (deltaProductLeft ρ b A ≅
      (pushforwardDModule (jetsWindowMap ρ b ≫ jetsGraphPair ρ b)).obj
        ((modulePullback (ρ.ambientAction b)).obj A)) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  let J := JetAlgebra k H (2 * b)
  have := smoothOfRelativeDimension_jets hG (2 * b)
  have : Smooth (affineJetScheme k H (2 * b)).hom :=
    SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * b)) _
  have : Smooth (affineJetScheme k H (2 * b) ⨯ graphAmbient ρ 0 b).hom :=
    smooth_prod_hom ‹_› (smooth_graphAmbient ρ 0 b)
  have := (smoothSeparated_familySource ρ J b).1
  have := isIso_graphLattice_zero ρ b
  have := smooth_graphLattice ρ 0 b
  have := isIso_jetsWindowMap ρ b
  have := isClosedImmersion_jetsGraphPair ρ b
  have : IsIso (jetsWindowMap ρ b).left :=
    isIso_over_left (jetsWindowMap ρ b)
  have hJ₀ : smoothSeparated k (affineJetScheme k H (2 * b)) := ⟨‹_›,
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
  have : IsClosedImmersion (jetEmbedding ρ b 1).left := isClosedImmersion_jetEmbedding ρ b 1
  let q₀ := graphLattice ρ 0 b
  let M := (modulePullback q₀).obj A
  have hM : IsHolonomicDModule M := isHolonomicDModule_transferPullback q₀ hA.1.1
  -- the lifts
  obtain ⟨l₀⟩ := nonempty_graphLift_zero_iso ρ b (fun B => IsZeroOn B
    ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ, isClosed_closure.isOpen_compl⟩)
    fun _ h => h
  obtain ⟨eD⟩ := nonempty_graphLift_delta_iso hG P ρ b 1
  -- the product as a direct image
  have : Smooth (graphAmbient ρ b (b + 1) ⨯ graphAmbient ρ 0 b).hom :=
    smooth_graphAmbient_prod ρ b (b + 1) 0 b
  obtain ⟨eB⟩ := nonempty_externalProduct_pushforward_over (X := graphAmbient ρ b (b + 1))
    (Y := graphAmbient ρ 0 b) hJ₀ (graphVariety ρ b (b + 1)).property
    (graphVariety ρ 0 b).property (jetEmbedding ρ b 1) hM
  let N := (modulePullback (prod.snd : affineJetScheme k H (2 * b) ⨯ _ ⟶ _)).obj M
  obtain ⟨eI⟩ := nonempty_pushforward_pullback_iso (jetsWindowMap ρ b) N
  obtain ⟨eC⟩ := nonempty_pushforwardDModule_comp_iso (jetsWindowMap ρ b) (jetsGraphPair ρ b)
  obtain ⟨eA⟩ := nonempty_satakeModule_pullback_iso ρ P b
  let ep : (modulePullback (jetsWindowMap ρ b)).obj N ≅
      (modulePullback (ρ.ambientProjection b J)).obj A :=
    (modulePullback (jetsWindowMap ρ b)).mapIso ((transferPullbackCompIso _ _).app A) ≪≫
      (transferPullbackCompIso _ _).app A ≪≫ (transferPullbackCongr (by
        rw [← Category.assoc]
        exact (congrArg (· ≫ q₀) (prod.lift_snd _ _)).trans
          (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]))).app A
  exact ⟨((externalProduct _ _).mapIso eD).app _ ≪≫
    ((externalProduct _ _).obj _).mapIso (l₀.app ⟨A, hA.2.1.isZeroOn_compl⟩) ≪≫ eB ≪≫
    (pushforwardDModule (jetsGraphPair ρ b)).mapIso eI.symm ≪≫ eC.app _ ≪≫
    (pushforwardDModule _).mapIso (ep ≪≫ (eA.app ⟨A, hA.1⟩).symm)⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The lift of an included module is its direct image to the graphs of level zero. -/
theorem nonempty_includedLift_iso (hA : windowModules ρ P 0 b A) :
    haveI := isIso_graphLattice_zero ρ (b + 1)
    Nonempty ((graphLift ρ 0 (b + 1)).obj ((pushforwardDModule (ρ.ambientInclusion b k)).obj A) ≅
      (pushforwardDModule (ρ.ambientInclusion b k ≫ inv (graphLattice ρ 0 (b + 1)))).obj A) := by
  have := isIso_graphLattice_zero ρ (b + 1)
  have := smooth_graphLattice ρ 0 (b + 1)
  have := ρ.isClosedImmersion_ambientInclusion b k
  let q := inv (graphLattice ρ 0 (b + 1))
  have : IsIso q.left := isIso_over_left q
  obtain ⟨l⟩ := nonempty_graphLift_zero_iso ρ (b + 1) (fun B => IsZeroOn B
    ⟨(closure (ρ.loopClosedPoint (b + 1) '' {g | ρ.IsBounded (b + 1) g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) fun _ h => h
  let B := (pushforwardDModule (ρ.ambientInclusion b k)).obj A
  have : IsClosedImmersion q.left := inferInstance
  obtain ⟨c⟩ := nonempty_pushforwardDModule_comp_iso (ρ.ambientInclusion b k) q
  obtain ⟨p⟩ := nonempty_pushforward_pullback_iso q
      ((modulePullback (graphLattice ρ 0 (b + 1))).obj B)
  exact ⟨    l.app ⟨B, hA.2.1.push.isZeroOn_compl⟩ ≪≫ p.symm ≪≫
      (pushforwardDModule q).mapIso ((transferPullbackCompIso _ _).app B ≪≫
        (transferPullbackCongr (IsIso.inv_hom_id _)).app B ≪≫ (transferPullbackIdIso _).app B) ≪≫
      c.app A⟩

include hG in
/-- **The universal classes of delta moved to the left**: the lift of the included module
represents the classes by codimension into the product. -/
theorem exists_universal_deltaMoveLeft (hA : windowModules ρ P 0 b A) :
    ∃ ψ ∈ codimensionClasses (graphComp ρ 0 b (b + 1)) (jetsDimension k H (2 * b))
        ((graphLift ρ 0 (b + 1)).obj ((pushforwardDModule (ρ.ambientInclusion b k)).obj A))
        (deltaProductLeft ρ b A),
      ∀ W, Set.BijOn
        (fun g : W ⟶ (graphLift ρ 0 (b + 1)).obj
            ((pushforwardDModule (ρ.ambientInclusion b k)).obj A) =>
          gradedPre ((modulePullback (graphComp ρ 0 b (b + 1))).map g) ψ)
        Set.univ (codimensionClasses (graphComp ρ 0 b (b + 1)) (jetsDimension k H (2 * b)) W
          (deltaProductLeft ρ b A) : Set _) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  let J := JetAlgebra k H (2 * b)
  have : Algebra.Smooth k J := JetAlgebra.smooth k H (2 * b)
  have : IsDomain J := JetAlgebra.isDomain_of_smooth k H (2 * b)
  let δ := jetsDimension k H (2 * b)
  have hd := smoothOfRelativeDimension_jets hG (2 * b)
  have hO : ∀ a c, smoothSeparated k (graphAmbient ρ a c) := fun a c =>
    ⟨smooth_graphAmbient ρ a c, isSeparated_graphAmbient ρ a c, quasiCompact_graphAmbient ρ a c⟩
  have := isIso_graphLattice_zero ρ (b + 1)
  let q := inv (graphLattice ρ 0 (b + 1))
  have : IsIso q.left := isIso_over_left q
  have hqc : IsClosedImmersion q.left := inferInstance
  have := ρ.isClosedImmersion_ambientInclusion b k
  have : IsClosedImmersion (ρ.ambientInclusion b k ≫ inv (graphLattice ρ 0 (b + 1))).left :=
    @IsClosedImmersion.comp _ _ _ (ρ.ambientInclusion b k).left q.left ‹_› hqc
  have := isClosedImmersion_jetsWindowMap_pair ρ b
  have hcomm : (jetsWindowMap ρ b ≫ jetsGraphPair ρ b) ≫ graphComp ρ 0 b (b + 1) =
      ρ.ambientAction b ≫ ρ.ambientInclusion b k ≫ inv (graphLattice ρ 0 (b + 1)) := by
    rw [← Category.assoc (ρ.ambientAction b), IsIso.eq_comp_inv, Category.assoc]
    exact jetsWindowMap_graphComp ρ b
  let ε : J →ₐ[k] k := ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * b)
  have hq : IsPullback (ρ.ambientAction b).left (ρ.latticeAmbient b J).hom
      (ρ.latticeAmbient b k).hom (Spec.map (CommRingCat.ofHom (algebraMap k J))) :=
    isPullback_familyMap ρ b (Algebra.ofId k J) (fun j => ρ.jetMatrix j b)
      fun j => ρ.jetMatrix_rightInverse j b
  have : SmoothOfRelativeDimension δ (ρ.ambientAction b).left :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange δ
    MorphismProperty.of_isPullback hq.flip hd
  have := (smoothSeparated_familySource ρ J b).1
  have := smooth_graphComp ρ 0 b (b + 1)
  have := quasiCompact_graphAmbient ρ b (b + 1)
  have := quasiCompact_graphAmbient ρ 0 b
  have := compactSpace_prod (graphAmbient ρ b (b + 1)) (graphAmbient ρ 0 b)
  exact exists_universal_classes_of_push_factor_over (smoothSeparated_prod (hO b (b + 1)) (hO 0 b))
    (hO 0 (b + 1)) (smoothSeparated_familySource ρ J b) (ambientVariety ρ b).property
    (graphComp ρ 0 b (b + 1)) (jetsWindowMap ρ b ≫ jetsGraphPair ρ b) _ (ρ.ambientAction b) hcomm δ
    ε (ρ.latticeAmbient b J).hom hq hA.1.1 (nonempty_deltaProductLeft_iso hG P ρ b hA).some
    (nonempty_includedLift_iso P ρ b hA).some

include hG in
/-- A module of the window `(0, b)`, included, is one of the window `(0, b + 1)`. -/
theorem windowModules_pushforward (hA : windowModules ρ P 0 b A) :
    windowModules ρ P 0 (b + 1) ((pushforwardDModule (ρ.ambientInclusion b k)).obj A) :=
  (windowModules_iff (Nat.zero_le _)).2
    ⟨isSatakeModule_pushforward ρ hG hA.1, hA.2.1.push.mono (by omega)⟩

section Universal

universe w

variable {W B C : Type*} [Category W] [Category B] [Category C]

private theorem ι_comp_obj {Q : ObjectProperty B} (G : B ⥤ C) {M : B} (h : Q M) :
    (Q.ι ⋙ G).obj ⟨M, h⟩ = G.obj M :=
  rfl

private theorem bijective_ι_comp_map {Q : ObjectProperty B} {G : B ⥤ C} {M N : Q.FullSubcategory}
    (h : Function.Bijective fun f : M.obj ⟶ N.obj => G.map f) :
    Function.Bijective fun f : M ⟶ N => (Q.ι ⋙ G).map f :=
  h.comp (ObjectProperty.fullyFaithfulι Q).homEquiv.bijective

variable [Abelian C] [HasExt.{w} C]

/-- Two objects that represent the same classes, the second one only after a functor that is
bijective on the maps to it. -/
private theorem nonempty_iso_of_universal_object {V : W ⥤ B} {Q : B ⥤ C} {E : C} {T T' : W} {L : B}
    (hL : V.obj T' = L) (K : ∀ M : B, Set (∀ n, Abelian.Ext (Q.obj M) E n))
    {ψ : ∀ n, Abelian.Ext (Q.obj (V.obj T)) E n} {φ : ∀ n, Abelian.Ext (Q.obj L) E n}
    (hψ : ∀ Z, Set.BijOn (fun f : Z ⟶ T => gradedPre (Q.map (V.map f)) ψ) Set.univ (K (V.obj Z)))
    (hφ : ∀ M, Set.BijOn (fun g : M ⟶ L => gradedPre (Q.map g) φ) Set.univ (K M))
    (hV : ∀ Z, Function.Bijective fun f : Z ⟶ T' => V.map f) : Nonempty (T ≅ T') := by
  subst hL
  obtain ⟨e⟩ := nonempty_iso_of_universal_families (F := V ⋙ Q)
    (N := (Functor.const (Discrete PUnit.{1})).obj E)
    (T := (Functor.const _).obj T) (T' := (Functor.const _).obj T')
    (fun _ Z => K (V.obj Z)) (fun _ => ψ) (fun _ => φ) (fun _ Z => hψ Z)
    (fun _ Z => (hφ _).comp (Set.bijOn_univ.2 (hV Z)))
    (fun _ => by simp [gradedPre_id, gradedPost_id])
    (fun _ => by simp [gradedPre_id, gradedPost_id])
  exact ⟨e.app ⟨⟨⟩⟩⟩

end Universal

include hG in
/-- **The step of the transition on each module**: whatever carries universal classes into the
product with delta among the modules of the window `(0, b + 1)` is the included module. -/
theorem nonempty_iso_pushforward_of_universal (hA : windowModules ρ P 0 b A)
    {T : (windowModules ρ P 0 (b + 1)).FullSubcategory}
    {ψ : ∀ n, Abelian.Ext ((modulePullback (graphComp ρ 0 b (b + 1))).obj
      ((moduleWindowLift ρ P 0 (b + 1)).obj T)) (deltaProductLeft ρ b A) n}
    (hψ : ∀ Z : (windowModules ρ P 0 (b + 1)).FullSubcategory, Set.BijOn
      (fun f : Z ⟶ T => gradedPre
        ((modulePullback (graphComp ρ 0 b (b + 1))).map ((moduleWindowLift ρ P 0 (b + 1)).map f)) ψ)
      Set.univ (codimensionClasses (graphComp ρ 0 b (b + 1)) (jetsDimension k H (2 * b))
        ((moduleWindowLift ρ P 0 (b + 1)).obj Z) (deltaProductLeft ρ b A) : Set _)) :
    Nonempty (T.obj ≅ (pushforwardDModule (ρ.ambientInclusion b k)).obj A) := by
  obtain ⟨φ, hφ, hbij⟩ := exists_universal_deltaMoveLeft hG P ρ b hA
  have hA' := windowModules_pushforward hG P ρ b hA
  obtain ⟨e⟩ := nonempty_iso_of_universal_object
    (ι_comp_obj (graphLift ρ 0 (b + 1)) hA')
    (fun M => SetLike.coe (codimensionClasses (graphComp ρ 0 b (b + 1)) (jetsDimension k H (2 * b))
      M (deltaProductLeft ρ b A))) hψ hbij fun Z => bijective_ι_comp_map
        (bijective_graphLift_zero_map ρ (b + 1) Z.property.2.1.isZeroOn_compl
          hA'.2.1.isZeroOn_compl)
  exact ⟨(windowModules ρ P 0 (b + 1)).ι.mapIso e⟩

end LanglandsSatake

end
