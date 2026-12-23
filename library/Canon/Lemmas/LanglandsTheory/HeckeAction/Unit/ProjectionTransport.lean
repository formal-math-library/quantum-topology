import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.LanglandsTheory.Family.GlobalFromUniversalValues
import Canon.Lemmas.LanglandsTheory.Family.LocallyCoCartesianOfFills
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ForgetSection
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionUniversal

/-!
# Transports along the projection from those along the Hecke map

When the colour of a family of tuples has a value with an arrow from the empty tuple to its
pullback along the trivial modification, all edges coCartesian, and pullback along the trivial
modification is bijective on arrows out of the values of a transport with universal components
along the Hecke map into the pullbacks from their ends, the sheaves on the global spaces have a transport with universal components
along the projection with the same ends.  Where universal edges are initial these components are
locally coCartesian in the automorphic family.

## Main results

* `LanglandsTheory.exists_projectionTransport`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

/-- A chain followed by a functor, as an edge of the nerve. -/
theorem chainMap_mk₁_nerveMap {C C' : Type (u + 1)} [Category.{0} C] [Category.{0} C']
    (F : C ⥤ C') {a b : C} (f : a ⟶ b) :
    chainMap (ComposableArrows.mk₁ f) ≫ nerveMap F =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (F.map f)) := by
  apply SSet.yonedaEquiv.injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve C') (n := ⦋1⦌)) _).symm
  exact ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The constant chain at a stage followed by a functor. -/
theorem constMap_nerveMap {C' : Type (u + 1)} [Category.{0} C']
    (F : InsertionStage.{u + 1} ⥤ C') (T : SSet.{u + 1}) (x : InsertionStage.{u + 1}) :
    InsertionStage.constMap T x ≫ nerveMap F =
      SSet.const (nerveEquiv.symm (F.obj x)) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => by
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => ?_
    exact heq_of_eq (F.map_id x)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (n : ℕ)

/-- The dg algebras of the global dg points. -/
abbrev globalBase :
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) ⟶ DGAlgebra k :=
  pullback.snd _ (toAnimated k)

/-- **Transports along the projection**, with the ends of one along the Hecke map. -/
theorem exists_projectionTransport
    (initial : ∀ e, IsUniversalGlobalEdge χ hχ e → IsInitialGlobalEdge χ hχ e)
    {V : (unitSingle.{u + 1} n).colourPoints (globalOperations χ hχ) ⟶ moduleFamily k}
    (hV : V ≫ moduleFamilyProj k =
      lift (pullback.snd _ _ ≫ globalBase χ hχ) (SSet.const InsertionData.onePoint))
    (hVc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (V.app (op ⦋1⦌) e))
    {Θ : Δ[1] ⊗ (unitSingle.{u + 1} n).dropFibre (globalOperations χ hχ) ⟶ moduleFamily k}
    (hΘ : Θ ≫ moduleFamilyProj k = lift (snd _ _ ≫ pullback.snd _ _ ≫ globalBase χ hχ)
      (fst _ _ ≫ InsertionData.emptyToOne))
    (hΘ₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ Θ =
      (unitSingle.{u + 1} n).unitMap (leftFibrations_globalOperations χ hχ hG) (unitPoints χ hχ n)
        (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n) ≫ V)
    (hΘc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (Θ.app (op ⦋1⦌) e))
    {T : SSet.{u + 1}} (i : T ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1}))
    (hi : i ≫ globalAutomorphicFamily.proj χ hχ =
      SSet.const (nerveEquiv.symm (heckeObject.{u + 1} n)))
    (hcolour : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d) (Y : SSet.{u + 1})
      (c : Y ⟶ partPoints (globalOperations χ hχ) (i.app d t).1.1)
      (hc : (c ≫ pullback.snd _ _) ≫ globalOperations χ hχ =
        SSet.const (nerveEquiv.symm (unitSingle.{u + 1} n).colourOperation)),
      c ≫ (i.app d t).1.2.1 = pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
        (c ≫ pullback.snd _ _) ((SSet.comp_const _ _).trans hc.symm) ≫ V)
    (h : T ⊗ Δ[1] ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1}))
    (hh : h ≫ globalAutomorphicFamily.proj χ hχ =
      snd T Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (heckeMap.{u + 1} n)))
    (h₀ : ι₀ ≫ h = i)
    (huniv : ∀ x : T _⦋0⦌, IsUniversalGlobalEdge χ hχ
      (h.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))).1)
    (hsupp : ∀ (x : T _⦋0⦌) (v : partPoints (globalOperations χ hχ)
        (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) ⟶
          moduleFamily k)
      (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
        (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) v),
      (h.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))).1 =
        (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
          (moduleFamilyProj k) (op ⦋1⦌)) →
      let P := sectionsFunctor (moduleFamilyProj k)
        ((unitSingle.{u + 1} n).middleMap (unitPoints χ hχ n) (unitPoints_operations χ hχ n))
        ((unitSingle.{u + 1} n).middleMap_base (unitPoints χ hχ n) (unitPoints_operations χ hχ n)
          (unitPoints_algebras χ hχ n))
      ∀ (T' : PartTransport (globalOperations χ hχ) (globalBase χ hχ)
          (((unitInsertion.{u + 1} n).toBaseParts InsertionStage.triangle.{u + 1}).map
            (finalPush (π := (unitInsertion.{u + 1} n).positions)
              (σ := InsertionStage.triangle.{u + 1}) (unitSingle.{u + 1} n).output)))
        ⦃b' : PartSections (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
          (((unitInsertion.{u + 1} n).toBaseParts InsertionStage.triangle.{u + 1}).obj
            (unitSingle.{u + 1} n).triangleEnd)⦄,
        let b : SectionsHo (moduleFamilyProj k) (operationPoints.base (globalOperations χ hχ)
          (globalBase χ hχ) ((unitInsertion.{u + 1} n).toBaseOperation.obj
            (unitSingle.{u + 1} n).upperOperation)) := (T'.pullFunctor (moduleFamilyProj k)).obj b'
        ∀ (g : P.obj (valueObj hv (startPart (unitSingle.{u + 1} n).output)) ⟶ P.obj b)
        {c c' : FinPtd.{u + 1}} (ψ : c ⟶ c'),
        (∀ j, ((ψ : Fin _ → Option _) j).isSome) → c' = FinPtd.of 1 →
        (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ g →
        ∃! r : valueObj hv (startPart (unitSingle.{u + 1} n).output) ⟶ b,
          (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ r ∧ P.map r = g) :
    ∃ g : T ⊗ Δ[1] ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1}),
      g ≫ globalAutomorphicFamily.proj χ hχ =
        snd T Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (projectionMap.{u + 1} n)) ∧
      ι₀ ≫ g = i ∧ ι₁ ≫ g = ι₁ ≫ h ∧
      ∀ x : T _⦋0⦌, IsLocallyCoCartesianEdge (globalAutomorphicFamily.proj χ hχ)
        (g.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_globalOperations χ hχ hG
  let ι := (globalAutomorphicFamily χ hχ).ι
  have hlow : InsertionStage.constMap T (.lower false) ≫
      nerveMap (unitInsertion.{u + 1} n).toBase =
        SSet.const (nerveEquiv.symm (heckeObject.{u + 1} n)) := constMap_nerveMap _ _ _
  have hup : chainMap InsertionStage.upperPair ≫ nerveMap (unitInsertion.{u + 1} n).toBase =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (heckeMap.{u + 1} n)) :=
    chainMap_mk₁_nerveMap _ _
  have hlong : chainMap InsertionStage.longPair ≫ nerveMap (unitInsertion.{u + 1} n).toForget =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (projectionMap.{u + 1} n)) :=
    chainMap_mk₁_nerveMap _ _
  obtain ⟨g, hg, hg₀, hg₁, hu⟩ := (unitSingle.{u + 1} n).exists_universalForgetTransport
    hW (unitPoints χ hχ n) (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n)
    (unitPoints_still χ hχ n) hV hVc hΘ hΘ₁ hΘc hp hpart (i ≫ ι)
    (((Category.assoc _ _ _).trans hi).trans hlow.symm) hcolour (h ≫ ι)
    (((Category.assoc _ _ _).trans hh).trans ((congrArg (snd T Δ[1] ≫ ·)
      hup.symm).trans
        (Category.assoc _ _ _).symm))
    (by rw [← Category.assoc, h₀]) huniv hsupp
  have hv₁ : ∀ b : T _⦋0⦌, g.app _ (b, stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
      (h.app _ (b, stdSimplex.obj₀Equiv.symm (1 : Fin 2))).1 := fun b =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hg₁ (op ⦋0⦌)) b
  have hle : SSet.Subcomplex.range g ≤ globalAutomorphicFamily χ hχ := by
    rintro d _ ⟨y, rfl⟩ v
    rw [show (globalHeckeSheaves χ hχ).map v.op (g.app d y) =
      g.app _ ((T ⊗ Δ[1] : SSet.{u + 1}).map v.op y) from (NatTrans.naturality_apply g v.op y).symm]
    generalize (T ⊗ Δ[1] : SSet.{u + 1}).map v.op y = z
    obtain ⟨b, t⟩ := z
    obtain ⟨j, rfl⟩ := (stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    have hmem := fun z : (T ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ =>
      (vertex_mem_fullSubcomplex_iff _).1 (h.app _ z).2
    fin_cases j
    · refine (congrArg (fun w => w ∈ _) ?_).mpr ((vertex_mem_fullSubcomplex_iff _).1 (i.app _ b).2)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hg₀ (op ⦋0⦌)) b
    · exact (congrArg (fun w => w ∈ _) (hv₁ b)).mpr (hmem _)
  refine ⟨Subcomplex.lift g hle, ?_, ?_, ?_, fun x => ?_⟩
  · rw [← Category.assoc, Subcomplex.lift_ι, hg, Category.assoc]
    exact congrArg (snd T Δ[1] ≫ ·) hlong
  · rw [← cancel_mono ι, Category.assoc, Subcomplex.lift_ι, hg₀]
  · rw [← cancel_mono ι, Category.assoc, Category.assoc, Subcomplex.lift_ι, hg₁]
  · refine isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_fullSubcomplex ?_)
    exact fillsHornsOverEdge_of_isInitialEdge
      (e := g.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))) hp.1
        (extendsFromSpines_of_leftFibration hW hp.1 hpart) (initial _ (hu x))

end LanglandsTheory

end
