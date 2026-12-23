import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ColourValue
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.PrescribedEdges
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ProjectionTransport

/-!
# Transports of the tuples with a given colour along the Hecke map and the projection

In a coCartesian automorphic family with universal lifts let a colour be given, with an arrow from
the empty tuple to the pullback of its value along the trivial modification with all edges
coCartesian, such that this pullback is bijective on arrows out of the values of universal edges
along the Hecke map out of tuples with this colour into the pullbacks from their ends.  Then every
family of tuples with this colour has transports along the Hecke map and along the projection with
the same ends.

## Main results

* `LanglandsTheory.colourValue`: the value of a colour on the global points of its operation.
* `LanglandsTheory.exists_transports_of_colour`: the two transports.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

/-- The colour as the output of the identity. -/
abbrev colourIdentity (n : ℕ) : ColourOperation.{u + 1} :=
  ⟨heckeObject n, heckeObject n, 𝟙 _, onlyColour.{u + 1} n⟩

/-- The colours of the tuple with one colour, as a chain. -/
abbrev colourChain (n : ℕ) : ComposableArrows FactorisationOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ (algebraPart.obj (heckeObject.{u + 1} n))

/-- Its only part. -/
abbrev colourPart (n : ℕ) :
    SubOperation FactorisationOperad.toFinPtd.{u + 1} (colourChain.{u} n) :=
  ⟨0, 0, 0, le_rfl, le_rfl, onlyColour.{u + 1} n⟩

/-- The chain of colours has one part. -/
theorem eq_colourPart (n : ℕ)
    (x : SubOperation FactorisationOperad.toFinPtd.{u + 1} (colourChain.{u} n)) :
    x = colourPart n := by
  obtain ⟨f, l, la, h₁, h₂, r⟩ := x
  obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : la = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact congrArg (SubOperation.mk (0 : Fin 1) 0 0 h₁ h₂) (Subsingleton.elim (α := Fin 1) _ _)

/-- The part lies over the identity of the colour. -/
theorem colourPart_toOperation (n : ℕ) :
    (SubOperation.toOperation (colourChain.{u} n)).obj (colourPart n) =
      (KeptOperation.toKept algebraEmbedding.{u + 1}).obj (colourIdentity n) :=
  congrArg (fun f => Operation.mk (π := FactorisationOperad.toFinPtd.{u + 1})
      (algebraPart.obj (heckeObject.{u + 1} n)) (algebraPart.obj (heckeObject.{u + 1} n)) f
      (onlyColour.{u + 1} n))
    (((colourChain.{u} n).map_id _).trans (algebraPart.map_id _).symm)

/-- The part has one position. -/
theorem colourPart_toFinPtd (n : ℕ) :
    (SubOperation.toFinPtd (colourChain.{u} n)).obj (colourPart n) = FinPtd.of 1 := by
  refine congrArg FinPtd.of ?_
  refine (congrArg Finset.card (Finset.eq_univ_iff_forall.2 fun a => ?_)).trans
    (Fintype.card_fin 1)
  refine SubOperation.mem_leaves.2 ?_
  rw [show (colourChain.{u} n).map (homOfLE (colourPart.{u} n).le_last) = 𝟙 _ from
    (colourChain.{u} n).map_id _, positionMap_id]
  exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀)

/-- The value of a colour on the global points over its operation. -/
def colourValue :
    (unitSingle.{u + 1} n).colourPoints (globalOperations χ hχ) ⟶ moduleFamily k :=
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (colourIdentity n)
  keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (colourIdentity n) ⟨_, v₀, hv₀⟩ (colourPart n)
    (colourPart_toOperation n)

/-- **Transports with a given colour along the Hecke map and the projection.** -/
theorem exists_transports_of_colour (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (lift : ∀ x : (globalHeckeSheaves χ hχ) _⦋0⦌,
      IsHalfTwistedOnCurve χ hχ x ∧
          IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x) →
        ∀ f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌,
          (nerve HeckeActionOperad.{u + 1}).δ 1 f = (globalProjection χ hχ).app _ x →
            ∃ e, (globalHeckeSheaves χ hχ).δ 1 e = x ∧
              (IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 0 e) ∧
                IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _
                  ((globalHeckeSheaves χ hχ).δ 0 e))) ∧
              (globalProjection χ hχ).app _ e = f ∧ IsUniversalGlobalEdge χ hχ e)
    (initial : ∀ e, IsUniversalGlobalEdge χ hχ e → IsInitialGlobalEdge χ hχ e)
    {Θ : Δ[1] ⊗ (unitSingle.{u + 1} n).dropFibre (globalOperations χ hχ) ⟶ moduleFamily k}
    (hΘ : Θ ≫ moduleFamilyProj k = CartesianMonoidalCategory.lift
      (snd _ _ ≫ pullback.snd _ _ ≫ globalBase χ hχ) (fst _ _ ≫ InsertionData.emptyToOne))
    (hΘ₁ : CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ Θ =
      (unitSingle.{u + 1} n).unitMap (leftFibrations_globalOperations χ hχ hG) (unitPoints χ hχ n)
        (unitPoints_operations χ hχ n) (unitPoints_algebras χ hχ n) ≫ colourValue χ hχ n hv₀)
    (hΘc : ∀ e, IsCoCartesianEdge (moduleFamilyProj k) (Θ.app (op ⦋1⦌) e))
    (hsupp : ∀ (v : partPoints (globalOperations χ hχ)
        (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) ⟶
          moduleFamily k)
      (hv : IsCorrespondenceSection (globalOperations χ hχ) (globalBase χ hχ) (moduleFamilyProj k)
        (InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase) v),
      IsUniversalGlobalEdge χ hχ ⟨_, v, hv⟩ →
      (globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1
          (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
            (moduleFamilyProj k) (op ⦋1⦌))) =
        (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
          (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
          (op ⦋0⦌)) →
      IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1
          (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
            (moduleFamilyProj k) (op ⦋1⦌))) ∧
        IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1
          (⟨_, v, hv⟩ : CorrespondenceSimplex (globalOperations χ hχ) (globalBase χ hχ)
            (moduleFamilyProj k) (op ⦋1⦌)))) →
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
          (sectionsIndex (moduleFamilyProj k) _).IsHomLift ψ r ∧ P.map r = g)
    {T : SSet.{u + 1}} (i : T ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1}))
    (hi : i ≫ globalAutomorphicFamily.proj χ hχ =
      SSet.const (nerveEquiv.symm (heckeObject.{u + 1} n)))
    (hc : i ≫ globalAutomorphicFamily.keepColours χ hχ ≫ (automorphicFamily k H X).ι =
      SSet.const (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (op ⦋0⦌))) :
    ∃ h g : T ⊗ Δ[1] ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1}),
      (h ≫ globalAutomorphicFamily.proj χ hχ =
          snd T Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (heckeMap.{u + 1} n)) ∧
        ι₀ ≫ h = i ∧ ∀ x : T _⦋0⦌, IsLocallyCoCartesianEdge (globalAutomorphicFamily.proj χ hχ)
          (h.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)))) ∧
      (g ≫ globalAutomorphicFamily.proj χ hχ =
          snd T Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (projectionMap.{u + 1} n)) ∧
        ι₀ ≫ g = i ∧ ∀ x : T _⦋0⦌, IsLocallyCoCartesianEdge (globalAutomorphicFamily.proj χ hχ)
          (g.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)))) ∧
      ι₁ ≫ g = ι₁ ≫ h := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (colourIdentity n)
  have hp : IsCoCartesianFamily (moduleFamilyProj k) := isCoCartesianFamily_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_globalOperations χ hχ hG
  let f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌ := ComposableArrows.mk₁ (heckeMap.{u + 1} n)
  have hf₁ : (nerve HeckeActionOperad.{u + 1}).δ 1 f = nerveEquiv.symm (heckeObject.{u + 1} n) :=
    ComposableArrows.ext₀ rfl
  have hedge : ∀ x : T _⦋0⦌, ∃ e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌,
      (globalAutomorphicFamily χ hχ : SSet.{u + 1}).δ 1 e = i.app _ x ∧
      (globalAutomorphicFamily.proj χ hχ).app _ e = f ∧ IsUniversalGlobalEdge χ hχ e.1 := fun x => by
    obtain ⟨e, he₁, he₀, hef, he⟩ := lift (i.app _ x).1
      ((vertex_mem_fullSubcomplex_iff _).1 (i.app _ x).2) f
      (hf₁.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) x).symm)
    have hx := he₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 (i.app _ x).2
    exact ⟨⟨e, mem_fullSubcomplex_of_edge (Edge.mk' e) hx he₀⟩, Subtype.ext he₁, hef, he⟩
  choose e he₁ hef heu using hedge
  have hec : ∀ x, IsLocallyCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) (e x) := fun x =>
    isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_fullSubcomplex
      (fillsHornsOverEdge_of_isInitialEdge (e := (e x).1) hp.1
        (extendsFromSpines_of_leftFibration hW hp.1 hpart) (initial _ (heu x))))
  obtain ⟨h, h₀, hh, hhe⟩ := exists_transport_with_components hA i (SSet.yonedaEquiv.symm f)
    (hi.trans (congrArg SSet.const
      ((InfinityCat.yonedaEquiv_symm_app_zero f).trans hf₁).symm)) e he₁
    (fun x => (hef x).trans (Equiv.apply_symm_apply _ _).symm)
    (fun x => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2 (hec x))
  have hcolour : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d) (Y : SSet.{u + 1})
      (c : Y ⟶ partPoints (globalOperations χ hχ) (i.app d t).1.1)
      (hk : (c ≫ pullback.snd _ _) ≫ globalOperations χ hχ =
        SSet.const (nerveEquiv.symm (unitSingle.{u + 1} n).colourOperation)),
      c ≫ (i.app d t).1.2.1 = pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
        (c ≫ pullback.snd _ _) ((SSet.comp_const _ _).trans hk.symm) ≫
          colourValue χ hχ n hv₀ := fun d t Y c hk =>
    comp_eq_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (colourIdentity n)
      ⟨_, v₀, hv₀⟩ (colourPart n) (colourPart_toOperation n)
      (fun _ _ h => colourOperation_whole_injective h) (eq_colourPart n) (i.app d t).1
      (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (ConcreteCategory.congr_hom (NatTrans.congr_app hc d) t) c hk
  obtain ⟨g, hg, hg₀, hg₁, hgc⟩ := exists_projectionTransport χ hχ hG n initial
    (keptValue_proj algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (colourIdentity n)
      ⟨_, v₀, hv₀⟩ (colourPart n) (colourPart_toOperation n) (colourPart_toFinPtd n))
    (isCoCartesianEdge_keptValue algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (colourIdentity n)
      ⟨_, v₀, hv₀⟩ (colourPart n) (colourPart_toOperation n))
    hΘ hΘ₁ hΘc i hi hcolour h hh h₀ (fun x => (hhe x).symm ▸ heu x)
    (fun x v hv hx => hsupp v hv (hx ▸ (hhe x).symm ▸ heu x) (by
      rw [← hx, hhe x]
      exact (congrArg (fun y : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋0⦌ =>
        (globalHeckeSheaves.keepColours χ hχ).app _ y.1) (he₁ x)).trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋0⦌)) x).trans
            (const_app_zero _ _))) (by
      rw [← hx, hhe x, show (globalHeckeSheaves χ hχ).δ 1 (e x).1 = (i.app _ x).1 from
        congrArg Subtype.val (he₁ x)]
      exact (vertex_mem_fullSubcomplex_iff _).1 (i.app _ x).2))
  exact ⟨h, g, ⟨hh, h₀, fun x => (hhe x).symm ▸ hec x⟩, ⟨hg, hg₀, hgc⟩, hg₁⟩

end LanglandsTheory

end
