import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourActs
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ColourSupport
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StepClasses
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitChains
import Canon.Lemmas.LanglandsSpectral.HK.Family.TransportIndependence

/-!
# The value carried to the trivial modification

The map of trivial modifications carries a point along the Hecke map to the identity of the
colour; transport does the same up to homotopy.  So a sheaf with the value of a colour on the
trivial modifications has the class of that value pulled back along the chains of one colour of
the trivial modifications.

## Main results

* `LanglandsTheory.exists_homotopy_of_paths`: two paths over an edge from equal points.
* `LanglandsTheory.dgPointsMap_colourChains`: chains over the identity of the colour, as points.
* `LanglandsTheory.sheafClass_eq_partClass_of_trivialValue`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsTheory.Hecke (NatOver)

noncomputable section

namespace LanglandsTheory

/-- **Two paths over one edge from equal points have homotopic ends.** -/
theorem exists_homotopy_of_paths {S B W K : SSet.{u}} {ω : W ⟶ S} {β : W ⟶ B}
    (hW : leftFibrations (lift ω β)) (E : (Δ[1] : SSet.{u}) ⟶ S) {t : S _⦋0⦌}
    (ht : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ E =
      (SSet.const t : (Δ[1] : SSet.{u}) ⟶ S))
    (b : K ⟶ B) {h h' : K ⊗ (Δ[1] : SSet.{u}) ⟶ W} (hω : h ≫ ω = snd _ _ ≫ E)
    (hω' : h' ≫ ω = snd _ _ ≫ E) (hβ : h ≫ β = fst _ _ ≫ b) (hβ' : h' ≫ β = fst _ _ ≫ b)
    (h₀ : ι₀ ≫ h = ι₀ ≫ h') :
    ∃ H : K ⊗ (Δ[1] : SSet.{u}) ⟶ W, H ≫ ω = SSet.const t ∧ H ≫ β = fst _ _ ≫ b ∧
      ι₀ ≫ H = ι₁ ≫ h ∧ ι₁ ≫ H = ι₁ ≫ h' := by
  have e₂ : stdSimplex.δ 2 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.{u}.δ_comp_σ_succ (i := 1)
  have e₁ : stdSimplex.δ 1 ≫ stdSimplex.σ 1 = 𝟙 (Δ[1] : SSet.{u}) :=
    stdSimplex.{u}.δ_comp_σ_self (i := 1)
  have e₀ : stdSimplex.δ 0 ≫ stdSimplex.σ 1 =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) := by
    ext d z
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change Fin.predAbove (1 : Fin 2)
      (Fin.succAbove (0 : Fin 3) (SSet.stdSimplex.asOrderHom z i)) = 1
    generalize SSet.stdSimplex.asOrderHom z i = x
    fin_cases x <;> rfl
  let G : K ⊗ (Δ[2] : SSet.{u}) ⟶ S ⊗ B :=
    lift (snd _ _ ≫ stdSimplex.σ 1 ≫ E) (fst _ _ ≫ b)
  obtain ⟨L, hL, hL₂, hL₁⟩ := hW.exists_triangle_lift₀ G h h' (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [G, Category.assoc, lift_fst, hω, whiskerLeft_snd_assoc, reassoc_of% e₂]
      · simp only [G, Category.assoc, lift_snd, hβ, whiskerLeft_fst_assoc]) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [G, Category.assoc, lift_fst, hω', whiskerLeft_snd_assoc, reassoc_of% e₁]
      · simp only [G, Category.assoc, lift_snd, hβ', whiskerLeft_fst_assoc]) h₀
  have hLω : L ≫ ω = snd _ _ ≫ stdSimplex.σ 1 ≫ E := by
    simpa only [G, Category.assoc, lift_fst] using hL =≫ fst _ _
  have hLβ : L ≫ β = fst _ _ ≫ b := by
    simpa only [G, Category.assoc, lift_snd] using hL =≫ snd _ _
  have h₁ : (ι₀ : K ⟶ _) ≫ K ◁ stdSimplex.δ (0 : Fin 3) = ι₁ ≫ K ◁ stdSimplex.δ 2 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, whiskerLeft_fst, ι₀_fst, ι₁_fst]
    · simp only [Category.assoc, whiskerLeft_snd, ι₀_snd_assoc, ι₁_snd_assoc, SSet.const_comp]
      exact congrArg SSet.const (SSet.stdSimplex.obj₀Equiv.injective rfl)
  have h₂ : (ι₁ : K ⟶ _) ≫ K ◁ stdSimplex.δ (0 : Fin 3) = ι₁ ≫ K ◁ stdSimplex.δ 1 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, whiskerLeft_fst]
    · simp only [Category.assoc, whiskerLeft_snd, ι₁_snd_assoc, SSet.const_comp]
      exact congrArg SSet.const (SSet.stdSimplex.obj₀Equiv.injective rfl)
  refine ⟨K ◁ stdSimplex.δ 0 ≫ L, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hLω, whiskerLeft_snd_assoc, reassoc_of% e₀, ht, SSet.comp_const]
  · rw [Category.assoc, hLβ, whiskerLeft_fst_assoc]
  · rw [reassoc_of% h₁, hL₂]
  · rw [reassoc_of% h₂, hL₁]

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)
  (hW : leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))

/-- The chains with roots over the identity of the colour as chains over it. -/
abbrev colourFibreChains (n : ℕ) :
    (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber
      (ColourOperation.toFactorisation.obj (colourIdentity.{u} n)) ⥤
        RootedColourChain.{u, u + 1} k H X where
  obj a := ⟨colourIdentity n, a.1, a.2⟩
  map φ := Hecke.colourHom φ
  map_id _ := RootedColourChain.Hom.ext' rfl rfl
  map_comp φ ψ := RootedColourChain.Hom.ext' (g := Hecke.colourHom φ ≫ Hecke.colourHom ψ)
    (Category.id_comp _).symm rfl

omit [CharZero k] in
/-- Chains over the identity of the colour read as chains over colours. -/
theorem keptColourChains_eq {T : SSet.{u + 1}} (n : ℕ)
    (f : T ⟶ pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X))
    (q : T ⟶ (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (ColourOperation.toFactorisation.obj (colourIdentity.{u} n))).points)
    (h₁ : f ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm (colourIdentity.{u} n)))
    (h₂ : f ≫ pullback.snd _ _ ≫ automorphicPoints.toChains k H X =
      q ≫ nerveMap (Functor.Fiber.fiberInclusion
        (p := RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _)
        (S := ColourOperation.toFactorisation.obj (colourIdentity.{u} n)))) :
    f ≫ keptColourChains k H X = q ≫ nerveMap (colourFibreChains n) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) t
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) t
  have key : ∀ {m : ℕ} {τ : ComposableArrows ColourOperation.{u + 1} m}
      {c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) m}
      (z : ComposableArrows ((RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber
        (ColourOperation.toFactorisation.obj (colourIdentity.{u} n))) m)
      (_ : τ = (CategoryTheory.Functor.const _).obj (colourIdentity.{u} n))
      (_ : c = z ⋙ Functor.Fiber.fiberInclusion) (h),
      RootedColourChain.ofChains τ c h = z ⋙ colourFibreChains n := by
    rintro m _ _ z rfl rfl h
    rfl
  exact key (q.app d t) e₁ e₂ (keptColourChains_compat k H X d (f.app d t))

omit [CharZero k] in
/-- **The comparison of points over the identity of a colour commutes with that of chains.** -/
theorem dgPointsMap_colourChains :
    Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (Hecke.colourChains χ hχ
        (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
        hR hR' (colourIdentity.{u} 0))) ≫
      (operationSpaceIso χ hχ hG (colourIdentity.{u} 0).whole).hom =
    (Hecke.fibreSpaceIso hR hR' (isPullback_localChains k H X) hW
        (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))).hom ≫
      keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} 0) := by
  let e₁ := (Hecke.fibreSpaceIso hR hR' (isPullback_localChains k H X) hW
    (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))).hom
  let e₂ := (operationSpaceIso χ hχ hG (colourIdentity.{u} 0).whole).hom
  let K := keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} 0)
  let F := ClassicalPrestack.deRhamMap (Hecke.colourChains χ hχ
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    hR hR' (colourIdentity.{u} 0))
  change Prestack.dgPointsMap F ≫ e₂ = e₁ ≫ K
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  have hbase : (Prestack.dgPointsMap F ≫ e₂) ≫ pullback.snd _ _ ≫ globalBase χ hχ =
      (e₁ ≫ K) ≫ pullback.snd _ _ ≫ globalBase χ hχ := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (operationSpaceIso_hom_base χ hχ hG _)).trans (Prestack.dgPointsMap_algebra F))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (e₁ ≫ ·) (keptPointsAt_base algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
      _)).trans (Hecke.fibreSpaceIso_hom_base hR hR' (isPullback_localChains k H X) hW _))).symm
  refine pullback.hom_ext ?_
    (((Category.assoc _ _ _).trans hbase).trans (Category.assoc _ _ _).symm)
  refine points_hom_ext (isPullback_globalChains χ hχ) ?_ ?_ ?_
  · simp only [Category.assoc]
    have hι : Prestack.dgPointsMap F ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
        (Prestack.dgPoints _).ι ≫ fst _ _ ≫ Prestack.Hom.points F := by
      rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
    refine ((congrArg (Prestack.dgPointsMap F ≫ ·)
      (operationSpaceIso_hom_chains χ hχ hG _)).trans ((reassoc_of% hι) _)).trans ?_
    refine Eq.trans ?_ (congrArg (e₁ ≫ ·) (keptPointsAt_chains 0 χ hχ)).symm
    rw [← Category.assoc e₁, ← Category.assoc (e₁ ≫ keptSource 0),
      keptColourChains_eq hR hR' 0 (e₁ ≫ keptSource 0)
        ((Prestack.dgPoints (operationFibre (RootedChainPoint.toBase k H X) hR hR'
          (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))).deRham).ι ≫
          fst _ _ ≫ ClassicalPrestack.deRhamPoints _) ?_ ?_]
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).symm
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _)
        (ClassicalPrestack.isPullback_deRhamPoints _).w.symm).trans rfl)
    · exact (Category.assoc _ _ _).trans ((congrArg (e₁ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ((pullback.lift_fst _ _ _).trans
          (SSet.comp_const _ _))))).trans (SSet.comp_const _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (e₁ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd_assoc _ _ _ _)).trans ?_))).trans
          (Hecke.fibreSpaceIso_hom_chains hR hR' (isPullback_localChains k H X) hW _))
      exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (pullback.lift_snd_assoc _ _ _ _)
  · simp only [Category.assoc]
    have h : ∀ {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {T : SSet.{u + 1}}
        (g : T ⟶ operationPoints (globalOperations χ hχ) ρ),
        g ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toOperation χ hχ =
          SSet.const (nerveEquiv.symm ρ) := fun g =>
      (congrArg (g ≫ ·) pullback.condition.symm).trans
        ((congrArg (g ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
    exact ((Category.assoc _ _ _).symm.trans (h (Prestack.dgPointsMap F ≫ e₂))).trans
      ((Category.assoc _ _ _).symm.trans (h (e₁ ≫ K))).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (_ ≫ ·) pullback.condition).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) pullback.condition).symm)
    exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ toAnimated k) ((Category.assoc _ _ _).trans hbase)))).trans
        ((congrArg (· ≫ toAnimated k) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _))

/-- The Hecke map to the colour as a map of parts of its chain. -/
abbrev toColourPartHom :
    (⟨0, 0, 1, le_rfl, Fin.zero_le 1, ModuleOperation.modulePosition _⟩ :
      SubOperation HeckeActionOperad.toFinPtd (ComposableArrows.mk₁ (heckeMap.{u + 1} 0))) ⟶
      ⟨0, 0, 0, le_rfl, le_rfl, algebraEmbedding.toFun _ (onlyColour.{u + 1} 0)⟩ :=
  ⟨le_rfl, le_rfl, Fin.zero_le 1, rfl⟩

omit [CharZero k] in
/-- **The map of trivial modifications and transport have homotopic ends.** -/
theorem exists_unitMap_homotopy
    (T : PartTransport (globalOperations χ hχ) (globalBase χ hχ) toColourPartHom.{u}) :
    ∃ r : (Prestack.dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :
      SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        operationPoints (globalOperations χ hχ) (colourIdentity.{u} 0).whole,
      r ≫ operationPoints.base (globalOperations χ hχ) (globalBase χ hχ) _ =
          fst _ _ ≫
            Prestack.dgPoints.algebra (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham ∧
        ι₀ ≫ r = (operationSpaceIso χ hχ hG (droppedOperation.{u} 0)).hom ≫
          InsertionData.SingleInsertion.unitMap (unitSingle.{u + 1} 0)
            (leftFibrations_globalOperations χ hχ hG) (unitPoints χ hχ 0)
            (unitPoints_operations χ hχ 0) (unitPoints_algebras χ hχ 0) ∧
        ι₁ ≫ r = (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ 0 hG)) ≫
          (operationSpaceIso χ hχ hG (actedOperation.{u} 0)).hom) ≫ T.target := by
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 1 :=
    ComposableArrows.mk₁ (heckeMap.{u + 1} 0)
  let f := toColourPartHom.{u}
  have hf : (SubOperation.toOperation σ).map f = actedToColour := Operation.Hom.ext rfl rfl
  let e₁ := (operationSpaceIso χ hχ hG (droppedOperation.{u} 0)).hom
  let g := Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ 0 hG)) ≫
    (operationSpaceIso χ hχ hG (actedOperation.{u} 0)).hom
  let I := unitSingle.{u + 1} 0
  let hu := leftFibrations_globalOperations χ hχ hG
  let carry := InsertionData.SingleInsertion.carry I hu (unitPoints χ hχ 0)
    (unitPoints_operations χ hχ 0) (unitPoints_algebras χ hχ 0)
  let h : (Prestack.dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :
      SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ _ := e₁ ▷ _ ≫ carry
  let h' : (Prestack.dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :
      SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ _ := g ▷ _ ≫ T.path
  let E : (Δ[1] : SSet.{u + 1}) ⟶ nerve (Operation HeckeActionOperad.toFinPtd.{u + 1}) :=
    I.insertArrow ≫ nerveMap (unitInsertion.{u + 1} 0).toBaseOperation
  have hE : partEdge f ≫ nerveMap (SubOperation.toOperation σ) = E := by
    refine (Hecke.partEdge_toOperation f).trans (Eq.trans ?_
      (SSet.yonedaEquiv_symm_comp _ _).symm)
    refine congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₁ rfl rfl ?_)
    exact hf.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hg : g ≫ operationPoints.base (globalOperations χ hχ) (globalBase χ hχ) _ =
      Prestack.dgPoints.algebra (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (operationSpaceIso_hom_base χ hχ hG _)).trans
      (Prestack.dgPointsMap_algebra _))
  obtain ⟨Hω, hH, hHb, hH₀, hH₁⟩ := exists_homotopy_of_paths
    (t := nerveEquiv.symm (colourIdentity.{u} 0).whole) hu E (by
      rw [← hE, SSet.const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
    (Prestack.dgPoints.algebra (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham)
    (h := h) (h' := h')
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (InsertionData.SingleInsertion.carry_ω I hu (unitPoints χ hχ 0)
        (unitPoints_operations χ hχ 0) (unitPoints_algebras χ hχ 0))).trans
      (whiskerRight_snd_assoc _ _ _)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.path_toOperation.trans
      (congrArg (snd _ _ ≫ ·) hE))).trans (whiskerRight_snd_assoc _ _ _)))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (InsertionData.SingleInsertion.carry_β I hu (unitPoints χ hχ 0)
        (unitPoints_operations χ hχ 0) (unitPoints_algebras χ hχ 0))).trans
      ((whiskerRight_fst_assoc _ _ _).trans
        (congrArg (fst _ _ ≫ ·) (operationSpaceIso_hom_base χ hχ hG _)))))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) T.path_base).trans
      ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) hg))))
    (by
      refine (show ι₀ ≫ h = e₁ ≫ ι₀ ≫ carry from rfl).trans ?_
      refine Eq.trans ?_ (show g ≫ ι₀ ≫ T.path = ι₀ ≫ h' from rfl)
      refine (congrArg (e₁ ≫ ·) (InsertionData.SingleInsertion.ι₀_carry I hu (unitPoints χ hχ 0)
        (unitPoints_operations χ hχ 0) (unitPoints_algebras χ hχ 0))).trans
        (Eq.trans ?_ (congrArg (g ≫ ·) T.ι₀_path).symm)
      refine Eq.trans ?_ (congrArg (· ≫ pullback.snd _ _)
        (operationSpaceIso_middleMap χ hχ 0 hG))
      exact ((Category.assoc _ _ _).trans (congrArg (e₁ ≫ ·) (pullback.lift_snd _ _ _))).symm)
  let r : (Prestack.dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :
      SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        operationPoints (globalOperations χ hχ) (colourIdentity.{u} 0).whole :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) Hω
      ((SSet.comp_const _ _).trans hH.symm)
  have hr₀ : ι₀ ≫ r = e₁ ≫ InsertionData.SingleInsertion.unitMap I hu (unitPoints χ hχ 0)
      (unitPoints_operations χ hχ 0) (unitPoints_algebras χ hχ 0) := by
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _))).trans
      (hH₀.trans ((show ι₁ ≫ h = e₁ ≫ ι₁ ≫ carry from rfl).trans ?_))
    exact ((Category.assoc _ _ _).trans (congrArg (e₁ ≫ ·) (pullback.lift_snd _ _ _))).symm
  have hr₁ : ι₁ ≫ r = g ≫ T.target := by
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine ((Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _))).trans
      (hH₁.trans ((show ι₁ ≫ h' = g ≫ ι₁ ≫ T.path from rfl).trans ?_))
    exact (congrArg (g ≫ ·) T.ι₁_path).trans (Category.assoc _ _ _).symm
  exact ⟨r, (pullback.lift_snd_assoc _ _ _ _).trans hHb, hr₀, hr₁⟩

variable {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)

/-- **A sheaf with the value of the colour on trivial modifications has the class of that value
pulled back along their chains of one colour.** -/
theorem sheafClass_eq_partClass_of_trivialValue
    (hx₁ : (colourPart.{u} 0).leaves.card = 1)
    {ζ : (chainPrestack χ hχ hG (droppedOperation.{u} 0)).toBasedCategory ⥤ᵇ
      (operationFibre (RootedChainPoint.toBase k H X) hR hR'
        (ColourOperation.toFactorisation.obj (colourIdentity.{u} 0))).toBasedCategory}
    (hζ : NatOver actedToColour (trivialFibreMap χ hχ 0 hG)
      (ζ.comp (Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) hR hR' (colourIdentity 0))))
    (x : (Prestack.QCoh (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :
      SSet.{u + 1}) _⦋0⦌)
    (hx : (homVertexEquiv _ _).symm x.1.1.1 = trivialValue hχ hG hv₀) :
    Prestack.sheafClass x =
      HeckeAction.partClass (hlift := hR) (hfac := hR') (isPullback_localChains k H X) hW hv₀
        (colourPart.{u} 0) hx₁ ζ := by
  have hiso := isIso_keptPointsAt_keptColourDgPoints χ hχ (colourIdentity.{u} 0)
  -- the transport of the Hecke map to its colour
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 1 :=
    ComposableArrows.mk₁ (heckeMap.{u + 1} 0)
  let f := toColourPartHom.{u}
  have hf : (SubOperation.toOperation σ).map f = actedToColour := Operation.Hom.ext rfl rfl
  obtain ⟨T, hT⟩ := Hecke.exists_partTransport_transport
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
    (isPullback_globalChains χ hχ) (leftFibrations_globalPoints χ hχ hG) f
  obtain ⟨r, hr, hr₀, hr₁⟩ := exists_unitMap_homotopy hχ hG T
  let e₁ := (operationSpaceIso χ hχ hG (droppedOperation.{u} 0)).hom
  let g := Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (trivialFibreMap χ hχ 0 hG)) ≫
    (operationSpaceIso χ hχ hG (actedOperation.{u} 0)).hom
  let K := inv (keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} 0))
  let bL := operationPoints.base
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
    ((KeptOperation.toKept algebraEmbedding).obj (colourIdentity.{u} 0))
  have hKb : K ≫ bL =
        operationPoints.base (globalOperations χ hχ) (globalBase χ hχ) _ :=
    (IsIso.inv_comp_eq _).2 (keptPointsAt_base algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) _).symm
  have hrb : (r ≫ K) ≫ bL = fst _ _ ≫
      Prestack.dgPoints.algebra (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :=
    (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hKb).trans hr)
  have hgb : ∀ j : (Prestack.dgPoints
      (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham : SSet.{u + 1}) ⟶ _ ⊗ Δ[1],
      j ≫ fst _ _ = 𝟙 _ → (j ≫ r ≫ K) ≫ bL =
        Prestack.dgPoints.algebra (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :=
    fun j hj => by rw [Category.assoc, hrb, reassoc_of% hj]
  -- the value on the global points over the identity of the colour
  let G := Hecke.pulledSheaf hv₀ (colourPart.{u} 0) hx₁
    ((operationSpaceIso χ hχ hG (colourIdentity.{u} 0).whole).hom ≫ K)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hKb).trans
      (operationSpaceIso_hom_base χ hχ hG _)))
  let R : (Prestack.dgPoints (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham :
      SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        partSpace (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourPart.{u} 0) := r ≫ K
  have hRb : R ≫ partSpace.base _ (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
      (colourPart.{u} 0) = fst _ _ ≫
        Prestack.dgPoints.algebra (chainPrestack χ hχ hG (droppedOperation.{u} 0)).deRham := hrb
  have hclass := HeckeAction.sheafClass_pulledSheaf_eq_of_homotopy hv₀ (y := colourPart.{u} 0) hx₁
    (g₀ := ι₀ ≫ R) (g₁ := ι₁ ≫ R) (by rw [Category.assoc, hRb, ι₀_fst_assoc])
    (by rw [Category.assoc, hRb, ι₁_fst_assoc]) R hRb rfl rfl
  refine Eq.trans ?_ (hclass.trans ?_)
  · refine congrArg Prestack.sheafClass (HeckeAction.sheaf_ext (hx.trans ?_))
    refine Eq.trans ?_ (Hecke.sectionMap_pulledSheaf hv₀ (colourPart.{u} 0) hx₁ _ _).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·)
      (Category.assoc r K (Hecke.partPoint (colourPart.{u} 0) ≫ v₀))).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ K ≫
          Hecke.partPoint (colourPart.{u} 0) ≫ v₀) hr₀)))).symm
    exact (Category.assoc _ _ _).symm
  · let Φ := (trivialFibreMap χ hχ 0 hG).comp (operationTransport (HeckeChain.toBase χ hχ)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
      ((SubOperation.toOperation σ).map f))
    have h₁ : Prestack.pullbackClass (ClassicalPrestack.deRhamMap Φ) (Prestack.sheafClass G) =
        Prestack.pullbackClass (ClassicalPrestack.deRhamMap (ζ.comp (Hecke.colourChains χ hχ
          (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
          hR hR' (colourIdentity 0)))) (Prestack.sheafClass G) :=
      NatOver.pullbackClass_eq ((NatOver.transport (trivialFibreMap χ hχ 0 hG) _).factor hζ
        ((Category.comp_id _).trans hf)) _
    refine Eq.trans (congrArg Prestack.sheafClass (HeckeAction.sheaf_ext ?_))
      (((Prestack.pullbackClass_sheafClass _ _).symm.trans
        (h₁.trans (Prestack.pullbackClass_sheafClass _ _))).trans ?_)
    · refine (Hecke.sectionMap_pulledSheaf hv₀ (colourPart.{u} 0) hx₁ _ _).trans (Eq.trans ?_
        ((HeckeAction.sectionMap_underlyingPullback _ _).trans (congrArg (_ ≫ ·)
          (Hecke.sectionMap_pulledSheaf hv₀ (colourPart.{u} 0) hx₁ _ _))).symm)
      refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·)
        (Category.assoc r K (Hecke.partPoint (colourPart.{u} 0) ≫ v₀))).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ K ≫
            Hecke.partPoint (colourPart.{u} 0) ≫ v₀) hr₁).trans ?_)))
      refine (congrArg (· ≫ K ≫ Hecke.partPoint (colourPart.{u} 0) ≫ v₀)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hT).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            ((congrArg Prestack.dgPointsMap (Hecke.deRhamMap_comp _ _)).trans
              (Prestack.dgPointsMap_comp _ _)).symm))))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
    · refine HeckeAction.sheafClass_eq_partClass (isPullback_localChains k H X) hW hv₀
        (colourPart.{u} 0) hx₁ ζ ?_
      refine ((HeckeAction.sectionMap_underlyingPullback _ _).trans (congrArg (_ ≫ ·)
        (Hecke.sectionMap_pulledSheaf hv₀ (colourPart.{u} 0) hx₁ _ _))).trans ?_
      refine (congrArg (· ≫ _) ((congrArg Prestack.dgPointsMap
        (Hecke.deRhamMap_comp ζ _)).trans (Prestack.dgPointsMap_comp _ _))).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (Prestack.dgPointsMap
        (ClassicalPrestack.deRhamMap ζ) ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
      refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (dgPointsMap_colourChains hχ hG hR hR' hW)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            (@IsIso.hom_inv_id_assoc _ _ _ _ _ hiso _ _)))))

end LanglandsTheory

end
