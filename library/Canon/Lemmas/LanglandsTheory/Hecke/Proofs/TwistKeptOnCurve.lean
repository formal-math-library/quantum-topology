import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalUniversalEdges
import Canon.Lemmas.LanglandsTheory.Hecke.ChainSigns
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PartLoops

/-!
# Universal values keep the half twist on the curve

When the chains on the curve and on discs are cofibred in groupoids over operations and algebras,
changing the signs of all roots of chains on the curve is an element of the centre of each fibre,
trivial on the fibres over other outputs than the module.  Its loops over the module are those at
which the half twist on the curve is asked, so the end of an edge with universal values is
half-twisted on the curve when its start is.

## Main results

* `LanglandsTheory.Hecke.isHalfTwistedOnCurve_end`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad SSet LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

variable
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! ξ : b ⟶ c, (HeckeChain.toBase χ hχ).map ξ = w ∧ φ ≫ ξ = g)

include hlift hfac in
/-- Chains cofibred in groupoids give a left fibration of nerves. -/
theorem leftFibrations_toBase : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)) :=
  leftFibrations_nerveMap_of_existsUnique _ hlift fun φ _ g w h => hfac φ g w h

include hlift hfac in
/-- The points of the global spaces form a left fibration. -/
theorem leftFibrations_toOperation :
    leftFibrations (lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ)) := by
  rw [show lift (globalAutomorphicPoints.toOperation χ hχ)
    (globalAutomorphicPoints.toAlgebras χ hχ) = (globalAutomorphicPoints χ hχ).hom from
      CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)]
  exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ _).flip (leftFibrations_toBase χ hχ hlift @hfac)

/-- The loops of the sign of all roots lie in the fibre of a part. -/
abbrev partSignLoop {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
    (x : SubOperation HeckeActionOperad.toFinPtd σ) :=
  signLoop hlift hfac (ε := fun b => (curveSign χ hχ).app b.1) (partOperation x)
    (fun b => toBase_map_curveSign χ hχ b.1) (fun φ => ((curveSign χ hχ).naturality φ.1).symm)
    (fun b => curveSign_comp_self χ hχ b.1)

/-- Off the module the sign of all roots of chains on the curve is trivial. -/
theorem curveSign_app_eq_id (c : HeckeChain χ hχ)
    (h : ((HeckeChain.toBase χ hχ).obj c).1.root ≠
      ModuleOperation.modulePosition ((HeckeChain.toBase χ hχ).obj c).1.tgt) :
    (curveSign χ hχ).app c = 𝟙 c := by
  rcases c with A | B
  · exact absurd rfl h
  · rfl

/-- Along a loop in the space of an operation the chains lie over it. -/
theorem toBase_fst_eq_of_operationPoints {ρ : HeckeOperation.{u}}
    (e : (operationPoints (globalOperations χ hχ) ρ) _⦋1⦌) (i : Fin 2) :
    ((HeckeChain.toBase χ hχ).obj (((globalAutomorphicPoints.toChains χ hχ).app _
      ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
        ((pullback.snd _ (globalOperations χ hχ)).app _ e)) :
        ComposableArrows (HeckeChain χ hχ) 1).obj i)).1 = ρ := by
  let z : (globalAutomorphicPoints χ hχ).left _⦋1⦌ :=
    (pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
      ((pullback.snd _ (globalOperations χ hχ)).app _ e)
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) (op ⦋1⦌)) z
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve HeckeOperation.{u}))
    (g := globalOperations χ hχ)) (op ⦋1⦌)) e
  exact (congrArg (fun F : ComposableArrows (HeckeOperationWithAlgebra k) 1 => (F.obj i).1)
    h₁).symm.trans (congrArg (fun F : ComposableArrows HeckeOperation.{u} 1 => F.obj i) h₂).symm

/-- The loops of the sign over the module change the signs of the roots on the curve. -/
theorem isGlobalNegationLoop_partSignLoop {n : ℕ}
    {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
    (x : SubOperation HeckeActionOperad.toFinPtd σ)
    (hx : x.root = ModuleOperation.modulePosition (σ.obj x.last))
    (v : (Prestack.dgPoints (partFibre hlift hfac x).deRham : SSet.{u + 1}) _⦋0⦌) :
    IsGlobalNegationLoop χ hχ ((pullback.snd _ (globalOperations χ hχ)).app _
      ((fibreSpaceIso hlift hfac (isPullback_globalChains χ hχ)
        (leftFibrations_toOperation χ hχ hlift hfac) (partOperation x)).hom.app _
          (partSignLoop χ hχ hlift hfac x v))) := by
  have hroot : ((HeckeChain.toBase χ hχ).obj (v.1.1.1.1.obj 0).1).1.root =
      ModuleOperation.modulePosition ((HeckeChain.toBase χ hχ).obj (v.1.1.1.1.obj 0).1).1.tgt := by
    rw [show ((HeckeChain.toBase χ hχ).obj (v.1.1.1.1.obj 0).1).1 = partOperation x from
      (v.1.1.1.1.obj 0).2]
    exact hx
  obtain ⟨A, hA⟩ := exists_eq_left χ hχ (v.1.1.1.1.obj 0).1 hroot
  refine ⟨?_, eq_σ_δ_of_eq_σ (signLoop_algebra hlift @hfac (isPullback_globalChains χ hχ)
    (leftFibrations_toOperation χ hχ hlift @hfac) _ (fun b => toBase_map_curveSign χ hχ b.1)
      (fun φ => ((curveSign χ hχ).naturality φ.1).symm)
      (fun b => curveSign_comp_self χ hχ b.1) v), A, curveNeg A,
    isNegation_curveNeg A, (signLoop_chains hlift @hfac (isPullback_globalChains χ hχ)
      (leftFibrations_toOperation χ hχ hlift @hfac) _ (fun b => toBase_map_curveSign χ hχ b.1)
      (fun φ => ((curveSign χ hχ).naturality φ.1).symm)
      (fun b => curveSign_comp_self χ hχ b.1) v).trans ?_⟩
  · have h := lift_app_signLoop hlift @hfac (isPullback_globalChains χ hχ)
      (leftFibrations_toOperation χ hχ hlift @hfac) (ε := fun b => (curveSign χ hχ).app b.1)
      (fun b => toBase_map_curveSign χ hχ b.1) (fun φ => ((curveSign χ hχ).naturality φ.1).symm)
      (fun b => curveSign_comp_self χ hχ b.1) v
    rwa [show lift (globalAutomorphicPoints.toOperation χ hχ)
      (globalAutomorphicPoints.toAlgebras χ hχ) = (globalAutomorphicPoints χ hχ).hom from
        CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)] at h
  · exact congrArg (fun t => ComposableArrows.mk₁ ((curveSign χ hχ).app t)) hA

/-- The half twist on the curve of an object of a face negates the sign on the parts over the
module. -/
theorem isNegationEdge_partSignLoop {n m : ℕ}
    {σ : ComposableArrows HeckeActionOperad.{u + 1} n} (τ : Fin (m + 1) →o Fin (n + 1))
    (s : partPoints (globalOperations χ hχ) σ ⟶ moduleFamily k)
    (x' : SubOperation HeckeActionOperad.toFinPtd (σ.whiskerLeft τ.monotone.functor))
    (hj : x'.root = ModuleOperation.modulePosition (σ.obj (τ x'.last)))
    (hx : ∀ e₀ : (partPoints (globalOperations χ hχ) (σ.whiskerLeft τ.monotone.functor)) _⦋1⦌,
      (pullback.fst _ (globalOperations χ hχ)).app _ e₀ =
          (nerve (SubOperation HeckeActionOperad.toFinPtd _)).σ 0 ((nerve (SubOperation
            HeckeActionOperad.toFinPtd _)).δ 1
              ((pullback.fst _ (globalOperations χ hχ)).app _ e₀)) →
        IsGlobalNegationLoop χ hχ ((pullback.snd _ (globalOperations χ hχ)).app _ e₀) →
          Prestack.IsNegationEdge
            ((pullback.snd _ (globalOperations χ hχ) ≫ pullback.snd
              (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
                ((partPoints (globalOperations χ hχ) _).δ 1 e₀))
            ((partPoints.restrict (globalOperations χ hχ) σ τ ≫ s).app _
                ((partPoints (globalOperations χ hχ) _).δ 1 e₀))
            ((partPoints.restrict (globalOperations χ hχ) σ τ ≫ s).app _ e₀))
    (v : (Prestack.dgPoints
      (partFibre hlift hfac ((SubOperation.restrict σ τ).obj x')).deRham : SSet.{u + 1}) _⦋0⦌) :
    Prestack.IsNegationEdge
      ((Prestack.dgPoints.algebra
        (partFibre hlift hfac ((SubOperation.restrict σ τ).obj x')).deRham).app _ v)
      ((fibreModules hlift hfac (isPullback_globalChains χ hχ) (leftFibrations_toOperation χ hχ hlift
        hfac) ((SubOperation.restrict σ τ).obj x') (s := s)).app _ v)
      ((fibreModules hlift hfac (isPullback_globalChains χ hχ) (leftFibrations_toOperation χ hχ hlift
        hfac) ((SubOperation.restrict σ τ).obj x') (s := s)).app _
          (partSignLoop χ hχ hlift hfac ((SubOperation.restrict σ τ).obj x') v)) := by
  obtain ⟨e₂, hq₂, hr₂⟩ := exists_constantPart_edge (ω := globalOperations χ hχ) (x := x')
    ((fibreSpaceIso hlift hfac (isPullback_globalChains χ hχ) (leftFibrations_toOperation χ hχ hlift
      @hfac) (partOperation ((SubOperation.restrict σ τ).obj x'))).hom.app _
        (partSignLoop χ hχ hlift hfac ((SubOperation.restrict σ τ).obj x') v))
  refine (isNegationEdge_restrict_iff hlift @hfac (isPullback_globalChains χ hχ)
    (leftFibrations_toOperation χ hχ hlift @hfac) τ s ((SubOperation.restrict σ τ).obj x')
    (εx := fun b => (curveSign χ hχ).app b.1)
    (fun b => toBase_map_curveSign χ hχ b.1) (fun φ => ((curveSign χ hχ).naturality φ.1).symm)
    (fun b => curveSign_comp_self χ hχ b.1) e₂ v (restrict_eq_partPoint e₂ _ hq₂ hr₂)).1
      (hx e₂ (eq_σ_δ_of_eq_σ hq₂) ?_)
  rw [hr₂]
  exact isGlobalNegationLoop_partSignLoop χ hχ hlift @hfac ((SubOperation.restrict σ τ).obj x') hj v

variable [CharZero k]

include hlift hfac in
/-- **Universal values keep the half twist on the curve.** -/
theorem isHalfTwistedOnCurve_end (e : (globalHeckeSheaves χ hχ) _⦋1⦌)
    (he : IsUniversalGlobalEdge χ hχ e)
    (hx : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 e)) :
    IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 0 e) := by
  have hc := isPullback_globalChains χ hχ
  have hW := leftFibrations_toOperation χ hχ hlift @hfac
  have hW' := leftFibrations_globalOperations χ hχ (leftFibrations_toBase χ hχ hlift @hfac)
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  intro e₀ hq hloop
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 1 := e.1
  -- the part
  obtain ⟨x', hx'⟩ : ∃ x', (pullback.fst _ (globalOperations χ hχ)).app _ e₀ =
      (nerve (SubOperation HeckeActionOperad.toFinPtd _)).σ 0 (nerveEquiv.symm x') :=
    ⟨_, hq.trans (congrArg ((nerve _).σ 0) (ComposableArrows.ext₀ rfl))⟩
  obtain ⟨f, l, la, h₁, h₂, out⟩ := x'
  obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : la = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨e₁, he₁⟩ := exists_partSpace_edge (σ := σ)
    (τ := (SimplexCategory.δ (n := 0) 0).toOrderHom) e₀ hx'
  obtain ⟨-, hR, A, g, hg, hA⟩ := (congrArg (IsGlobalNegationLoop χ hχ) he₁).mp hloop
  obtain rfl := eq_curveNeg_of_isNegation hg
  -- the output is the module
  have hout : out = ModuleOperation.modulePosition (σ.obj 1) := by
    have h := (congrArg (fun F : ComposableArrows (HeckeChain χ hχ) 1 =>
      ((HeckeChain.toBase χ hχ).obj (F.obj 0)).1) hA).symm.trans
        (toBase_fst_eq_of_operationPoints χ hχ e₁ 0)
    have hmod : ∀ ρ : HeckeOperation.{u}, ((HeckeChain.toBase χ hχ).obj (Collage.left A)).1 = ρ →
        ρ.root = ModuleOperation.modulePosition ρ.tgt := by
      rintro _ rfl
      rfl
    exact hmod _ h
  -- the input of the module
  have hmem : ModuleOperation.modulePosition (σ.obj 0) ∈
      (startPart (π := HeckeActionOperad.toFinPtd) out).leaves := by
    refine SubOperation.mem_leaves.2 ?_
    subst hout
    exact ModuleOperation.positionsMap_modulePosition _
  obtain ⟨j, hj⟩ : ∃ j, (startPart (π := HeckeActionOperad.toFinPtd) out).leaves.orderEmbOfFin
      rfl j = ModuleOperation.modulePosition (σ.obj 0) := by
    refine ⟨((startPart (π := HeckeActionOperad.toFinPtd) out).leaves.orderIsoOfFin rfl).symm
      ⟨_, hmem⟩, ?_⟩
    exact congrArg Subtype.val
      (((startPart (π := HeckeActionOperad.toFinPtd) out).leaves.orderIsoOfFin rfl).apply_symm_apply
        ⟨_, hmem⟩)
  -- the half twist at the input
  have hneg := isNegationEdge_partSignLoop χ hχ hlift @hfac
    (SimplexCategory.δ (n := 0) 1).toOrderHom e.2.1
    ⟨0, 0, 0, le_rfl, le_rfl, (leafPart out j).root⟩ hj hx
  -- the loop at the end
  obtain ⟨v, hv⟩ := exists_signLoop_eq hlift @hfac hc hW _
    (ε := fun b => (curveSign χ hχ).app b.1) (fun b => toBase_map_curveSign χ hχ b.1)
    (fun φ => ((curveSign χ hχ).naturality φ.1).symm) (fun b => curveSign_comp_self χ hχ b.1)
    e₁ hR (Collage.left A) ((curveSign χ hχ).app (Collage.left A)) hA (fun b h => by
      obtain ⟨b, hb⟩ := b
      change b = _ at h
      subst h
      simp)
  refine (isNegationEdge_restrict_iff hlift @hfac hc hW (SimplexCategory.δ (n := 0) 0).toOrderHom
    e.2.1 (endPart out) _ _ _ e₀ v
    ((restrict_eq_partPoint e₀ e₁ hx' he₁).trans (congrArg _ hv.symm))).2 ?_
  refine isNegationEdge_endPart hlift @hfac hc hW hm hW' e.2.2 out (he out)
    (fun b => (curveSign χ hχ).app b.1) (fun b => toBase_map_curveSign χ hχ b.1)
    (fun φ => ((curveSign χ hχ).naturality φ.1).symm) (fun b => curveSign_comp_self χ hχ b.1)
    (fun b => (curveSign χ hχ).app b.1) (fun b => toBase_map_curveSign χ hχ b.1)
    (fun φ => ((curveSign χ hχ).naturality φ.1).symm) (fun b => curveSign_comp_self χ hχ b.1)
    (fun b => (curveSign χ hχ).naturality _) j
    (fun b => (curveSign χ hχ).app b.1) (fun b => toBase_map_curveSign χ hχ b.1)
    (fun φ => ((curveSign χ hχ).naturality φ.1).symm) (fun b => curveSign_comp_self χ hχ b.1)
    (fun b => (curveSign χ hχ).naturality _) hneg (fun i hi b => ?_) v
  refine Eq.trans ?_ ((curveSign χ hχ).naturality _)
  refine ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (curveSign_app_eq_id χ hχ _ ?_).symm))
  rw [show ((HeckeChain.toBase χ hχ).obj (transportObj _ hlift _ b).1).1 =
    partOperation (leafPart out i) from (transportObj _ hlift _ b).2]
  exact fun h => hi ((Finset.orderEmbOfFin _ rfl).injective (h.trans hj.symm))

end LanglandsTheory.Hecke

end
