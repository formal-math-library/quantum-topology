import Canon.Lemmas.LanglandsTheory.ChartDetect.Proofs.SmoothChart
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.FrameDetection
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.StartSupport
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialLocus
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpaceEdges
import Canon.Lemmas.LanglandsTheory.UnitAssociative.OneStepMove
import Canon.Lemmas.LanglandsTheory.UnitLocus.ColourCuts

/-!
# The support of the colour at the images of the points

Along the transport of a point over the Hecke map to the colour alone the chain on the curve
restricts to that of the image on the disc.  So where the modification on the curve is nowhere
trivial that on the disc is nowhere trivial, whatever the trivialisation, and a sheaf on the local
Hecke space supported on the unit locus of the Grassmannian vanishes at the image.

See more: Gaitsgory's outline for GL(2),
the unit of the spherical category.

## Main results

* `LanglandsTheory.exists_transportHom`
* `LanglandsTheory.homologyVanishes_colourImage`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands CartesianMonoidalCategory
  LanglandsStatement SSet LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

section Path

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {σ : ComposableArrows O 1} {W B : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {C : Type (u + 1)} [Category.{u} C]

/-- The path of a transport at a point gives an arrow over the map of parts in a category to
whose nerve the points map over the operations. -/
theorem exists_hom_of_path (K : W ⟶ nerve C) (F : C ⥤ Operation π)
    (hK : ∀ e : W _⦋1⦌, (K.app _ e : ComposableArrows C 1) ⋙ F = ω.app _ e)
    {x y : SubOperation π σ} {f : x ⟶ y} (T : PartTransport ω β f) (q : (partSpace ω x) _⦋0⦌) :
    ∃ (a b : C) (m : a ⟶ b),
      a = ((pullback.snd _ _ ≫ K).app (op ⦋0⦌) q : ComposableArrows C 0).obj 0 ∧
      b = ((pullback.snd _ _ ≫ K).app (op ⦋0⦌) (T.target.app _ q) : ComposableArrows C 0).obj 0 ∧
      HEq (F.map m) ((SubOperation.toOperation σ).map f) := by
  let S : (partSpace ω x ⊗ (Δ[1] : SSet.{u + 1})) _⦋1⦌ :=
    ((partSpace ω x).σ 0 q, SSet.yonedaEquiv (𝟙 Δ[1]))
  let w := T.path.app _ S
  let E : ComposableArrows C 1 := K.app _ w
  have h₀ : W.δ 0 w = (T.target ≫ pullback.snd _ ω).app _ q := by
    refine (SSet.δ_naturality_apply T.path 0 _).symm.trans (Eq.trans
      (congrArg (T.path.app (op ⦋0⦌)) (show _ = ι₁.app (op ⦋0⦌) q from ?_))
      (ConcreteCategory.congr_hom (NatTrans.congr_app T.ι₁_path _) q))
    refine Prod.ext (SSet.δ_comp_σ_self_apply (S := partSpace ω x) (n := 0) 0 q)
      (SSet.stdSimplex.ext _ _ fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  refine ⟨E.obj 0, E.obj 1, E.map' 0 1, ?_, ?_, ?_⟩
  · exact congrArg (fun c : ComposableArrows C 0 => c.obj 0)
      ((SSet.δ_naturality_apply K 1 w).symm.trans
        (congrArg (fun z => K.app (op ⦋0⦌) z) (δ₁_path T.ι₀_path q)))
  · exact congrArg (fun c : ComposableArrows C 0 => c.obj 0)
      ((SSet.δ_naturality_apply K 0 w).symm.trans (congrArg (fun z => K.app (op ⦋0⦌) z) h₀))
  · have hpush : (partEdge f).app _ S.2 = ComposableArrows.mk₁ f :=
      Equiv.apply_symm_apply SSet.yonedaEquiv (nerve.edgeMk f).edge
    have hω : ω.app _ w = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map f) := by
      refine (points_app_ω (partEdge f) T.path T.path_toOperation S).trans
        ((congrArg _ hpush).trans ?_)
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Functor.hcongr_hom ((hK w).trans hω) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

end Path

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} (n : ℕ)

section Proper

variable [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The map to the colour alone, on the operations. -/
abbrev toColourOperation :
    (UnitLocus.actingOperation.{u} n).toOperationObj ⟶ (colourIdentity.{u} n).whole :=
  (SubOperation.toOperation _).map (toColourEnd.{u} n)

omit [Algebra.FiniteType k H] in
/-- Under it lie the two cuts and the node off all labels. -/
theorem lift_toColourOperation {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (x : CrossChain A B)
    (hA : A.operation = UnitLocus.actingOperation n) (hB : B.operation = colourIdentity n)
    (hx : HEq x.operation (toColourOperation.{u} n))
    (h : (FactorisationOperation.colour B.chain.operation).isHecke = true) :
    x.operation.lift (B.node ((ChainPoint.startNode h).around Set.univ)) =
        (GlobalCut.start A.operation).1 ∧
      x.operation.lift (B.node ((ChainPoint.endNode h).around Set.univ)) =
        (UnitLocus.endCut A.operation).1 ∧
      x.operation.lift (B.node ((ChainPoint.startNode h).offPoints Set.univ)) = wholeNode _ := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e⟩ := B
  dsimp only at e hB
  subst e hB
  obtain ⟨o, φ, hpts, res, hnat⟩ := x
  dsimp only at hx ⊢
  revert o
  obtain ⟨ρ, R', p', tor', r', r₁', r₂'⟩ := A
  dsimp only at hA
  subst hA
  intro o hpts res hnat hx
  obtain rfl := eq_of_heq hx
  exact UnitLocus.lift_colour_nodes _ rfl rfl h

/-- A morphism of chains from one on the curve to one on a disc is a map to the disc. -/
theorem exists_crossChain {c₀ c₁ : HeckeChain χ hχ} (m : c₀ ⟶ c₁)
    {A : RootedGlobalChain.{u, u + 1} L} {B : RootedColourChain.{u, u + 1} k H X}
    (h₀ : c₀ = .left A) (h₁ : c₁ = .right (.inl B)) :
    ∃ x : CrossChain A.chain B.colourChain,
      HEq ((HeckeChain.toBase χ hχ).map m).1 x.operation := by
  subst h₀ h₁
  exact ⟨(m : RootedCrossChain χ A B).chain, HEq.rfl⟩

/-- The chain on the disc of a point of the local space over the colour. -/
abbrev colourChainAt (w : (operationPoints
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    ((KeptOperation.toKept algebraEmbedding.{u + 1}).obj (colourIdentity.{u} n))) _⦋0⦌) :
    RootedChainPoint.{u, u + 1} k H X :=
  (chainsOf ((pullback.snd (SSet.const (nerveEquiv.symm
    ((KeptOperation.toKept algebraEmbedding.{u + 1}).obj (colourIdentity.{u} n))))
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)).app _ w)).obj 0

/-- A point of the local space over the colour as one under an operation with a colour as
output. -/
abbrev keptSource :
    operationPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      ((KeptOperation.toKept algebraEmbedding.{u + 1}).obj (colourIdentity.{u} n)) ⟶
      pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) :=
  toKeptPoints algebraEmbedding (colourIdentity.{u} n) ≫
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- The chains of the kept points are those on the discs. -/
theorem keptPointsAt_chains :
    keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} n) ≫ pullback.snd _ _ ≫
      pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
        globalAutomorphicPoints.toChains χ hχ =
      keptSource (X := X) (H := H) n ≫
        keptColourChains k H X ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)

/-- The chain of a kept point. -/
theorem exists_keptChain (w : (operationPoints
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    ((KeptOperation.toKept algebraEmbedding.{u + 1}).obj (colourIdentity.{u} n))) _⦋0⦌) :
    ∃ B : RootedColourChain.{u, u + 1} k H X,
      (show ComposableArrows (HeckeChain χ hχ) 0 from
        (keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
          (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} n) ≫ pullback.snd _ _ ≫
        pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
          globalAutomorphicPoints.toChains χ hχ).app (op ⦋0⦌) w).obj 0 = .right (.inl B) ∧
        B.operation = colourIdentity n ∧ B.point = colourChainAt n w := by
  let u₁ := (keptSource (X := X) (H := H) n).app _ w
  refine ⟨((keptColourChains k H X).app _ u₁).obj 0, ?_, ?_, ?_⟩
  · exact congrArg (fun c : ComposableArrows (HeckeChain χ hχ) 0 => c.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (keptPointsAt_chains n χ hχ) (op ⦋0⦌)) w)
  · have h : keptSource (X := X) (H := H) n ≫
        pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
          (automorphicPoints.toOperation k H X) =
      SSet.const (nerveEquiv.symm (colourIdentity.{u} n)) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ _).trans (SSet.comp_const _ _)))
    exact congrArg (fun c : ComposableArrows ColourOperation.{u + 1} 0 => c.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) w)
  · have h : keptSource (X := X) (H := H) n ≫
        pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
          (automorphicPoints.toOperation k H X) =
      pullback.snd _ _ ≫ pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd_assoc _ _ _ _))
    exact congrArg (fun c => ((automorphicPoints.toChains k H X).app (op ⦋0⦌) c).obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) w)

variable {χ hχ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The path of the transport at a point, as a morphism of chains over the map to the colour. -/
theorem exists_transportHom
    (T : PartTransport (globalOperations χ hχ) (globalBase χ hχ) (toColourEnd.{u} n))
    (y : (dgPoints (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ (c₀ c₁ : HeckeChain χ hχ) (m : c₀ ⟶ c₁),
      c₀ = (ClassicalPrestack.classicalPointAt y).1 ∧
      c₁ = (show ComposableArrows (HeckeChain χ hχ) 0 from
        (pullback.snd _ _ ≫ pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
          globalAutomorphicPoints.toChains χ hχ).app (op ⦋0⦌)
            (colourImage χ hχ n hG T y)).obj 0 ∧
      HEq ((HeckeChain.toBase χ hχ).map m).1 (toColourOperation.{u} n) := by
  have hK : ∀ e : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋1⦌,
      ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
        globalAutomorphicPoints.toChains χ hχ).app (op ⦋1⦌) e :
          ComposableArrows (HeckeChain χ hχ) 1) ⋙ HeckeChain.toBase χ hχ ⋙
          CategoryTheory.Prod.fst _ _ = (globalOperations χ hχ).app _ e := fun e =>
    (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) 1 =>
      z ⋙ CategoryTheory.Prod.fst _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := reducedHeckeChains (k := k))
          (g := nerveMap (HeckeChain.toBase χ hχ))) (op ⦋1⦌))
        ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e))).symm
  obtain ⟨a, b, m, ha, hb, hm⟩ := exists_hom_of_path
    (pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
      globalAutomorphicPoints.toChains χ hχ)
    (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _) hK T
    ((operationSpaceIso χ hχ hG (actedOperation.{u} n)).hom.app _ y)
  exact ⟨a, b, m, ha.trans (congrArg (fun c : ComposableArrows (HeckeChain χ hχ) 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (operationSpaceIso_hom_chains χ hχ hG (actedOperation.{u} n)) (op ⦋0⦌)) y)), hb, hm⟩

end Proper

section Curve

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **A chain that avoids trivial modification avoids it on the disc**: a map to the disc followed
by a map to a point of the Grassmannian with non-zero algebra does not end at trivial
modification. -/
theorem not_isTrivialModification {L : StackLine (bunStack X (hopfGroup k H))}
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (chainPrestack χ hχ hG (actedOperation.{u} n)).obj}
    (ha : a ∈ Kashiwara.avoiding _ (trivialLocus χ hχ n hG))
    {A : RootedGlobalChain.{u, u + 1} L} (hA : a.1 = .left A)
    (hAop : A.chain.operation = UnitLocus.actingOperation n)
    {B : RootedColourChain.{u, u + 1} k H X} (x : CrossChain A.chain B.colourChain)
    (hB : B.operation = colourIdentity n) (hx : HEq x.operation (toColourOperation.{u} n))
    {C : RootedGrassmannianPoint k H X n} (f : B.point ⟶ C.point)
    (e : B.point.chain.operation = C.point.chain.operation) (hf : f.chain.operation = eqToHom e)
    (hne : Nontrivial C.point.chain.algebra) : ¬ UnitLocus.IsTrivialModification C := by
  intro hC
  obtain ⟨a, hao⟩ := a
  subst hA
  obtain ⟨⟨c, hc⟩, ψ, hψ⟩ :=
    (chainPrestack χ hχ hG (actedOperation.{u} n)).exists_lift ⟨.left A, hao⟩
      (x.map ≫ f.chain.map)
  obtain ⟨A', hA', hA'op⟩ := exists_eq_left_of_acted χ hχ n hG ⟨c, hc⟩
  subst hA'
  have hd := @IsHomLift.codomain_eq _ _ _ _ _ _ _ _ _ _ ψ hψ
  have hψ' := @IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ ψ hψ
  have hop := operation_eq_eqToHom (ψ.1 : A ⟶ A') hAop hA'op
    ((fiber_map_fst (HeckeChain.toBase χ hχ) ψ).trans rfl)
  have hBh : (FactorisationOperation.colour B.colourChain.chain.operation).isHecke = true :=
    e ▸ C.isHecke
  obtain ⟨h₀, h₁, h₂⟩ := lift_toColourOperation n x hAop hB hx hBh
  have htriv : UnitLocus.HasTrivialModification A'.chain :=
    UnitLocus.hasTrivialModification_of_isTrivialModification (ψ.1 : A ⟶ A').chain _ hop x hBh
      h₀ h₁ h₂ C f.chain e hf (eqToHom hd.symm)
      (((Category.assoc _ _ _).symm.trans (Category.id_comp _).symm).trans hψ'.symm) hC
  refine ha ⟨.left A', hc⟩ ψ ?_ fun A'' h'' => ?_
  · rw [hd]
    exact hne
  · cases h''
    exact htriv

end Curve

/-- **The colour vanishes at the images of the chains avoiding trivial modification** when its
restriction to the Grassmannian vanishes off the unit locus. -/
theorem homologyVanishes_colourImage [CharZero k] [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    [ConnectedSpace (PrimeSpectrum H)]
    {L : StackLine (bunStack X (hopfGroup k H))}
    (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    (hH : HopfAlgebra.IsReductive k H)
    (hU : ∀ (y : (dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n)) :
        SSet.{u + 1}) _⦋0⦌),
      ClassicalPrestack.classicalPointAt y ∈
          Kashiwara.avoiding _ (UnitLocus.unitLocus k H X n) → ∀ (j : ℤ) a,
        ((valueTuple _ (grassmannianRestriction ⟨_, v₀, hv₀⟩ rfl) y).obj a
          ).toDGModule.HomologyVanishes j)
    (T : PartTransport (globalOperations χ hχ) (globalBase χ hχ) (toColourEnd.{u} n))
    (y : (dgPoints (chainPrestack χ hχ hG (actedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌)
    (hy : ClassicalPrestack.classicalPointAt y ∈
      Kashiwara.avoiding _ (trivialLocus χ hχ n hG)) (j : ℤ) :
    ∀ a, ((tupleOf ((colourValue χ hχ n hv₀).app _ (colourImage χ hχ n hG T y))).obj a
      ).toDGModule.HomologyVanishes j := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (colourIdentity.{u} n)
  let κ := keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} n)
  let w₀ := (inv κ).app _ (colourImage χ hχ n hG T y)
  obtain ⟨A, hA, hAop⟩ :=
    exists_eq_left_of_acted χ hχ n hG (ClassicalPrestack.classicalPointAt y)
  obtain ⟨c₀, c₁, m₁, hc₀, hc₁, hm₁⟩ := exists_transportHom n hG T y
  obtain ⟨B, hB₁, hB, hP⟩ := exists_keptChain n χ hχ w₀
  have hw : κ.app _ w₀ = colourImage χ hχ n hG T y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id κ) _) _
  obtain ⟨x, hx⟩ := exists_crossChain χ hχ m₁ (hc₀.trans hA) (hc₁.trans ((congrArg
    (fun z => (show ComposableArrows (HeckeChain χ hχ) 0 from
      (pullback.snd _ _ ≫ pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
        globalAutomorphicPoints.toChains χ hχ).app (op ⦋0⦌) z).obj 0) hw.symm).trans hB₁))
  refine homologyVanishes_of_grassmannianRestriction hH hv₀ _ j fun y' m e hm => ?_
  unfold ValueVanishes
  rw [tupleOf_sectionValue]
  refine hU y' (fun b g hb hmem => ?_) j
  have hlift : partOfOperation algebraEmbedding (moduleFamilyProj k) (colourIdentity.{u} n)
      ⟨_, v₀, hv₀⟩ (colourPart n) (colourPart_toOperation n) ≫ pullback.snd _ _ =
        pullback.snd _ _ := pullback.lift_snd _ _ _
  have hsnd := ConcreteCategory.congr_hom (NatTrans.congr_app hlift (op ⦋0⦌)) w₀
  have hP' := hP.trans (congrArg (fun z => (chainsOf z).obj 0) hsnd.symm)
  have key : ∀ {P P' Q : RootedChainPoint.{u, u + 1} k H X} (_ : P = P') (m : P' ⟶ Q)
      (h : P'.chain.operation = Q.chain.operation) (_ : m.chain.operation = eqToHom h),
      ∃ (f : P ⟶ Q) (h' : P.chain.operation = Q.chain.operation),
        f.chain.operation = eqToHom h' := by
    rintro P _ Q rfl m h hm
    exact ⟨m, h, hm⟩
  obtain ⟨f, hf, hfop⟩ := key hP' m e hm
  have hnt : Nontrivial b.obj.point.chain.algebra := hb
  refine not_isTrivialModification n hy hA hAop x hB (hx.symm.trans hm₁)
    (f ≫ (RootedGrassmannianPoint.toRooted k H X n).map g)
    (hf.trans ((ClassicalPrestack.classicalPointAt y').obj.operation_eq.trans
      b.obj.operation_eq.symm)) ?_ hnt hmem
  show f.chain.operation ≫ g.hom.hom.chain.operation = _
  rw [hfop, g.hom.operation_eq]
  exact eqToHom_trans _ _

end LanglandsTheory

end
