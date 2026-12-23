import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClassicalPointsPullback
import Canon.Lemmas.LanglandsTheory.Spherical.Values
import Canon.Lemmas.LanglandsTheory.UnitAssociative.LeafTransfer
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepPositions
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SectionEdges
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpaceEdges

/-!
# The value at a single step

For a section of the crystals on the local spaces, the leaf at a step of a point over the
convolution of steps has the modules of the value of the Grassmannian restriction at that step, up
to quasi-isomorphisms over the algebra, when the inert move to the step is one.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_grassmannianPoint`: dg points over steps;
* `LanglandsTheory.UnitAssociative.iff_of_isStep`: properties kept by quasi-isomorphisms;
* `LanglandsTheory.UnitAssociative.homologyVanishes_leaf_iff_of_isStep`: homology.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation)
open LanglandsTheory.Hecke (IsMapOver)

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {p : ℕ} (i : Fin (p + 1))

variable (k H X) in
/-- The operations of the dg points of the local Hecke spaces. -/
abbrev spaceOperations : dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶
    nerve FactorisationOperation.{u + 1} :=
  pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X

variable (k H X) in
/-- Their dg algebras. -/
abbrev spaceAlgebras : dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶ DGAlgebra k :=
  pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)

/-- The chain of the whole of the steps. -/
abbrev stepsChain : ComposableArrows FactorisationOperad.{u + 1} 1 :=
  ComposableArrows.mk₁ (stepsMap (all (p + 1)) (surjective_all p))

/-- The chain of the inert map to a step. -/
abbrev inertChain : ComposableArrows FactorisationOperad.{u + 1} 1 :=
  ComposableArrows.mk₁ (stepInert.{u} i)

variable (X) in
/-- A point of the Grassmannian over the reduced algebra of a dg algebra is a dg point. -/
theorem exists_grassmannianPoint (R : (DGAlgebra k) _⦋0⦌) (G : (grassmannianGerbe k H X 0).obj)
    (hG : G.obj.point.chain.algebra = reducedAlgebraOf R) :
    ∃ y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌,
      (Prestack.dgPoints.algebra _).app _ y = R ∧ deRhamPointObject _ y = G ∧
        ClassicalPrestack.classicalPointAt y = G :=
  ⟨⟨(⟨(ComposableArrows.mk₀ G, (toAnimated k).app _ R), ComposableArrows.ext₀ hG⟩, R), rfl⟩,
    rfl, rfl, rfl⟩

/-- The image of a dg point of the Grassmannian has its chain and its algebra. -/
theorem chainsOf_grassmannianParts
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌) :
    chainsOf ((pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
        (FactorisationOperad.single (heckeColour.{u} 0))))) (spaceOperations k H X)).app _
          ((grassmannianParts k H X 0).app _ y)) =
        ComposableArrows.mk₀ (deRhamPointObject _ y).obj.point ∧
      algebrasOf ((pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
        (FactorisationOperad.single (heckeColour.{u} 0))))) (spaceOperations k H X)).app _
          ((grassmannianParts k H X 0).app _ y)) =
        (Prestack.dgPoints.algebra _).app _ y := by
  let G := grassmannianGerbe k H X 0
  let r := pullback.snd (nerveMap (SubOperation.toOperation (ComposableArrows.mk₀
    (FactorisationOperad.single (heckeColour.{u} 0))))) (spaceOperations k H X)
  have h : grassmannianParts k H X 0 ≫ r ≫ pullback.fst _ _ =
      (Prestack.dgPoints G.deRham).ι ≫ fst _ _ ≫ RootedGrassmannianPoint.toHeckeSpace k H X 0 := by
    rw [grassmannianParts]
    erw [pullback.lift_snd_assoc, pullback.lift_fst]
  have h' : grassmannianParts k H X 0 ≫ r ≫ (spaceAlgebras k H X) =
      (Prestack.dgPoints G.deRham).ι ≫ snd _ _ := by
    rw [grassmannianParts]
    erw [pullback.lift_snd_assoc, pullback.lift_snd]
  refine ⟨?_, ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) y⟩
  refine (congrArg ((automorphicPoints.toChains k H X).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (show RootedGrassmannianPoint.toHeckeSpace k H X 0 ≫ automorphicPoints.toChains k H X = _ from
      pullback.lift_snd _ _ _) (op ⦋0⦌)) y.1.1).trans ?_
  exact ComposableArrows.ext₀ rfl

/-- The whole of the steps. -/
abbrev stepsWhole : SubOperation FactorisationOperad.toFinPtd (stepsChain.{u} (p := p)) :=
  ⟨0, 0, 1, le_rfl, Fin.zero_le 1, (0 : Fin 1)⟩

/-- The part at a step. -/
abbrev stepAtStart : SubOperation FactorisationOperad.toFinPtd (stepsChain.{u} (p := p)) :=
  ⟨0, 0, 0, le_rfl, le_rfl, i⟩

/-- The inert operation at a level. -/
abbrev inertPart (l : Fin 2) : SubOperation FactorisationOperad.toFinPtd (inertChain.{u} i) :=
  ⟨0, l, 1, Fin.zero_le l, Fin.le_last l, (0 : Fin 1)⟩

/-- The part at the step before the inert map. -/
abbrev inertStart : SubOperation FactorisationOperad.toFinPtd (inertChain.{u} i) :=
  ⟨0, 0, 0, le_rfl, le_rfl, i⟩

/-- The identity of the colour after the inert map. -/
abbrev inertEnd : SubOperation FactorisationOperad.toFinPtd (inertChain.{u} i) :=
  ⟨1, 1, 1, le_rfl, le_rfl, (0 : Fin 1)⟩

/-- The move over the inert map at a point. -/
abbrev inertMove (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))) :
    SSet.Edge (pointOf (ω := spaceOperations k H X) (inertPart i 0) a ha).point
      (pointOf (ω := spaceOperations k H X) (inertPart i 1) a ha).point :=
  moveEdge (π := FactorisationOperad.toFinPtd) (ω := spaceOperations k H X)
    (σ := inertChain.{u} i) (i := 0) (l := 0) (l' := 1) (j := 1) le_rfl (Fin.zero_le 1) le_rfl
      (0 : Fin 1) a ha

/-- The map from the whole of the steps to the part at a step. -/
def wholeToStep : stepsWhole.{u} (p := p) ⟶ stepAtStart i :=
  ⟨le_rfl, le_rfl, Fin.zero_le 1, rfl⟩

/-- It lies over the map to the part. -/
theorem toOperation_wholeToStep :
    (SubOperation.toOperation (stepsChain.{u} (p := p))).map (wholeToStep i) = toStepPart i :=
  Operation.Hom.ext ((stepsChain.{u} (p := p)).map_id _) rfl

/-- The map from the inert operation to the part at the step. -/
def inertToStep : inertPart.{u} i 0 ⟶ inertStart i :=
  ⟨le_rfl, le_rfl, Fin.zero_le 1, (stepInert_index_eq_some.{u} i).2 rfl⟩

/-- It lies over the map to the part. -/
theorem toOperation_inertToStep :
    (SubOperation.toOperation (inertChain.{u} i)).map (inertToStep i) = spanToPart i :=
  Operation.Hom.ext ((inertChain.{u} i).map_id _) rfl

/-- The map from the inert operation at the level of its end to the identity of the colour. -/
def inertToIdentity : inertPart.{u} i 1 ⟶ inertEnd i :=
  ⟨Fin.zero_le 1, le_rfl, le_rfl, by
    rw [show (inertChain.{u} i).map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ from
      (inertChain.{u} i).map_id _]
    exact congrFun (positionMap_id _ _) _⟩

/-- It is over the map of parts that moves the level. -/
theorem fst_inertMove (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))) :
    (pullback.fst (nerveMap (SubOperation.toOperation (inertChain.{u} i)))
      (spaceOperations k H X)).app _ (inertMove i a ha).edge =
        ComposableArrows.mk₁ (moveHom (π := FactorisationOperad.toFinPtd) (inertChain.{u} i)
          (i := 0) (l := 0) (l' := 1) (j := 1) le_rfl (Fin.zero_le 1) le_rfl (0 : Fin 1)) :=
  fst_moveEdge ..

/-- It is constant in the space. -/
theorem snd_inertMove (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))) :
    (pullback.snd (nerveMap (SubOperation.toOperation (inertChain.{u} i)))
      (spaceOperations k H X)).app _ (inertMove i a ha).edge =
        (dgPointsOver (automorphicPoints.toAlgebras k H X)).σ 0 a :=
  snd_moveEdge ..

/-- A map changed by equalities of its ends gives the same arrow. -/
theorem mk₁_conj {C : Type*} [Category* C] {a a' b b' : C} (e : a = a') (f : a' ⟶ b')
    (e' : b' = b) : ComposableArrows.mk₁ (eqToHom e ≫ f ≫ eqToHom e') = ComposableArrows.mk₁ f :=
  (mk₁_eqToHom_comp e _).trans (mk₁_comp_eqToHom f e')

/-- It lies over the map to the identity. -/
theorem toOperation_inertToIdentity :
    (SubOperation.toOperation (inertChain.{u} i)).map (inertToIdentity i) = spanToIdentity i :=
  Operation.Hom.ext rfl ((inertChain.{u} i).map_id _)

variable [CharZero k]
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
  (hinert : ∀ (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
    ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
      ((levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
  {Pr : ∀ v : (moduleFamily k) _⦋0⦌, Fin (vertexTuple v).index.card → Prop}
  (hPr : ∀ {v w : (moduleFamily k) _⦋0⦌} (e : SSet.Edge v w) {i j},
    Koszul.fibre (levelEdgeMap e).indexHom j = {i} → ((levelEdgeMap e).maps j).IsQuasiIsoAt i →
      (moduleFamilyToAlgebra k).app _ e.edge =
        (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ v) → (Pr v i ↔ Pr w j))

include hPr hinert hFM in
/-- **The leaf at a step has the properties of the value of the Grassmannian restriction at that
step** that quasi-isomorphisms over a constant algebra keep. -/
theorem iff_of_isStep
    (P : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := p))
      stepsWhole)
    {Y : RootedChainPoint.{u, u + 1} k H X} (hY : chainsOf P.val = ComposableArrows.mk₀ Y)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebrasOf P.val)
    (hstep : IsStep i Y (deRhamPointObject _ y).obj.point)
    (c : Fin (stepsWhole.{u} (p := p)).leaves.card)
    (hc : (stepsWhole.{u} (p := p)).leaves.orderEmbOfFin rfl c = i)
    (j : Fin (vertexTuple (Prestack.sectionValue _ (grassmannianRestriction M hM) y)).index.card) :
    Pr ((sectionAt F hF (stepsChain.{u} (p := p))).app _ P.point)
        (leafPosition (isCorrespondenceSection_sectionAt F hF _) P c) ↔
      Pr (Prestack.sectionValue _ (grassmannianRestriction M hM) y) j := by
  classical
  let τ : ComposableArrows FactorisationOperad.{u + 1} 0 :=
    ComposableArrows.mk₀ (steps.{u + 1} (p + 1))
  let τ' : ComposableArrows FactorisationOperad.{u + 1} 0 :=
    ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0))
  let stepAt : SubOperation FactorisationOperad.toFinPtd τ := ⟨0, 0, 0, le_rfl, le_rfl, i⟩
  obtain ⟨Q, S, l, m, g, ⟨hY₀, hQ₀, hl, el⟩, ⟨hS₀, hQ₀', hm, em⟩, hS₁, hG₀, hg, eg⟩ := hstep
  let R := algebrasOf P.val
  obtain ⟨A, hA, hA', -⟩ := exists_chain_of_spacePoint P.val
  obtain rfl : A = Y := congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (hA.symm.trans hY)
  have hQR : Q.chain.algebra = reducedAlgebraOf R := hl.symm.trans hA'
  have hSR : S.chain.algebra = reducedAlgebraOf R := hm.trans hQR
  obtain ⟨vQ, hvQ, hvQR, hvQω⟩ := exists_spacePoint R Q hQR
  obtain ⟨vS, hvS, hvSR, hvSω⟩ := exists_spacePoint R S hSR
  obtain ⟨hvG, hvGR⟩ := chainsOf_grassmannianParts y
  -- the points over the parts
  have hQω := hvQω.trans (ComposableArrows.ext₀ hQ₀ : ComposableArrows.mk₀ Q.chain.operation =
    ComposableArrows.mk₀ (stepPart i))
  obtain ⟨PQ, hPQ⟩ := exists_partPoint (ω := spaceOperations k H X) (stepAtStart i) vQ hQω
  obtain ⟨PQ', hPQ'⟩ := exists_partPoint (ω := spaceOperations k H X) (inertStart i) vQ hQω
  obtain ⟨PQ₀, hPQ₀⟩ := exists_partPoint (ω := spaceOperations k H X) stepAt vQ hQω
  have hSω : (spaceOperations k H X).app _ vS = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0)) :=
    hvSω.trans (ComposableArrows.ext₀ hS₀)
  let PG₀ : PartPoint (spaceOperations k H X) τ' (singlePart (heckeColour 0)) :=
    ⟨(grassmannianParts k H X 0).app _ y, by
      have h : grassmannianParts k H X 0 ≫ pullback.fst _ _ =
          SSet.const (ComposableArrows.mk₀ (singlePart (heckeColour 0))) := by
        rw [grassmannianParts]
        exact pullback.lift_fst _ _ _
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y).trans
        (const_app_zero _ _)⟩
  obtain ⟨PG, hPG⟩ := exists_partPoint (ω := spaceOperations k H X) (inertEnd i) PG₀.val
    (PG₀.ω_val.trans (ComposableArrows.ext₀ rfl))
  -- the edges over the parts
  obtain ⟨r₁, -, hr₁β, hr₁ω⟩ := exists_spaceEdge R hA' hQR l (congrArg Prod.snd el) hY rfl hvQ hvQR
  obtain ⟨r₂, -, hr₂β, hr₂ω⟩ :=
    exists_spaceEdge R hSR hQR m (congrArg Prod.snd em) hvS hvSR hvQ hvQR
  obtain ⟨r₃, -, hr₃β, hr₃ω⟩ := exists_spaceEdge R hSR (hg.symm.trans hSR) g
    (congrArg Prod.snd eg) hvS hvSR hvG (hvGR.trans hy)
  obtain ⟨e₁, he₁, he₁r⟩ := exists_edge (ω := spaceOperations k H X) (wholeToStep i) r₁.edge
    (hr₁ω.trans ((congrArg ComposableArrows.mk₁ (congrArg Prod.fst el)).trans
      ((mk₁_conj hY₀ (toStepPart i) hQ₀.symm).trans
        (congrArg ComposableArrows.mk₁ (toOperation_wholeToStep i).symm))))
    P PQ r₁.src_eq (r₁.tgt_eq.trans hPQ.symm)
  obtain ⟨e₂, he₂, he₂r⟩ := exists_edge (ω := spaceOperations k H X) (inertToStep i) r₂.edge
    (hr₂ω.trans ((congrArg ComposableArrows.mk₁ (congrArg Prod.fst em)).trans
      ((mk₁_conj hS₀ (spanToPart i) hQ₀'.symm).trans
        (congrArg ComposableArrows.mk₁ (toOperation_inertToStep i).symm))))
    (pointOf (inertPart i 0) vS hSω) PQ' (r₂.src_eq.trans (val_pointOf _ vS hSω).symm)
    (r₂.tgt_eq.trans hPQ'.symm)
  obtain ⟨e₃, he₃, he₃r⟩ := exists_edge (ω := spaceOperations k H X) (inertToIdentity i) r₃.edge
    (hr₃ω.trans ((congrArg ComposableArrows.mk₁ (congrArg Prod.fst eg)).trans
      ((mk₁_conj hS₁ (spanToIdentity i) hG₀.symm).trans
        (congrArg ComposableArrows.mk₁ (toOperation_inertToIdentity i).symm))))
    (pointOf (inertPart i 1) vS hSω) PG (r₃.src_eq.trans (val_pointOf (inertPart i 1) vS hSω).symm)
    (r₃.tgt_eq.trans hPG.symm)
  -- the leaves
  obtain ⟨d, hd⟩ := exists_leaf_eq (s := (stepAtStart i).leaves) (SubOperation.mem_leaves.2
    ((positionMap_levelEq (wholeToStep i) i).trans rfl) : i ∈ (stepAtStart i).leaves)
  obtain ⟨c₂, hc₂⟩ := exists_leaf_eq (s := (inertPart i 0).leaves) (SubOperation.mem_leaves.2
    ((stepInert_index_eq_some.{u} i).2 rfl) : i ∈ (inertPart i 0).leaves)
  obtain ⟨d₂, hd₂⟩ := exists_leaf_eq (s := (inertStart i).leaves) (SubOperation.mem_leaves.2
    ((positionMap_levelEq (inertToStep i) i).trans rfl) : i ∈ (inertStart i).leaves)
  obtain ⟨d₃, hd₃⟩ := exists_leaf_eq (s := (inertPart i 1).leaves) (a := (0 : Fin 1))
    (SubOperation.mem_leaves.2 ((positionMap_levelEq (inertToIdentity i) _).trans rfl))
  obtain ⟨d₄, hd₄⟩ := exists_leaf_eq (s := (inertEnd i).leaves) (a := (0 : Fin 1))
    (SubOperation.mem_leaves.2 ((positionMap_levelEq (inertToIdentity i) _).trans rfl))
  have hmove : ({c' | SubOperation.leavesMap
      (moveHom (π := FactorisationOperad.toFinPtd) (inertChain.{u} i) (i := 0) (l := 0) (l' := 1)
        (j := 1) le_rfl (Fin.zero_le 1) le_rfl (0 : Fin 1)) c' = some d₃} : Finset _) = {c₂} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun c' _ => ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (leavesMap_eq_some_iff _).2 ?_⟩
      rw [hc₂, hd₃]
      exact (stepInert_index_eq_some.{u} i).2 rfl
    · refine ((inertPart i 0).leaves.orderEmbOfFin rfl).injective (Eq.trans ?_ hc₂.symm)
      exact (stepInert_index_eq_some.{u} i).1
        (SubOperation.mem_leaves.1 ((inertPart i 0).leaves.orderEmbOfFin_mem rfl c'))
  -- the same values on restricted chains
  have same : ∀ {v v' : (moduleFamily k) _⦋0⦌} (_ : v = v') (a : Fin (vertexTuple v).index.card)
      (a' : Fin (vertexTuple v').index.card), (a : ℕ) = a' → (Pr v a ↔ Pr v' a') := by
    rintro v _ rfl a a' h
    rw [Fin.ext h]
  have hs := isCorrespondenceSection_sectionAt F hF (stepsChain.{u} (p := p))
  have hs' := isCorrespondenceSection_sectionAt F hF (inertChain.{u} i)
  have hQQ : (sectionAt F hF (stepsChain.{u} (p := p))).app _ PQ.point =
      (sectionAt F hF (inertChain.{u} i)).app _ PQ'.point :=
    (sectionAt_point_eq F hF (σ := stepsChain.{u} (p := p)) (τ := τ) (θ := OrderHom.const _ 0)
      (ComposableArrows.ext₀ rfl) (x := stepAt) (x' := stepAtStart i) rfl rfl rfl HEq.rfl PQ₀ PQ
      (hPQ.trans hPQ₀.symm)).trans
    (sectionAt_point_eq F hF (σ := inertChain.{u} i) (τ := τ) (θ := OrderHom.const _ 0)
      (ComposableArrows.ext₀ rfl) (x := stepAt) (x' := inertStart i) rfl rfl rfl HEq.rfl PQ₀ PQ'
      (hPQ'.trans hPQ₀.symm)).symm
  have hGG : (sectionAt F hF (inertChain.{u} i)).app _ PG.point =
      (sectionAt F hF τ').app _ PG₀.point :=
    sectionAt_point_eq F hF (σ := inertChain.{u} i) (τ := τ') (θ := OrderHom.const _ 1)
      (ComposableArrows.ext₀ rfl) (x := singlePart (heckeColour 0)) (x' := inertEnd i) rfl rfl rfl
        HEq.rfl PG₀ PG hPG
  have hval : Prestack.sectionValue _ (grassmannianRestriction M hM) y =
      (sectionAt F hF τ').app _ PG₀.point := by
    have key : ∀ (N : (localHeckeSheaves k H X) _⦋0⦌) (hN : N.1 = τ'),
        N = ⟨τ', sectionAt F hF τ', isCorrespondenceSection_sectionAt F hF τ'⟩ →
          Prestack.sectionValue _ (grassmannianRestriction N hN) y =
            (sectionAt F hF τ').app _ PG₀.point := by
      rintro N hN rfl
      exact sectionValue_grassmannianRestriction (isCorrespondenceSection_sectionAt F hF τ') y
    exact key M hM (hFM.symm.trans (exists_sectionAt F hF τ').choose_spec)
  have hone : ∀ a : Fin (vertexTuple ((sectionAt F hF τ').app _ PG₀.point)).index.card,
      (a : ℕ) = 0 := fun a => by
    have h := card_section_point (isCorrespondenceSection_sectionAt F hF τ') PG₀
    rw [leaves_singlePart] at h
    omega
  have hlow : ∀ d : Fin (inertEnd i).leaves.card, (d : ℕ) = 0 :=
    val_eq_zero_of_subset_singleton fun a _ =>
      Finset.mem_singleton.2 (Subsingleton.elim (α := Fin 1) a 0)
  refine (iff_of_levelEdge hs hPr he₁ rfl (by rw [he₁r]; exact hr₁β)
    (leaves_single_of_eq (wholeToStep i) (hc.trans hd.symm))).trans ?_
  refine (same hQQ _ (leafPosition hs' PQ' d₂) ?_).trans ?_
  · exact (val_eq_zero_of_subset_singleton (fun a ha => Finset.mem_singleton.2
      (Option.some_injective _ ((positionMap_levelEq (wholeToStep i) a).symm.trans
        (SubOperation.mem_leaves.1 ha)))) d).trans
      (val_eq_zero_of_subset_singleton (fun a ha => Finset.mem_singleton.2
      (Option.some_injective _ ((positionMap_levelEq (inertToStep i) a).symm.trans
        (SubOperation.mem_leaves.1 ha)))) d₂).symm
  refine (iff_of_levelEdge hs' hPr he₂ rfl
    (by rw [he₂r, val_pointOf]; exact hr₂β.trans (congrArg _ hvSR).symm)
    (leaves_single_of_eq (inertToStep i) (hc₂.trans hd₂.symm))).symm.trans ?_
  refine (iff_of_edge hs' hPr (e := inertMove i vS hSω) (fst_inertMove ..) ?_ hmove
    (hinert vS hSω _ _ ?_)).trans ?_
  · rw [snd_inertMove, val_pointOf, SSet.σ_naturality_apply]
  · rw [fibre_eq_leaves hs' (fst_inertMove ..), hmove, Finset.map_singleton]
    rfl
  refine (iff_of_levelEdge hs' hPr he₃ rfl (by
    rw [he₃r]
    exact hr₃β.trans (congrArg _ (hvSR.symm.trans
      (congrArg algebrasOf (val_pointOf (inertPart i 1) vS hSω).symm))))
    (leaves_single_of_eq (inertToIdentity i) (hd₃.trans hd₄.symm))).trans ?_
  refine (same (hGG.trans hval.symm) _ j ?_)
  exact (hlow d₄).trans (hone
    (Fin.cast (congrArg (fun v => (vertexTuple v).index.card) hval) j)).symm

include hinert hFM in
/-- **Homology at a leaf is that at the step.** -/
theorem homologyVanishes_leaf_iff_of_isStep
    (P : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := p))
      stepsWhole)
    {Y : RootedChainPoint.{u, u + 1} k H X} (hY : chainsOf P.val = ComposableArrows.mk₀ Y)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebrasOf P.val)
    (hstep : IsStep i Y (deRhamPointObject _ y).obj.point)
    (c : Fin (stepsWhole.{u} (p := p)).leaves.card)
    (hc : (stepsWhole.{u} (p := p)).leaves.orderEmbOfFin rfl c = i)
    (j : Fin (vertexTuple (Prestack.sectionValue _ (grassmannianRestriction M hM) y)).index.card)
    (n : ℤ) :
    ((vertexTuple ((sectionAt F hF (stepsChain.{u} (p := p))).app _ P.point)).obj
        (leafPosition (isCorrespondenceSection_sectionAt F hF _) P c)).HomologyVanishes n ↔
      ((vertexTuple (Prestack.sectionValue _ (grassmannianRestriction M hM) y)).obj
        j).HomologyVanishes n :=
  iff_of_isStep (Pr := fun v a => ((vertexTuple v).obj a).HomologyVanishes n) i F hF hFM hinert
    (fun e _ _ hi hq _ => homologyVanishes_iff_of_isQuasiIsoAt (levelEdgeMap e) hi hq n)
    P hY hy hstep c hc j

end LanglandsTheory.UnitAssociative

end
