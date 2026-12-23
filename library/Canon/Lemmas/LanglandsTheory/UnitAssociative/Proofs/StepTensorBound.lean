import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EdgeSigns
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeUniversalValuePoints
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepValueBounds

/-!
# The bound on a tensor product over the steps

On the dg points of the fibre of chains with roots over the convolution of steps, an arrow out of
the value at the steps that is coCartesian over their convolution has at a field point whose steps
are of shapes `l` an end without homology above `-⟨2ρ, ∑ l⟩`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.indexHom_levelEdgeMap_eq`: the positions of an edge, from its pointed sets;
* `LanglandsTheory.exists_partPoint_of_fibrePoint`: the value at a part at a point of the fibre;
* `LanglandsTheory.UnitAssociative.forall_homologyVanishes_of_steps`: the bound.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  InfinityCat.Operators ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsStatement.FactorisationOperation

namespace LanglandsTheory

section Index

variable {k : Type u} [CommRing k]

/-- An edge of modules moves the positions by its map of pointed sets. -/
theorem indexHom_levelEdgeMap_eq {v w : (moduleFamily k) _⦋0⦌} (e : SSet.Edge v w) {a b : ℕ}
    {f : FinPtd.of.{u + 1} a ⟶ FinPtd.of b}
    (he : (moduleFamilyToNFin k).app _ e.edge = ComposableArrows.mk₁ f) :
    ∃ (ha : a = (vertexTuple v).index.card) (hb : b = (vertexTuple w).index.card),
      ∀ c : Fin a, (levelEdgeMap e).indexHom (Fin.cast ha c) =
        (f c : Option (Fin b)).map (Fin.cast hb) := by
  have h := (moduleFamilyToNFin_eq e.edge (congrArg tupleOf e.src_eq)
    (congrArg tupleOf e.tgt_eq) (α := (levelEdgeMap e).indexHom)
    (indexHom_conj_heq _ _ (moduleEdgeMap e.edge)).symm).symm.trans he
  exact apply_eq_of_mk₁_eq h

end Index

/-- The value of an object of sections at a point is its family there. -/
theorem coCartesianSectionsEval_app_eq_familyAt {B E K : SSet.{u}} {p : E ⟶ B ⊗ NFin.{u}}
    {a : K ⟶ B} (y : (sectionsOn p a) _⦋0⦌) (v : K _⦋0⦌) :
    (coCartesianSectionsEval p (a ▷ NFin.{u}) v).app _ y = (familyAt y).app _ v := by
  refine congrArg ((familiesMap p (a ▷ NFin.{u})).app _) (Prod.ext ?_ ?_)
  · exact const_app_zero (X := (sectionsOn p a : SSet.{u})) v y
  · exact (const_app_zero y v).symm

/-- The value at a point of an arrow of sections lies over the map of pointed sets of the arrow. -/
theorem toNFin_evalEdge {k : Type u} [Field k] {K : SSet.{u + 1}} {a : K ⟶ DGAlgebra k}
    {s t : (sectionsOn (moduleFamilyProj k) a) _⦋0⦌} (θ : SSet.Edge s t) (v : K _⦋0⦌) :
    (moduleFamilyToNFin k).app _ (evalEdge θ v).edge =
      (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})).app _ θ.edge := by
  have h : coCartesianSectionsEval (moduleFamilyProj k) (a ▷ NFin.{u + 1}) v ≫
      moduleFamilyToNFin k =
      coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1}) := by
    rw [show moduleFamilyToNFin k = moduleFamilyProj k ≫ snd _ _ from (lift_snd _ _).symm,
      ← Category.assoc, coCartesianSectionsEval_comp, Category.assoc, whiskerRight_snd, lift_snd]
  rw [← h, NatTrans.comp_app_apply]
  exact congrArg ((moduleFamilyToNFin k).app (op ⦋1⦌)) (θ.map_edge _)

section Fibre

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
  {q : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {n : ℕ} {σ : ComposableArrows O n}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s) (x : SubOperation π σ)

omit [CharZero k] in
/-- **The value at a part, pulled back to the fibre over its operation, is at each point the
section at a point over the part** with the chain and the algebra of the point. -/
theorem exists_partPoint_of_fibrePoint
    (v : (Prestack.dgPoints (operationFibre q hlift hfac
      ((SubOperation.toOperation σ).obj x)).deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ P : PartPoint (pullback.fst a (toAnimated k) ≫ ω) σ x,
      c.app _ ((pullback.fst a (toAnimated k)).app _ P.val) =
          ComposableArrows.mk₀ (ClassicalPrestack.classicalPointAt v).1 ∧
      (pullback.snd a (toAnimated k)).app _ P.val = (Prestack.dgPoints.algebra _).app _ v ∧
      (coCartesianSectionsEval (moduleFamilyProj k)
          (Prestack.dgPoints.algebra _ ▷ NFin.{u + 1}) v).app _
        ((sectionsPullback (moduleFamilyProj k) (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
          (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
            (SSet.yonedaEquiv (partValue x hs))) = s.app _ P.point := by
  let i := (Hecke.fibreSpaceIso hlift hfac hc hW ((SubOperation.toOperation σ).obj x)).hom
  let ω' := pullback.fst a (toAnimated k) ≫ ω
  let z : (partSpace ω' x) _⦋0⦌ := i.app _ v
  have hfst : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω').app _
      ((toPoints ω' σ x).app _ z) = ComposableArrows.mk₀ x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      toPoints ω' σ x ≫ pullback.fst _ _ = _) (op ⦋0⦌)) z).trans
      ((const_app_zero _ _).trans (ComposableArrows.ext₀ rfl))
  let P : PartPoint ω' σ x := ⟨(toPoints ω' σ x).app _ z, hfst⟩
  have hval : P.val = (pullback.snd _ _ : partSpace ω' x ⟶ _).app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (toPoints_snd x) (op ⦋0⦌)) z
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [hval]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Hecke.fibreSpaceIso_hom_chains hlift @hfac hc hW _) (op ⦋0⦌)) v).trans ?_
    exact ComposableArrows.ext₀ rfl
  · rw [hval]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (Hecke.fibreSpaceIso_hom_base hlift @hfac hc hW _) (op ⦋0⦌)) v
  · have hfam := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((familyAt_sectionsPullback i (Hecke.fibreSpaceIso_hom_base hlift @hfac hc hW _)
        (SSet.yonedaEquiv (partValue x hs))).trans
          (congrArg (i ≫ ·) (familyAt_partValue hs x))) (op ⦋0⦌)) v
    refine ((coCartesianSectionsEval_app_eq_familyAt _ v).trans hfam).trans ?_
    rfl

end Fibre

namespace UnitAssociative

open LanglandsTheory.Translations (stepsOperation)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {p : ℕ}
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hc : IsPullback (automorphicPoints.toChains k H X)
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
    (lift (smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hH : HopfAlgebra.IsReductive k H) {T : HopfAlgebra.BorelTorus k H Λ}
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
  (hinert : ∀ (i : Fin (p + 1)) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
    ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
      ((levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
  (hperverse : IsShiftedPerverse M hM) (hdelta : ∀ x, IsDeltaAtUnit T M hM x)

/-- Every step is a leaf of the whole of the steps. -/
theorem mem_leaves_stepsWhole (i : Fin (p + 1)) :
    i ∈ (stepsWhole.{u} (p := p)).leaves :=
  SubOperation.mem_leaves.2 rfl

/-- The leaves of the whole of the steps are the steps, all sent to the output. -/
theorem leavesMap_pushHom (c : Fin (stepsWhole.{u} (p := p)).leaves.card) :
    ∃ d, SubOperation.leavesMap
      (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := p)) (0 : Fin 1)) c =
        some d := by
  obtain ⟨d, hd⟩ := exists_leaf_eq (s := (endPart (π := FactorisationOperad.toFinPtd)
    (σ := stepsChain.{u} (p := p)) (0 : Fin 1)).leaves) (a := (0 : Fin 1))
    (SubOperation.mem_leaves.2 (positionMap_map_self _ _))
  exact ⟨d, (leavesMap_eq_some_iff _).2 (by rw [hd]; rfl)⟩

include hH hFM hinert hperverse hdelta in
/-- **A tensor product over the steps has at a field point with steps of shapes `l` nothing above
`-⟨2ρ, ∑ l⟩`**: an arrow out of the value at the steps that is coCartesian over their
convolution, read at a point of the fibre with a chain isomorphic to one with those steps. -/
theorem forall_homologyVanishes_of_steps
    {m : (Prestack.QCoh (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (stepsOperation.{u} p)).deRham : SSet.{u + 1}) _⦋0⦌}
    (θ : SSet.Edge ((sectionsPullback (moduleFamilyProj k)
        (Hecke.fibreSpaceIso hR hR' hc hW _).hom
        (Hecke.fibreSpaceIso_hom_base hR hR' hc hW _)).app _
          (SSet.yonedaEquiv (partValue (stepsWhole.{u} (p := p))
            (isCorrespondenceSection_sectionAt F hF _)))) m.1)
    (hθp : (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁
      ((SubOperation.toFinPtd (stepsChain.{u} (p := p))).map
        (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := p)) (0 : Fin 1))))
    (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hRf : IsFieldAlgebra R)
    {v : (Prestack.dgPoints (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (stepsOperation.{u} p)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex R)
    {Y' : RootedChainPoint.{u, u + 1} k H X}
    (y : Y' ⟶ (ClassicalPrestack.classicalPointAt v).1)
    (hy : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (stepsOperation.{u} p)) (RootedChainPoint.Hom.chain y).map) y)
    (hiso : IsIso (RootedChainPoint.Hom.chain y).map)
    {l : Fin (p + 1) → (Λ →+ ℤ)} (hl : ∀ i, T.IsDominant (l i))
    (hsteps : ∀ i, ∃ G : (grassmannianGerbe k H X 0).obj,
      IsStep i Y' G.obj.point ∧ HasPositionShape G.obj T (l i))
    {n : ℤ} (hn : -((∑ i, l i) T.twoRho) < n) :
    ∀ j, ((Prestack.valueTuple _ m v).obj j).toDGModule.HomologyVanishes n := by
  classical
  intro j
  let hs := isCorrespondenceSection_sectionAt F hF (stepsChain.{u} (p := p))
  obtain ⟨P, hPc, hPR, hPv⟩ := exists_partPoint_of_fibrePoint hR @hR' hc hW hs
    (stepsWhole.{u} (p := p)) v
  let x := (sectionsPullback (moduleFamilyProj k) (Hecke.fibreSpaceIso hR hR' hc hW _).hom
    (Hecke.fibreSpaceIso_hom_base hR @hR' hc hW
      ((SubOperation.toOperation (stepsChain.{u} (p := p))).obj stepsWhole))).app _
        (SSet.yonedaEquiv (partValue (stepsWhole.{u} (p := p)) hs))
  let e := evalEdge θ v
  have he : (moduleFamilyToNFin k).app _ e.edge = ComposableArrows.mk₁
      ((SubOperation.toFinPtd (stepsChain.{u} (p := p))).map
        (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := p))
          (0 : Fin 1))) := by
    refine Eq.trans ?_ hθp
    exact toNFin_evalEdge θ v
  obtain ⟨ha, hb, hidx⟩ := indexHom_levelEdgeMap_eq e he
  -- every position of the start goes to the only position of the end
  have hfib : ∀ c, c ∈ Koszul.fibre (levelEdgeMap e).indexHom j := fun c => by
    obtain ⟨c', rfl⟩ := (finCongr ha).surjective c
    obtain ⟨d, hd⟩ := leavesMap_pushHom c'
    refine mem_fibre.2 ((hidx c').trans ?_)
    refine (congrArg (fun o : Option (Fin _) => o.map (Fin.cast hb)) (hd :
      ((SubOperation.toFinPtd (stepsChain.{u} (p := p))).map
        (pushHom (π := FactorisationOperad.toFinPtd)
        (σ := stepsChain.{u} (p := p)) (0 : Fin 1))) c' = some d)).trans ?_
    refine congrArg some (Fin.ext ?_)
    have hd0 : (d : ℕ) = 0 := val_eq_zero_of_subset_singleton (a := (0 : Fin 1))
      (fun b _ => Finset.mem_singleton.2 (Subsingleton.elim (α := Fin 1) b 0)) d
    have hj0 : (j : ℕ) = 0 := val_eq_zero_of_subset_singleton (a := (0 : Fin 1))
      (fun b _ => Finset.mem_singleton.2 (Subsingleton.elim (α := Fin 1) b 0))
      (Fin.cast hb.symm j)
    simp [hd0, hj0]
  let σc := (stepsWhole.{u} (p := p)).leaves.orderEmbOfFin rfl
  let b : Fin (vertexTuple _).index.card → ℤ :=
    fun c => -(l (σc (Fin.cast ha.symm c)) T.twoRho)
  have hsum : ∑ c ∈ Koszul.fibre (levelEdgeMap e).indexHom j, b c = -((∑ i, l i) T.twoRho) := by
    rw [Finset.eq_univ_iff_forall.2 hfib, AddMonoidHom.finsetSum_apply, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv ((finCongr ha.symm).trans (Equiv.ofBijective σc
      ⟨σc.injective, fun i => exists_leaf_eq (mem_leaves_stepsWhole i)⟩)) _ _ fun c => rfl
  refine homologyVanishes_eval θ hθ v hv hRf j ⟨Fin.cast ha ⟨0, ?_⟩, hfib _⟩ b
    (fun c _ i hi => ?_) (hsum ▸ hn)
  · exact Finset.card_pos.2 ⟨_, mem_leaves_stepsWhole (0 : Fin (p + 1))⟩
  obtain ⟨G, hstep, hshape⟩ := hsteps (σc (Fin.cast ha.symm c))
  have hleaf := homologyVanishes_leaf_of_twoRho_lt (σc (Fin.cast ha.symm c)) hR @hR' hH F hF hFM
    (hinert _) hperverse hdelta P hRf (hPR.trans hv) hPc y hy hiso hstep (hl _) hshape
    (Fin.cast ha.symm c) rfl hi
  have key : ∀ {w w' : (moduleFamily k) _⦋0⦌} (_ : w = w') (d : Fin (vertexTuple w).index.card)
      (d' : Fin (vertexTuple w').index.card), (d : ℕ) = d' →
      ((vertexTuple w').obj d').HomologyVanishes i →
      ((tupleOf w).obj d).toDGModule.HomologyVanishes i := by
    rintro w _ rfl d d' h hv
    obtain rfl : d = d' := Fin.ext h
    exact LanglandsTheory.homologyVanishes_level_iff.1 hv
  exact key hPv c (leafPosition hs P (Fin.cast ha.symm c)) rfl hleaf

end UnitAssociative

end LanglandsTheory

end
