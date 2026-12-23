import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.TwoStepGerbeCentre
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.RootLifts
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SliceValueBounds
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepGerbe
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepOffUnit

/-!
# Tensor products of values at steps off the trivial first steps

A crystal on the chains of two steps over their whole with the pullback to the chains with roots
of the tensor product of the values at the steps has no values at the field points whose first
step is not trivial, when the values have none off the unit locus.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.UnitAssociative.exists_fieldSliceLift`: roots over a field;
* `LanglandsTheory.UnitAssociative.forall_homologyVanishes_of_not_firstStepExtends`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  InfinityCat.Operators ClassicalLanglands LanglandsStatement LanglandsSpectral CommDGAlgCat
  LanglandsStatement.FactorisationOperation
open LanglandsTheory.Translations (stepsOperation stepSlice)
open LanglandsTheory.Hecke (RootedFibre forgetObj forgetMap sliceForget outputPart toOutputPart
  chainBase_exists_lift chainBase_existsUnique_factor)

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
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
  (hH : HopfAlgebra.IsReductive k H)
  (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))

include hH in
/-- **Chains of two steps over the whole have roots over a field.** -/
theorem exists_fieldSliceLift (z : (stepSlice 1 (forgetObj w)).obj)
    (hz : IsField ((stepSlice 1 (forgetObj w)).p.obj z)) :
    ∃ (z' : (sliceTotal (operationTransport (RootedChainPoint.toBase k H X) hR hR'
        (toOutputPart (stepsOperation.{u} 1))) w).obj)
      (j : z ⟶ (sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
        (toOutputPart (stepsOperation.{u} 1)) w).obj z'),
      IsIso ((stepSlice 1 (forgetObj w)).p.map j) := by
  let hinv := invertible_runDet_chainPoint (X := X) hH
  let hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E),
      _ := fun {_ _} f {_ _} h => exists_runPushMap hH f h
  obtain ⟨Q, rfl⟩ := exists_squareRootPoint_of_isField (Hecke.runLineOn hinv hpush
    chainBase_exists_lift chainBase_existsUnique_factor (toOutputPart (stepsOperation.{u} 1))
    (forgetObj w) (stepRun 0)) hz
  obtain ⟨z', φ, h, hφ⟩ := exists_hom_stepGerbe hinv hpush hR hR' chainBase_exists_lift
    chainBase_existsUnique_factor (fun P _ _ _ h => RunMul.exists_bijective_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') w (y := Q.point)
    ⟨Q.root, Q.invertible, Q.square, Q.square_surjective⟩
  exact ⟨z', φ.point, hφ ▸ (eqToIso h).isIso_hom⟩

variable
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
  (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
  (hinert : ∀ (i : Fin 2) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
    ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
      ((levelEdgeMap ((inertMove i a ha).map
        (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
  (hoff : ∀ y, ClassicalPrestack.classicalPointAt y ∈
      UnitSupport.offUnit (k := k) (H := H) (X := X) →
    ∀ (n : ℤ) i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj
      i).toDGModule.HomologyVanishes n)
  {m : (Prestack.QCoh (operationFibre (RootedChainPoint.toBase k H X) hR hR'
    (stepsOperation.{u} 1)).deRham : SSet.{u + 1}) _⦋0⦌}
  (θ : SSet.Edge ((sectionsPullback (moduleFamilyProj k)
      (Hecke.fibreSpaceIso hR hR' hc hW _).hom
      (Hecke.fibreSpaceIso_hom_base hR hR' hc hW _)).app _
        (SSet.yonedaEquiv (partValue (stepsWhole.{u} (p := 1))
          (isCorrespondenceSection_sectionAt F hF _)))) m.1)
  (hθp : (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁
    ((SubOperation.toFinPtd (stepsChain.{u} (p := 1))).map
      (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1)) (0 : Fin 1))))
  (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
include hFM hinert hoff hθp hθ in
/-- **The tensor product of the values has no values at a field point with a first step off the
unit locus.** -/
theorem forall_homologyVanishes_of_step_offUnit
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hRf : IsFieldAlgebra R)
    {v : (Prestack.dgPoints (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (stepsOperation.{u} 1)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex R)
    {G : (grassmannianGerbe k H X 0).obj}
    (hstep : IsStep (0 : Fin 2) (ClassicalPrestack.classicalPointAt v).1 G.obj.point)
    (hG : G ∈ UnitSupport.offUnit) (n : ℤ) :
    ∀ j, ((Prestack.valueTuple _ m v).obj j).toDGModule.HomologyVanishes n := by
  classical
  intro j
  let hs := isCorrespondenceSection_sectionAt F hF (stepsChain.{u} (p := 1))
  obtain ⟨P, hPc, hPR, hPv⟩ := exists_partPoint_of_fibrePoint hR hR' hc hW hs
    (stepsWhole.{u} (p := 1)) v
  obtain ⟨A, hA, hA', -⟩ := exists_chain_of_spacePoint P.val
  obtain rfl : A = (ClassicalPrestack.classicalPointAt v).1 :=
    congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (hA.symm.trans hPc)
  obtain ⟨g, hg, hgd, hgc⟩ := exists_grassmannianPoint X (algebrasOf P.val) G
    (hstep.algebra_eq.trans hA')
  obtain ⟨c, hcst⟩ := exists_leaf_eq (mem_leaves_stepsWhole.{u} (p := 1) (0 : Fin 2))
  obtain ⟨ha, hb, hidx⟩ := indexHom_levelEdgeMap_eq (evalEdge θ v)
    (f := (SubOperation.toFinPtd (stepsChain.{u} (p := 1))).map
      (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1)) (0 : Fin 1)))
    ((toNFin_evalEdge θ v).trans hθp)
  refine homologyVanishes_eval_of_acyclic θ hθ v hv hRf j (c := Fin.cast ha c) ?_ (fun i => ?_) n
  · obtain ⟨d, hd⟩ := leavesMap_pushHom (p := 1) c
    refine mem_fibre.2 ((hidx c).trans ?_)
    refine (congrArg (fun o : Option (Fin _) => o.map (Fin.cast hb)) (hd :
      ((SubOperation.toFinPtd (stepsChain.{u} (p := 1))).map
        (pushHom (π := FactorisationOperad.toFinPtd) (σ := stepsChain.{u} (p := 1))
          (0 : Fin 1))) c = some d)).trans (congrArg some (Fin.ext ?_))
    have hd0 : (d : ℕ) = 0 := val_eq_zero_of_subset_singleton (a := (0 : Fin 1))
      (fun b _ => Finset.mem_singleton.2 (Subsingleton.elim (α := Fin 1) b 0)) d
    have hj0 : (j : ℕ) = 0 := val_eq_zero_of_subset_singleton (a := (0 : Fin 1))
      (fun b _ => Finset.mem_singleton.2 (Subsingleton.elim (α := Fin 1) b 0))
      (Fin.cast hb.symm j)
    simp [hd0, hj0]
  have hcard : 0 < (vertexTuple
      (Prestack.sectionValue _ (grassmannianRestriction M hM) g)).index.card := by
    change 0 < (tupleOf _).index.card
    rw [tupleOf_sectionValue]
    exact (Prestack.exists_valueTuple_eq (grassmannianRestriction M hM)
      (hg.trans (hPR.trans hv))).choose_spec ▸ Nat.one_pos
  have hval := hoff g (hgc ▸ hG) i
  rw [← tupleOf_sectionValue] at hval
  have hleaf := (homologyVanishes_leaf_iff_of_isStep (0 : Fin 2) F hF hFM (hinert _) P hPc hg
    (by rw [hgd]; exact hstep) c hcst ⟨0, hcard⟩ i).2
      (LanglandsTheory.homologyVanishes_level_iff.2 (hval _))
  have key : ∀ {w w' : (moduleFamily k) _⦋0⦌} (_ : w = w') (d : Fin (vertexTuple w).index.card)
      (d' : Fin (vertexTuple w').index.card), (d : ℕ) = d' →
      ((vertexTuple w').obj d').HomologyVanishes i →
      ((tupleOf w).obj d).toDGModule.HomologyVanishes i := by
    rintro w _ rfl d d' h hv
    obtain rfl : d = d' := Fin.ext h
    exact LanglandsTheory.homologyVanishes_level_iff.1 hv
  exact key hPv (Fin.cast ha c) (leafPosition hs P c) rfl hleaf

include hH hFM hinert hoff hθp hθ in
/-- **On the slice there are no values at the field points with a first step that is not trivial**,
for a crystal with the pullback to the chains with roots of the tensor product over the steps. -/
theorem forall_homologyVanishes_of_not_firstStepExtends
    {M₀ : Prestack.qcohHo.obj (op (stepSlice 1 (forgetObj w)).deRham)}
    (j₀ : (Prestack.sheafPullback (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj
        (operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1))
        ((operationTransport (RootedChainPoint.toBase k H X) hR hR'
          (toOutputPart (stepsOperation.{u} 1))).toFunctor ⋙ coyoneda.obj (op w))))).obj
      (SSet.hoObj m) ≅
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap (sliceForget hR hR' chainBase_exists_lift
        chainBase_existsUnique_factor (toOutputPart (stepsOperation.{u} 1)) w))).obj M₀)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hRf : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (stepSlice 1 (forgetObj w)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra (stepSlice 1 (forgetObj w)).deRham).app _ y = algebraVertex R)
    {z : (stepSlice 1 (forgetObj w)).obj} (hyz : ClassicalPrestack.classicalPointAt y = z)
    (hext : ¬ FirstStepExtends z.1.1 z.1.2.symm) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple (stepSlice 1 (forgetObj w)).deRham M₀.as.as y).obj
      i).toDGModule.HomologyVanishes n := by
  let TR := operationTransport (RootedChainPoint.toBase k H X) hR hR'
    (toOutputPart (stepsOperation.{u} 1))
  let WR := sliceTotal TR w
  let VR := operationFibre (RootedChainPoint.toBase k H X) hR hR' (stepsOperation.{u} 1)
  let φ := sliceForget hR hR' chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart (stepsOperation.{u} 1)) w
  let t := ClassicalPrestack.elementsProj VR (TR.toFunctor ⋙ coyoneda.obj (op w))
  have hz : IsField ((stepSlice 1 (forgetObj w)).p.obj z) :=
    hyz ▸ isField_classicalPointAt hRf hy
  obtain ⟨z', j, hj⟩ := exists_fieldSliceLift hR hR' hH w z hz
  have hz' : IsField z'.1.1.chain.algebra :=
    (CommAlgCat.algEquivOfIso (asIso ((stepSlice 1 (forgetObj w)).p.map j))).symm.toMulEquiv.isField
      hz
  have hext' : ¬ FirstStepExtends z'.1.1.chain z'.1.2.symm := fun h =>
    hext (FirstStepExtends.of_injective j.1.1 (fiber_map_fst (Hecke.chainBase k H X) j.1)
      (CommAlgCat.algEquivOfIso (asIso ((stepSlice 1 (forgetObj w)).p.map j))).injective h)
  -- a field over which the first step is a point of the Grassmannian, and a dg point there
  obtain ⟨K, ι, hK, hstep⟩ := exists_fieldExtension_isStep hR hR' hH z'.1.2 hz' (0 : Fin 2)
  obtain ⟨z'', χ, hχ⟩ := WR.exists_lift z' (ι : WR.p.obj z' ⟶ K)
  have hK'' : WR.p.obj z'' = K := @IsHomLift.codomain_eq _ _ _ _ WR.p _ _ _ _ _ χ hχ
  have hKf : IsField (WR.p.obj z'') := hK''.symm ▸ hK
  have : IsDomain (WR.p.obj z'') := hKf.isDomain
  obtain ⟨ε, -⟩ := exists_resolution_reducedComponents (WR.p.obj z'')
  obtain ⟨q, ψ, h, hq, hψ⟩ := exists_dgPoint_of_classicalPoint (X := WR) ε
  have hS : IsFieldAlgebra (resolvedAlgebra (ofAlgebra k (WR.p.obj z'' : Type u))) := by
    let _ : Field (WR.p.obj z'') := hKf.toField
    exact isFieldAlgebra_resolvedAlgebra _
  let x := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap φ)).app _ q
  have hx := (algebra_dgPointsMap (ClassicalPrestack.deRhamMap φ) q).trans hq
  let v := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap t)).app _ q
  have hv := (algebra_dgPointsMap (ClassicalPrestack.deRhamMap t) q).trans hq
  refine (forall_homologyVanishes_iff_of_classicalHom M₀.as.as hRf hS hy hx
    (eqToHom hyz ≫ j ≫ φ.map (χ ≫ ψ) ≫ eqToHom (classicalPointAt_dgPointsMap φ q).symm) n).2 ?_
  refine (forall_homologyVanishes_iff_of_pullbackIso _ _ j₀ hq n).1 ?_
  have hcl : ClassicalPrestack.classicalPointAt v = t.obj (ClassicalPrestack.classicalPointAt q) :=
    classicalPointAt_dgPointsMap t q
  let f : t.obj z' ⟶ ClassicalPrestack.classicalPointAt v := t.map (χ ≫ ψ) ≫ eqToHom hcl.symm
  let κ : K ⟶ VR.p.obj (ClassicalPrestack.classicalPointAt v) :=
    (eqToHom hK''.symm ≫ ε.hom ≫ eqToHom h) ≫
      eqToHom ((t.w_obj _).symm.trans (congrArg VR.p.obj hcl.symm))
  have hmap : VR.p.map f = eqToHom (t.w_obj z') ≫ ι ≫ κ := by
    rw [Functor.map_comp, eqToHom_map, show VR.p.map (t.map (χ ≫ ψ)) = _ from
      Functor.congr_hom t.w (χ ≫ ψ), Functor.map_comp, hψ,
      @IsHomLift.fac' _ _ _ _ WR.p _ _ _ _ _ χ hχ]
    simp [κ]
    exact congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)
  have hlift : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (stepsOperation.{u} 1)) (ι ≫ κ)) f.1 := by
    refine IsHomLift.of_fac' _ _ _ (Prod.ext z'.1.2 rfl)
      (Prod.ext (ClassicalPrestack.classicalPointAt v).2 rfl) (Prod.ext ?_ ?_)
    · exact (fiber_map_fst (RootedChainPoint.toBase k H X) f).trans (by simp)
    · rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd]
      exact hmap.trans ((congrArg (eqToHom _ ≫ ·) (Category.comp_id (ι ≫ κ))).symm)
  obtain ⟨G, hG⟩ := hstep κ _ f.1 hlift
  have hvf : IsField (ClassicalPrestack.classicalPointAt v).1.chain.algebra :=
    isField_classicalPointAt hS hv
  refine forall_homologyVanishes_of_step_offUnit hR hR' hc hW F hF hFM hinert hoff θ hθp hθ hS hv
    hG (mem_offUnit_of_isStep hR hR' (ClassicalPrestack.classicalPointAt v).2.symm hvf
      (fun hv' => hext' ?_) hG) n
  refine FirstStepExtends.of_injective (RootedChainPoint.Hom.chain f.1)
    (fiber_map_fst (RootedChainPoint.toBase k H X) f) ?_ hv'
  let _ : Field (t.obj z').1.chain.algebra := IsField.toField hz'
  have : Nontrivial (ClassicalPrestack.classicalPointAt v).1.chain.algebra := hvf.nontrivial
  exact (RootedChainPoint.Hom.chain f.1).map.hom.toRingHom.injective

end LanglandsTheory.UnitAssociative

end
