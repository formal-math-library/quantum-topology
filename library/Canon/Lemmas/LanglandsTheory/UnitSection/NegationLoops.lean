import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.NegationHomotopy
import Canon.Lemmas.LanglandsTheory.UnitSection.LocusEquivalence

/-!
# A half-twisted sheaf is half-twisted on the gerbe of roots over tuples

The map from roots of the trivial line to the Grassmannian carries `-1` of the gerbe to the change
of sign of the root of a chain, so the pullback of a half-twisted sheaf on the local Hecke space is
half-twisted on the gerbe.

See more: Gaitsgory-Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.1.

## Main results

* `LanglandsTheory.UnitSection.isNegation_gerbePointMap`: `-1` changes the sign of the root.
* `LanglandsTheory.UnitSection.mem_halfTwisted_gerbeToGrassmannian`: the pullback is half-twisted.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet HopfAlgebra

namespace LanglandsTheory.UnitSection

open FactorisationOperation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

/-- **`-1` of the gerbe changes the sign of the root of the chain.** -/
theorem isNegation_gerbePointMap (P : (tupleRootsGerbe X n).obj) :
    RootedChainPoint.IsNegation (gerbePointMap hH ((gerbeNeg _).hom.app P)).hom := by
  refine ⟨nonempty_rootSet_wholeIdentity, ⟨rootSet_eq⟩, ?_, fun {D D'} h e x => ?_⟩
  · exact congrArg (fun f => f.hom.chain) (unitPointMap_id hH (fun i => P.point.2 ⟨i⟩) _)
  · subst e
    rfl

omit [IsAlgClosed k] [CharZero k] in
/-- The image of a point of the de Rham prestack in the chains of a functor. -/
theorem nerveMap_deRhamMap_apply {Y Y' : ClassicalPrestack.{u} k}
    (φ : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory) {D : Type _}
    [Category D] (F : Y'.obj ⥤ D) (e : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋1⦌) :
    ((fibreProduct Y'.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫
        nerveMap F).app _ ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap φ)).app _ e).1.1 =
      e.1.1.1.1 ⋙ φ.toFunctor ⋙ F :=
  rfl

/-- A functor takes the chain of an arrow to the chain of its image. -/
theorem comp_eq_mk₁ {C : Type*} [Category* C] {D : Type*} [Category* D] (F : C ⥤ D) {X₀ X₁ : C}
    {f : X₀ ⟶ X₁} {c : ComposableArrows C 1} (h : c = ComposableArrows.mk₁ f) :
    c ⋙ F = ComposableArrows.mk₁ (F.map f) :=
  h ▸ ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The pullback of a half-twisted sheaf to the gerbe of roots over tuples is half-twisted.** -/
theorem mem_halfTwisted_gerbeToGrassmannian (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    (h : IsHalfTwisted M) :
    (ClassicalPrestack.dmodPullback (gerbeToGrassmannian (X := X) (n := n) hH)).app _
        (grassmannianRestriction M hM) ∈
      (halfTwisted (StackLine.trivial (pointsStack X (ULift.{u} (Fin (n + 1)))))).obj (op ⦋0⦌) := by
  obtain ⟨b, s, hs⟩ := M
  cases hM
  refine (vertex_mem_fullSubcomplex_iff _).2 fun e he => ?_
  refine (NegationHomotopy.isNegatedBy_underlyingPullback _ _ e).2 ?_
  obtain ⟨P, a, R, h₁, h₂⟩ := he
  have h₂' : (Prestack.dgPoints.algebra (tupleRootsGerbe X n).deRham).app (op ⦋1⦌) e =
      (DGAlgebra k).σ 0 R := h₂
  let g := ClassicalPrestack.deRhamMap (gerbeToGrassmannian (X := X) (n := n) hH)
  let e' := (Prestack.dgPointsMap g).app _ e
  let Pt := partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X)
    (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
  let e'' : Pt _⦋1⦌ := (grassmannianParts k H X n).app _ e'
  have hq : (pullback.fst _ _ : Pt ⟶ _).app _ e'' =
      (nerve (SubOperation FactorisationOperad.toFinPtd _)).σ 0
        (ComposableArrows.mk₀ (singlePart (heckeColour n))) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _) _) e').trans
      (InfinityCat.const_app_one _ _)
  have hdeg : ∀ {Y : SSet.{u + 1}} {w : Y _⦋1⦌} {v : Y _⦋0⦌}, w = Y.σ 0 v →
      w = Y.σ 0 (Y.δ 1 w) := by
    rintro Y _ v rfl
    exact (congrArg (Y.σ 0) (δ_comp_σ_succ_apply (i := (0 : Fin 1)) v)).symm
  let r₁ : Pt ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X) := pullback.snd _ _
  have hf : grassmannianParts k H X n ≫ r₁ ≫
      pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) =
        (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X n))).ι ≫
          fst _ _ ≫ RootedGrassmannianPoint.toHeckeSpace k H X n := by
    rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_fst]
  have ha : grassmannianParts k H X n ≫ r₁ ≫
      pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k) =
        Prestack.dgPoints.algebra _ := by
    rw [grassmannianParts, pullback.lift_snd_assoc, pullback.lift_snd]
  have hloop : IsNegationLoop (r₁.app _ e'') := by
    have hz : (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        (r₁.app _ e'') = (RootedGrassmannianPoint.toHeckeSpace k H X n).app _ e'.1.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hf _) e'
    have hR : (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        (r₁.app _ e'') = (DGAlgebra k).σ 0 R :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋1⦌)) e').trans
        ((ConcreteCategory.congr_hom
          (NatTrans.congr_app (Prestack.dgPointsMap_algebra g) (op ⦋1⦌)) e).trans h₂')
    have hhom : (automorphicPoints k H X).hom.app _
        ((RootedGrassmannianPoint.toHeckeSpace k H X n).app _ e'.1.1) =
        (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k).σ 0
          (ComposableArrows.mk₀ (identity (heckeColour n)), a) := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _
        (RootedGrassmannianPoint.toHeckeSpace_fac k H X n)) _) e'.1.1).trans ?_
      refine Prod.ext ?_ ?_
      · exact (InfinityCat.const_app_one (A := (ClassicalPrestack.deRham
            (grassmannianGerbe k H X n)).points) (K := nerve FactorisationOperation.{u + 1})
          (ComposableArrows.mk₀ (identity (heckeColour n))) e'.1.1 :)
      · exact (congrArg Prod.snd h₁ :)
    refine ⟨hdeg ((congrArg _ hz).trans hhom), hdeg hR, (gerbePoint hH P).point,
      (gerbePointMap hH ((gerbeNeg _).hom.app P)).hom, isNegation_gerbePointMap hH P, ?_⟩
    refine (congrArg _ hz).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _
      (RootedGrassmannianPoint.toHeckeSpace_fac k H X n)) _) e'.1.1).trans ?_
    refine (nerveMap_deRhamMap_apply (gerbeToGrassmannian hH)
      (RootedGrassmannianPoint.toRooted k H X n) e).trans ?_
    exact comp_eq_mk₁ ((gerbeToGrassmannian hH).toFunctor ⋙
      RootedGrassmannianPoint.toRooted k H X n)
      (congrArg Prod.fst h₁)
  have hneg := h e'' (hdeg hq) hloop
  have hnat : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) (a : A _⦋1⦌),
      f.app _ (A.δ 1 a) = B.δ 1 (f.app _ a) :=
    fun f a => NatTrans.naturality_apply f (SimplexCategory.δ 1).op a
  have hm : Prestack.sectionMap _ (grassmannianRestriction ⟨_, s, hs⟩ rfl) =
      grassmannianParts k H X n ≫ s := (homVertexEquiv _ _).symm_apply_apply _
  unfold Prestack.IsNegatedBy
  rw [hm, ← ha]
  have hd := hnat (grassmannianParts k H X n) e'
  change Prestack.IsNegationEdge
    ((r₁ ≫ pullback.snd _ _).app _ ((grassmannianParts k H X n).app _ _))
    (s.app _ ((grassmannianParts k H X n).app _ _)) (s.app _ e'')
  rw [hd]
  exact hneg

end LanglandsTheory.UnitSection

end
