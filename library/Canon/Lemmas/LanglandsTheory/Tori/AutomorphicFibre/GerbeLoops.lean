import Canon.Lemmas.LanglandsTheory.LevelFibre.IdentityPoints
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.IdentityPointDescent
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.NegationHomotopy

/-!
# Loops of `-1` of the gerbe and loops of chains

The point over the identity of the module without labels of a loop of `-1` of the gerbe of square
roots changes the signs of the roots of a chain, so a sheaf on the gerbe that gives a sheaf
half-twisted on the curve is half-twisted.

## Main results

* `LanglandsTheory.IdentityPoints.isGlobalNegationLoop_fromGerbe`
* `LanglandsTheory.IdentityPoints.isNegatedBy_of_isHalfTwistedOnCurve`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet

namespace LanglandsTheory.IdentityPoints

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) [CharZero k]

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The chain of `-1` of a bundle with root changes the signs of its roots. -/
theorem isNegation_map_gerbeNeg (P : SquareRootPoint L) :
    RootedGlobalChain.IsNegation (SingleBundle.functor.map ((gerbeNeg L).hom.app P)) := by
  let A := SingleBundle.rootedChain P
  let f : A ⟶ A :=
    { chain := GlobalChain.Hom.id A.chain
      root := fun {D _} h => (gerbeNeg L).hom.app (A.rootPoint D) ≫
        RootedGlobalChain.castPoint (RootedGlobalChain.eq_of_eq_lift_id h)
      root_point := fun {D _} h => by
        refine (SquareRootPoint.comp_point _ _).trans ?_
        rw [RootedGlobalChain.castPoint_point (RootedGlobalChain.eq_of_eq_lift_id h)
          (congrArg Subtype.val h).le]
        exact Category.id_comp _ }
  have hf : RootedGlobalChain.IsNegation f := ⟨rfl, fun {D c} h e x =>
    (SquareRootPoint.comp_root _ _ x).trans
      ((SquareRootPoint.Hom.root (RootedGlobalChain.castPoint e)).map_neg x)⟩
  have hP := SingleBundle.isPlain_rootedChain P
  suffices h : SingleBundle.functor.map ((gerbeNeg L).hom.app P) = f from h ▸ hf
  refine PlainChain.hom_ext hP hP (PlainChain.cut_eq hP _ _)
    (PlainChain.cut_eq hP (SingleBundle.cut P.point)
      ((SingleBundle.cut P.point).lift f.chain.operation)) ?_
  refine (SingleBundle.root_map _ _).trans ?_
  refine Eq.trans ?_ (Category.comp_id ((gerbeNeg L).hom.app _)).symm
  have hn := (gerbeNeg L).hom.naturality (SingleBundle.toStart P)
  exact (IsIso.inv_comp_eq (SingleBundle.toStart P)).2 hn.symm

omit [CharZero k] in
/-- **The identity point of a loop of `-1`** changes the signs of the roots of a chain. -/
theorem isGlobalNegationLoop_fromGerbe
    {e : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌} (he : e ∈ negLoops L) :
    IsGlobalNegationLoop χ hχ
      ((pullback.snd _ _ : bunIdentityPoints χ hχ ⟶ _).app _ ((fromGerbe χ hχ).app _ e)) := by
  obtain ⟨P, a, R, h₁, h₂⟩ := he
  have h₂' : (Prestack.dgPoints.algebra (squareRootGerbe L).deRham).app _ e =
      (DGAlgebra k).σ 0 R := h₂
  have hpt : (fromGerbe χ hχ ≫ pullback.snd _ _ ≫ pullback.fst _ _).app _ e =
      (fromDeRham χ hχ).app _ ((Prestack.dgPoints.point _).app _ e) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fromGerbe_point χ hχ) _) e
  have halg : (fromGerbe χ hχ ≫ pullback.snd _ _ ≫ pullback.snd _ _).app _ e =
      (DGAlgebra k).σ 0 R :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fromGerbe_algebra χ hχ) _) e).trans h₂'
  have hdeg : ∀ {Y : SSet.{u + 1}} {w : Y _⦋1⦌} {s : Y _⦋0⦌}, w = Y.σ 0 s →
      w = Y.σ 0 (Y.δ 1 w) := by
    rintro Y _ s rfl
    exact (congrArg (Y.σ 0) (δ_comp_σ_succ_apply (i := (0 : Fin 1)) s)).symm
  have hhom : (globalAutomorphicPoints χ hχ).hom.app _
      ((fromGerbe χ hχ ≫ pullback.snd _ _ ≫ pullback.fst _ _).app _ e) =
        (nerve HeckeOperation.{u} ⊗ animatedAlgebras k).σ 0
          (nerveEquiv.symm bunIdentity.{u}, a) := by
    rw [hpt]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst _ _ (gerbeChains_base χ hχ)) _)
        ((Prestack.dgPoints.point _).app _ e)).trans ?_
    refine Prod.ext ?_ ?_
    · exact (InfinityCat.const_app_one (A := (squareRootGerbe L).deRham.points)
        (K := nerve HeckeOperation.{u}) (nerveEquiv.symm bunIdentity.{u})
        ((Prestack.dgPoints.point _).app _ e) :)
    · exact (congrArg Prod.snd h₁ :)
  refine ⟨hdeg hhom, hdeg halg, SingleBundle.rootedChain P,
    SingleBundle.functor.map ((gerbeNeg L).hom.app P), isNegation_map_gerbeNeg P, ?_⟩
  refine (congrArg ((globalAutomorphicPoints.toChains χ hχ).app _) hpt).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_snd _ _ (gerbeChains_base χ hχ)) _)
      ((Prestack.dgPoints.point _).app _ e)).trans ?_
  refine (congrArg (fun c : ComposableArrows (SquareRootPoint L) 1 => c ⋙ BundleLevel.chains χ hχ ⋙
    (HeckeChain.IsBunLevel χ hχ).ι) (congrArg Prod.fst h₁)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [CharZero k] [Algebra.FiniteType k H] [IsProper X.hom] in
/-- A loop of `-1` has equal ends. -/
theorem negLoops_ends
    {e : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌} (he : e ∈ negLoops L) :
    (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 0 e =
      (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 e := by
  obtain ⟨P, a, R, h₁, h₂⟩ := he
  have hσ : ∀ {Y : SSet.{u + 1}} (s : Y _⦋0⦌), Y.δ 0 (Y.σ 0 s) = Y.δ 1 (Y.σ 0 s) := fun s =>
    (δ_comp_σ_self_apply (i := (0 : Fin 1)) s).trans
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) s).symm
  have key : ∀ {A B : SSet.{u + 1}} (w : (A ⊗ B) _⦋1⦌) (a : A _⦋1⦌) (b : B _⦋1⦌),
      w = (a, b) → A.δ 0 a = A.δ 1 a → B.δ 0 b = B.δ 1 b →
        (A ⊗ B).δ 0 w = (A ⊗ B).δ 1 w := by
    rintro A B _ a b rfl ha hb
    exact Prod.ext ha hb
  exact Subtype.ext (key e.1 e.1.1 ((DGAlgebra k).σ 0 R) (Prod.ext rfl h₂)
    (Subtype.ext (key e.1.1.1 _ _ h₁ (ComposableArrows.ext₀ rfl) (hσ a))) (hσ R))

omit [CharZero k] in
/-- The chains of parts of the tuple of one colour are all equal. -/
theorem nerve_subOperation_eq {d : SimplexCategoryᵒᵖ}
    (a b : (nerve (SubOperation HeckeActionOperad.toFinPtd.{u + 1}
      (constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0))).obj d) : a = b :=
  CategoryTheory.Functor.ext (fun _ => LevelFibre.subOperation_eq eq_bunPosition.{u, u} _ _)
    fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _

/-- **A sheaf that gives one half-twisted on the curve is half-twisted.** -/
theorem isNegatedBy_of_isHalfTwistedOnCurve
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
    (h : IsHalfTwistedOnCurve χ hχ
      ((correspondenceFamily.ofSections eq_bunPosition.{u, u} (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
        (bunIdentityPoint_algebra χ hχ)).app _ F))
    {e : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌}
    (he : e ∈ negLoops L) : Prestack.IsNegatedBy (squareRootGerbe L).deRham F e := by
  let Y := (squareRootGerbe L).deRham
  let g := ClassicalPrestack.deRhamMap (BundleLevel.gerbeMap χ hχ)
  -- the loop of identity points
  let ω := globalOperations χ hχ
  let P := partPoints ω (constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0)
  let τ := partPoints.toIdentity eq_bunPosition.{u, u} ω 0
  have hτ : IsIso τ := LevelFibre.isIso_toIdentity eq_bunPosition.{u, u} ω
  let e' := (fromGerbe χ hχ).app _ e
  let e'' : P _⦋1⦌ := (inv τ).app _ e'
  have he'' : τ.app _ e'' = e' :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id τ) _) e'
  have hloop : IsGlobalNegationLoop χ hχ ((pullback.snd _ _ : P ⟶ _).app _ e'') := by
    have hs := ConcreteCategory.congr_hom
      (NatTrans.congr_app (bunIdentityPoints.toIdentity_snd χ hχ 0) (op ⦋1⦌)) e''
    rw [← hs, NatTrans.comp_app_apply, he'']
    exact isGlobalNegationLoop_fromGerbe χ hχ he
  have hneg := h e'' (nerve_subOperation_eq _ _) hloop
  -- read at the gerbe
  have hmap : (Prestack.dgPointsMap g).app _ e = (τ ≫ bunIdentityPoint χ hχ).app _ e'' := by
    rw [← fromGerbe_bunIdentityPoint, NatTrans.comp_app_apply, NatTrans.comp_app_apply, he'']
  have hg : Prestack.IsNegatedBy Y F ((Prestack.dgPointsMap g).app _ e) := by
    rw [hmap]
    have ha : (τ ≫ bunIdentityPoint χ hχ) ≫ Prestack.dgPoints.algebra Y =
        pullback.snd _ _ ≫ pullback.snd _ _ := by
      rw [Category.assoc, bunIdentityPoint_algebra, ← Category.assoc]
      exact congrArg (· ≫ _) (pullback.lift_snd _ _ _)
    have hnat : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) (a : A _⦋1⦌),
        f.app _ (A.δ 1 a) = B.δ 1 (f.app _ a) :=
      fun f a => NatTrans.naturality_apply f (SimplexCategory.δ 1).op a
    have hd := hnat (τ ≫ bunIdentityPoint χ hχ) e''
    have hm : (τ ≫ bunIdentityPoint χ hχ) ≫ Prestack.sectionMap Y F = _ :=
      (Category.assoc _ _ _).trans
        (globalHeckeSheaves.sectionsToSimplex_eq χ hχ eq_bunPosition.{u, u} F).symm
    change Prestack.IsNegationEdge _ _ _
    rw [← hd]
    refine Eq.mpr (congrArg₂ (fun (r : _ → _) (m : P ⟶ moduleFamily k) =>
      Prestack.IsNegationEdge (r (P.δ 1 e'')) (m.app _ (P.δ 1 e'')) (m.app _ e''))
      (congrArg (fun f : P ⟶ DGAlgebra k => fun y => f.app _ y) ha) hm) hneg
  exact NegationHomotopy.isNegatedBy_of_homotopy g
    (ClassicalPrestack.deRhamHomotopy (BundleLevel.gerbeUnit χ hχ))
    (ClassicalPrestack.deRhamHomotopy_proj _) (ClassicalPrestack.ι₀_deRhamHomotopy _)
    (ClassicalPrestack.ι₁_deRhamHomotopy _) F (negLoops_ends he) hg

end LanglandsTheory.IdentityPoints

end
