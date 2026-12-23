import Canon.DerivedGeometry.SmoothPoints
import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyComp
import Canon.Lemmas.InfinityCat.MarkedDescent.HomotopyInverse
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.BundleLevel

/-!
# Sections descend along the identity points of the module without labels

The points of the automorphic spaces over the identity of the module without labels are the dg
points of the gerbe of square roots up to homotopy over the dg algebras, so sheaves on the gerbe
descend along the map from the identity points.

## Main results

* `LanglandsTheory.IdentityPoints.descends_bunIdentityPoint`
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

/-- The identity operation of the module without labels. -/
abbrev bunIdentity : HeckeOperation.{u} :=
  Operation.identity (π := HeckeActionOperad.toFinPtd)
    (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition.{u}

omit [CharZero k] in
/-- It has one endomorphism. -/
theorem subsingleton_bunIdentity_hom : Subsingleton (bunIdentity.{u} ⟶ bunIdentity.{u}) :=
  ⟨fun _ _ => Operation.Hom.ext
    (Subsingleton.elim (h := LanglandsSpectral.subsingleton_moduleObject_hom) _ _)
    (Subsingleton.elim (h := LanglandsSpectral.subsingleton_moduleObject_hom) _ _)⟩

omit [CharZero k] in
/-- Chains of operations with algebras over the identity are determined by the algebras. -/
theorem baseChain_ext {n : ℕ} {z z' : ComposableArrows (HeckeOperationWithAlgebra k) n}
    (h : ∀ i, (z.obj i).1 = bunIdentity) (h' : ∀ i, (z'.obj i).1 = bunIdentity)
    (e : z ⋙ CategoryTheory.Prod.snd _ _ = z' ⋙ CategoryTheory.Prod.snd _ _) : z = z' := by
  have e₁ : z ⋙ CategoryTheory.Prod.fst _ _ = z' ⋙ CategoryTheory.Prod.fst _ _ := by
    refine CategoryTheory.Functor.hext (fun i => (h i).trans (h' i).symm) fun i j f => ?_
    have key : ∀ {a b a' b' : HeckeOperation.{u}} (_ : a = bunIdentity) (_ : b = bunIdentity)
        (_ : a' = bunIdentity) (_ : b' = bunIdentity) (g : a ⟶ b) (g' : a' ⟶ b'), HEq g g' := by
      rintro _ _ _ _ rfl rfl rfl rfl g g'
      exact heq_of_eq (Subsingleton.elim (h := subsingleton_bunIdentity_hom) g g')
    exact key (h i) (h j) (h' i) (h' j) _ _
  exact congrArg₂ (fun a b => a.prod' b) e₁ e

omit [CharZero k] in
/-- A transformation that is constant after a functor gives a homotopy constant after it. -/
theorem nerveHomotopy_comp {J D E : Type (u + 1)} [Category.{u} J] [Category.{u} D]
    [Category.{u} E] {F G : J ⥤ D} (α : F ⟶ G) (q : D ⥤ E) (hα : ∀ a, HEq (q.map (α.app a))
      (𝟙 (q.obj (F.obj a)))) (hq : F ⋙ q = G ⋙ q) :
    nerveHomotopy α ≫ nerveMap q = fst _ _ ≫ nerveMap (F ⋙ q) := by
  have key : transformationFunctor α ⋙ q = CategoryTheory.Prod.snd _ _ ⋙ F ⋙ q := by
    have h : ∀ a, q.map (α.app a) = eqToHom (Functor.congr_obj hq a) := fun a => by
      have aux : ∀ {x y : E} (_ : x = y) (g : x ⟶ y) (_ : HEq g (𝟙 x)) (p : x = y),
          g = eqToHom p := by
        rintro x _ rfl g hg p
        exact eq_of_heq hg
      exact aux (Functor.congr_obj hq a) _ (hα a) _
    refine CategoryTheory.Functor.ext (fun ⟨b, a⟩ => ?_) ?_
    · fin_cases b
      exacts [rfl, (Functor.congr_obj hq a).symm]
    · rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨g, f⟩
      have hle := leOfHom g
      obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
      have hG := Functor.congr_hom hq.symm f
      simp only [Functor.comp_map] at hG
      fin_cases b <;> fin_cases b'
      · exact (congrArg q.map (Category.id_comp _)).trans
          ((Category.id_comp _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))
      · refine (q.map_comp _ _).trans ?_
        change q.map (α.app a) ≫ q.map (G.map f) = _
        rw [h, hG]
        simp
        exact (Category.id_comp _).symm
      · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
      · exact (congrArg q.map (Category.id_comp _)).trans hG
  ext n ⟨σ, t⟩
  exact (Functor.assoc _ _ _).trans
    (congrArg ((SimplexCategory.toCat.map (stdSimplex.objEquiv t)).toFunctor.prod' σ ⋙ ·) key)

/-- The chains of the identity points, among those over the module without labels alone. -/
def levelChains : bunIdentityPoints χ hχ ⟶ nerve (HeckeChain.IsBunLevel χ hχ).FullSubcategory where
  app d := ↾fun x => (HeckeChain.IsBunLevel χ hχ).lift
    ((pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ).app d x)
    (bunIdentityPoints.isBunLevel χ hχ x)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have key : ∀ {n : ℕ} {c c' : ComposableArrows (HeckeChain χ hχ) n} (_ : c = c')
        (h : ∀ i, HeckeChain.IsBunLevel χ hχ (c.obj i))
        (h' : ∀ i, HeckeChain.IsBunLevel χ hχ (c'.obj i)),
        (HeckeChain.IsBunLevel χ hχ).lift c h = (HeckeChain.IsBunLevel χ hχ).lift c' h' := by
      rintro n c _ rfl h h'
      rfl
    exact (key (ConcreteCategory.congr_hom ((pullback.snd _ _ ≫ pullback.fst _ _ ≫
      globalAutomorphicPoints.toChains χ hχ).naturality θ) x)
      (bunIdentityPoints.isBunLevel χ hχ _)
      (fun i => bunIdentityPoints.isBunLevel χ hχ x (θ.unop.toOrderHom i))).trans rfl

omit [CharZero k] in
/-- They are the chains. -/
theorem levelChains_ι :
    levelChains χ hχ ≫ nerveMap (HeckeChain.IsBunLevel χ hχ).ι =
      pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ :=
  rfl

omit [CharZero k] in
/-- Their bundles with roots are those of the identity points. -/
theorem levelChains_bunRoots :
    levelChains χ hχ ≫ nerveMap (HeckeChain.bunRoots χ hχ) = bunIdentityRoots χ hχ :=
  rfl

/-- The operation, constant at the identity of the module without labels. -/
abbrev identityVertex : (Δ[0] : SSet.{u + 1}) ⟶ nerve HeckeOperation.{u} :=
  SSet.const (nerveEquiv.symm bunIdentity.{u})

/-- The chains of bundles with roots of the points of the de Rham prestack of the gerbe. -/
abbrev gerbeChains : (squareRootGerbe L).deRham.points ⟶ nerve (HeckeChain χ hχ) :=
  (DerivedGeometry.fibreProduct (squareRootGerbe L).pointsProjection
      (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _ ≫
    nerveMap (BundleLevel.chains χ hχ ⋙ (HeckeChain.IsBunLevel χ hχ).ι)

omit [CharZero k] in
/-- They lie over the identity and the reduced algebras. -/
theorem gerbeChains_base :
    lift (SSet.const (nerveEquiv.symm bunIdentity.{u})) (squareRootGerbe L).deRham.proj ≫
        reducedHeckeChains =
      gerbeChains χ hχ ≫ nerveMap (HeckeChain.toBase χ hχ) := by
  ext d ⟨⟨c, a⟩, hc⟩
  refine baseChain_ext (fun _ => rfl) (fun _ => rfl) ?_
  exact (show (animatedAlgebras.reducedPiZero k).app d a = c ⋙ (squareRootGerbe L).p from
    hc.symm).trans (congrArg (c ⋙ ·) (BundleLevel.chains_toBase_algebra χ hχ)).symm

/-- The points of the automorphic spaces of the points of the de Rham prestack of the gerbe. -/
def fromDeRham : (squareRootGerbe L).deRham.points ⟶ (globalAutomorphicPoints χ hχ).left :=
  pullback.lift
    (lift (SSet.const (nerveEquiv.symm bunIdentity.{u})) (squareRootGerbe L).deRham.proj)
    (gerbeChains χ hχ) (gerbeChains_base χ hχ)

omit [CharZero k] in
/-- They keep the algebras. -/
theorem fromDeRham_toAlgebras :
    fromDeRham χ hχ ≫ globalAutomorphicPoints.toAlgebras χ hχ = (squareRootGerbe L).deRham.proj :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

omit [CharZero k] in
/-- They lie over the identity. -/
theorem fromDeRham_toOperation :
    fromDeRham χ hχ ≫ globalAutomorphicPoints.toOperation χ hχ =
      SSet.const (nerveEquiv.symm bunIdentity.{u}) :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)

/-- **The identity points of the dg points of the gerbe.** -/
def fromGerbe :
    (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) ⟶ bunIdentityPoints χ hχ :=
  pullback.lift (stdSimplex.isTerminalObj₀.from _)
    (pullback.lift (Prestack.dgPoints.point _ ≫ fromDeRham χ hχ)
      (Prestack.dgPoints.algebra (squareRootGerbe L).deRham)
      (by
        rw [Category.assoc, fromDeRham_toAlgebras]
        ext d x
        exact x.2))
    (by
      rw [pullback.lift_fst_assoc, Category.assoc, fromDeRham_toOperation]
      rfl)

omit [CharZero k] in
/-- It keeps the algebras. -/
theorem fromGerbe_algebra :
    fromGerbe χ hχ ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
      Prestack.dgPoints.algebra (squareRootGerbe L).deRham :=
  (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

omit [CharZero k] in
/-- Back in the gerbe it is the bundle with root of the chain of one. -/
theorem fromGerbe_bunIdentityPoint :
    fromGerbe χ hχ ≫ bunIdentityPoint χ hχ =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (BundleLevel.gerbeMap χ hχ)) := by
  ext d x
  refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (show fromGerbe χ hχ ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫
          globalAutomorphicPoints.toChains χ hχ =
        Prestack.dgPoints.point _ ≫ gerbeChains χ hχ by
        rw [fromGerbe, pullback.lift_snd_assoc, pullback.lift_fst_assoc, Category.assoc]
        exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ (gerbeChains_base χ hχ))) d) x
    have key : ∀ {n : ℕ} {c : ComposableArrows (HeckeChain χ hχ) n}
        {c' : ComposableArrows (HeckeChain.IsBunLevel χ hχ).FullSubcategory n}
        (_ : c = c' ⋙ (HeckeChain.IsBunLevel χ hχ).ι)
        (hc : ∀ i, HeckeChain.IsBunLevel χ hχ (c.obj i)),
        (HeckeChain.IsBunLevel χ hχ).lift c hc ⋙ HeckeChain.bunRoots χ hχ =
          c' ⋙ HeckeChain.bunRoots χ hχ := by
      rintro n _ c' rfl hc
      rfl
    have h' : _ = ((Prestack.dgPoints.point _ ≫ (DerivedGeometry.fibreProduct
        (squareRootGerbe L).pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _).app d
          x) ⋙ BundleLevel.chains χ hχ ⋙ (HeckeChain.IsBunLevel χ hχ).ι := h
    exact (key (c' := _ ⋙ BundleLevel.chains χ hχ) (h'.trans (Functor.assoc _ _ _).symm) _).trans
      (Functor.assoc _ _ _)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (show fromGerbe χ hχ ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫
          globalAutomorphicPoints.toAlgebras χ hχ =
        Prestack.dgPoints.point _ ≫ (squareRootGerbe L).deRham.proj by
        rw [fromGerbe, pullback.lift_snd_assoc, pullback.lift_fst_assoc, Category.assoc,
          fromDeRham_toAlgebras]) d) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (fromGerbe_algebra χ hχ) d) x

/-- The homotopy of dg points of the gerbe from the identity to the chain of the bundle. -/
def gerbeHomotopy :
    (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) ⊗ Δ[1] ⟶
      Prestack.dgPoints (squareRootGerbe L).deRham :=
  Prestack.dgPointsHomotopy (ClassicalPrestack.deRhamHomotopy (BundleLevel.gerbeUnit χ hχ))
    (ClassicalPrestack.deRhamHomotopy_proj _)

omit [CharZero k] in
/-- It starts at the identity. -/
theorem ι₀_gerbeHomotopy : ι₀ ≫ gerbeHomotopy χ hχ = 𝟙 _ :=
  (Prestack.lift_id_const_dgPointsHomotopy _ _ _ _
    (ClassicalPrestack.ι₀_deRhamHomotopy (BundleLevel.gerbeUnit χ hχ))).trans
      (Prestack.dgPointsMap_id _)

omit [CharZero k] in
/-- It ends at the bundle with root of the chain. -/
theorem ι₁_gerbeHomotopy :
    ι₁ ≫ gerbeHomotopy χ hχ = fromGerbe χ hχ ≫ bunIdentityPoint χ hχ :=
  (Prestack.lift_id_const_dgPointsHomotopy _ _ _ _
    (ClassicalPrestack.ι₁_deRhamHomotopy (BundleLevel.gerbeUnit χ hχ))).trans
      (fromGerbe_bunIdentityPoint χ hχ).symm

omit [CharZero k] in
/-- The comparison of chains keeps operations and algebras. -/
theorem counit_toBase :
    nerveHomotopy (BundleLevel.counit χ hχ) ≫ nerveMap (HeckeChain.toBase χ hχ) =
      fst _ _ ≫ nerveMap ((HeckeChain.IsBunLevel χ hχ).ι ⋙ HeckeChain.toBase χ hχ) := by
  exact nerveHomotopy_comp (BundleLevel.counit χ hχ) (HeckeChain.toBase χ hχ)
    (fun c => BundleLevel.toBase_counit χ hχ c) (BundleLevel.toBase_counit_functor χ hχ)

/-- The chains of the homotopy of identity points: from a chain to that of its bundle with root. -/
abbrev homotopyChains : bunIdentityPoints χ hχ ⊗ Δ[1] ⟶ nerve (HeckeChain χ hχ) :=
  levelChains χ hχ ▷ Δ[1] ≫ nerveHomotopy (BundleLevel.counit χ hχ)

omit [CharZero k] in
/-- The chains of the homotopy keep operations and algebras. -/
theorem homotopyChains_base :
    fst _ _ ≫ (pullback.snd _ _ ≫ pullback.fst _ _ ≫ (globalAutomorphicPoints χ hχ).hom) ≫
        reducedHeckeChains =
      homotopyChains χ hχ ≫ nerveMap (HeckeChain.toBase χ hχ) := by
  refine Eq.symm ((Category.assoc _ _ _).trans ?_)
  rw [counit_toBase, ← Category.assoc, whiskerRight_fst, Category.assoc,
    show nerveMap ((HeckeChain.IsBunLevel χ hχ).ι ⋙ HeckeChain.toBase χ hχ) =
      nerveMap (HeckeChain.IsBunLevel χ hχ).ι ≫ nerveMap (HeckeChain.toBase χ hχ) from rfl,
    ← Category.assoc (levelChains χ hχ), levelChains_ι]
  simp only [Category.assoc]
  exact congrArg (fun f => fst _ _ ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ f)
    (pullback.condition (f := reducedHeckeChains (k := k))
      (g := nerveMap (HeckeChain.toBase χ hχ))).symm

/-- The points of the automorphic spaces of the homotopy of identity points. -/
def homotopyPoints : bunIdentityPoints χ hχ ⊗ Δ[1] ⟶ (globalAutomorphicPoints χ hχ).left :=
  pullback.lift (fst _ _ ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫
      (globalAutomorphicPoints χ hχ).hom) (homotopyChains χ hχ)
    (by rw [Category.assoc]; exact homotopyChains_base χ hχ)

omit [CharZero k] in
/-- They keep operations and algebras. -/
theorem homotopyPoints_hom :
    homotopyPoints χ hχ ≫ (globalAutomorphicPoints χ hχ).hom =
      fst _ _ ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ (globalAutomorphicPoints χ hχ).hom :=
  pullback.lift_fst _ _ _

/-- **The homotopy of identity points** from a point to that of its bundle with root. -/
def pointHomotopy : bunIdentityPoints χ hχ ⊗ Δ[1] ⟶ bunIdentityPoints χ hχ :=
  pullback.lift (stdSimplex.isTerminalObj₀.from _)
    (pullback.lift (homotopyPoints χ hχ) (fst _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _)
      (by
        rw [← Category.assoc, homotopyPoints_hom]
        simp only [Category.assoc]
        exact congrArg (fun f => fst _ _ ≫ pullback.snd _ _ ≫ f) pullback.condition))
    (by
      rw [pullback.lift_fst_assoc, ← Category.assoc, homotopyPoints_hom]
      simp only [Category.assoc]
      refine Eq.trans ?_ (congrArg (fst _ _ ≫ ·) pullback.condition)
      rw [← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))

omit [CharZero k] in
/-- It keeps the algebras. -/
theorem pointHomotopy_algebra :
    pointHomotopy χ hχ ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
      fst _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _ :=
  (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

omit [CharZero k] in
/-- Its points are those of the homotopy. -/
theorem pointHomotopy_point :
    pointHomotopy χ hχ ≫ pullback.snd _ _ ≫ pullback.fst _ _ = homotopyPoints χ hχ :=
  (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

omit [CharZero k] in
/-- The points of the identity points of the gerbe. -/
theorem fromGerbe_point :
    fromGerbe χ hχ ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      Prestack.dgPoints.point _ ≫ fromDeRham χ hχ :=
  (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

omit [CharZero k] in
/-- It starts at the identity. -/
theorem ι₀_pointHomotopy : ι₀ ≫ pointHomotopy χ hχ = 𝟙 _ := by
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (pullback.hom_ext ?_ ?_)
  · rw [Category.id_comp, Category.assoc, Category.assoc]
    refine (congrArg (ι₀ ≫ ·) (pointHomotopy_point χ hχ)).trans ?_
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (ι₀ ≫ ·) (homotopyPoints_hom χ hχ)).trans ((ι₀_fst_assoc _ _).trans ?_)
      exact (Category.assoc _ _ _).symm
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      rw [ι₀_comp_assoc, ι₀_nerveHomotopy]
      exact (levelChains_ι χ hχ).trans (Category.assoc _ _ _).symm
  · rw [Category.id_comp, Category.assoc, Category.assoc, pointHomotopy_algebra]
    exact ι₀_fst_assoc _ _

omit [CharZero k] in
/-- It ends at the point of the bundle with root. -/
theorem ι₁_pointHomotopy :
    ι₁ ≫ pointHomotopy χ hχ = bunIdentityPoint χ hχ ≫ fromGerbe χ hχ := by
  refine pullback.hom_ext (stdSimplex.isTerminalObj₀.hom_ext _ _) (pullback.hom_ext ?_ ?_)
  · simp only [Category.assoc]
    rw [fromGerbe_point]
    refine (congrArg (ι₁ ≫ ·) (pointHomotopy_point χ hχ)).trans ?_
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (ι₁ ≫ ·) (homotopyPoints_hom χ hχ)).trans ((ι₁_fst_assoc _ _).trans ?_)
      simp only [Category.assoc]
      refine Eq.trans ?_ (congrArg (bunIdentityPoint χ hχ ≫ Prestack.dgPoints.point _ ≫ ·)
        (pullback.lift_fst _ _ (gerbeChains_base χ hχ))).symm
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        exact (pullback.condition (f := identityVertex) (g := globalOperations χ hχ)).symm
      · simp only [Category.assoc, lift_snd]
        rfl
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
      simp only [Category.assoc]
      refine Eq.trans ?_ (congrArg (bunIdentityPoint χ hχ ≫ Prestack.dgPoints.point _ ≫ ·)
        (pullback.lift_snd _ _ (gerbeChains_base χ hχ))).symm
      rw [ι₁_comp_assoc, ι₁_nerveHomotopy]
      rfl
  · simp only [Category.assoc]
    rw [pointHomotopy_algebra, fromGerbe_algebra, bunIdentityPoint_algebra]
    exact ι₁_fst_assoc _ _

omit [CharZero k] in
/-- **Sections descend along the identity points.** -/
theorem descends_bunIdentityPoint [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    (hp : InnerFibration (moduleFamilyProj k)) :
    MarkedPair.Descends (moduleFamilyProj k)
      (lift (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (SSet.const (NFin.pt 1)))
      (bunIdentityPoint χ hχ) := by
  have hb : ∀ {Y : SSet.{u + 1}} (f : Y ⟶ Prestack.dgPoints (squareRootGerbe L).deRham)
      (g : Y ⟶ DGAlgebra k) (_ : f ≫ Prestack.dgPoints.algebra _ = g),
      f ≫ lift (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (SSet.const (NFin.pt 1)) =
        lift g (SSet.const (NFin.pt 1)) :=
    fun f g h => by rw [comp_lift, h, SSet.comp_const]
  refine MarkedPair.descends_of_homotopyInverse hp _ (fromGerbe χ hχ) ?_
    (gerbeHomotopy χ hχ) ?_ (ι₀_gerbeHomotopy χ hχ) (ι₁_gerbeHomotopy χ hχ)
    (pointHomotopy χ hχ) ?_ (ι₀_pointHomotopy χ hχ) (ι₁_pointHomotopy χ hχ)
  · rw [← Category.assoc]
    refine (hb _ _ ?_)
    rw [Category.assoc, bunIdentityPoint_algebra, fromGerbe_algebra]
  · refine (hb _ _ ?_).trans (hb (fst _ _) _ rfl).symm
    exact Prestack.dgPointsHomotopy_algebra _ _
  · rw [← Category.assoc, ← Category.assoc]
    refine (hb _ (fst _ _ ≫ pullback.snd _ _ ≫ pullback.snd _ _) ?_).trans (hb _ _ ?_).symm
    · rw [Category.assoc, bunIdentityPoint_algebra, pointHomotopy_algebra]
    · rw [Category.assoc, bunIdentityPoint_algebra]

end LanglandsTheory.IdentityPoints

end
