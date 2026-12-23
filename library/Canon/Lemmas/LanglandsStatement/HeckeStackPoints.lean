import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.SingleBundle
import Canon.Lemmas.LanglandsStatement.HeckeStackRoots
import Canon.Lemmas.LanglandsStatement.ModuleChainPoints

/-!
# The points of the global spaces over an operation with the module as output

If the chains on the curve over an operation with the module as output are the points of a stack,
then so are those for all outputs, and the points of the global spaces over animated algebras are
those of its de Rham prestack.  Where one Hecke colour acts at all labels this is the Hecke stack
with a square root of the line at both bundles, and where no colour acts it is the gerbe of square
roots.

## Main results

* `LanglandsStatement.HeckeStackPoints.isEquivalenceOver_deRhamMap`: equivalent prestacks in
  groupoids have equivalent de Rham prestacks.
* `LanglandsStatement.HeckeStackPoints.exists_equivalence`,
  `LanglandsStatement.HeckeStackPoints.exists_isEquivalenceOver`: the comparisons.
* `LanglandsStatement.HeckeStackPoints.exists_isEquivalenceOver_rootedHeckeStack`: where one Hecke
  colour acts the points are those of the Hecke stack.
* `LanglandsStatement.HeckeStackPoints.isEquivalence_rootFunctor`: without colours the chains are
  bundles with a root.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.ModuleFibre SSet
open LanglandsTheory.BunPicard (ReachesPoints isEquivalence_fibre_of_fullyFaithful)
open LanglandsStatement.ModuleChainFibre

namespace LanglandsStatement.HeckeStackPoints

section Equivalence

variable {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k}
  (F : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- An equivalence of prestacks in groupoids reaches every point over the identity of its
algebra. -/
theorem reachesPoints_of_essSurj [F.toFunctor.EssSurj] : ReachesPoints F := fun z => by
  let e : F.obj (F.toFunctor.objPreimage z) ⟶ z := (F.toFunctor.objObjPreimageIso z).hom
  let f := eqToHom (F.w_obj (F.toFunctor.objPreimage z)).symm ≫ Z.p.map e
  obtain ⟨y, φ, hφ⟩ := Y.exists_lift (F.toFunctor.objPreimage z) f
  have hy : Z.p.obj (F.obj y) = Z.p.obj z := (F.w_obj y).trans (IsHomLift.codomain_eq Y.p f φ)
  have hl := (F.isHomLift_iff f φ).2 hφ
  obtain ⟨χ, hχ, -⟩ := Z.existsUnique_factor (F.map φ) e (eqToHom hy)
    ((congrArg (· ≫ _) (IsHomLift.fac' Z.p f (F.map φ))).trans (by simp [f]))
  exact ⟨y, χ, IsHomLift.of_fac' Z.p _ χ hy rfl (by simp [hχ.1])⟩

/-- **Equivalent prestacks in groupoids have equivalent de Rham prestacks.** -/
theorem isEquivalenceOver_deRhamMap [F.toFunctor.IsEquivalence] :
    IsEquivalenceOver (ClassicalPrestack.deRham Y).proj (ClassicalPrestack.deRham Z).proj
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap F)) := by
  have := animatedAlgebras.quasicategory k
  exact isEquivalenceOver_of_isWeakEquivalence_fibres (ClassicalPrestack.deRham Y).property
    (ClassicalPrestack.deRham Z).property (ClassicalPrestack.deRhamMap F).hom
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap F fun R _ =>
      isEquivalence_fibre_of_fullyFaithful F (reachesPoints_of_essSurj F) R)

end Equivalence

/-- **Chains with roots by which no colour acts are bundles with a root.** -/
theorem isEquivalence_rootFunctor {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] [GrpObj G] (L : StackLine (bunStack X G)) :
    (rootFunctor L (GlobalCut.start SingleBundle.operation)).toFunctor.IsEquivalence := by
  have plain (a : (rootedCurveFibre L SingleBundle.operation).obj) :
      PlainChain.IsPlain a.1.chain.operation :=
    ⟨congrArg ModuleOperation.src a.2, congrArg ModuleOperation.tgt a.2⟩
  refine { faithful := ⟨fun {a b φ ψ} e => Subtype.ext ?_⟩, full := ⟨fun {a b} m => ?_⟩,
           essSurj := ⟨fun P => ?_⟩ }
  · exact PlainChain.hom_ext (plain a) (plain b) _ _ e
  · obtain ⟨f, h, e⟩ := PlainChain.exists_hom (plain a) (plain b) _ _ m
    obtain ⟨o, ho⟩ := PlainChain.existsUnique_operation (plain a) (plain b)
    exact ⟨⟨f, IsHomLift.of_fac' _ _ _ a.2 b.2 ((ho _).trans (ho _).symm)⟩, e⟩
  · exact ⟨⟨SingleBundle.rootedChain P, rfl⟩,
      ⟨eqToIso (congrArg (SingleBundle.rootedChain P).rootPoint
        (PlainChain.cut_eq (SingleBundle.isPlain_rootedChain P) _ _)) ≪≫
          (@asIso _ _ _ _ _ (SingleBundle.isIso_toStart P)).symm⟩⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) {ρ : ModuleOperation.{u + 1}}
  {Z : ClassicalPrestack k} {F : (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ Z.toBasedCategory}
  (hF : F.toFunctor.IsEquivalence)

include hF in
/-- **The chains over an operation with the module as output** are the points of any stack
equivalent to that of the chains on the curve. -/
theorem exists_equivalence : ∃ e : (operation χ hχ).Fiber ρ.toOperationObj ≌ Z.obj,
    e.functor ⋙ Z.p = Functor.Fiber.fiberInclusion ⋙ HeckeChain.toBase χ hχ ⋙
      CategoryTheory.Prod.snd _ _ := by
  obtain ⟨K, hK, hK'⟩ := exists_toCurve χ hχ ρ
  have : K.IsEquivalence := (CategoryTheory.Equivalence.mk K (ofCurve χ hχ ρ) (eqToIso hK'.symm)
    (eqToIso hK)).isEquivalence_functor
  refine ⟨(K ⋙ F.toFunctor).asEquivalence, ?_⟩
  change K ⋙ F.toFunctor ⋙ Z.p = _
  rw [F.w]
  exact congrArg (· ⋙ Functor.Fiber.fiberInclusion ⋙ HeckeChain.toBase χ hχ ⋙
    CategoryTheory.Prod.snd _ _) hK'

include hF in
/-- **The points of the global spaces over an operation with the module as output** form the de Rham
prestack of any stack equivalent to that of the chains on the curve. -/
theorem exists_isEquivalenceOver :
    ∃ (Y : Prestack k) (i : Y.points ⟶ (globalAutomorphicPoints χ hχ).left)
      (e : Y.points ⟶ Z.deRham.points),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (globalAutomorphicPoints.toOperation χ hχ)
          (SSet.const (nerveEquiv.symm ρ.toOperationObj)) ∧
        i ≫ globalAutomorphicPoints.toAlgebras χ hχ = Y.proj ∧
        IsEquivalenceOver Y.proj Z.deRham.proj e :=
  ⟨(rootedCurveFibre L ρ).deRham, toGlobalPoints χ hχ ρ, _, isPullback_toGlobalPoints χ hχ ρ,
    toGlobalPoints_toAlgebras χ hχ ρ, isEquivalenceOver_deRhamMap F⟩

/-- **Where one Hecke colour acts the global spaces are the Hecke stack**: on a smooth projective
curve their points are those of the de Rham prestack of the Hecke stack with a square root of the
line at the bundle before the modification and at the modified bundle. -/
theorem exists_isEquivalenceOver_rootedHeckeStack {k H : Type u} [Field k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L)
    (hχ : IsDetRatio χ) {ρ : ModuleOperation.{u + 1}}
    (h : SatakeTheory.HeckeKernel.IsStep (HeckeStackChains.allLabels ρ)) :
    ∃ (Y : Prestack k) (i : Y.points ⟶ (globalAutomorphicPoints χ hχ).left)
      (e : Y.points ⟶
        (HeckeStackChains.rootedHeckeStack L (ULift.{u} (Fin ρ.tgt.size))).deRham.points),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (globalAutomorphicPoints.toOperation χ hχ)
          (SSet.const (nerveEquiv.symm ρ.toOperationObj)) ∧
        i ≫ globalAutomorphicPoints.toAlgebras χ hχ = Y.proj ∧
        IsEquivalenceOver Y.proj
          (HeckeStackChains.rootedHeckeStack L (ULift.{u} (Fin ρ.tgt.size))).deRham.proj e :=
  exists_isEquivalenceOver χ hχ (HeckeStackChains.isEquivalence_toRootedHeckeStack L h)

end LanglandsStatement.HeckeStackPoints

end
