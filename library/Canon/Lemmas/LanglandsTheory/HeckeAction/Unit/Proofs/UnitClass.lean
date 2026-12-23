import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourActs
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.LocalUnitValues
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitImageChains
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitLocusCover
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.UnitLocusValues

/-!
# The value of a colour on trivial modifications has the class one

The images of the chains along the projection reach, flat locally, points of the Grassmannian
under the unit section.  So when the restriction of a colour to the Grassmannian pulls back along
the unit section to the structure sheaf, its value on trivial modifications, being idempotent, is
the structure sheaf.

See more: Gaitsgory, geometric Langlands outline for GL₂, spherical unit.

## Main results

* `LanglandsTheory.sheafClass_trivialValue_eq_one`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands CartesianMonoidalCategory
  LanglandsStatement SSet LanglandsSpectral LanglandsStatement.HeckeActionOperad CommDGAlgCat

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hH : HopfAlgebra.IsReductive k H)

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The value of a colour on trivial modifications has the class one** when it is idempotent and
the colour pulls back to the structure sheaf along the unit section. -/
theorem sheafClass_trivialValue_eq_one
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    (hunit : sheafClass ((underlyingPullback (ClassicalPrestack.deRhamMap (k := k)
      (UnitSection.unitSection hH (n := n)))).app _
        (grassmannianRestriction ⟨_, v₀, hv₀⟩ rfl)) = 1)
    (x : (QCoh (chainPrestack χ hχ hG (droppedOperation.{u} n)).deRham : SSet.{u + 1}) _⦋0⦌)
    (hx : (homVertexEquiv _ _).symm x.1.1.1 = trivialValue hχ hG hv₀)
    (h : sheafClass x * sheafClass x = sheafClass x) : sheafClass x = 1 := by
  have := isIso_keptPointsAt_keptColourDgPoints χ hχ (colourIdentity.{u} n)
  let π := partOfOperation algebraEmbedding (moduleFamilyProj k) (colourIdentity.{u} n)
    (⟨_, v₀, hv₀⟩ : CorrespondenceSimplex (_ ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (op ⦋0⦌)) (colourPart n) (colourPart_toOperation n)
  let κ' := inv (keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (colourIdentity.{u} n))
  let W := unitImage n χ hχ hG ≫ κ' ≫ π
  refine sheafClass_eq_one_of_grassmannian_values (n := n) hv₀ W x
    (hx.trans (by simp only [W, κ', π, trivialValue, colourValue, keptValue, Category.assoc]; rfl))
    h fun y => ?_
  let w : (colourSpace k H X n) _⦋0⦌ := W.app _ y
  let w₀ := κ'.app _ ((unitImage n χ hχ hG).app _ y)
  obtain ⟨R, hR⟩ : ∃ R, algebrasOf ((colourSpacePoints k H X n).app _ w) = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hbase : ∀ {d : SimplexCategoryᵒᵖ} (z : (colourSpace k H X n).obj d),
      (moduleFamilyToAlgebra k).app d (v₀.app d z) =
        algebrasOf ((colourSpacePoints k H X n).app d z) := fun {d} z => by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hv₀.1 d) z
    exact congrArg Prod.fst e
  have hchain : colourSpaceChain w = colourChainAt n w₀ := by
    have hlift : π ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hlift (op ⦋0⦌)) w₀
    have e' : (colourSpacePoints k H X n).app (op ⦋0⦌) w =
        (π ≫ pullback.snd _ _).app (op ⦋0⦌) w₀ := by
      simp only [w, W, w₀, NatTrans.comp_app_apply]
      rfl
    exact congrArg (fun z => (chainsOf z).obj 0) (e'.trans e)
  have key : ∀ {P P' : RootedChainPoint.{u, u + 1} k H X} (_ : P = P')
      (S : Set (grassmannianGerbe k H X n).obj),
      (∀ (G : (grassmannianGerbe k H X n).obj) (m : P' ⟶ G.obj.point),
        (∃ h : _ = _, (RootedChainPoint.Hom.chain m).operation = eqToHom h) → G ∈ S) →
      ∀ (G : (grassmannianGerbe k H X n).obj) (m : P ⟶ G.obj.point),
        (∃ h : _ = _, (RootedChainPoint.Hom.chain m).operation = eqToHom h) → G ∈ S := by
    rintro P _ rfl S hS
    exact hS
  obtain ⟨ι, hι, T, φ, hflat, hcover, hy⟩ := exists_unitSection_cover hH w
    (key hchain _ (mem_unitLocus_of_unitImage n χ hχ hG y)) hR
  refine ⟨ι, hι, R, T, φ, (hbase w).trans hR, hflat,
    forall_mem_range_zeroHomologyMap φ hcover, fun i => ?_⟩
  obtain ⟨y', e, he₁, he₀, heR, x', ⟨g⟩⟩ := hy i
  exact ⟨y', SSet.Edge.mk e he₁ he₀, (hbase e).trans heR,
    nonempty_value_iso_unit_of_hom (k := k) (UnitSection.unitSection hH) hunit g⟩

end LanglandsTheory

end
