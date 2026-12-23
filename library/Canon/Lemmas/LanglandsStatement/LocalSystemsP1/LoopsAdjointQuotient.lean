import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Corepresented
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LieCoordinates
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginRetraction

/-!
# The origin in the fibre of the adjoint quotient stack

Let `Q` be the stack quotient of the Lie algebra of `G` and `z : BG ⟶ Q` extend the origin. When
the loops of `BG` at the trivial torsor are `G`, up to an equivalence `Q` is a left fibration
over `BG` of which `z` is a strict section, the fibre over the trivial torsor is `Spec Sym(m/m²)`,
and the base change of the section meets it in the origin.

## Main definitions and results

* `LanglandsStatement.ProjectiveLine.originPoint`: the origin over the ground ring.
* `LanglandsStatement.ProjectiveLine.exists_adjointQuotient_originFibre`: the statement.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.mappingFibration
open InfinityCat.CatTransfer DerivedGeometry

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The origin of the Lie algebra over the ground ring. -/
abbrev originPoint : (lieAlgebraFunctor k H).Elements :=
  (lieAlgebraFunctor k H).elementsMk (CommAlgCat.of k k) (1 : (pointReduction k H _).ker)

variable {k H}

/-- **The fibre of `g/G` over the trivial torsor and the origin in it.** -/
theorem exists_adjointQuotient_originFibre {BG Q : Over (animatedAlgebras k)}
    (η : classifyingPoints k H ⟶ BG) (η' : (adjointQuotient k H).animatedPoints ⟶ Q) (z : BG ⟶ Q)
    (hη : IsUniversalMapTo IsDerivedStack η) (hη' : IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    (hk : IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))))
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H η))) V))
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.left) ≫ arrowSource BG.left)
      ((torsorArrows η).app _ (universalPair R)))
    (hspec : IsDerivedStack (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (lieCoordinateRing k H)))).obj) :
    ∃ (W : Over (animatedAlgebras k)) (φ : W ⟶ BG) (e : Q ⟶ W)
      (η'' : (adjointQuotient k H).animatedPoints ⟶ W)
      (hfac : η''.left ≫ φ.left = nerveMap (adjointActedFunctor k H).torsorFunctor ≫ η.left)
      (z₁ : BG ⟶ W) (hz₁ : z₁ ≫ φ = 𝟙 BG)
      (ηc : (ClassicalPrestack.ofFunctor (lieAlgebraFunctor k H)).animatedPoints ⟶
        (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (lieCoordinateRing k H)))).obj)
      (u : (Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (lieCoordinateRing k H)))).obj ⟶
        Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
          sliceEnd (torsorVertex H η) ≫ BG.hom)),
      leftFibrations φ.left ∧ IsEquivalenceOver Q.hom W.hom e.left ∧
        IsUniversalMapTo IsDerivedStack η'' ∧
        AreNaturallyEquivalentOver W.hom (z ≫ e).left z₁.left ∧
        AreNaturallyEquivalentOver φ.left (η ≫ z₁).left
          (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η'').left ∧
        ηc.left.app (op ⦋0⦌) (ComposableArrows.mk₀ ((lieAlgebraFunctor k H).elementsMk _
          (tautologicalPoint k H))) = Prestack.Spec.identityPoint _ ∧
        IsEquivalenceOver (Prestack.Spec _).obj.hom
          (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
            sliceEnd (torsorVertex H η) ≫ BG.hom) u.left ∧
        AreNaturallyEquivalentOver
          (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
            sliceEnd (torsorVertex H η) ≫ BG.hom)
          (ηc ≫ u).left (quotientFibreMap η η'' φ hfac).left ∧
        AreNaturallyEquivalentOver
          (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
            sliceEnd (torsorVertex H η) ≫ BG.hom)
          ((SSet.const (ComposableArrows.mk₀ (originPoint k H)) :
              (Δ[0] : SSet.{u + 1}) ⟶ nerve _) ≫
            nerveMap (adjointActedFunctor k H).unitPoint ≫ torsorSlice H η ≫
              pullback.lift (sliceEnd (torsorVertex H η) ≫ z₁.left) (𝟙 _)
                (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
                  ((Over.comp_left _ _ _ _ _).symm.trans (congrArg (fun f => f.left) hz₁))).trans
                    (Category.comp_id _))).trans (Category.id_comp _).symm))
          ((SSet.const (ComposableArrows.mk₀ (originPoint k H)) :
              (Δ[0] : SSet.{u + 1}) ⟶ nerve _) ≫ (ηc ≫ u).left) := by
  have := animatedAlgebras.quasicategory k
  have hBG : IsDerivedStack BG := hη.2.1
  obtain ⟨W, φ, e, η'', z₁, hφ, he, hη'', hfac, hz₁, hze, hz₁η⟩ :=
    exists_adjointQuotient_section η η' z hη hη' hz
  obtain ⟨ηc, u, hc, hu, huq⟩ := exists_isEquivalenceOver_spec_quotientFibre η η'' φ hfac hBG
    hη'' hφ hk hM hloop (isInitialTautologicalPoint k H) hspec
  refine ⟨W, φ, e, η'', hfac, z₁, hz₁, ηc, u, hφ, he, hη'', hze, hz₁η, hc, hu, huq, ?_⟩
  let A := adjointActedFunctor k H
  let c : (Δ[0] : SSet.{u + 1}) ⟶ nerve A.space.Elements :=
    SSet.const (ComposableArrows.mk₀ (originPoint k H))
  have hslice : leftFibrations (sliceEnd (torsorVertex H η)) := by
    have := hη.1.innerFibration
    have : Quasicategory BG.left := quasicategory_of_innerFibration BG.hom
    exact leftFibrations_sliceEnd _
  have hfib : leftFibrations (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
      sliceEnd (torsorVertex H η) ≫ BG.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hφ)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hslice hη.1)
  refine areNaturallyEquivalentOver_trans hfib.isCoCartesianFibration ?_
    (areNaturallyEquivalentOver_symm hfib.isCoCartesianFibration
      (areNaturallyEquivalentOver_comp_left c huq))
  -- the homotopy of the section to the origin, at the trivial torsor
  obtain ⟨K, K₀, K₁, hK, -⟩ := hz₁η.exists_invertibleTransformation
  let t : (Δ[0] : SSet.{u + 1}) ⟶ nerve (TrivialTorsors k H) :=
    c ≫ nerveMap A.atlasFunctor ≫ nerveMap A.torsorFunctor
  let s : (Δ[0] : SSet.{u + 1}) ⟶ slice (torsorVertex H η) :=
    c ≫ nerveMap A.unitPoint ≫ torsorSlice H η
  have ht : t ≫ η.left = s ≫ sliceEnd (torsorVertex H η) := by
    refine Eq.trans ?_ ((congrArg (c ≫ nerveMap A.unitPoint ≫ ·)
      (torsorSlice_sliceEnd H η)).symm.trans (by simp only [s, Category.assoc]))
    exact congrArg (fun F => c ≫ nerveMap F ≫ η.left) (atlasFunctor_torsorFunctor (A := A))
  have hz : z₁.left ≫ φ.left = 𝟙 BG.left :=
    (Over.comp_left _ _ _ _ _).symm.trans (congrArg (fun f => f.left) hz₁)
  have hline : (t ▷ Δ[1] ≫ K) ≫ φ.left = (fst _ _ ≫ s) ≫ sliceEnd (torsorVertex H η) := by
    refine (Category.assoc _ _ _).trans ((congrArg (t ▷ Δ[1] ≫ ·) hK).trans ?_)
    refine (whiskerRight_fst_assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (fst _ _ ≫ ·) (Eq.trans ?_ ht)
    exact congrArg (t ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (η.left ≫ ·) hz).trans
      (Category.comp_id _)))
  refine areNaturallyEquivalentOver_of_overHomotopy
    (T := Over.mk (s ≫ sliceEnd (torsorVertex H η) ≫ BG.hom)) (Q := Over.mk _) hfib
    (pullback.lift _ _ hline) ?_ ?_ ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _))
  · refine (pullback.hom_ext ?_ ?_).trans
      ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) (Category.assoc _ _ _)))
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·)
        (pullback.lift_fst _ _ _))).symm
      refine (ι₀_comp_assoc t K).trans ((congrArg (t ≫ ·) K₀).trans ?_)
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z₁.left) ht)).trans
        (Category.assoc _ _ _)
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (ι₀_fst_assoc _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (s ≫ ·) (pullback.lift_snd _ _ _))).symm)
      exact (Category.comp_id _).symm
  · refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (ι₁_comp_assoc t K).trans ((congrArg (t ≫ ·) K₁).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (c ≫ ·) (pullback.lift_fst _ _ _))).symm
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η''.left) ?_)
      refine (Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans ?_)
      exact (congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.const_comp _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (ι₁_fst_assoc _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (c ≫ ·) (pullback.lift_snd _ _ _))).symm)
      rfl

end LanglandsStatement.ProjectiveLine
