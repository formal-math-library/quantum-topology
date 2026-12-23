/-
The trivial torsors in the fibres of the classifying stack.
-/
import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.SectionsComparison
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.TorsorValues
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# The trivial torsors in the fibres of the classifying stack

When torsors over ordinary algebras are the points of `BG` over them, the trivial torsors over an
algebra and the group acting on them are the components that they reach in the fibre of `BG`.

## Main results

* `DerivedGeometry.TorsorValues.isWeakEquivalence_liftFull_trivialTorsors`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat DerivedGeometry.DeRhamLine.LinePoint HopfAlgebra
open HigherCat (restrictFull liftFull reached)

noncomputable section

namespace DerivedGeometry.TorsorValues

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Torsors over one algebra form a groupoid. -/
@[implicit_reducible]
def fiberGroupoid (A : CommAlgCat.{u} k) :
    Groupoid.{u} ((LocallyTrivialTorsor.forget k H).Fiber A) :=
  have : ∀ {a b : (LocallyTrivialTorsor.forget k H).Fiber A} (f : a ⟶ b), IsIso f :=
    fun {a b} f ↦ by
    have := f.2
    have hf : (LocallyTrivialTorsor.forget k H).IsStronglyCocartesian
        ((LocallyTrivialTorsor.forget k H).map f.1) f.1 :=
      (ClassicalPrestack.torsors k H).isStronglyCocartesian f.1
    have : IsIso ((LocallyTrivialTorsor.forget k H).map f.1) := by
      rw [IsHomLift.fac' (LocallyTrivialTorsor.forget k H) (𝟙 A) f.1]
      infer_instance
    have : IsIso f.1 := Functor.IsStronglyCocartesian.isIso_of_base_isIso
      (LocallyTrivialTorsor.forget k H) ((LocallyTrivialTorsor.forget k H).map f.1) f.1
    have : (LocallyTrivialTorsor.forget k H).IsHomLift (𝟙 A) (asIso f.1).hom := f.2
    exact ⟨⟨inv f.1, IsHomLift.lift_id_inv (LocallyTrivialTorsor.forget k H) A (asIso f.1)⟩,
      Functor.Fiber.hom_ext (IsIso.hom_inv_id f.1), Functor.Fiber.hom_ext (IsIso.inv_hom_id f.1)⟩
  Groupoid.ofIsIso this

variable (H) in
/-- The trivial torsors over an algebra among all torsors over it. -/
def trivialInFiber (A : CommAlgCat.{u} k) :
    ActedFunctor.PointsOver (ActedFunctor.point (affineGroupFunctor k H)) A ⥤
      (LocallyTrivialTorsor.forget k H).Fiber A :=
  Functor.Fiber.inducedFunctor
    (F := ActedFunctor.PointsOver.incl _ A ⋙ torsorClassifyingFunctor k H)
    (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp; rfl)

instance faithful_trivialInFiber (A : CommAlgCat.{u} k) : (trivialInFiber H A).Faithful where
  map_injective {_ _ f g} h := ActedFunctor.PointsOver.hom_ext
    (congrArg ActedFunctor.QuotientPoint.Hom.elem
      ((fullyFaithfulClassifyingFunctor k H).map_injective
        (congrArg Functor.Fiber.fiberInclusion.map h) :
      (ActedFunctor.PointsOver.incl _ A).map f = (ActedFunctor.PointsOver.incl _ A).map g))

instance full_trivialInFiber (A : CommAlgCat.{u} k) : (trivialInFiber H A).Full where
  map_surjective {a b} f := by
    obtain ⟨m, hm⟩ := (fullyFaithfulClassifyingFunctor k H).full.map_surjective
      (X := (ActedFunctor.PointsOver.incl _ A).obj a)
      (Y := (ActedFunctor.PointsOver.incl _ A).obj b)
      f.1
    have := f.2
    have hbase : m.base = 𝟙 A := by
      refine Eq.trans ?_ ((IsHomLift.fac' (LocallyTrivialTorsor.forget k H) (𝟙 A) f.1).trans
        ((Category.id_comp _).trans (Category.comp_id _)))
      exact congrArg LocallyTrivialTorsor.Hom.base hm
    refine ⟨⟨m.elem, rfl⟩, Functor.Fiber.hom_ext ?_⟩
    refine (congrArg (torsorClassifyingFunctor k H).map ?_).trans hm
    exact ActedFunctor.QuotientPoint.Hom.ext hbase.symm rfl

variable {BG : Prestack k} (η : classifyingPoints k H ⟶ BG.obj)
  {ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj}

/-- **The trivial torsors in a fibre of the classifying stack.** -/
theorem isWeakEquivalence_liftFull_trivialTorsors
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (hψη : AreNaturallyEquivalentOver BG.obj.hom
      (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left)
    (A : CommAlgCat.{u} k) :
    HigherCat.IsWeakEquivalence
      (liftFull (pointsFamily A (ActedFunctor.point (affineGroupFunctor k H)) η)
        (HigherCat.app_mem_reached _)) := by
  let P := ActedFunctor.point (affineGroupFunctor k H)
  have := kanComplex_fibre_of_leftFibration BG.property
    ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))
  let _ : Groupoid.{u} ((LocallyTrivialTorsor.forget k H).Fiber A) := fiberGroupoid A
  let g := pointsFamily A P η
  let ψA := nerveFiberToPullback (LocallyTrivialTorsor.forget k H) A ≫
    pullback.map (ClassicalPrestack.torsors k H).pointsProjection
      (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
      ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)
  have hψA : HigherCat.IsWeakEquivalence ψA :=
    (HigherCat.isWeakEquivalence_of_isIso _).comp (hψ A)
  obtain ⟨-, K, hK₀, hK₁, hK, -⟩ := hψη
  rw [Over.w (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ)] at hK
  let K' : nerve (ActedFunctor.PointsOver P A) ⊗ Δ[1] ⟶ pullback BG.obj.hom
      (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))) :=
    pullback.lift ((nerveMap (ActedFunctor.PointsOver.incl P A) ▷ Δ[1]) ≫ K)
      (SSet.stdSimplex.isTerminalObj₀.from _) (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hK).trans
          ((whiskerRight_fst_assoc _ _ _).trans ?_))
        refine Eq.trans ?_ (SSet.comp_const _ _).symm
        refine (congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
          (nerveMap_incl_forget A P))).trans ?_
        exact SSet.comp_const _ _)
  have h₀ : SSet.ι₀ ≫ K' = nerveMap (trivialInFiber H A) ≫ ψA := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine ((Category.assoc _ _ _).trans (congrArg (SSet.ι₀ ≫ ·) 
      (pullback.lift_fst _ _ _))).trans ?_
    refine ((SSet.ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) hK₀)).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (nerveMap (trivialInFiber H A) ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst_assoc _ _ _ _))))).symm
    rfl
  have h₁ : SSet.ι₁ ≫ K' = g := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    refine ((Category.assoc _ _ _).trans (congrArg (SSet.ι₁ ≫ ·) 
      (pullback.lift_fst _ _ _))).trans ?_
    exact ((SSet.ι₁_comp_assoc _ _).trans (congrArg (_ ≫ ·) hK₁)).trans
      (pullback.lift_fst _ _ _).symm
  have hr := HigherCat.reached_eq_of_homotopy K' h₀ h₁
  have hmem : ∀ v, (nerveMap (trivialInFiber H A) ≫ ψA).app _ v ∈ reached g := fun v ↦
    hr ▸ HigherCat.app_mem_reached _ v
  exact (HigherCat.isWeakEquivalence_liftFull_iff_of_homotopy hmem
    (HigherCat.app_mem_reached g) K' h₀ h₁).1
      (HigherCat.isWeakEquivalence_liftFull_nerveMap_comp (trivialInFiber H A) hψA (reached g)
        (HigherCat.reached_closed g) hmem fun y hy ↦ (hr ▸ hy :))

end DerivedGeometry.TorsorValues

end
