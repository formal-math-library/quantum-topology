import Canon.Lemmas.FurtherTheory.RightAdjointValue.Laws
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.LanglandsStatement.RankOne.GivenByKernel

/-!
# Invariance of functors with a given kernel

A linear functor whose underlying functor is equivalent to `M ↦ p_*(q^* M ⊗ P)` has every sheaf
isomorphic to `P` as its kernel.

## Main results

* `LanglandsStatement.IsRightAdjointOn.congr`: invariance of the values of a right adjoint.
* `DerivedGeometry.Prestack.IsTransformBy.congr`: invariance.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsStatement

open InfinityCat.MapEdge (cls component homMk_component_comp)

/-- A functor equivalent to one with the values of a right adjoint has the values of one. -/
theorem IsRightAdjointOn.congr {X C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {π : C ⟶ D}
    {T : X ⟶ D} {R R' : X ⟶ C} (h : IsRightAdjointOn π T R) (hR : AreNaturallyEquivalent R' R) :
    IsRightAdjointOn π T R' := by
  obtain ⟨ε, ε₀, ε₁, hε⟩ := h
  obtain ⟨b, b₀, b₁, hb⟩ := hR
  obtain ⟨a, a₀, a₁, ha⟩ := MapEdge.exists_cls_eq
    (cls (b ≫ π) (by rw [← Category.assoc, b₀] : ι₀ ≫ b ≫ π = R' ≫ π)
      (by rw [← Category.assoc, b₁] : ι₁ ≫ b ≫ π = R ≫ π) ≫ cls ε ε₀ ε₁)
  refine ⟨a, a₀, a₁, fun x => ?_⟩
  obtain ⟨v, hv, hbase, hhom⟩ := hε x
  have := quasicategory_overObjects π (T.app _ x)
  let e : Edge (π.app _ (R.app _ x)) (T.app _ x) := component ε ε₀ ε₁ x
  let e' : Edge (π.app _ (R'.app _ x)) (T.app _ x) := component a a₀ a₁ x
  have hv' : v = SSet.yonedaEquiv (overObjects.pointOfEdge e) := by
    refine overObjects.eq_yonedaEquiv_pointOfEdge e hbase ?_
    rw [hhom, lift_whiskerRight_assoc, const_comp]
    refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
    exact congrArg (fun w => lift (SSet.const w) (𝟙 Δ[1]) ≫ ε) (InitialVertex.const_app_zero x _)
  have hfin := (isStronglyFinal_iff_isHomTerminal v).2 hv
  rw [hv'] at hfin
  -- the edge of `R' x` to `R x` lies over `T x`
  obtain ⟨k, hk⟩ := overObjects.exists_edge_of_homMk_comp_eq (F := π) (δ := e') (ε := e)
    (component b b₀ b₁ x) (by
      refine Eq.trans ?_ (homMk_component_comp ha.symm x)
      refine congrArg (fun g => HomotopyCategory.homMk g ≫ _) (Truncated.Edge.ext ?_)
      exact (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ b) π).symm)
  have hinv : IsInvertibleEdge k := overObjects.isConservative_base π _ k
    (isInvertibleEdge_of_edge_eq (f := component b b₀ b₁ x)
      (f' := k.map (overObjects.base π _)) hk.symm (isInvertibleEdge_of_edge_eq
        (f := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ b))) rfl (hb x)))
  refine ⟨SSet.yonedaEquiv (overObjects.pointOfEdge e'), ?_,
    overObjects.base_app_pointOfEdge e', ?_⟩
  · have := (isInvertibleEdge_iff_isIso_class k).1 hinv
    obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (inv (HomotopyCategory.homMk k.toTruncated))
    exact (isStronglyFinal_iff_isHomTerminal _).1 (isStronglyFinal_of_isInvertibleEdge hfin
      ((isInvertibleEdge_iff_isIso_class g).2 (hg ▸ inferInstance)))
  · rw [Equiv.symm_apply_apply, overObjects.homotopy_pointOfEdge]
    refine (congrArg (snd _ _ ≫ ·) (Equiv.symm_apply_apply _ _)).trans ?_
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
    exact congrArg (· ≫ a)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp))

end LanglandsStatement

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y W : Prestack k}
  {F F' : tensoredQCoh Y ⟶ tensoredQCoh W} {P P' : (QCoh (prod Y W) : SSet.{u + 1}) _⦋0⦌}

/-- **Invariance**: an isomorphic sheaf is a kernel of every equivalent linear functor. -/
theorem IsTransformBy.congr (h : IsTransformBy P F) (i : hoObj P ≅ hoObj P')
    (hF : IsLinearFunctor (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y)
      (tensoredQCohAlgebra W) F)
    (hF' : IsLinearFunctor (associativeMonoidal (pointMonoidal k)) (tensoredQCohAlgebra Y)
      (tensoredQCohAlgebra W) F')
    (e : AreNaturallyEquivalent hF.underlying hF'.underlying) : IsTransformBy P' F' := by
  have := quasicategory_dgAlgebra k
  have hZ := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (prod Y W)
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (QCoh (prod Y W) : SSet.{u + 1}) := quasicategory_fibre (qcohProj _) _
  obtain ⟨_, -, hS⟩ := LanglandsTheory.RankOne.exists_isEquivalence_underlying_tensoredQCoh W
  have := hS.1
  have := hS.2.1
  obtain ⟨_, s, d, T, hs, hd, hc, hT, hR⟩ := h
  obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_iso i
  exact ⟨hF', s, d, T, hs, hd,
    (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e).1 hc,
    hT.congr hZ (areNaturallyEquivalent_refl _)
      (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_const_of_isInvertibleEdge hf)
      (areNaturallyEquivalent_refl _), hR.congr (e.symm.comp_right d)⟩

end DerivedGeometry.Prestack

end
