import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.LanglandsSpectral.SL.AtlasAccessible
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AnimatedAlgebrasPresentable
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingGenerators
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingLocallySmall

/-!
# The classifying stack of an affine group of finite type is accessible

A small set of points of `pt/H` reaches every point, the slices of points are affine, and every
animated algebra is compact for some cardinal.  So for one regular cardinal `κ` the stack takes
colimits of small `κ`-filtered diagrams of animated algebras to colimits.

## Main results

* `LanglandsSpectral.exists_isWeakEquivalence_start_classifyingStack`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **A classifying stack takes colimits of sufficiently filtered small diagrams of animated
algebras to colimits.** -/
theorem exists_isWeakEquivalence_start_classifyingStack [Algebra.FiniteType k H]
    (hη : IsClassifyingStack k H η) :
    ∃ κ : Cardinal.{u}, κ.IsRegular ∧ ∀ {K : SSet.{u + 1}} [∀ n, Small.{u} (K.obj n)]
      (h : K ⊗ Δ[1] ⟶ animatedAlgebras k) (x : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌),
        SSet.IsCardinalFiltered.{u} κ K → InfinityCat.IsColimitCocone h x →
          HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (Prestack.proj Z)
            (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h)) ι₀) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨ι, u, hu⟩ := exists_generators_classifyingStack hη
  refine exists_isWeakEquivalence_start_of_atlas Z.property u hu
    (fun i => isAffineMorphism_forget_points_classifyingStack hη (u i)) fun b => ?_
  obtain ⟨κ, hκ, -, h⟩ := InfinityCat.exists_cardinal_isCardinalCompact
    (isPresentable_animatedAlgebras k).sset (fun _ : PUnit.{u + 1} => b) Cardinal.aleph0
  exact ⟨κ, hκ, h PUnit.unit⟩

end LanglandsSpectral

end
