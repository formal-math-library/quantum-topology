import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.LanglandsSpectral.SL.FilteredElements
import Canon.Lemmas.LanglandsSpectral.SL.TupleColimits

/-!
# Tuples and incidences take filtered colimits of animated algebras to colimits

Components of animated algebras are left adjoint to the inclusion of algebras, and reduced
quotients keep filtered colimits; so a filtered colimit of animated algebras gives one of their
reduced algebras of components, to which tuples of points of `X` and incidences are continuous.

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_tuplesDeRham`
* `LanglandsSpectral.isWeakEquivalence_start_incidenceDeRham`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) {ι : Type u} [Finite ι]
  [LocallyOfFinitePresentation X.hom] {K : SSet.{u + 1}} [∀ n, Small.{u} (K.obj n)]
  {κ : Cardinal.{u}}

/-- A filtered colimit of animated algebras gives one of reduced algebras of components. -/
theorem isColimitCocone_comp_reducedPiZero (hκ : Cardinal.aleph0 ≤ κ)
    (hK : SSet.IsCardinalFiltered.{u} κ K) {h : K ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone (h ≫ animatedAlgebras.reducedPiZero k)
      ((animatedAlgebras.reducedPiZero k).app _ x) := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  have h₁ : InfinityCat.IsColimitCocone (h ≫ animatedAlgebras.piZero k)
      ((animatedAlgebras.piZero k).app _ x) := adj.isColimitCocone_comp (K := K) hh
  exact Category.assoc h (animatedAlgebras.piZero k) _ ▸
    isColimitCocone_comp_nerveMap hκ hK (CommAlgCat.nilradicalReduction k)
      (fun J _ _ G d hd => nonempty_isColimit_nilradicalReduction hd) h₁

/-- **Tuples take filtered colimits of animated algebras to colimits.** -/
theorem isWeakEquivalence_start_tuplesDeRham (hκ : Cardinal.aleph0 ≤ κ)
    (hK : SSet.IsCardinalFiltered.{u} κ K) {h : K ⊗ Δ[1] ⟶ animatedAlgebras k}
    {x : (animatedAlgebras k) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (tuplesDeRham X ι).proj
      (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h)) ι₀) :=
  isWeakEquivalence_start_nerveElements (animatedAlgebras.reducedPiZero k) (tupleFunctor X ι) hκ hK
    hh.1 (isColimitCocone_comp_reducedPiZero hκ hK hh)
    fun _ _ _ _ _ hd => tupleFunctor_filteredColimit X hd

/-- **Incidences take filtered colimits of animated algebras to colimits.** -/
theorem isWeakEquivalence_start_incidenceDeRham [IsNoetherianRing k] [IsSeparated X.hom]
    [QuasiCompact X.hom] (hκ : Cardinal.aleph0 ≤ κ) (hK : SSet.IsCardinalFiltered.{u} κ K)
    {h : K ⊗ Δ[1] ⟶ animatedAlgebras k} {x : (animatedAlgebras k) _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      ((incidenceDeRham X ι).hom ≫ (tuplesDeRham X ι).proj)
      (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h)) ι₀) := by
  have e : (incidenceDeRham X ι).hom ≫ (tuplesDeRham X ι).proj =
      (nerveElements (animatedAlgebras.reducedPiZero k) (incidenceFunctor X ι)).hom :=
    Over.w (elementsOverMap (animatedAlgebras.reducedPiZero k) (incidenceTuple X ι))
  have key : ∀ q,
      q = (nerveElements (animatedAlgebras.reducedPiZero k) (incidenceFunctor X ι)).hom →
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd q
        (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h)) ι₀) := by
    rintro _ rfl
    exact isWeakEquivalence_start_nerveElements (animatedAlgebras.reducedPiZero k)
      (incidenceFunctor X ι) hκ hK hh.1 (isColimitCocone_comp_reducedPiZero hκ hK hh)
      fun _ _ _ _ _ hd => incidenceFunctor_filteredColimit X hd
  exact key _ e

end LanglandsSpectral

end
