import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.DerivedGeometry.PerfectStacks.FibreProduct.Stack
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.GroupoidColimits

/-!
# Filtered colimits of ordinary algebras and fibre products of prestacks

Homotopy fibre products commute with filtered colimits of spaces.  So when three prestacks send a
filtered colimit of ordinary algebras to a colimit, so does their fibre product.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.7.4.

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_fibreProduct`
* `LanglandsSpectral.isWeakEquivalence_start_of_fibres`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open DerivedGeometry DerivedGeometry.Prestack InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)
  {I : Type (u + 1)} [Category.{u} I] [IsFiltered I] {G : I ⥤ CommAlgCat.{u} k} (d : Cocone G)

/-- **Fibre products keep filtered colimits of ordinary algebras.** -/
theorem isWeakEquivalence_start_fibreProduct (hX : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd (X).proj (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫
      nerveCocone d ≫ animatedAlgebras.ofAlgebraFunctor k)) ι₀))
    (hU : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd (U).proj (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫
      nerveCocone d ≫ animatedAlgebras.ofAlgebraFunctor k)) ι₀))
    (hV : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd (V).proj (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫
      nerveCocone d ≫ animatedAlgebras.ofAlgebraFunctor k)) ι₀)) :
    HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd (fibreProduct f g).proj (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷
        Δ[1] ≫ nerveCocone d ≫ animatedAlgebras.ofAlgebraFunctor k)) ι₀) := by
  let h : (nerve I : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k :=
    nerveCocone d ≫ animatedAlgebras.ofAlgebraFunctor k
  let h₀ := snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫ h
  suffices key : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd (fibreProduct f (g ≫ 𝟙 V)).proj h₀) ι₀) by
    rwa [Category.comp_id] at key
  let Q := fibreProduct f (𝟙 V)
  let π := Hom.points (fibreProduct.fst f (𝟙 V))
  have hπ : π ≫ X.proj = Q.proj := Hom.points_proj _
  have hrlp : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp π :=
    (isPointwiseEquivalence_id V).rlp_monomorphisms_fst f
  have hQ : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd Q.proj h₀) ι₀) := by
    refine Eventual.isWeakEquivalence_start_of_fibrewise Q.property X.property π hπ (fun b => ?_)
      hX
    refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
      (f' := pullback.fst Q.proj (SSet.const (X := Δ[0]) b))
      (f := pullback.fst X.proj (SSet.const (X := Δ[0]) b)) ?_ hrlp)
    refine IsPullback.of_bot ?_ (SSet.pullbackFibreMap_fst _ _ _).symm
      (IsPullback.of_hasPullback X.proj (SSet.const b))
    rw [SSet.pullbackFibreMap_snd, hπ]
    exact IsPullback.of_hasPullback Q.proj (SSet.const b)
  refine Eventual.isWeakEquivalence_start_of_isPullback
    (fibreProduct.isPullback_mapRight_snd f (𝟙 V) g) (Hom.points_proj _) (Hom.points_proj _)
    (Hom.points_proj _) (fibreProduct.leftFibrations_snd f (𝟙 V)) U.property V.property
    (x := (animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm d.pt)) ?_
    (fun A _ s => exists_homotopy_const_largeNerve A s) hQ hU hV
  rw [← Category.assoc, InfinityCat.ι₁_nerveCocone]
  exact SSet.const_comp _ _

omit [IsFiltered I] in
/-- A fibrewise weak equivalence of prestacks carries a colimit in its target to one in its
source. -/
theorem isWeakEquivalence_start_of_fibres {Y W : Prestack k} (φ : Y ⟶ W)
    (h : ∀ b, HigherCat.IsWeakEquivalence
      (pullbackFibreMap φ.hom.left (Over.w φ.hom) (SSet.const (X := Δ[0]) b)))
    (hW : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd (W).proj (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫
      nerveCocone d ≫ animatedAlgebras.ofAlgebraFunctor k)) ι₀)) :
    HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd (Y).proj (snd (Δ[0] : SSet.{u + 1}) (nerve I) ▷ Δ[1] ≫
      nerveCocone d ≫ animatedAlgebras.ofAlgebraFunctor k)) ι₀) :=
  Eventual.isWeakEquivalence_start_of_fibrewise Y.property W.property φ.hom.left (Over.w φ.hom) h
    hW

end LanglandsSpectral

end
