import Canon.InfinityCat.PresentablyMonoidal
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.CompactlyGeneratedTransformation
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.ProjectionTransformation
import Canon.Lemmas.InfinityCat.Operators.TensorTriple

/-!
# The projection formula from dualisable generators

Let a symmetric monoidal functor between presentably symmetric monoidal infinity-categories have a
right adjoint that preserves small colimits, and let `i` be a functor preserving small colimits out
of a compactly generated infinity-category, with dualisable values at compact objects.  Then the
projection maps at all values of `i` are equivalences.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, Lemma 9.3.6;
Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `InfinityCat.Operators.isInvertibleEdge_projectionMap_of_preservesColimits`: the statement.
* `InfinityCat.Operators.isInvertibleEdge_projectionMap_of_compactlyGenerated`: the case of a
  presentably symmetric monoidal target.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Cardinal

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {G : underlyingQCat D ⟶ underlyingQCat C}
  (adj : Adjunction (underlyingFunctor hf) G)

/-- Projection maps at the values of a colimit-preserving functor out of a compactly generated
infinity-category are equivalences if its values at compact objects are dualisable; the tensor
products of the target need only preserve small colimits in each variable. -/
theorem isInvertibleEdge_projectionMap_of_preservesColimits
    [Quasicategory (underlying D.proj : SSet.{u})]
    (hC : C.IsPresentablySymmetricMonoidal.{w})
    (hD : ∀ T, D.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    (hG : PreservesSmallColimits.{w} G.hom) {K : SSet.{u}} (hK : IsCompactlyGenerated.{w} K)
    (i : K ⟶ (underlying C.proj : SSet.{u})) (hi : PreservesSmallColimits.{w} i)
    (hdual : ∀ s : K _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ s → IsDualisable C.proj (i.app _ s))
    (M : (underlyingQCat D).obj _⦋0⦌) (z : K _⦋0⦌) {P : (underlyingQCat C).obj _⦋0⦌}
    {Q : (underlyingQCat D).obj _⦋0⦌} {d : Edge P (G.hom.app _ Q)}
    (hd : IsProjectionMap hf adj M (i.app _ z) d) : IsInvertibleEdge d := by
  have : K.Quasicategory := hK.1
  obtain ⟨_, -⟩ := hC.1
  obtain ⟨T, hT⟩ := exists_tensorProduct C
  obtain ⟨T', hT'⟩ := exists_tensorProduct D
  obtain ⟨τ, h₀, h₁, hτ⟩ := exists_projectionTransformation hf adj hT hT' M i
  refine (hτ z P Q d hd).2 (hK.isInvertibleTransformation τ ?_ ?_ (fun s hs => ?_) z)
  · have e : lift (SSet.const (G.hom.app _ M)) i ≫ T =
        i ≫ lift (SSet.const (G.hom.app _ M)) (𝟙 _) ≫ T := by
      rw [comp_lift_assoc, comp_const, Category.comp_id]
    rw [h₀, e]
    exact PresentableObj.preservesSmallColimits_comp hi ((hC.2 T hT).2 _)
  · have e : lift (SSet.const M) (i ≫ (underlyingFunctor hf).hom) ≫ T' ≫ G.hom =
        (i ≫ (underlyingFunctor hf).hom) ≫ (lift (SSet.const M) (𝟙 _) ≫ T') ≫ G.hom := by
      rw [Category.assoc (lift _ _), comp_lift_assoc, comp_const, Category.comp_id]
    rw [h₁, e]
    exact PresentableObj.preservesSmallColimits_comp
      (PresentableObj.preservesSmallColimits_comp hi ((preservesSmallColimits_iff _).2
        fun _ _ _ _ hh => adj.isColimitCocone_comp hh))
      (PresentableObj.preservesSmallColimits_comp ((hD T' hT').2 M) hG)
  · obtain ⟨P', Q', d', hd'⟩ := exists_isProjectionMap hf adj M (i.app _ s)
    exact (hτ s P' Q' d' hd').1 (isInvertibleEdge_projectionMap hf adj hd' (hdual s hs))

/-- Projection maps at the values of a colimit-preserving functor out of a compactly generated
infinity-category are equivalences if its values at compact objects are dualisable. -/
theorem isInvertibleEdge_projectionMap_of_compactlyGenerated
    (hC : C.IsPresentablySymmetricMonoidal.{w}) (hD : D.IsPresentablySymmetricMonoidal.{w})
    (hG : PreservesSmallColimits.{w} G.hom) {K : SSet.{u}} (hK : IsCompactlyGenerated.{w} K)
    (i : K ⟶ (underlying C.proj : SSet.{u})) (hi : PreservesSmallColimits.{w} i)
    (hdual : ∀ s : K _⦋0⦌, SSet.IsCardinalCompact.{w} ℵ₀ s → IsDualisable C.proj (i.app _ s))
    (M : (underlyingQCat D).obj _⦋0⦌) (z : K _⦋0⦌) {P : (underlyingQCat C).obj _⦋0⦌}
    {Q : (underlyingQCat D).obj _⦋0⦌} {d : Edge P (G.hom.app _ Q)}
    (hd : IsProjectionMap hf adj M (i.app _ z) d) : IsInvertibleEdge d := by
  obtain ⟨_, -⟩ := hD.1
  exact isInvertibleEdge_projectionMap_of_preservesColimits hf adj hC hD.2 hG hK i hi hdual M z hd

end Operators

end InfinityCat
