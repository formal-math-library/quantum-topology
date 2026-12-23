import Canon.InfinityFoundations.AdjointFunctor.Proofs.Adjoints
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.Proofs.SphereGenerators
import Canon.Lemmas.InfinityCat.Stable.RightAdjointCompact

/-!
# The point at a compact object has a cocontinuous right adjoint

Let `U` be presentable stable and `S` a compact free generator of it, as for spectra and the
sphere.  A compact object `c` of a compactly generated stable category `A` is the value at `S` of
a colimit-preserving `U ⟶ A`; it keeps the desuspensions of `S` compact, and these detect
invertible edges, so its right adjoint, the functor of maps out of `c`, preserves small colimits.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.3.2.

## Main results

* `InfinityCat.Adjunction.preservesColimitsOfShape_of_point`: filtered colimits.
* `InfinityCat.exists_point_adjunction`: the point and its right adjoint.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj

/-- Some compact objects with compact images detect invertible edges of the source of a point at a
compact object. -/
theorem exists_detecting_compact_images {U D : SSet.QCat.{u}} {F : U ⟶ D} {S : U.obj _⦋0⦌}
    (hU : IsPresentable.{w} U.obj) (hUs : SSet.IsStableCategory U.obj)
    (hDs : SSet.IsStableCategory D.obj) (hS : SSet.IsCardinalCompact.{w} Cardinal.aleph0 S)
    (hev : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U.obj E).ι ≫ SSet.evalAt E S))
    (hF : SSet.PreservesSmallColimits.{w} F.hom)
    (hFS : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (F.hom.app _ S)) :
    ∃ G : Set (U.obj _⦋0⦌), DetectsInvertible G ∧
      (∀ g ∈ G, SSet.IsCardinalCompact.{w} Cardinal.aleph0 g) ∧
        ∀ g ∈ G, SSet.IsCardinalCompact.{w} Cardinal.aleph0 (F.hom.app _ g) := by
  obtain ⟨G, -, hGc, hdet, hmin⟩ := exists_detecting_of_evalAt hU hUs hS hev
  exact ⟨G, hdet, hGc, fun g hg =>
    hmin {x | SSet.IsCardinalCompact.{w} Cardinal.aleph0 (F.hom.app _ x)} hFS
      (fun z hz h => (isCardinalCompact_suspension_iff hDs Cardinal.aleph0
        (comp_mem_suspensionDiagrams hUs hDs hF hz)).2 h) hg⟩

/-- **A right adjoint of a point at a compact object preserves filtered colimits.** -/
theorem Adjunction.preservesColimitsOfShape_of_point {U D : SSet.QCat.{u}} {F : U ⟶ D} {G : D ⟶ U}
    (adj : InfinityCat.Adjunction F G) {S : U.obj _⦋0⦌} (hU : IsPresentable.{w} U.obj)
    (hUs : SSet.IsStableCategory U.obj) (hDs : SSet.IsStableCategory D.obj)
    (hS : SSet.IsCardinalCompact.{w} Cardinal.aleph0 S)
    (hev : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U.obj E).ι ≫ SSet.evalAt E S))
    (hFS : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (F.hom.app _ S))
    (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)]
    (hK : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K) : PreservesColimitsOfShape K G.hom := by
  have hF : SSet.PreservesSmallColimits.{w} F.hom :=
    (preservesSmallColimits_iff F.hom).2 fun _ _ _ _ hc => adj.isColimitCocone_comp hc
  obtain ⟨T, hdet, hT, hFT⟩ := exists_detecting_compact_images hU hUs hDs hS hev hF hFS
  exact adj.preservesColimitsOfShape_of_detectsInvertible hU.1 hT hFT hdet K hK

/-- **The point at a compact object.** -/
theorem exists_point_adjunction {U A : SSet.QCat.{u}} {S : U.obj _⦋0⦌}
    (hU : IsPresentable.{w} U.obj) (hUs : SSet.IsStableCategory U.obj)
    (hS : SSet.IsCardinalCompact.{w} Cardinal.aleph0 S)
    (hev : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U.obj E).ι ≫ SSet.evalAt E S))
    (hA : IsPresentable.{w} A.obj) (hAs : SSet.IsStableCategory A.obj)
    (hgen : IsCompactlyGenerated.{w} A.obj) {c : A.obj _⦋0⦌}
    (hc : SSet.IsCardinalCompact.{w} Cardinal.aleph0 c) :
    ∃ (F : U ⟶ A) (G : A ⟶ U), Nonempty (Adjunction F G) ∧
      SSet.PreservesSmallColimits.{w} F.hom ∧ SSet.PreservesSmallColimits.{w} G.hom ∧
        ∃ e : Edge (F.hom.app _ S) c, IsInvertibleEdge e := by
  obtain ⟨j, hj, e, he⟩ :=
    exists_cocontinuous_of_isEquivalence_evalAt S (hev A.obj A.property hA hAs) c
  obtain ⟨g, hg⟩ := (InfinityFoundations.exists_rightAdjoint_iff hU hA j).2 hj
  let F : U ⟶ A := ObjectProperty.homMk j
  let G : A ⟶ U := ObjectProperty.homMk g
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F) (G := G) hg
  refine ⟨F, G, ⟨adj⟩, hj, ?_, e, he⟩
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  let i := @asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated) this
  have hjS : SSet.IsCardinalCompact.{w} Cardinal.aleph0 (j.app _ S) :=
    isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ hc
  obtain ⟨Gs, hdet, hGc, hFS⟩ := exists_detecting_compact_images (F := F) hU hUs hAs hS hev hj hjS
  obtain ⟨T, hT, hTc, hTgen⟩ := hgen.exists_generators
  exact adj.preservesSmallColimits_of_detectsInvertible hUs hAs hU.1 hA.1 hU.2.1 hA.2.1 hGc
    hFS hdet T hTc (DetectsInvertible.of_smallColimitClosure hTgen)

end InfinityCat
