import Canon.Lemmas.Bordism.Higher.CutPoints.Proofs.BoxEquivalence
import Canon.Lemmas.Bordism.Higher.CutPoints.Proofs.Doubling
import Canon.Lemmas.Bordism.Higher.CutPoints.Proofs.Squash
import Canon.Lemmas.HigherBord.Proofs.BoundaryTheorySpan

/-!
# Boundary theories in terms of framed manifolds with boundary

Lurie's framed bordisms are closed framed submanifolds of `ℝ^∞ × ℝ^d` with cut points, and his
framed bordisms with a boundary theory are framed submanifolds with boundary, cut in the same way.
They are weakly equivalent to the framed bordisms in boxes of Calaque and Scheimbauer, without and
with boundary theory, and the inclusions of the former into the latter correspond to each other.
So a boundary theory for a field theory is its extension to the framed manifolds with boundary.

The source treats the case `n + 1 = d = 3`.  Lurie completes the bordisms to a symmetric monoidal
`(∞, d)`-category; functors with values in such a category do not see the completion.  The last
vector of the frame points inward at the boundary.  With this convention a boundary theory for `Z`
is a 1-morphism from the unit to the value of `Z` at the point, as in Lurie's classification
(`HigherBord.exists_isFramedBoundaryTheory_of_arrow`).

## Main results

* `HigherBord.exists_span_cutBord_inclusion`: the two inclusions are weakly equivalent.
* `HigherBord.exists_functor_cutBord`, `HigherBord.exists_functor_cutBdryBord`: functors on the
  bordisms in boxes correspond to functors on Lurie's bordisms.
* `HigherBord.isFramedBoundaryTheory_iff_cutBord`: boundary theories correspond to extensions along
  Lurie's inclusion.
-/

open CategoryTheory Simplicial HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherBord

variable {n d : ℕ}

/-- The closed framed manifolds that are cut transversally within the distance one of the cut points
are all closed framed manifolds with cut points, at every level up to weak equivalence. -/
theorem wideBord.isWeakEquivalence_ι (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((wideBord.ι n d 1).app M).app K) :=
  (CutCondition.isWeakEquivalence_wide_union M K).comp (isWeakEquivalence_union_wide M K)

/-- The framed manifolds with boundary that are cut transversally within the distance one of the cut
points are all framed manifolds with boundary and cut points, at every level up to weak
equivalence. -/
theorem wideBdryBord.isWeakEquivalence_ι (M : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((wideBdryBord.ι n d 1).app M).app K) :=
  (CutCondition.isWeakEquivalence_wideBoundary_union M K).comp
    (isWeakEquivalence_union_wideBoundary M K)

variable (n d) in
/-- **Lurie's framed bordisms with boundary theory are weakly equivalent to those of Calaque and
Scheimbauer**, and so are the framed bordisms, compatibly with the inclusions: some map `j` of
diagrams has weak equivalences at every level to the inclusion `cutBord.inclusion` of the closed
framed manifolds among those with boundary and to the inclusion `PBordFrBdryGamma.inclusion`. -/
theorem exists_span_cutBord_inclusion :
    ∃ (W₀ W : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (j : W₀ ⟶ W) (f₀ : W₀ ⟶ cutBord n d)
      (f : W ⟶ cutBdryBord n d) (g₀ : W₀ ⟶ PBordFrGamma (n + 1) d) (g : W ⟶ PBordFrBdryGamma n d),
      j ≫ f = f₀ ≫ cutBord.inclusion n d ∧ j ≫ g = g₀ ≫ PBordFrBdryGamma.inclusion n d ∧
      ∀ M K, IsWeakEquivalence ((f₀.app M).app K) ∧ IsWeakEquivalence ((f.app M).app K) ∧
        IsWeakEquivalence ((g₀.app M).app K) ∧ IsWeakEquivalence ((g.app M).app K) :=
  ⟨_, _, wideBord.inclusion n d 1, wideBord.ι n d 1, wideBdryBord.ι n d 1,
    wideBord.toPBord n d one_pos, wideBdryBord.toPBord n d one_pos, wideBord.inclusion_ι n d 1,
    (wideBord.toPBord_inclusion n d one_pos).symm, fun M K => ⟨wideBord.isWeakEquivalence_ι M K,
      wideBdryBord.isWeakEquivalence_ι M K, wideBord.isWeakEquivalence_toPBord M K,
      wideBdryBord.isWeakEquivalence_toPBord M K⟩⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}

/-- **Field theories correspond to field theories on Lurie's framed bordisms**: they agree on the
manifolds that are cut transversally within the distance one of the cut points, and this determines
one from the other up to equivalence. -/
theorem exists_functor_cutBord (hC : IsSymmetricMonoidalComplete C) :
    (∀ Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) C).Obj,
      ∃ F : (symmMonoidalFun (cutBord n d) C).Obj, ∀ F', IsEquivalentObj _
        (objMap (symmMonoidalFun.precomp (wideBord.ι n d 1) C) F')
        (objMap (symmMonoidalFun.precomp (wideBord.toPBord n d one_pos) C) Z) ↔
          IsEquivalentObj _ F F') ∧
    ∀ F : (symmMonoidalFun (cutBord n d) C).Obj,
      ∃ Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) C).Obj, ∀ Z', IsEquivalentObj _
        (objMap (symmMonoidalFun.precomp (wideBord.toPBord n d one_pos) C) Z')
        (objMap (symmMonoidalFun.precomp (wideBord.ι n d 1) C) F) ↔ IsEquivalentObj _ Z Z' :=
  ⟨exists_corresponding _ wideBord.isWeakEquivalence_ι hC,
    exists_corresponding _ wideBord.isWeakEquivalence_toPBord hC⟩

/-- **Functors on the framed bordisms with boundary theory correspond to functors on Lurie's**: they
agree on the manifolds with boundary that are cut transversally within the distance one of the cut
points, and this determines one from the other up to equivalence. -/
theorem exists_functor_cutBdryBord (hC : IsSymmetricMonoidalComplete C) :
    (∀ Zb : (symmMonoidalFun (PBordFrBdryGamma n d) C).Obj,
      ∃ F : (symmMonoidalFun (cutBdryBord n d) C).Obj, ∀ F', IsEquivalentObj _
        (objMap (symmMonoidalFun.precomp (wideBdryBord.ι n d 1) C) F')
        (objMap (symmMonoidalFun.precomp (wideBdryBord.toPBord n d one_pos) C) Zb) ↔
          IsEquivalentObj _ F F') ∧
    ∀ F : (symmMonoidalFun (cutBdryBord n d) C).Obj,
      ∃ Zb : (symmMonoidalFun (PBordFrBdryGamma n d) C).Obj, ∀ Zb', IsEquivalentObj _
        (objMap (symmMonoidalFun.precomp (wideBdryBord.toPBord n d one_pos) C) Zb')
        (objMap (symmMonoidalFun.precomp (wideBdryBord.ι n d 1) C) F) ↔ IsEquivalentObj _ Zb Zb' :=
  ⟨exists_corresponding _ wideBdryBord.isWeakEquivalence_ι hC,
    exists_corresponding _ wideBdryBord.isWeakEquivalence_toPBord hC⟩

/-- **Boundary theories correspond to extensions along Lurie's inclusion.**  Let the functor `Fb` on
Lurie's framed bordisms with boundary theory correspond to `Zb`, and the functor `F` on his framed
bordisms to `Z`.  Then `Zb` is a boundary theory for `Z` if and only if the composite of `Fb` with
the inclusion `cutBord.inclusion` is `F` up to equivalence. -/
theorem isFramedBoundaryTheory_iff_cutBord (hC : IsSymmetricMonoidalComplete C)
    {Zb : (symmMonoidalFun (PBordFrBdryGamma n d) C).Obj}
    {Z : (symmMonoidalFun (PBordFrGamma (n + 1) d) C).Obj}
    {Fb : (symmMonoidalFun (cutBdryBord n d) C).Obj} {F : (symmMonoidalFun (cutBord n d) C).Obj}
    (hb : IsEquivalentObj _
      (objMap (symmMonoidalFun.precomp (wideBdryBord.toPBord n d one_pos) C) Zb)
      (objMap (symmMonoidalFun.precomp (wideBdryBord.ι n d 1) C) Fb))
    (h : IsEquivalentObj _ (objMap (symmMonoidalFun.precomp (wideBord.toPBord n d one_pos) C) Z)
      (objMap (symmMonoidalFun.precomp (wideBord.ι n d 1) C) F)) :
    IsFramedBoundaryTheory Zb Z ↔
      IsEquivalentObj _ (objMap (symmMonoidalFun.precomp (cutBord.inclusion n d) C) Fb) F :=
  isEquivalentObj_restriction_iff (wideBord.inclusion_ι n d 1)
    (wideBord.toPBord_inclusion n d one_pos).symm wideBord.isWeakEquivalence_ι
      wideBord.isWeakEquivalence_toPBord hC hb h

end HigherBord
