import Canon.DerivedGeometry.Descent
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex

/-!
# Locality of left fibrations without automorphisms

A left fibration whose projection is a monomorphism has at most one map into it from anything
over the base.  It is local along a map as soon as the maps into it extend along the map.

## Main results

* `SSet.subsingleton_overSHom_of_mono`: the mapping spaces into it have at most one simplex in
  each degree.
* `SSet.isLocalAlong_of_mono`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace SSet

variable {B : SSet.{u}} {T T' W : Over B}

/-- The mapping spaces into a monomorphism over the base have at most one simplex in each
degree. -/
theorem subsingleton_overSHom_of_mono [Mono W.hom] (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((overSHom T W).obj n) :=
  ⟨fun a b => Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f =>
    (cancel_mono (W.hom.app m)).1 ((a.2 m f).trans (b.2 m f).symm)))⟩

/-- The map over the base that a simplex of a mapping space gives, at the first vertex of the
simplex. -/
def overHomOfSimplex {n : SimplexCategoryᵒᵖ} (σ : (overSHom T W).obj n) : T ⟶ W :=
  Over.homMk
    { app := fun m => σ.1.app m (SimplexCategory.const m.unop n.unop 0).op
      naturality := fun m m' φ => by
        have h := σ.1.naturality φ (SimplexCategory.const m.unop n.unop 0).op
        refine Eq.trans ?_ h
        refine congrArg (fun t => T.left.map φ ≫ σ.1.app m' t) (Quiver.Hom.unop_inj ?_)
        ext i
        rfl }
    (by
      ext m x
      exact ConcreteCategory.congr_hom (σ.2 m _) x)

/-- A left fibration that is a monomorphism over the base is local along a map as soon as every
map into it extends. -/
theorem isLocalAlong_of_mono [Mono W.hom] (g : T ⟶ T') (hW : leftFibrations W.hom)
    (h : (T ⟶ W) → Nonempty (T' ⟶ W)) : IsLocalAlong g W := by
  have : ∀ n, IsIso ((overSHomPrecomp g W).app n) := fun n => by
    have := subsingleton_overSHom_of_mono (T := T) (W := W) n
    have := subsingleton_overSHom_of_mono (T := T') (W := W) n
    refine (isIso_iff_bijective _).2 ⟨fun a b _ => Subsingleton.elim a b, fun σ => ?_⟩
    obtain ⟨ψ⟩ := h (overHomOfSimplex σ)
    exact ⟨⟨⟨fun m _ => ψ.left.app m, fun φ _ => ψ.left.naturality φ⟩,
      fun m _ => congr_app (Over.w ψ) m⟩, Subsingleton.elim _ _⟩
  have : IsIso (overSHomPrecomp g W) := NatIso.isIso_of_isIso_app _
  have : KanComplex (overSHom T' W) := kanComplex_overSHom T' W hW
  exact InfinityCat.isEquivalence_of_isIso _

end SSet
