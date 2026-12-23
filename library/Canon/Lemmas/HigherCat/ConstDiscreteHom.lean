import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Lemmas.HigherCat.PathHom

/-!
# The arrows of a constant diagram on a discrete simplicial set

The space of arrows between two objects `x` and `y` of the constant diagram on a simplicial set
`K` is, in every level, the homotopy fibre over `(x, y)` of the diagonal of `K`, and its
simplicial operators are identities: it is a constant diagram. When `K` is discrete this
homotopy fibre is a discrete simplicial set, so the space of arrows of a constant diagram on a
discrete simplicial set is again a constant diagram on a discrete simplicial set.

## Main definitions

* `HigherCat.homSpaceConstIso`: the space of arrows of a constant diagram is the constant
  diagram on the homotopy fibre of the diagonal.
* `HigherCat.homSpaceConstDiscreteIso`: for a discrete simplicial set it is the constant diagram
  on a discrete simplicial set.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable (n : ℕ)

/-- The space of arrows from `x` to `y` of the constant diagram on a simplicial set `K` is the
constant diagram on the homotopy fibre over `(x, y)` of the diagonal of `K`. -/
noncomputable def homSpaceConstIso (K : SSet.{u}) (x y : K _⦋0⦌) :
    homSpace (NUpleSimplicialSpace.const (n + 1) K) x y ≅
      NUpleSimplicialSpace.const n (hoPullback (lift (𝟙 K) (𝟙 K))
        (lift (SSet.const x : Δ[0] ⟶ K) (SSet.const y : Δ[0] ⟶ K))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun φ =>
    (Category.comp_id _).trans (((Category.id_comp _).symm.trans
      (comp_homSpace_const_map n K x y (𝟙 _) φ)).trans (Category.id_comp _).symm)

/-- The space of arrows from `x` to `y` of the constant diagram on a discrete simplicial set is
the constant diagram on a discrete simplicial set: the one on the fibre of the diagonal over
`(x, y)`, which is a point when `x = y` and empty otherwise. -/
noncomputable def homSpaceConstDiscreteIso (S : Type u) (x y : (discrete.obj S) _⦋0⦌) :
    homSpace (NUpleSimplicialSpace.const (n + 1) (discrete.obj S)) x y ≅
      NUpleSimplicialSpace.const n (discrete.obj (discreteFibre
        (lift (𝟙 (discrete.obj S)) (𝟙 (discrete.obj S)))
        (lift (SSet.const x : Δ[0] ⟶ discrete.obj S) (SSet.const y : Δ[0] ⟶ discrete.obj S)))) :=
  homSpaceConstIso n (discrete.obj S) x y ≪≫
    (Functor.const _).mapIso (discreteFibreIso (hasConstantPaths_discrete_tensor S S) _ _)

end HigherCat
