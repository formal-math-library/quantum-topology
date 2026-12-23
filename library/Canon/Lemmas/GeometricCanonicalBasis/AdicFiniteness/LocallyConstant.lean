import Canon.Lemmas.GeometricCanonicalBasis.ProEtaleCover

/-!
# Locally constant presheaves on the pro-étale site

We say that a presheaf of abelian groups on the pro-étale site looks like the locally constant
functions to a finite group, if it does so at all points of its affine objects. The points of `U`
are the morphisms `Ω ⟶ U` from a fixed object `Ω`.

## Main definitions

* `IsLocallyConstantPresheaf Ω N`: the presheaf `N` looks like the locally constant functions on the
  points.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A presheaf on the pro-étale site of `S` that looks like the locally constant functions on the
points `ψ : Ω ⟶ U` with values in a finite group. -/
structure IsLocallyConstantPresheaf {S : Scheme.{u}} (Ω : S.ProEt)
    (N : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) : Prop where
  finite : Finite (N.obj (op Ω))
  surjective {U : S.ProEt} (hU : IsAffine U.left) (ψ : Ω ⟶ U) : Function.Surjective (N.map ψ.op)
  exists_map_eq_zero {U : S.ProEt} (hU : IsAffine U.left) {ψ : Ω ⟶ U} {t : N.obj (op U)}
    (h : N.map ψ.op t = 0) : ∃ W : U.left.Opens, IsClosed (W : Set U.left) ∧
      Set.range ψ.left ⊆ W ∧ N.map (proEtOpenι U W).op t = 0
  exists_map_ne_zero {U : S.ProEt} (hU : IsAffine U.left) {ψ : Ω ⟶ U} {t : N.obj (op U)}
    (h : N.map ψ.op t ≠ 0) : ∃ W : U.left.Opens, IsClosed (W : Set U.left) ∧
      Set.range ψ.left ⊆ W ∧ ∀ ψ' : Ω ⟶ U, Set.range ψ'.left ⊆ W → N.map ψ'.op t ≠ 0

end ComparisonTheorems.GeometricCanonicalBasis
