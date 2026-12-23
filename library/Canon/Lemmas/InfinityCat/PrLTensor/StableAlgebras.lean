import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.PrLModules

/-!
# Commutative algebras among presentable stable infinity-categories

A presentably stable symmetric monoidal infinity-category is a commutative algebra among presentable
infinity-categories whose underlying infinity-category is stable.  These algebras and all maps
between them form an infinity-category.

## Main definition

* `InfinityCat.PrLTensor.stableAlgebras`: the infinity-category of these algebras.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.PrLTensor

/-- The infinity-category of commutative algebras among presentable stable infinity-categories and
colimit-preserving functors: the full subcategory of the commutative algebras among presentable
infinity-categories on those with a stable underlying infinity-category.  These are the commutative
algebras in the operad of presentable stable infinity-categories, the full suboperad of that of
presentable infinity-categories (`InfinityCat.PrLTensor.exists_iso_stableAlgebras`).

See more: gaitsgory-rozenblyum-vol1 p.94 ; gaitsgory-rozenblyum-vol1 p.76 ; lurie-ha p.722 -/
noncomputable def stableAlgebras :
    (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}).Subcomplex :=
  fullSubcomplex _ {A | SSet.IsStableCategory (CatInfty.obj (forgetAlgebra.app _ A)).obj}

end InfinityCat.PrLTensor
