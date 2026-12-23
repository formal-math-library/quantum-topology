import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Operators
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Nerve

/-!
# The simplicial spaces of constructible bundles

The constructible bundles of solidly framed manifolds with walls over the `n`-simplex, and their
isomorphisms, in families over simplices, form a simplicial groupoid.  The nerves of these
groupoids, for all `n`, are a simplicial object in bisimplicial sets.

## Main definitions

* `HigherFusion.constructibleBundles`: these nerves.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex IsSmooth)
open Region (simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)

namespace ConstructibleBundle

variable {P Q : ParameterSpace} {a b m n : ℕ}

/-- Chains pull back along equal maps to equal chains. -/
theorem Chain.pull_congr (c : Chain Q a n) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') : c.pull g hg = c.pull g' hg' := by
  subst h
  rfl

/-- The simplicial set of the chains of `a` isomorphisms of families over simplices of constructible
bundles over the `n`-simplex. -/
def chains (a n : ℕ) : SSet.{0} where
  obj L := Chain (simplex L.unop.len) a n
  map α := TypeCat.ofHom fun c => c.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)
  map_id L := by
    ext c : 3
    exact c.pull_congr (simplexMap_id _) _ (ParameterSpace.contDiff_vec_retract _)
  map_comp α β := by
    ext c : 3
    exact c.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) _
      ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _))

/-- Some of the bundles of chains. -/
def selectChains (n : ℕ) (β : Fin (b + 1) → Fin (a + 1)) : chains a n ⟶ chains b n where
  app _ := TypeCat.ofHom (Chain.select β)
  naturality _ _ _ := rfl

/-- The restriction of chains along an operator of the simplex. -/
def reindexChains (a : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) : chains a n ⟶ chains a m where
  app _ := TypeCat.ofHom (Chain.reindex θ)
  naturality _ _ _ := rfl

/-- Restriction along the identity changes nothing. -/
theorem reindexChains_id (a n : ℕ) : reindexChains a (OrderHom.id (α := Fin (n + 1))) = 𝟙 _ := by
  ext L c : 4
  exact c.reindex_id

/-- Restriction in two steps is restriction along the composite. -/
theorem reindexChains_comp {l : ℕ} (a : ℕ) (θ : Fin (m + 1) →o Fin (n + 1))
    (φ : Fin (l + 1) →o Fin (m + 1)) :
    reindexChains a (θ.comp φ) = reindexChains a θ ≫ reindexChains a φ := by
  ext L c : 4
  exact c.reindex_comp θ φ

end ConstructibleBundle

open ConstructibleBundle

/-- The nerves of the simplicial groupoids of constructible bundles over the simplices: an
`n`-simplex of an `a`-simplex of a `p`-simplex is a chain of `a` isomorphisms of families over the
`p`-simplex of constructible bundles over the `n`-simplex. -/
def constructibleBundles : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => chains A.unop.len N.unop.len
      map := fun β => selectChains N.unop.len β.unop.toOrderHom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun A => reindexChains A.unop.len θ.unop.toOrderHom
      naturality := fun _ _ _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => reindexChains_id _ _)
  map_comp θ φ := NatTrans.ext (funext fun _ =>
    reindexChains_comp _ θ.unop.toOrderHom φ.unop.toOrderHom)

end HigherFusion

end
