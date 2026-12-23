import Canon.Lemmas.HigherFusion.Ribbon.Bun.Restrictions

/-!
# The simplicial space of constructible bundles

The constructible bundles over the `n`-simplex and their isomorphisms, in families over simplices,
form a simplicial groupoid.  The nerves of these groupoids, for all `n`, are a simplicial object in
bisimplicial sets.

## Main definitions

* `HigherFusion.SmoothSpace.Chain`: the chains of isomorphisms of constructible bundles.
* `HigherFusion.bun`: the nerves.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex IsSmooth)
open Region (simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)

variable {P Q : ParameterSpace} {l m n q : ℕ}

namespace SmoothSpace

/-- A chain of `q` isomorphisms of families over `P` of constructible bundles over the `n`-simplex:
the isomorphisms between any two bundles of the chain. -/
@[ext]
structure Chain (P : ParameterSpace) (q n : ℕ) where
  /-- The bundles. -/
  bundle : Fin (q + 1) → SmoothSpace P n
  /-- The isomorphisms. -/
  iso : Fin (q + 1) → Fin (q + 1) → P.Places n → Place
  isConstructibleBundle : ∀ a, (bundle a).IsConstructibleBundle
  isSmoothMap : ∀ a b, (bundle a).IsSmoothMap (bundle b) (iso a b)
  refl : ∀ a, ∀ x ∈ (bundle a).space, iso a a x = x.2
  trans : ∀ a b c, ∀ x ∈ (bundle a).space, iso b c (x.1, iso a b x) = iso a c x

namespace Chain

/-- The restriction of a chain along a smooth map of the parameters. -/
def pull (c : Chain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) : Chain P q n where
  bundle a := (c.bundle a).pull g hg
  iso a b x := c.iso a b ((g x.1.1, x.1.2), x.2)
  isConstructibleBundle a := (c.isConstructibleBundle a).pull hg
  isSmoothMap a b := (c.isSmoothMap a b).pull hg
  refl a _ h := c.refl a _ h
  trans a b d _ h := c.trans a b d _ h

/-- The restriction of a chain along an operator of the simplex. -/
def reindex (θ : Fin (m + 1) →o Fin (n + 1)) (c : Chain P q n) : Chain P q m where
  bundle a := (c.bundle a).reindex θ
  iso a b x := c.iso a b ((x.1.1, stdSimplex.map θ x.1.2), x.2)
  isConstructibleBundle a := (c.isConstructibleBundle a).reindex θ
  isSmoothMap a b := (c.isSmoothMap a b).reindex θ
  refl a _ h := c.refl a _ h
  trans a b d _ h := c.trans a b d _ h

/-- Some of the bundles of a chain with their isomorphisms. -/
def select {p : ℕ} (β : Fin (p + 1) → Fin (q + 1)) (c : Chain P q n) : Chain P p n where
  bundle a := c.bundle (β a)
  iso a b := c.iso (β a) (β b)
  isConstructibleBundle a := c.isConstructibleBundle (β a)
  isSmoothMap a b := c.isSmoothMap (β a) (β b)
  refl a := c.refl (β a)
  trans a b d := c.trans (β a) (β b) (β d)

/-- Chains pull back along equal maps to equal chains. -/
theorem pull_congr (c : Chain Q q n) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') : c.pull g hg = c.pull g' hg' := by
  subst h
  rfl

/-- Restriction along the identity changes nothing. -/
theorem reindex_id (c : Chain P q n) : c.reindex OrderHom.id = c :=
  Chain.ext (funext fun a => (c.bundle a).reindex_id) (funext fun a => funext fun b =>
    funext fun x => congrArg (fun s => c.iso a b ((x.1.1, s), x.2)) (stdSimplex.map_id_apply x.1.2))

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp (c : Chain P q n) (θ : Fin (m + 1) →o Fin (n + 1))
    (φ : Fin (l + 1) →o Fin (m + 1)) : c.reindex (θ.comp φ) = (c.reindex θ).reindex φ :=
  Chain.ext (funext fun a => (c.bundle a).reindex_comp θ φ) (funext fun a => funext fun b =>
    funext fun x => congrArg (fun s => c.iso a b ((x.1.1, s), x.2))
      (stdSimplex.map_comp_apply φ θ x.1.2).symm)

end Chain

/-- The simplicial set of the chains of `q` isomorphisms of families over simplices of constructible
bundles over the `n`-simplex. -/
def chains (q n : ℕ) : SSet.{0} where
  obj L := Chain (simplex L.unop.len) q n
  map α := TypeCat.ofHom fun c => c.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)
  map_id L := by
    ext c : 3
    exact c.pull_congr (simplexMap_id _) _ (ParameterSpace.contDiff_vec_retract _)
  map_comp α β := by
    ext c : 3
    exact c.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) _
      ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _))

end SmoothSpace

open SmoothSpace

/-- The constructible bundles of manifolds with walls over the simplices (Ayala and Francis,
Definition 2.3), as the nerves of simplicial groupoids.  In degree `(n, a)` the `p`-simplices are
the chains of `a` isomorphisms of families over the `p`-simplex of constructible bundles over the
`n`-simplex. -/
def bun : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => chains A.unop.len N.unop.len
      map := fun β =>
        { app := fun _ => TypeCat.ofHom (Chain.select β.unop.toOrderHom)
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom (Chain.reindex θ.unop.toOrderHom)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact Chain.reindex_id c
  map_comp θ φ := by
    ext A L c : 5
    exact Chain.reindex_comp c θ.unop.toOrderHom φ.unop.toOrderHom

end HigherFusion

end
