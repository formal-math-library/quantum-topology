import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Category
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FromRegions
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Nerve

/-!
# Chains of bundles with given fibres

The chains of isomorphisms of bundles over the simplex whose fibres over the vertices are given
regions are the chains of isomorphisms of a category, a full subcategory of that of constructible
bundles.

## Main definitions

* `HigherFusion.Region.LabelledBundle`: the bundles with given fibres.
* `HigherFusion.Region.labelledChainEquiv`: the chains of their isomorphisms.
-/

open CategoryTheory Opposite Set

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube simplex)

variable {O : SSet.{0}} {V : O ⟶ regions} {a n : ℕ} {L : SimplexCategoryᵒᵖ}

variable (V n L) in
/-- A family over a simplex of bundles over the `n`-simplex whose fibres are regions with given
labels. -/
structure LabelledBundle where
  /-- The labels of the fibres. -/
  label : Fin (n + 1) → O.obj L
  /-- The bundle. -/
  bundle : SimplexBundle (simplex L.unop.len) n
  fibre : ∀ j, bundle.fibre j = V.app L (label j)

variable (hV : ∀ L (l : O.obj L), IsBoundedManifold (V.app L l : Region (simplex L.unop.len)))

include hV in
/-- The fibres are bounded manifolds. -/
theorem LabelledBundle.isBoundedManifold (b : LabelledBundle V n L) (j : Fin (n + 1)) :
    (b.bundle.fibre j).IsBoundedManifold :=
  b.fibre j ▸ hV L (b.label j)

/-- A bundle with given fibres as a constructible bundle. -/
def LabelledBundle.toConstructible (b : LabelledBundle V n L) :
    ConstructibleBundle (simplex L.unop.len) n :=
  b.bundle.toConstructible (b.isBoundedManifold hV)

/-- The chains of isomorphisms of bundles with given fibres are the chains of isomorphisms of the
constructible bundles that they give. -/
def labelledChainEquiv (a n : ℕ) (L : SimplexCategoryᵒᵖ) : LabelledChain V a n L ≃
    HigherCat.IsoChain (InducedCategory _ (LabelledBundle.toConstructible (n := n) (L := L) hV))
      a where
  toFun c :=
    let b (d) : LabelledBundle V n L := ⟨c.label d, c.chain.bundle d, c.fibre d⟩
    let c' := ConstructibleBundle.chainEquiv _ a n
      (c.chain.toConstructible fun d => (b d).isBoundedManifold hV)
    { obj := b
      hom := fun d e => ⟨c'.hom d e⟩
      refl := fun d => InducedCategory.hom_ext (c'.refl d)
      trans := fun d e f => InducedCategory.hom_ext (c'.trans d e f) }
  invFun c :=
    have hU (d) (j) (x) (hx : x ∈ (LabelledBundle.bundle (c.obj d)).U j) :
        x ∈ ((LabelledBundle.toConstructible hV (c.obj d)).unzip j).space :=
      ⟨((LabelledBundle.bundle (c.obj d)).subset j x hx).1, hx⟩
    { label := fun d => LabelledBundle.label (c.obj d)
      chain :=
        { bundle := fun d => LabelledBundle.bundle (c.obj d)
          iso := fun d e => (c.hom d e).hom.map
          isoFrame := fun d e => (c.hom d e).hom.mapFrame
          isFramedMap := fun d e j => (isFramedMap_unzip_iff_id
            (LabelledBundle.isBoundedManifold hV (c.obj d) j)
            (LabelledBundle.isBoundedManifold hV (c.obj e) j)
            ((LabelledBundle.bundle (c.obj d)).exists_isOpen j)
            ((LabelledBundle.bundle (c.obj e)).exists_isOpen j)).2 ((c.hom d e).hom.isFramedMap j)
          refl := fun d j x hx => ConstructibleBundle.Hom.eq_id_iff.1
            (congrArg InducedCategory.Hom.hom (c.refl d)) j x (hU d j x hx)
          trans := fun d e f j x hx => ConstructibleBundle.Hom.comp_eq_iff.1
            (congrArg InducedCategory.Hom.hom (c.trans d e f)) j x (hU d j x hx)
          link := fun d e i j h x hx => (c.hom d e).hom.link i j h x (hU d j x hx) }
      fibre := fun d => LabelledBundle.fibre (c.obj d) }

end HigherFusion.Region

end
