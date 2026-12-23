import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# The simplicial spaces of solidly framed constructible bundles

The solidly framed constructible bundles over the `n`-simplex whose fibres are given regions, and
their isomorphisms, in families over simplices, form a simplicial groupoid.  The nerves of these
groupoids, for all `n`, are a simplicial object in bisimplicial sets.  The regions are labelled by
the simplices of a simplicial set.

## Main definitions

* `HigherFusion.Region.regions`: the simplicial set of families of regions.
* `HigherFusion.Region.bundles V`: the nerves for the regions with labels given by `V`.
* `HigherFusion.Region.rigidBundles V`: the part of the isomorphisms that are the identity over the
  vertices.
-/

open CategoryTheory Simplicial Opposite HigherBord Set

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube simplex IsSmooth)

/-- The map of the parameters of an operator. -/
def simplexMap {p q : ℕ} (α : Fin (q + 1) →o Fin (p + 1)) : (simplex q).Point → (simplex p).Point :=
  ExtSimplex.map α

/-- The map of the parameters of an operator is smooth. -/
theorem isSmooth_simplexMap {p q : ℕ} (α : Fin (q + 1) →o Fin (p + 1)) :
    IsSmooth (simplexMap α) :=
  (ExtSimplex.pushforward α).contDiff.comp (contDiff_retractToSimplex q)

/-- The map of the parameters of the identity. -/
theorem simplexMap_id (p : ℕ) : simplexMap OrderHom.id = (id : (simplex p).Point → _) :=
  funext ExtSimplex.map_id

/-- The map of the parameters of a composite. -/
theorem simplexMap_comp {p q r : ℕ} (α : Fin (q + 1) →o Fin (p + 1))
    (β : Fin (r + 1) →o Fin (q + 1)) :
    simplexMap (α.comp β) = simplexMap α ∘ simplexMap β :=
  funext (ExtSimplex.map_comp β α)

/-- The simplicial set of the families of regions over simplices. -/
def regions : SSet.{0} where
  obj L := Region (simplex L.unop.len)
  map α := TypeCat.ofHom fun R => R.pull (simplexMap α.unop.toOrderHom)
  map_id L := by
    ext R : 3
    exact congrArg R.pull (simplexMap_id _)
  map_comp α β := by
    ext R : 3
    exact congrArg R.pull (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom)

variable {O : SSet.{0}} (V : O ⟶ regions) {a b m n : ℕ} {L L' L'' : SimplexCategoryᵒᵖ}

/-- A chain of `a` isomorphisms of families over a simplex of bundles over the `n`-simplex, the
fibres being regions with given labels. -/
@[ext]
structure LabelledChain (a n : ℕ) (L : SimplexCategoryᵒᵖ) where
  /-- The labels of the fibres. -/
  label : Fin (a + 1) → Fin (n + 1) → O.obj L
  /-- The bundles and their isomorphisms. -/
  chain : BundleChain (simplex L.unop.len) a n
  fibre : ∀ c j, (chain.bundle c).fibre j = V.app L (label c j)

namespace LabelledChain

variable {V}

/-- The restriction along an operator of the parameters. -/
def restrict (α : L ⟶ L') (c : LabelledChain V a n L) : LabelledChain V a n L' where
  label d j := O.map α (c.label d j)
  chain := c.chain.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)
  fibre d j := (congrArg (fun R => R.pull (simplexMap α.unop.toOrderHom)) (c.fibre d j)).trans
    (ConcreteCategory.congr_hom (V.naturality α) (c.label d j)).symm

/-- Some of the bundles of a chain. -/
def select (β : Fin (b + 1) →o Fin (a + 1)) (c : LabelledChain V a n L) :
    LabelledChain V b n L where
  label d := c.label (β d)
  chain := c.chain.select β
  fibre d := c.fibre (β d)

/-- The restriction along an operator of the simplex. -/
def reindex (θ : Fin (m + 1) →o Fin (n + 1)) (c : LabelledChain V a n L) :
    LabelledChain V a m L where
  label d j := c.label d (θ j)
  chain := c.chain.reindex θ
  fibre d j := c.fibre d (θ j)

/-- Restriction along the identity of the parameters changes nothing. -/
theorem restrict_id (c : LabelledChain V a n L) : c.restrict (𝟙 L) = c := by
  refine LabelledChain.ext ?_ ?_
  · exact funext fun d => funext fun j => ConcreteCategory.congr_hom (O.map_id L) (c.label d j)
  · exact c.chain.pull_congr (g' := id) (simplexMap_id _)
      (hg' := ParameterSpace.contDiff_vec_retract _)

/-- Restriction in two steps is restriction along the composite. -/
theorem restrict_comp (α : L ⟶ L') (β : L' ⟶ L'') (c : LabelledChain V a n L) :
    c.restrict (α ≫ β) = (c.restrict α).restrict β := by
  refine LabelledChain.ext ?_ ?_
  · exact funext fun d => funext fun j => ConcreteCategory.congr_hom (O.map_comp α β) (c.label d j)
  · exact c.chain.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom)
      (hg' := (isSmooth_simplexMap _).comp (isSmooth_simplexMap _))

/-- Restriction along the identity of the simplex changes nothing. -/
theorem reindex_id (c : LabelledChain V a n L) : c.reindex OrderHom.id = c :=
  LabelledChain.ext rfl c.chain.reindex_id

/-- Restriction along operators of the simplex in two steps is restriction along the composite. -/
theorem reindex_comp {l : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (φ : Fin (l + 1) →o Fin (m + 1))
    (c : LabelledChain V a n L) : c.reindex (θ.comp φ) = (c.reindex θ).reindex φ :=
  LabelledChain.ext rfl (c.chain.reindex_comp θ φ)

end LabelledChain

/-- The nerves of the simplicial groupoids of solidly framed constructible bundles over the
simplices, the fibres being regions with given labels: an `n`-simplex of an `a`-simplex of a
`p`-simplex is a chain of `a` isomorphisms of families over the `p`-simplex of bundles over the
`n`-simplex. -/
def bundles : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A =>
        { obj := LabelledChain V A.unop.len N.unop.len
          map := fun α => TypeCat.ofHom (LabelledChain.restrict α)
          map_id := fun L => by
            ext c : 3
            exact c.restrict_id
          map_comp := fun α β => by
            ext c : 3
            exact c.restrict_comp α β }
      map := fun β =>
        { app := fun _ => TypeCat.ofHom (LabelledChain.select β.unop.toOrderHom)
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom (LabelledChain.reindex θ.unop.toOrderHom)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact LabelledChain.reindex_id c
  map_comp θ φ := by
    ext A L c : 5
    exact LabelledChain.reindex_comp θ.unop.toOrderHom φ.unop.toOrderHom c

variable {V} in
/-- The isomorphisms of the chain are the identity over the vertices, where the labels are the
same. -/
def LabelledChain.IsRigid (c : LabelledChain V a n L) : Prop :=
  (∀ d e, c.label d = c.label e) ∧ c.chain.IsRigid

/-- The part of the nerves of the groupoids of bundles that consists of the isomorphisms that are
the identity over the vertices. -/
def rigidBundles : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A =>
        { obj := fun L => {c : LabelledChain V A.unop.len N.unop.len L // c.IsRigid}
          map := fun α => TypeCat.ofHom fun c => ⟨c.1.restrict α,
            fun d e => congrArg (fun l j => O.map α (l j)) (c.2.1 d e), c.2.2.pull _ _⟩
          map_id := fun L => by
            ext c : 3
            exact Subtype.ext c.1.restrict_id
          map_comp := fun α β => by
            ext c : 3
            exact Subtype.ext (c.1.restrict_comp α β) }
      map := fun β =>
        { app := fun _ => TypeCat.ofHom fun c => ⟨c.1.select β.unop.toOrderHom,
            fun _ _ => c.2.1 _ _, c.2.2.select _⟩
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun c => ⟨c.1.reindex θ.unop.toOrderHom,
            fun d e => congrArg (· ∘ θ.unop.toOrderHom) (c.2.1 d e), c.2.2.reindex _⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact Subtype.ext c.1.reindex_id
  map_comp θ φ := by
    ext A L c : 5
    exact Subtype.ext (c.1.reindex_comp θ.unop.toOrderHom φ.unop.toOrderHom)

/-- The inclusion of the rigid chains. -/
def rigidBundlesι : rigidBundles V ⟶ bundles V where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom Subtype.val
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end HigherFusion.Region

end
