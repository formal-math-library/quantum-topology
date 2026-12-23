import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkedBundles
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentLifts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedOperators

/-!
# The simplicial space of constructible bundles of manifolds with walls

The constructible bundles of manifolds with walls over the `n`-simplex, and their isomorphisms, in
families over simplices, form a simplicial groupoid.  The nerves of these groupoids, for all `n`,
are a simplicial object in bisimplicial sets.  The bundles of solidly framed manifolds lie over it.

## Main definitions

* `HigherFusion.WalledBundle.HasConstructibleLinks`: the bundles whose link maps are constructible
  bundles.
* `HigherFusion.walledBundles`: the nerves of the groupoids of these bundles.
* `HigherFusion.forgetFramings`: the map from the bundles of solidly framed manifolds.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth isSmooth_fst isSmooth_snd)
open Region (face lower unzipMap unzipMap_mem_face lower_unzipMap simplexMap isSmooth_simplexMap
  simplexMap_id simplexMap_comp)
open ConstructibleBundle (isSmooth_pullParam isSmooth_unzipParam)

namespace WalledBundle

variable {P Q : ParameterSpace} {a b m n : ℕ}

/-- The link maps of every member `p` of a family of constructible bundles are constructible
bundles: they are fibre bundles over the walls and over their complement, over every open face of
the cube.  Such a face consists of the points whose coordinates vanish exactly in the set `Z`.

To ask this of the whole family at once (`HigherFusion.Cell.not_isConstructibleMap_thinSlide`) would
exclude families whose total space is constant (`HigherFusion.Cell.exists_homeomorph_thinSlide`). -/
def HasConstructibleLinks (X : WalledBundle P n) : Prop :=
  ∀ (i j : Fin (n + 1)) (h : i ≤ j) (p : P.Point) (Z : Set (Fin j)),
    ((X.unzip j).withFrame 0).IsConstructibleMap ((X.unzip i).withFrame 0) (Prod.map id (lower h))
      {b | b.1 = p ∧ b.2 ∈ face i j ∧ ∀ k, b.2 k = 0 ↔ k ∈ Z} (X.link i j h)

namespace HasConstructibleLinks

/-- The condition on the link maps is natural in the parameters. -/
theorem pull {X : WalledBundle Q n} (h : X.HasConstructibleLinks) {g : P.Point → Q.Point}
    (hg : IsSmooth g) : (X.pull g hg).HasConstructibleLinks := by
  intro i j hij p Z
  have hG : IsSmooth (P := (cube (X.unzip i).dim).prod (P.prod (cube j)))
      (Q := (cube (X.unzip i).dim).prod (Q.prod (cube j))) (Prod.map id (Prod.map g id)) :=
    (isSmooth_fst (Q := P.prod (cube j))).prodMk ((isSmooth_pullParam hg j).comp isSmooth_snd)
  exact ⟨(h i j hij (g p) Z).1.pullOn hG (fun z hz => ⟨hz.1, congrArg g hz.2.1, hz.2.2⟩)
    (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl, (h i j hij (g p) Z).2.pullOn hG
      (fun z hz => ⟨hz.1, congrArg g hz.2.1, hz.2.2⟩) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl⟩

/-- The condition on the link maps is natural in the simplex. -/
theorem reindex {X : WalledBundle P n} (h : X.HasConstructibleLinks)
    (θ : Fin (m + 1) →o Fin (n + 1)) : (X.reindex θ).HasConstructibleLinks := by
  intro i j hij p Z
  let Z' : Set (Fin (θ j)) := {k | ∃ l ∈ Z, (θ ⟨l, l.2.trans j.2⟩ : ℕ) = k}
  have hG : IsSmooth (P := (cube (X.unzip (θ i)).dim).prod (P.prod (cube j)))
      (Q := (cube (X.unzip (θ i)).dim).prod (P.prod (cube (θ j))))
      (Prod.map id (Prod.map id (unzipMap θ j))) :=
    (isSmooth_fst (Q := P.prod (cube j))).prodMk ((isSmooth_unzipParam θ j).comp isSmooth_snd)
  have hZ (b : (P.prod (cube j)).Point) (hb : b.1 = p ∧ b.2 ∈ face i j ∧ ∀ k, b.2 k = 0 ↔ k ∈ Z) :
      b.1 = p ∧ unzipMap θ j b.2 ∈ face (θ i) (θ j) ∧ ∀ k, unzipMap θ j b.2 k = 0 ↔ k ∈ Z' := by
    refine ⟨hb.1, unzipMap_mem_face θ hij hb.2.1, fun k => ?_⟩
    simp only [unzipMap, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    refine exists_congr fun l => ?_
    split_ifs with hl
    exacts [(hb.2.2 l).trans (and_iff_left hl).symm, by simp [hl]]
  have hL {w : (P.prod (cube j)).Points (X.unzip (θ j)).dim} (hw : w.2.2 ∈ face i j)
      (hs : (w.1, w.2.1, unzipMap θ j w.2.2) ∈ (X.unzip (θ j)).space) :=
    X.reindex_of_mem θ hij (w := w) ⟨hs, hw⟩
  have hS {T : Set ((P.prod (cube (θ j))).Points (X.unzip (θ j)).dim)}
      (hT : T ⊆ (X.unzip (θ j)).space) (y : Fin (X.unzip (θ i)).dim → ℝ)
      {w : (P.prod (cube j)).Points (X.unzip (θ j)).dim} (hw : w.2.2 ∈ face i j) :
      ((w.1, w.2.1, unzipMap θ j w.2.2) ∈ T ∧ w.2 ∈ overCube P j) ∧
          (X.reindex θ).link i j hij w = y ↔
        (w.1, w.2.1, unzipMap θ j w.2.2) ∈ T ∧
          X.link (θ i) (θ j) (θ.monotone hij) (w.1, w.2.1, unzipMap θ j w.2.2) = y :=
    ⟨fun h => ⟨h.1.1, (hL hw (hT h.1.1)).symm.trans h.2⟩,
      fun h => ⟨⟨h.1, hw.1⟩, (hL hw (hT h.1)).trans h.2⟩⟩
  have hs := (X.isManifold (θ j)).subset
  have hl (T : Set ((P.prod (cube (θ i))).Points (X.unzip (θ i)).dim))
      (z : (P.prod (cube j)).Points (X.unzip (θ i)).dim) :=
    iff_of_eq (congrArg (fun u => (z.1, z.2.1, u) ∈ T) (lower_unzipMap θ hij z.2.2))
  exact ⟨(h (θ i) (θ j) (θ.monotone hij) p Z').1.pullOn hG
      (fun z hz => ⟨(hl _ z).2 hz.1.1, hZ _ hz.2⟩) (fun w hw => hS Subset.rfl w.2.1 hw.2.2.1)
        fun w hw => hS hs w.2.1 hw.2.2.1,
    (h (θ i) (θ j) (θ.monotone hij) p Z').2.pullOn hG
      (fun z hz => ⟨⟨(hl _ z).2 hz.1.1.1, fun hw => hz.1.2 ⟨(hl _ z).1 hw, hz.1.1.2⟩⟩, hZ _ hz.2⟩)
        (fun w hw => hS Subset.rfl w.2.1 hw.2.2.1) fun w hw => hS hs w.2.1 hw.2.2.1⟩

end HasConstructibleLinks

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

/-- The chains of bundles whose link maps are constructible bundles. -/
def linkedChains (a n : ℕ) : (chains a n).Subcomplex where
  obj _ := {c | ∀ d, (Chain.bundle c d).HasConstructibleLinks}
  map α _ hc d := (hc d).pull (isSmooth_simplexMap α.unop.toOrderHom)

end WalledBundle

open WalledBundle

/-- The constructible bundles of manifolds with walls over the simplices (Ayala and Francis,
Definition 2.3), as the nerves of simplicial groupoids: an `n`-simplex of an `a`-simplex of a
`p`-simplex is a chain of `a` isomorphisms of families over the `p`-simplex of constructible bundles
over the `n`-simplex. -/
def walledBundles : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => linkedChains A.unop.len N.unop.len
      map := fun β =>
        { app := fun _ => TypeCat.ofHom fun c =>
            ⟨Chain.select β.unop.toOrderHom c.1, fun _ => c.2 _⟩
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun c =>
            ⟨Chain.reindex θ.unop.toOrderHom c.1, fun d => (c.2 d).reindex _⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact Subtype.ext (Chain.reindex_id c.1)
  map_comp θ φ := by
    ext A L c : 5
    exact Subtype.ext (Chain.reindex_comp θ.unop.toOrderHom c.1 φ.unop.toOrderHom)

/-- The constructible bundles of solidly framed manifolds with walls, without their framings. -/
def forgetFramings : fullBundles ConstructibleBundle.linkedBundles ⟶ walledBundles where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun c => ⟨ConstructibleBundle.Chain.shape c.1, c.2⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end HigherFusion

end
