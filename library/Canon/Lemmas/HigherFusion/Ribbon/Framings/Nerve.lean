import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedNerve
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Operators

/-!
# The simplicial space of solidly framed constructible bundles

The solidly framed constructible bundles of manifolds with walls over the `n`-simplex, and their
isomorphisms, in families over simplices, form a simplicial groupoid.  The nerves of these
groupoids, for all `n`, lie over those of the constructible bundles without solid framings.

## Main definitions

* `HigherFusion.solidBundles`: the nerves of the groupoids of solidly framed bundles.
* `HigherFusion.forgetSolid`: the map that forgets the solid framings.
-/

open CategoryTheory Opposite Set

noncomputable section

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth)
open Region (unzipMap_mem simplexMap isSmooth_simplexMap simplexMap_id simplexMap_comp)
open ConstructibleBundle (unzipPoint unzipPoint_id unzipPoint_comp)

namespace WalledBundle

variable {P Q : ParameterSpace} {l m n q : ℕ}

/-- A chain of `q` isomorphisms of families of solidly framed constructible bundles over the
`n`-simplex, whose link maps are constructible bundles. -/
structure SolidChain (P : ParameterSpace) (q n : ℕ) where
  /-- The chain without the solid framings. -/
  chain : Chain P q n
  /-- The solid framings. -/
  framing : chain.SolidFraming
  hasConstructibleLinks : ∀ a, (chain.bundle a).HasConstructibleLinks

namespace SolidChain

/-- Chains are equal if they are so without the framings and the framings take the tangent vectors
to the same vectors. -/
theorem ext_of_map {c c' : SolidChain P q n} (h : c.chain = c'.chain)
    (H : ∀ a j, HEq ((c.framing.framing a).map j) ((c'.framing.framing a).map j)) : c = c' := by
  obtain ⟨c, φ, _⟩ := c
  obtain ⟨c', φ', _⟩ := c'
  obtain rfl : c = c' := h
  obtain rfl : φ = φ' := Chain.SolidFraming.ext (funext fun a =>
    SolidFraming.ext (funext fun j => eq_of_heq (H a j)))
  rfl

/-- The chain of families over the parameters `P` given by one over `Q`. -/
def pull (c : SolidChain Q q n) (g : P.Point → Q.Point) (hg : IsSmooth g) : SolidChain P q n :=
  ⟨c.chain.pull g hg, c.framing.pull g hg, fun a => (c.hasConstructibleLinks a).pull hg⟩

/-- Chains pull back along equal maps to equal chains. -/
theorem pull_congr (c : SolidChain Q q n) {g g' : P.Point → Q.Point} (h : g = g')
    (hg : IsSmooth g) (hg' : IsSmooth g') : c.pull g hg = c.pull g' hg' := by
  subst h
  rfl

variable (θ : Fin (m + 1) →o Fin (n + 1)) (c : SolidChain P q n)

/-- The restriction of a chain along an operator of the simplex. -/
def reindex : SolidChain P q m :=
  ⟨c.chain.reindex θ, c.framing.reindex θ, fun a => (c.hasConstructibleLinks a).reindex θ⟩

/-- Restriction along the identity changes nothing. -/
theorem reindex_id : c.reindex OrderHom.id = c := by
  refine ext_of_map c.chain.reindex_id fun a j => heq_of_eq (funext fun x => ?_)
  have e := unzipPoint_id j x.1
  by_cases hx : x.1.2 ∈ overCube P j
  · exact ((c.framing.framing a).reindexMap_of_mem OrderHom.id hx).trans
      (congrArg (fun w => (c.framing.framing a).map j (w, x.2)) e)
  · exact ((c.framing.framing a).reindexMap_of_notMem OrderHom.id hx).trans
      (((c.framing.framing a).isTangentMap j).eq_zero x fun h =>
        hx (mem_overCube (X := c.chain.bundle a) h.1)).symm

/-- Restriction in two steps is restriction along the composite. -/
theorem reindex_comp (φ : Fin (l + 1) →o Fin (m + 1)) :
    c.reindex (θ.comp φ) = (c.reindex θ).reindex φ := by
  refine ext_of_map (c.chain.reindex_comp θ φ) fun a j => heq_of_eq (funext fun x => ?_)
  have e := unzipPoint_comp θ φ j x.1
  have H₁ := (c.framing.framing a).reindexMap_of_mem (θ.comp φ) (x := x)
  have H₂ := ((c.framing.framing a).reindex θ).reindexMap_of_mem φ (x := x)
  by_cases hx : x.1.2 ∈ overCube P j
  · exact ((H₁ hx).trans (congrArg (fun w => (c.framing.framing a).map (θ (φ j)) (w, x.2)) e)).trans
      ((H₂ hx).trans ((c.framing.framing a).reindexMap_of_mem θ (j := φ j)
        (x := (unzipPoint φ j x.1, x.2)) (unzipMap_mem φ j hx))).symm
  · exact ((c.framing.framing a).reindexMap_of_notMem (θ.comp φ) hx).trans
      (((c.framing.framing a).reindex θ).reindexMap_of_notMem φ hx).symm

end SolidChain

/-- The simplicial set of the chains of `a` isomorphisms of families over simplices of solidly
framed constructible bundles over the `n`-simplex. -/
def solidChains (a n : ℕ) : SSet.{0} where
  obj L := SolidChain (simplex L.unop.len) a n
  map α := TypeCat.ofHom fun c => c.pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)
  map_id L := by
    ext c : 3
    exact c.pull_congr (simplexMap_id _) _ (ParameterSpace.contDiff_vec_retract _)
  map_comp α β := by
    ext c : 3
    exact c.pull_congr (simplexMap_comp α.unop.toOrderHom β.unop.toOrderHom) _
      ((isSmooth_simplexMap _).comp (isSmooth_simplexMap _))

end WalledBundle

open WalledBundle

/-- The solidly framed constructible bundles of manifolds with walls over the simplices (Ayala and
Francis, Definitions 2.11 and 2.33), as the nerves of simplicial groupoids: an `n`-simplex of an
`a`-simplex of a `p`-simplex is a chain of `a` isomorphisms of families over the `p`-simplex of
solidly framed constructible bundles over the `n`-simplex. -/
def solidBundles : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => solidChains A.unop.len N.unop.len
      map := fun β =>
        { app := fun _ => TypeCat.ofHom fun c => ⟨c.chain.select β.unop.toOrderHom,
            c.framing.select β.unop.toOrderHom, fun _ => c.hasConstructibleLinks _⟩
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom (SolidChain.reindex θ.unop.toOrderHom)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact SolidChain.reindex_id c
  map_comp θ φ := by
    ext A L c : 5
    exact SolidChain.reindex_comp θ.unop.toOrderHom c φ.unop.toOrderHom

/-- The map that forgets the solid framings. -/
def forgetSolid : solidBundles ⟶ walledBundles where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun c => ⟨c.chain, c.hasConstructibleLinks⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end HigherFusion

end
