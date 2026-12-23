/-
The Y-graph filtration of the module of homology spheres: that of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight
import Canon.HomologySphere.FiniteType

/-!
# The Y-graph filtration in the two forms

The free module on the integral homology 3-spheres is filtered by the alternating sums of surgeries
on families of disjoint Y-graphs.  In the proofs, `Canon.yGraphFiltration`, a Y-graph is an
embedding of an open handlebody of genus three with a fixed link of six components in it.  In the
official `HomologySphere.yGraphFiltration` it is a graph clasper with one node and three leaves.

## Main results

* `Published2.Links.HomologySphere.map_yGraphFiltration_eq`: the filtrations agree.
-/

noncomputable section

namespace Published2.Links.HomologySphere

/-- **The Y-graph filtrations agree**, over every ring and in every degree: the bijection
`Manifold3.HomologySphereClass.otherEquiv` of the classes of oriented integral homology 3-spheres,
which sends a class to that of the same manifold, carries the official filtration onto that of the
proofs. -/
theorem map_yGraphFiltration_eq (R : Type) [CommRing R] (d : ℕ) :
    (HomologySphere.yGraphFiltration R d).map
        (Finsupp.domLCongr (R := R) (M := R) Manifold3.HomologySphereClass.otherEquiv).toLinearMap =
      Canon.yGraphFiltration R d := by
  rw [← Clasper.map_yFiltration_eq]
  congr 1
  exact LinearMap.ext fun x => Finsupp.equivMapDomain_eq_mapDomain _ x

/-- An element of the free module lies in a term of the official Y-graph filtration exactly when the
corresponding element lies in the same term of the filtration of the proofs. -/
theorem mem_yGraphFiltration_iff (R : Type) [CommRing R] (d : ℕ)
    (x : Manifold3.HomologySphereClass →₀ R) :
    x.equivMapDomain Manifold3.HomologySphereClass.otherEquiv ∈ Canon.yGraphFiltration R d ↔
      x ∈ HomologySphere.yGraphFiltration R d := by
  rw [← map_yGraphFiltration_eq]
  exact (Finsupp.domLCongr (R := R) (M := R)
    Manifold3.HomologySphereClass.otherEquiv).injective.mem_set_image

end Published2.Links.HomologySphere
