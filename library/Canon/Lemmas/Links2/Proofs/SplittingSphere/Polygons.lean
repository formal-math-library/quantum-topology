/-
Links of polygons: sublinks, and components separated by a sphere.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Split.Classes
import Canon.Published2.SplittingSphere
import Mathlib.Geometry.Polygon.Basic

/-!
# Sublinks of polygons, and spheres between them

A link of closed polygons with the same number of vertices is given in the proofs by all its
vertices.  Its sublinks are the families of polygons of Mathlib with indices in a set, in increasing
order, and two components are apart in the sense of the proofs exactly when a sphere separates them
in the official sense.

## Main results

* `Published2.Links.SplittingSphere.subPolygons_eq`: sublinks.
* `Published2.Links.SplittingSphere.isApart_iff`: components on different sides of a sphere.
-/

open Set Topology LowDimensionalTopology.Tower Reidemeister

noncomputable section

namespace Published2.Links.SplittingSphere

variable {k m : ℕ} (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3))

/-- The polygons with the given vertices. -/
def polygons (i : Fin k) : Polygon (EuclideanSpace ℝ (Fin 3)) m :=
  ⟨fun t => v (i, (t : ℕ))⟩

/-- **Sublinks.**  The polygons of the sublink with the indices in `S` are those of the link, taken
in the increasing order of Mathlib; so the sublink consists of the curves with an index in `S`. -/
theorem subPolygons_eq (S : Finset (Fin k)) :
    polygons (subPolygons v S) = polygons v ∘ S.orderEmbOfFin rfl ∧
      ⋃ a, range (polyCurve (subPolygons v S) a) = ⋃ i ∈ S, range (polyCurve v i) := by
  refine ⟨rfl, ?_⟩
  rw [← Finset.set_biUnion_coe, ← S.range_orderEmbOfFin rfl, biUnion_range]
  rfl

/-- In an open subset of space two points are joined by a path exactly when they lie in one
connected component. -/
private theorem joinedIn_iff {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsOpen F)
    {a b : EuclideanSpace ℝ (Fin 3)} (ha : a ∈ F) :
    JoinedIn F a b ↔ b ∈ connectedComponentIn F a := by
  constructor
  · intro h
    have hc := (isPathConnected_pathComponentIn ha).isConnected.isPreconnected
    exact hc.subset_connectedComponentIn (mem_pathComponentIn_self ha) pathComponentIn_subset h
  · intro h
    have hc : IsConnected (connectedComponentIn F a) := isConnected_connectedComponentIn_iff.2 ha
    exact ((hF.connectedComponentIn.isConnected_iff_isPathConnected.1 hc).joinedIn a
      (mem_connectedComponentIn ha) b h).mono (connectedComponentIn_subset F a)

/-- **Components on different sides of a sphere.**  Two components of a link of polygons are apart
exactly when a 2-sphere in the complement of the link separates them. -/
theorem isApart_iff {i j : Fin k} :
    IsApart v i j ↔ Published2.SplittingSphere.AreSeparated (⋃ l, range (polyCurve v l))
      (range (polyCurve v i)) (range (polyCurve v j)) := by
  refine exists_congr fun c => and_congr_right fun hc => ?_
  have hS : IsOpen (range fun y => c (y, 0))ᶜ :=
    (isCompact_range (hc.continuous.comp (by fun_prop))).isClosed.isOpen_compl
  have hoff : (∀ l, ∀ x ∈ range (fun y => c (y, 0)), ∀ t, polyCurve v l t ≠ x) ↔
      Disjoint (range fun y => c (y, 0)) (⋃ l, range (polyCurve v l)) := by
    rw [disjoint_iUnion_right]
    exact forall_congr' fun l => ⟨fun h => disjoint_left.2 fun x hx ⟨t, ht⟩ => h x hx t ht,
      fun h x hx t ht => disjoint_left.1 h hx ⟨t, ht⟩⟩
  rw [hoff]
  refine and_congr_right fun hd => ?_
  have hsub : ∀ l, range (polyCurve v l) ⊆ (range fun y => c (y, 0))ᶜ := fun l =>
    subset_compl_iff_disjoint_left.2 (disjoint_iUnion_right.1 hd l)
  have hcomp : ∀ l s, polyCurve v l s ∈
      connectedComponentIn (range fun y => c (y, 0))ᶜ (polyCurve v l 0) := fun l s =>
    (isPreconnected_range_polyCurve v l).subset_connectedComponentIn (mem_range_self 0) (hsub l)
      (mem_range_self s)
  constructor
  · rintro h _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    rw [joinedIn_iff hS (hsub i (mem_range_self s)), ← connectedComponentIn_eq (hcomp i s)] at hst
    refine h ?_
    rw [connectedComponentIn_eq hst, ← connectedComponentIn_eq (hcomp j t)]
    exact mem_connectedComponentIn (hsub j (mem_range_self 0))
  · intro h h'
    exact h _ (mem_range_self 0) _ (mem_range_self 0)
      ((joinedIn_iff hS (hsub i (mem_range_self 0))).2 h')

end Published2.Links.SplittingSphere
