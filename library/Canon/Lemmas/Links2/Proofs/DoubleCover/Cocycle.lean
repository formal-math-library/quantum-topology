/-
Mod 2 cocycles on complexes in a vector space, and the double coverings that they determine.
-/
import Canon.Lemmas.Checks.GluedSimplices
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover
import Canon.Published2.SimplicialCocycle

/-!
# Double coverings of complexes in a vector space

The proofs give a mod 2 cocycle on a complex `K` in a vector space by a function of two points, and
construct the double covering as a complex in a larger vector space.  The abstract complex of the
vertices and simplices of `K` has official 1-cocycles with values in the group of order two.  They
are the cocycles of the proofs, and their covering complexes have the simplices of the double
coverings.

## Main definitions and results

* `Published2.Links.DoubleCover.ofEdgeCocycle`: the official cocycle of one of the proofs.
* `Published2.Links.DoubleCover.isEdgeCocycle_iff`: the cocycles agree.
* `Published2.Links.DoubleCover.isPlacement_complex`: the coverings agree.
-/

open Geometry Multiplicative
open scoped Classical

noncomputable section

namespace Published2.Links.DoubleCover

open Canon (IsEdgeCocycle)
open Canon.DoubleCover (complex liftVertex liftFace liftVertex_inj)
open Checks.GluedSimplices (ofGeometric IsPlacement)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {c : E → E → ZMod 2}

/-- A set of vertices is a simplex of the abstract complex when it is one in the vector space. -/
theorem mem_ofGeometric {s : Finset K.vertices} :
    s ∈ ofGeometric K ↔ s.image Subtype.val ∈ K.faces := by
  change s.map _ ∈ K.faces ↔ _
  rw [Finset.map_eq_image]
  rfl

/-- The official cocycle with the values of a cocycle of the proofs on the edges. -/
def ofEdgeCocycle (hc : IsEdgeCocycle K c) :
    SimplicialCocycle (ofGeometric K) (Multiplicative (ZMod 2)) where
  toFun x y := if {x, y} ∈ ofGeometric K then ofAdd (c x y) else 1
  map_self x := by
    split_ifs with h
    · rw [hc.self_eq_zero (mem_ofGeometric.1 h) (by simp), ofAdd_zero]
    · rfl
  map_swap x y := by
    rw [Finset.pair_comm y x]
    split_ifs with h
    · rw [← ofAdd_neg, ofAdd.apply_eq_iff_eq, eq_neg_iff_add_eq_zero,
        hc _ (mem_ofGeometric.1 h) y (by simp) x (by simp) y (by simp),
        hc.self_eq_zero (mem_ofGeometric.1 h) (by simp)]
    · exact inv_one.symm
  map_of_notMem x y h := if_neg h
  isFlat x y z h := by
    have hsub {u v : K.vertices} (hu : u ∈ ({x, y, z} : Finset K.vertices))
        (hv : v ∈ ({x, y, z} : Finset K.vertices)) : {u, v} ∈ ofGeometric K :=
      ((ofGeometric K).isRelLowerSet_faces h).2
        (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty _ _)
    have hmem := mem_ofGeometric.1 h
    change ite _ _ _ * ite _ _ _ * ite _ _ _ = _
    rw [if_pos (hsub (by simp) (by simp)), if_pos (hsub (by simp) (by simp)),
      if_pos (hsub (by simp) (by simp)), ← ofAdd_add, ← ofAdd_add,
      hc _ hmem x (by simp) y (by simp) z (by simp), hc _ hmem x (by simp) z (by simp) x (by simp),
      hc.self_eq_zero hmem (by simp), ofAdd_zero]

/-- The official cocycle has the given values on the edges. -/
theorem ofEdgeCocycle_apply (hc : IsEdgeCocycle K c) {x y : K.vertices}
    (h : {x, y} ∈ ofGeometric K) : ofEdgeCocycle hc x y = ofAdd (c x y) :=
  if_pos h

/-- **The cocycles agree**, for every complex `K` in a vector space: a function `c` of two points is
a cocycle in the sense of `Canon.IsEdgeCocycle` exactly when it agrees on the edges and at the
vertices of `K` with an official 1-cocycle with values in the group of order two, and then with only
one. -/
theorem isEdgeCocycle_iff : IsEdgeCocycle K c ↔
    ∃! g : SimplicialCocycle (ofGeometric K) (Multiplicative (ZMod 2)),
      ∀ x y, {x, y} ∈ ofGeometric K → g x y = ofAdd (c x y) := by
  refine ⟨fun hc => ⟨ofEdgeCocycle hc, fun x y h => ofEdgeCocycle_apply hc h, fun g hg =>
    SimplicialCocycle.ext (funext fun x => funext fun y => ?_)⟩, ?_⟩
  · by_cases h : {x, y} ∈ ofGeometric K
    · exact (hg x y h).trans (ofEdgeCocycle_apply hc h).symm
    · exact (g.map_of_notMem x y h).trans ((ofEdgeCocycle hc).map_of_notMem x y h).symm
  · rintro ⟨g, hg, -⟩ s hs x hx y hy z hz
    have hv {u : E} (hu : u ∈ s) : u ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.2 hu) (Finset.singleton_nonempty u)
    have hsub {u : Finset K.vertices} (hu : u.Nonempty) (h : ∀ v ∈ u, v.1 ∈ s) :
        u ∈ ofGeometric K :=
      mem_ofGeometric.2 (K.down_closed hs (Finset.image_subset_iff.2 h) (hu.image _))
    have h3 := g.isFlat ⟨x, hv hx⟩ ⟨y, hv hy⟩ ⟨z, hv hz⟩ (hsub (by simp) (by simp [hx, hy, hz]))
    change g _ _ * g _ _ * g _ _ = 1 at h3
    rw [g.map_swap ⟨x, hv hx⟩, mul_inv_eq_one, hg _ _ (hsub (by simp) (by simp [hx, hy])),
      hg _ _ (hsub (by simp) (by simp [hy, hz])), hg _ _ (hsub (by simp) (by simp [hx, hz])),
      ← ofAdd_add] at h3
    exact ofAdd.injective h3

/-- **The coverings agree**, for every complex in a vector space and every mod 2 cocycle on it: the
double covering of the proofs is the official covering complex of the cocycle, with the vertex
`(i, v)` placed at the vertex over `v` in the sheet `i`. -/
theorem isPlacement_complex (hc : IsEdgeCocycle K c) {V : Finset E} (hV : ∀ s ∈ K.faces, s ⊆ V) :
    IsPlacement (ofEdgeCocycle hc).cover (complex V hc hV)
      fun x => liftVertex V x.2 (toAdd x.1) := by
  have hvert (v : K.vertices) : (v : E) ∈ V := hV _ v.2 (Finset.mem_singleton_self _)
  refine ⟨fun x y h => ?_, fun t => ⟨?_, ?_⟩⟩
  · obtain ⟨h2, h1⟩ := liftVertex_inj (hvert x.2) h
    exact Prod.ext (toAdd.injective h1) (Subtype.ext h2)
  · rintro ⟨s, hs, v, hv, i, rfl⟩
    have hs' : ∀ u ∈ s, u ∈ K.vertices := fun u hu =>
      K.down_closed hs (Finset.singleton_subset_iff.2 hu) (Finset.singleton_nonempty u)
    have hpair {x y : K.vertices} (hx : x.1 ∈ s) (hy : y.1 ∈ s) : {x, y} ∈ ofGeometric K :=
      mem_ofGeometric.2 (K.down_closed hs (by simp [Finset.insert_subset_iff, hx, hy])
        (by simp))
    refine ⟨s.attach.image fun u : s => (ofAdd (i + c v u), ⟨u, hs' u u.2⟩), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ofGeometric, Finset.image_image, Finset.image_image]
      change s.attach.image Subtype.val ∈ K.faces
      rwa [Finset.attach_image_val]
    · simp only [Finset.forall_mem_image, Finset.mem_attach, true_imp_iff]
      intro a b
      rw [ofEdgeCocycle_apply hc (hpair a.2 b.2), ← ofAdd_add, add_assoc,
        hc s hs v hv a a.2 b b.2]
    · rw [liftFace, Finset.coe_image, Finset.coe_image, ← Set.image_comp]
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩
      · rintro ⟨u, -, rfl⟩
        exact ⟨u, u.2, rfl⟩
  · rintro ⟨S, ⟨hS, hrel⟩, hSt⟩
    obtain ⟨x, hx⟩ : S.Nonempty :=
      Finset.image_nonempty.1 ((ofGeometric K).isRelLowerSet_faces hS).1
    have hsub (y) (hy : y ∈ S) : {x.2, y.2} ∈ ofGeometric K :=
      ((ofGeometric K).isRelLowerSet_faces hS).2 (by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy⟩)
        (Finset.insert_nonempty _ _)
    refine ⟨_, mem_ofGeometric.1 hS, x.2,
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx), toAdd x.1,
      Finset.coe_injective (hSt.trans ?_)⟩
    rw [liftFace, Finset.image_image, Finset.image_image, Finset.coe_image]
    refine Set.image_congr fun y hy => ?_
    have h := hrel x hx y hy
    rw [ofEdgeCocycle_apply hc (hsub y hy)] at h
    rw [h]
    rfl

end Published2.Links.DoubleCover
