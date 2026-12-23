import Canon.Lemmas.Links2.Graph.GraphMap
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Sums of oriented edges

Sums `∑ₑ c(e) e` of oriented edges of a graph, the reversal of their edges, the ends of their edges,
and their images under a map of graphs.

## Main definitions

* `Published2.GraphHomology.pathSum R p`: the sum of the oriented edges of a list.
* `Published2.GraphHomology.mapSum R f`: the linear map that sends an oriented edge `e` to the sum
  of the edges of the path `f(e)`.

## Main results

* `Published2.GraphHomology.mapSum_apply_reverse`: if a sum changes its sign when its edges are
  reversed, then so does its image.
* `Published2.GraphHomology.mapDomain_target_mapSum`: for such a sum, the ends of the edges of the
  image are the images of the ends.
-/

open Finsupp Published2.Graph

namespace Published2.GraphHomology

variable {V L W K : Type*} {R : Type*} [CommRing R] {Γ : LinkGraph V L} {Δ : LinkGraph W K}

/-- The sum of the oriented edges in the list `p`, each taken as often as it occurs. -/
noncomputable def pathSum (R : Type*) [CommRing R] (p : List L) : L →₀ R :=
  (p.map fun e => single e 1).sum

@[simp]
theorem pathSum_nil : pathSum R ([] : List L) = 0 :=
  rfl

@[simp]
theorem pathSum_cons (e : L) (p : List L) : pathSum R (e :: p) = single e 1 + pathSum R p := by
  simp [pathSum]

@[simp]
theorem pathSum_append (p q : List L) : pathSum R (p ++ q) = pathSum R p + pathSum R q := by
  simp [pathSum]

/-- The coefficient of an edge in the sum of a path is the number of times that the path runs over
it. -/
theorem pathSum_apply [DecidableEq L] (p : List L) (e : L) : pathSum R p e = p.count e := by
  induction p with
  | nil => simp
  | cons d p ih =>
    rw [pathSum_cons, Finsupp.add_apply, ih, single_apply, List.count_cons]
    by_cases h : d = e <;> simp [h, add_comm]

/-- Reversing the edges of a sum reads its coefficients at the reversed edges. -/
theorem mapDomain_reverse_apply (c : L →₀ R) (e : L) :
    mapDomain Γ.reverse c e = c (Γ.reverse e) := by
  conv_lhs => rw [← Γ.reverse_reverse e]
  exact mapDomain_apply (Function.LeftInverse.injective Γ.reverse_reverse) c _

/-- Reversing the edges of the sum of a path gives the sum of the inverse path. -/
theorem mapDomain_reverse_pathSum (p : List L) :
    mapDomain Γ.reverse (pathSum R p) = pathSum R (inverse Γ p) := by
  induction p with
  | nil => simp [inverse]
  | cons e p ih =>
    rw [inverse_cons, pathSum_append, pathSum_cons, mapDomain_add, ih, mapDomain_single]
    simp [add_comm]

/-- Along an edge path the sum of the ends of the edges and the first vertex are the sum of the
starts of the edges and the last vertex. -/
theorem mapDomain_target_pathSum {x y : V} {p : List L} (h : IsEdgePath Γ x p y) :
    mapDomain Γ.target (pathSum R p) + single x 1 =
      mapDomain Γ.source (pathSum R p) + single y 1 := by
  induction p generalizing x with
  | nil => rw [show x = y from h]; simp
  | cons e p ih =>
    rw [pathSum_cons, mapDomain_add, mapDomain_add, mapDomain_single, mapDomain_single, h.1,
      add_assoc (single x 1), ← ih h.2]
    abel

/-- The ends of the edges of the inverse path are the starts of the edges of the path. -/
theorem mapDomain_target_pathSum_inverse (p : List L) :
    mapDomain Γ.target (pathSum R (inverse Γ p)) = mapDomain Γ.source (pathSum R p) := by
  rw [← mapDomain_reverse_pathSum, ← mapDomain_comp]
  rfl

/-- The linear map that sends an oriented edge `e` to the sum of the edges of the path `f(e)`. -/
noncomputable def mapSum (R : Type*) [CommRing R] (f : GraphMap Γ Δ) : (L →₀ R) →ₗ[R] K →₀ R :=
  linearCombination R fun e => pathSum R (f.onEdge e)

@[simp]
theorem mapSum_single (f : GraphMap Γ Δ) (e : L) (r : R) :
    mapSum R f (single e r) = r • pathSum R (f.onEdge e) :=
  linearCombination_single ..

/-- The image of the sum of a path is the sum of the image of the path. -/
theorem mapSum_pathSum (f : GraphMap Γ Δ) (p : List L) :
    mapSum R f (pathSum R p) = pathSum R (f.mapPath p) := by
  induction p with
  | nil => simp [GraphMap.mapPath_nil]
  | cons e p ih => rw [pathSum_cons, map_add, ih, GraphMap.mapPath_cons]; simp

/-- The map on sums is compatible with the reversal of the edges. -/
theorem mapSum_mapDomain_reverse (f : GraphMap Γ Δ) (c : L →₀ R) :
    mapSum R f (mapDomain Γ.reverse c) = mapDomain Δ.reverse (mapSum R f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [mapDomain_add, map_add, map_add, mapDomain_add, hc, hd]
  | single e r =>
    rw [mapDomain_single, mapSum_single, mapSum_single, f.onEdge_reverse, mapDomain_smul,
      mapDomain_reverse_pathSum]

/-- If a sum changes its sign when its edges are reversed, then so does its image. -/
theorem mapSum_apply_reverse (f : GraphMap Γ Δ) {c : L →₀ R} (hc : ∀ e, c (Γ.reverse e) = -c e)
    (k : K) : mapSum R f c (Δ.reverse k) = -mapSum R f c k := by
  have h : mapDomain Γ.reverse c = -c := by
    ext e
    rw [mapDomain_reverse_apply, hc, Finsupp.neg_apply]
  rw [← mapDomain_reverse_apply, ← mapSum_mapDomain_reverse, h, map_neg, Finsupp.neg_apply]

/-- If a sum changes its sign when its edges are reversed, then the ends of the edges of its image
are the images of the ends of its edges. -/
theorem mapDomain_target_mapSum (f : GraphMap Γ Δ) {c : L →₀ R}
    (hc : ∀ e, c (Γ.reverse e) = -c e) :
    mapDomain Δ.target (mapSum R f c) = mapDomain f.onVertex (mapDomain Γ.target c) := by
  set D : L → W →₀ R := fun e =>
    mapDomain Δ.target (pathSum R (f.onEdge e)) - single (f.onVertex (Γ.target e)) 1 with hD
  have hDr : ∀ e, D (Γ.reverse e) = D e := fun e => by
    have h := mapDomain_target_pathSum (R := R) (f.isEdgePath_onEdge e)
    rw [hD]
    change _ - single (f.onVertex (Γ.source e)) 1 = _ - single (f.onVertex (Γ.target e)) 1
    rw [f.onEdge_reverse, mapDomain_target_pathSum_inverse, sub_eq_sub_iff_add_eq_add, ← h]
  have h0 : ∑ e ∈ c.support, c e • D e = 0 := by
    refine Finset.sum_involution (fun e _ => Γ.reverse e) (fun e _ => ?_) (fun e _ _ => Γ.reverse_ne e)
      (fun e he => ?_) fun e _ => Γ.reverse_reverse e
    · rw [hDr, hc, neg_smul, add_neg_cancel]
    · rw [mem_support_iff, hc, neg_ne_zero]
      exact mem_support_iff.1 he
  rw [← mapDomain_comp, ← sub_eq_zero, ← h0]
  simp only [hD, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [mapSum, linearCombination_apply, Finsupp.sum, ← lmapDomain_apply _ R, map_sum]
    simp only [map_smul, lmapDomain_apply]
  · simp [mapDomain, Finsupp.sum]

section Formulas

/-! The same sums, given by functions on the oriented edges that are zero outside a finite set. -/

variable {c : L → R} (hc : c.support.Finite)

/-- The values of a sum on the fibres of a map. -/
theorem finsum_fiber (g : L → V) (x : V) :
    ∑ᶠ (e) (_ : g e = x), c e = mapDomain g (ofSupportFinite c hc) x := by
  classical
  have h : ∀ e, (∑ᶠ (_ : g e = x), c e) = if g e = x then c e else 0 := fun e => by
    by_cases h : g e = x <;> simp [h]
  rw [finsum_congr h, finsum_eq_sum_of_support_subset (s := hc.toFinset), mapDomain, Finsupp.sum,
    finsetSum_apply]
  · exact Finset.sum_congr rfl fun e _ => (single_apply).symm
  · intro e he
    by_contra h'
    exact he (by simp_all)

/-- The image of a sum under a map of graphs. -/
theorem finsum_mul_count [DecidableEq K] (f : GraphMap Γ Δ) (k : K) :
    ∑ᶠ e, c e * ((f.onEdge e).count k : R) = mapSum R f (ofSupportFinite c hc) k := by
  rw [mapSum, linearCombination_apply, Finsupp.sum, finsetSum_apply,
    finsum_eq_sum_of_support_subset (s := hc.toFinset)]
  · exact Finset.sum_congr rfl fun e _ => by
      rw [Finsupp.smul_apply, pathSum_apply, smul_eq_mul]
      rfl
  · intro e he
    by_contra h'
    exact he (by simp_all)

theorem ofSupportFinite_add {d : L → R} (hc : c.support.Finite) (hd : d.support.Finite)
    (h : (c + d).support.Finite) :
    ofSupportFinite (c + d) h = ofSupportFinite c hc + ofSupportFinite d hd :=
  Finsupp.ext fun _ => rfl

theorem ofSupportFinite_smul (r : R) (hc : c.support.Finite) (h : (r • c).support.Finite) :
    ofSupportFinite (r • c) h = r • ofSupportFinite c hc :=
  Finsupp.ext fun _ => rfl

/-- The ends of the edges of a sum of two sums. -/
theorem finsum_target_add {d : L → R} (hc : c.support.Finite) (hd : d.support.Finite) (x : V) :
    ∑ᶠ (e) (_ : Γ.target e = x), (c + d) e =
      ∑ᶠ (e) (_ : Γ.target e = x), c e + ∑ᶠ (e) (_ : Γ.target e = x), d e := by
  have h : (c + d).support.Finite := (hc.union hd).subset (Function.support_add c d)
  rw [finsum_fiber hc, finsum_fiber hd, finsum_fiber h, ofSupportFinite_add hc hd h,
    mapDomain_add, Finsupp.add_apply]

/-- The ends of the edges of a multiple of a sum. -/
theorem finsum_target_smul (hc : c.support.Finite) (r : R) (x : V) :
    ∑ᶠ (e) (_ : Γ.target e = x), (r • c) e = r • ∑ᶠ (e) (_ : Γ.target e = x), c e := by
  have h : (r • c).support.Finite := hc.subset (Function.support_const_smul_subset r c)
  rw [finsum_fiber hc, finsum_fiber h, ofSupportFinite_smul r hc h, mapDomain_smul,
    Finsupp.smul_apply]

/-- A path runs over finitely many edges. -/
theorem finite_support_count_sub_count [DecidableEq L] (p : List L) :
    (fun e => (p.count e : R) - p.count (Γ.reverse e)).support.Finite := by
  refine (p.finite_toSet.union (p.finite_toSet.preimage
    (Function.LeftInverse.injective Γ.reverse_reverse).injOn)).subset fun e he => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or] at h
  exact he (by simp [List.count_eq_zero_of_not_mem h.1, List.count_eq_zero_of_not_mem h.2])

end Formulas

end Published2.GraphHomology
