/-
Unknotted spheres in three-space, with and without a bound for the number of affine pieces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Standard
import Canon.Published2.Polyhedra.UnknottedSphere

/-!
# Unknotted spheres and numbers of pieces

A homeomorphism of a finite-dimensional space that moves only a bounded set is piecewise linear
exactly when it agrees at every point with one of finitely many affine maps.  The spheres in
three-space that such a homeomorphism carries onto the boundary of a tetrahedron are therefore the
unknotted piecewise-linear ones.

## Main results

* `Published2.Links.PiecewiseLinear.isPL_iff_exists_hasPieces`
* `Published2.Links.PiecewiseLinear.isUnknottedSphere_iff_exists_isStandardSphere`
-/

open Set PLBlob LowDimensionalTopology.Tower

namespace Published2.Links.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homeomorphism that moves only a bounded set is piecewise linear exactly when it has finitely
many affine pieces. -/
theorem isPL_iff_exists_hasPieces [FiniteDimensional ℝ E] (h : E ≃ₜ E)
    (hb : Bornology.IsBounded {x | h x ≠ x}) :
    IsPL (fun x : (univ : Set E) => (⟨h x, mem_univ _⟩ : (univ : Set E))) ↔
      ∃ K, HasPieces K h := by
  classical
  rw [isPL_iff]
  constructor
  · rintro ⟨-, hs⟩
    choose u hu A hA using hs
    obtain ⟨s, hc⟩ := hb.isCompact_closure.elim_nhds_subcover'
      (fun x _ => Subtype.val '' u ⟨x, mem_univ x⟩)
      fun x _ => (Homeomorph.Set.univ E).isOpenMap.image_mem_nhds (hu ⟨x, mem_univ x⟩)
    let B : Finset (E →ᵃ[ℝ] E) := insert (AffineMap.id ℝ E) (s.biUnion fun x => A ⟨x, mem_univ _⟩)
    refine ⟨B.card, fun i => (B.equivFin.symm i).1, fun x _ => ?_⟩
    suffices ∃ a ∈ B, h x = a x by
      obtain ⟨a, ha, hx⟩ := this
      exact ⟨B.equivFin ⟨a, ha⟩, by simpa using hx⟩
    by_cases hx : h x = x
    · exact ⟨_, Finset.mem_insert_self _ _, hx⟩
    · obtain ⟨y, hy, z, hz, rfl⟩ := mem_iUnion₂.1 (hc (subset_closure hx))
      obtain ⟨a, ha, hxa⟩ := hA _ z hz
      exact ⟨a, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨y, hy, ha⟩), hxa⟩
  · rintro ⟨K, A, hA⟩
    refine ⟨by fun_prop, fun x => ⟨univ, Filter.univ_mem, Finset.univ.image A, fun y _ => ?_⟩⟩
    obtain ⟨i, hi⟩ := hA y (mem_univ _)
    exact ⟨A i, Finset.mem_image_of_mem A (Finset.mem_univ i), hi⟩

/-- The boundary of a simplex that spans the space. -/
theorem frontier_convexHull_range {n : ℕ} (t : Affine.Simplex ℝ E (n + 1))
    (ht : affineSpan ℝ (range t.points) = ⊤) :
    frontier (convexHull ℝ (range t.points)) = t.closedInterior \ t.interior := by
  let b : AffineBasis (Fin (n + 2)) ℝ E := ⟨t.points, t.independent, ht⟩
  have hi : interior (convexHull ℝ (range t.points)) = t.interior := by
    refine b.interior_convexHull.trans (Set.ext fun x => ?_)
    have hx : x ∈ t.interior ↔ ∀ i, b.coord i x ∈ Ioo 0 1 := by
      rw [← t.affineCombination_mem_interior_iff (b.sum_coord_apply_eq_one x)]
      exact iff_of_eq (congrArg (· ∈ t.interior) (b.affineCombination_coord_eq_self x).symm)
    refine ⟨fun h => hx.2 fun i => ⟨h i, ?_⟩, fun h i => (hx.1 h i).1⟩
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← b.sum_coord_apply_eq_one x]
    exact Finset.single_lt_sum hj (Finset.mem_univ _) (Finset.mem_univ _) (h j)
      fun k _ _ => (h k).le
  rw [t.convexHull_eq_closedInterior] at hi ⊢
  rw [t.isClosed_closedInterior.frontier_eq, hi]

/-- **Unknotted spheres in three-space.**  A set is an unknotted sphere exactly when it is a
standard sphere for some number of pieces. -/
theorem isUnknottedSphere_iff_exists_isStandardSphere {S : Set Space3} :
    Polyhedra.IsUnknottedSphere 2 S ↔ ∃ K, IsStandardSphere K S := by
  constructor
  · rintro ⟨h, t, hc, hS⟩
    let k : Space3 ≃ₜ Space3 := (Homeomorph.Set.univ Space3).symm.trans
      (h.toHomeomorph.trans (Homeomorph.Set.univ Space3))
    have hk : ∀ x, k x = (h ⟨x, mem_univ x⟩).1 := fun _ => rfl
    have ht : affineSpan ℝ (range t.points) = ⊤ :=
      t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)
    have hb : Bornology.IsBounded {x | k x ≠ x} := by
      refine (hc.isCompact.image continuous_subtype_val).isBounded.subset fun x hx => ?_
      exact ⟨⟨x, mem_univ x⟩, subset_closure (sub_ne_zero.2 hx), rfl⟩
    obtain ⟨K, hK⟩ := (isPL_iff_exists_hasPieces k hb).1 h.isPL
    refine ⟨K, k, ⟨t.points, t.independent, ht⟩, hK, hb, ?_⟩
    rw [← frontier_convexHull_range t ht] at hS
    ext x
    refine ⟨?_, fun hx => ⟨k.symm x, (hS ⟨k.symm x, mem_univ _⟩).2 ?_, k.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hS ⟨y, mem_univ y⟩).1 hy
    · rwa [← hk, k.apply_symm_apply]
  · rintro ⟨K, k, b, hK, hb, hS⟩
    let t : Affine.Simplex ℝ Space3 3 := ⟨b, b.ind⟩
    have hb' : Bornology.IsBounded {x | k.symm x ≠ x} := hb.subset fun x hx h => hx (by
      rw [k.symm_apply_eq, h])
    refine ⟨⟨(Homeomorph.Set.univ Space3).trans (k.trans (Homeomorph.Set.univ Space3).symm),
      (isPL_iff_exists_hasPieces k hb).2 ⟨K, hK⟩,
      (isPL_iff_exists_hasPieces k.symm hb').2 ⟨K, hK.symm⟩⟩, t, ?_, fun x => ?_⟩
    · refine HasCompactSupport.intro'
        ((Homeomorph.Set.univ Space3).isCompact_preimage.2 hb.isCompact_closure)
        (isClosed_closure.preimage continuous_subtype_val) fun x hx => ?_
      by_contra h
      exact hx (subset_closure (sub_ne_zero.1 h))
    · rw [← frontier_convexHull_range t b.tot]
      change x.1 ∈ S ↔ k x.1 ∈ _
      rw [← hS, k.injective.mem_set_image]

end Published2.Links.PiecewiseLinear
