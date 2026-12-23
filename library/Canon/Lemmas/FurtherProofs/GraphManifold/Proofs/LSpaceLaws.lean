/-
The laws of the recursion for closed graph manifolds that are no L-spaces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.LeafGluing
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.SmallLSpace

/-!
# The lack of an L-space as a Floer property

Closed graph manifolds that are no L-spaces satisfy the laws of the recursion over the trees of
pieces.

## Main results

* `GraphManifold.exists_mem_closure_of_noLSpace`: slopes of the two sides of a torus fit together.
* `GraphManifold.isFloerProperty_noLSpace`: the laws.
-/

open Set
open scoped OnePoint

namespace FurtherProofs.GraphManifold

open Words

/-- If a pair of pants times the circle with two solid tori is glued to a tree of pieces and the
closed manifolds are no L-spaces, then slopes of the two sides fit together. -/
theorem exists_mem_closure_of_noLSpace {s : Code} {A B C : Gluing}
    (ht : (Code.node B .solid C .solid).IsReduced)
    (hN : (⟨s, A, .node B .solid C .solid⟩ : ClosedCode).NoLSpace) :
    ∃ x ∈ closure (fillingSlopes ClosedCode.NoLSpace s),
      A.toGL • x ∈ closure (fillingSlopes ClosedCode.NoLSpace (.node B .solid C .solid)) := by
  obtain ⟨g, g', W, W', G, h, h', h1, hgood, hS, hT⟩ := exists_hasCurves_leaf_gluing s A ht
  obtain ⟨u, hu, hu'⟩ := W.exists_isLine
  obtain ⟨v, hv, hv'⟩ := W'.exists_isLine
  by_contra hno
  have hd : Disjoint (closure (mixedSlopes ray (reflect '' W.lines)))
      (closure (mixedSlopes ray W'.lines)) := by
    rw [hS, hT, closure_image_smul, closure_image_smul, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact hno ⟨x, hx, smul_left_cancel G.toGL (hxy.trans (mul_smul _ _ _)) ▸ hy⟩
  refine h1.1 hN ?_
  by_cases hSb : ∃ w, IsBundle Words.IsStraight Words.IsTurning w (reflect '' W.lines)
  · obtain ⟨w, hw⟩ := hSb
    exact (isGeometry.exists_isOneWay_iff_of_isBundle hw).2 fun h0 => disjoint_left.1 hd
      (subset_closure (isGeometry.mixedSlopes_of_isBundle hw ▸ rfl)) (subset_closure h0)
  by_cases hTb : ∃ w, IsBundle Words.IsStraight Words.IsTurning w W'.lines
  · obtain ⟨w, hw⟩ := hTb
    obtain ⟨ε, hε⟩ := (isGeometry.exists_isOneWay_iff_of_isBundle hw).2 fun h0 =>
      disjoint_left.1 hd (subset_closure h0)
        (subset_closure (isGeometry.mixedSlopes_of_isBundle hw ▸ rfl))
    exact ⟨_, hε.symm isGeometry⟩
  refine (exists_isOneWay_iff_disjoint (W.finite_lines.image _) W'.finite_lines (u := ![-u 1, -u 0])
    (by simpa using hu.symm.neg_neg) hv ?_ hv' hgood (not_exists.1 hSb) (not_exists.1 hTb)).2 hd
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨k, hk⟩ := hu' a ha
  exact ⟨k, by simpa using hk.reflect⟩

/-- **The laws of the Floer side**: what is known about closed graph manifolds that are no
L-spaces. -/
theorem isFloerProperty_noLSpace : IsFloerProperty ClosedCode.NoLSpace Code.IsThin where
  symm := ClosedCode.NoLSpace.symm
  rotate := ClosedCode.NoLSpace.rotate
  swap := ClosedCode.NoLSpace.swap
  exchange := ClosedCode.NoLSpace.exchange
  lens := noLSpace_solid_iff
  small hA hB hC := noLSpace_small_iff (fun _ _ _ _ => Code.fillingSlopes_interval _)
    (fun {_ _ _ G} _ _ ht h => by
      obtain ⟨x, hx, hx'⟩ := exists_mem_closure_of_noLSpace ht h.symm
      exact ⟨_, hx', by rwa [← G.symm.symm_smul_smul x, G.symm_symm] at hx⟩)
    (fun h => by simp [h] at hA) (fun h => by simp [h] at hB) hC
  longitude_mem _ _ := Code.longitude_mem_fillingSlopes _
  eq_singleton _ _ _ := eq_singleton_of_notMem_closure fun _ _ => Code.fillingSlopes_interval _
  glue _ _ hs ht ht' := noLSpace_leaf_iff hs ht ht'
  thin _ _ hs ht := noLSpace_leaf_iff_of_isThin hs ht
  fillingSlopes_thin {s} _ _ h := by
    obtain ⟨⟨x, hx⟩, -⟩ := h
    have h1 : s.longitude = x := mem_singleton_iff.1 (hx ▸ s.longitude_mem_fillingSlopes)
    rw [hx, h1]

end FurtherProofs.GraphManifold
