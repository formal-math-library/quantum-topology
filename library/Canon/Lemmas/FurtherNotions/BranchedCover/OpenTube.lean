/-
Open tubes and flat charts of tame links in the 3-sphere.
-/
import Canon.Lemmas.BranchedCover.TameLink
import Canon.Lemmas.Topology.BranchedCover.TubeMeridian
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Open tubes of tame links

Let `K i` be finitely many disjoint tame knots of the 3-sphere, with union `L`.

## Main results

* `FurtherNotions.exists_openTube`: each knot is the core of an open copy of `S¹ × ℂ` that meets `L` in
  this core only.
* `FurtherNotions.exists_tameChart`: around each of its points `L` is the axis of an open copy of
  `ℂ × ℝ`.
-/

open Set Topology Metric

namespace FurtherNotions

variable {n : ℕ} {K : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Each component of a tame link is the core of an open copy of `S¹ × ℂ` that meets the link in
this core only. -/
theorem exists_openTube (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) (i : Fin n) :
    ∃ N : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding N ∧
      (∀ q, N q ∈ ⋃ i, K i ↔ q.2 = 0) ∧ (range fun z => N (z, 0)) = K i := by
  obtain ⟨ν, hν, hνK, -⟩ := ht i
  -- the other components stay away from the core
  set F := ⋃ j : {j // j ≠ i}, K j with hF
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun j =>
    Checks.CyclicCovers.isClosed_of_isTame (ht j)
  have hFK : ∀ q, (q.2 : ℂ) = 0 → ν q ∉ F := fun q hq h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd j.2) hj (hνK ▸ ⟨q, hq, rfl⟩)
  obtain ⟨r, hr, hr1, hrF⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ q, ‖(q.2 : ℂ)‖ < r → ν q ∉ F := by
    rcases (ν ⁻¹' F).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, le_rfl, fun q _ hq => (h ▸ hq : q ∈ (∅ : Set _))⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := (hFc.preimage hν.continuous).isCompact.exists_isMinOn h
        (f := fun q => ‖(q.2 : ℂ)‖) (by fun_prop)
      exact ⟨‖(q₀.2 : ℂ)‖, norm_pos_iff.2 fun h0 => hFK q₀ h0 hq₀,
        mem_closedBall_zero_iff.1 q₀.2.2, fun q hq hqF => (hmin hqF).not_gt hq⟩
  -- the disc of radius `r` is a plane
  set e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall 0 r
  have hes : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have het : e.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have he0 : ∀ w, e w = 0 ↔ w = 0 := fun w => by
    rw [← (e.isOpenEmbedding hes).injective.eq_iff (a := w),
      show e 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero _ _]
  have hb : ∀ w, ‖e w‖ < r := fun w =>
    mem_ball_zero_iff.1 (het ▸ e.map_source (hes ▸ mem_univ w))
  let g' : ℂ → closedBall (0 : ℂ) 1 := fun w =>
    ⟨e w, mem_closedBall_zero_iff.2 ((hb w).le.trans hr1)⟩
  have hg' : IsEmbedding g' := IsEmbedding.of_comp
    ((e.isOpenEmbedding hes).continuous.subtype_mk _) continuous_subtype_val
      (e.isOpenEmbedding hes).isEmbedding
  let g : Circle × ℂ → Circle × closedBall (0 : ℂ) 1 := Prod.map id g'
  have hg : IsEmbedding g := IsEmbedding.id.prodMap hg'
  have hgr : range g = {q | ‖(q.2 : ℂ)‖ < r} := by
    ext q
    refine ⟨?_, fun hq => ?_⟩
    · rintro ⟨q, rfl⟩
      exact hb q.2
    · exact ⟨(q.1, e.symm q.2), Prod.ext rfl
        (Subtype.ext (e.right_inv (het ▸ mem_ball_zero_iff.2 hq)))⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨ν ∘ g, ⟨hν.comp hg, ?_⟩, fun q => ⟨fun hq => ?_, fun hq => ?_⟩, ?_⟩
  · rw [range_comp, hgr]
    refine hν.isInducing.isOpen_image_of_subset_interior_range
      (isOpen_lt (by fun_prop) continuous_const) ((image_mono fun p hp => ?_).trans
        ((Knot.isOpen_image_openSolidTorus_of_chartedSpace
          hν.continuous hν.injective).subset_interior_iff.2 (image_subset_range _ _)))
    exact lt_of_lt_of_le (show ‖(p.2 : ℂ)‖ < r from hp) hr1
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    rcases eq_or_ne j i with rfl | hji
    · rw [← hνK] at hj
      obtain ⟨q', hq', h⟩ := hj
      rw [hν.injective h] at hq'
      exact (he0 _).1 hq'
    · exact absurd (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩) (hrF _ (hb q.2))
  · exact mem_iUnion.2 ⟨i, hνK ▸ ⟨_, (he0 _).2 hq, rfl⟩⟩
  · rw [← hνK]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (he0 0).2 rfl, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, congrArg ν (Prod.ext rfl (Subtype.ext (((he0 0).2 rfl).trans hq.symm)))⟩

/-- Around each of its points a tame link is the axis of an open copy of `ℂ × ℝ`. -/
theorem exists_tameChart (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ ⋃ i, K i) :
    ∃ c : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding c ∧
      (∀ q, c q ∈ ⋃ i, K i ↔ q.1 = 0) ∧ y ∈ range c := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨N, hN, hNL, hNK⟩ := exists_openTube hd ht i
  rw [← hNK] at hi
  obtain ⟨z, rfl⟩ := hi
  -- an open arc around `z`
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  let a : ℝ → Circle := fun r => Circle.exp (t + 2 * Real.arctan r)
  have ha : IsOpenEmbedding a := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun r s h => ?_)
      (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp (isOpenMap_add_two_mul_arctan t))
    have h1 : Circle.exp (2 * Real.arctan r) = Circle.exp (2 * Real.arctan s) := by
      simpa only [a, Circle.exp_add, mul_right_inj] using h
    have hr := Real.arctan_mem_Ioo r
    have hs := Real.arctan_mem_Ioo s
    have h2 := congrArg (fun u : Circle => Complex.arg u) h1
    rw [Circle.arg_exp (by linarith [hr.1]) (by linarith [hr.2]),
      Circle.arg_exp (by linarith [hs.1]) (by linarith [hs.2])] at h2
    exact Real.arctan_injective (by linarith)
  refine ⟨N ∘ Prod.map a id ∘ Prod.swap,
    hN.comp ((ha.prodMap IsOpenEmbedding.id).comp (Homeomorph.prodComm ℂ ℝ).isOpenEmbedding),
    fun q => hNL _, (0, 0), by simp [a]⟩

end FurtherNotions
