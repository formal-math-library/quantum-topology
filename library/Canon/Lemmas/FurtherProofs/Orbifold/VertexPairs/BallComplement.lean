/-
The complement of closed balls round vertices of a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.VertexCollar

/-!
# The complement of the balls round the vertices

The vertices of a connected three-orbifold have disjoint balls.  If their closed inner parts are
taken away, then the rest is open and connected, because each shell round an inner part is
connected.

## Main results

* `FurtherProofs.Orbifold.isConnected_compl_iUnion`: the argument in a topological space.
* `FurtherProofs.Orbifold.IsCapped.isConnected_compl_iUnion`
-/

open Set

/-- The two-sphere with three cone points is connected. -/
instance FurtherProofs.WebHomology.Turnover.instConnectedSpace :
    ConnectedSpace FurtherProofs.WebHomology.Turnover :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)

namespace FurtherProofs.Orbifold

variable {S X ι : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- Let each `B i` lie in an open set `W i`, with connected difference, and let the sets `W i` be
disjoint.  Then the union of the sets `B i` does not disconnect the space. -/
theorem isConnected_compl_iUnion [ConnectedSpace X] {B W : ι → Set X}
    (hB : IsClosed (⋃ i, B i)) (hW : ∀ i, IsOpen (W i)) (hBW : ∀ i, B i ⊆ W i)
    (hd : Pairwise (Function.onFun Disjoint W)) (hc : ∀ i, IsConnected (W i \ B i)) :
    IsConnected (⋃ i, B i)ᶜ := by
  classical
  choose p hp using fun i => (hc i).nonempty
  have h0 {i j : ι} {y : X} (hi : y ∈ W i) (hj : y ∈ W j) : i = j :=
    hd.eq (not_disjoint_iff.2 ⟨y, hi, hj⟩)
  have h1 (i : ι) : W i \ B i ⊆ (⋃ i, B i)ᶜ := fun y hy h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact hy.2 (h0 hy.1 (hBW j hj) ▸ hj)
  refine ⟨?_, isPreconnected_of_forall_constant fun f hf => ?_⟩
  · obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
    · simp
    · exact ⟨p i, h1 i (hp i)⟩
  let g (y : X) : Bool := if h : ∃ i, y ∈ W i then f (p h.choose) else f y
  have h2 {i : ι} {y : X} (hi : y ∈ W i) : g y = f (p i) := by
    have h : ∃ i, y ∈ W i := ⟨i, hi⟩
    rw [show g y = f (p h.choose) from dif_pos h, h0 h.choose_spec hi]
  have h3 {y : X} (hy : y ∈ (⋃ i, B i)ᶜ) : g y = f y := by
    by_cases h : ∃ i, y ∈ W i
    · obtain ⟨i, hi⟩ := h
      exact (h2 hi).trans ((hc i).isPreconnected.constant (hf.mono (h1 i)) (hp i)
        ⟨hi, fun hb => hy (mem_iUnion_of_mem i hb)⟩)
    · exact dif_neg h
  have hg : Continuous g := continuous_iff_continuousAt.2 fun y => by
    by_cases h : ∃ i, y ∈ W i
    · obtain ⟨i, hi⟩ := h
      exact continuousAt_const.congr
        (Filter.eventuallyEq_of_mem ((hW i).mem_nhds hi) fun z hz => (h2 hz).symm)
    · have hy : y ∈ (⋃ i, B i)ᶜ := fun hb => h ((mem_iUnion.1 hb).imp fun i hi => hBW i hi)
      have hn := hB.isOpen_compl.mem_nhds hy
      exact (hf.continuousAt hn).congr (Filter.eventuallyEq_of_mem hn fun z hz => (h3 hz).symm)
  intro y hy z hz
  rw [← h3 hy, ← h3 hz]
  exact PreconnectedSpace.constant inferInstance hg

namespace IsCapped

theorem isOpen_insert_target {w : OpenPartialHomeomorph (ℝ × S) X} {c : ℝ} {x : X}
    (h : IsCapped w c x) : IsOpen (insert x w.target) := by
  have h1 : insert x w.target = ⋃ a : ℝ, insert x (w '' {p : ℝ × S | a < c * p.1}) := by
    rw [← w.image_source_eq_target, h.source_eq, ← insert_iUnion, ← image_iUnion]
    exact congrArg (fun s => insert x (w '' s))
      (eq_univ_of_forall fun p : ℝ × S => mem_iUnion.2 (exists_lt (c * p.1))).symm
  rw [h1]
  exact isOpen_iUnion h.isOpen

variable {w : ι → OpenPartialHomeomorph (ℝ × S) X} {c : ι → ℝ} {x : ι → X}
  (h : ∀ i, IsCapped (w i) (c i) (x i))
include h

theorem isClosed_iUnion [T2Space X] [Finite ι] (a : ι → ℝ) :
    IsClosed (⋃ i, insert (x i) (w i '' {p | a i ≤ c i * p.1})) :=
  isClosed_iUnion_of_finite fun i => ((h i).isCompact (a i)).isClosed

/-- The complement of closed balls round finitely many points is connected. -/
theorem isConnected_compl_iUnion [T2Space X] [ConnectedSpace X] [ConnectedSpace S] [Finite ι]
    (hc : ∀ i, c i ≠ 0)
    (hd : Pairwise (Function.onFun Disjoint fun i => insert (x i) (w i).target)) (a : ι → ℝ) :
    IsConnected (⋃ i, insert (x i) (w i '' {p | a i ≤ c i * p.1}))ᶜ := by
  refine Orbifold.isConnected_compl_iUnion (isClosed_iUnion h a)
    (fun i => (h i).isOpen_insert_target) (fun i => insert_subset_insert (image_subset_iff.2
      fun p _ => (w i).map_source ((h i).source_eq ▸ mem_univ p))) hd fun i => ?_
  have h1 : insert (x i) (w i).target \ insert (x i) (w i '' {p | a i ≤ c i * p.1}) =
      w i '' ({t | c i * t < a i} ×ˢ univ) := by
    rw [← (w i).image_source_eq_target, (h i).source_eq]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨rfl | ⟨p, -, rfl⟩, hy⟩
      · exact absurd (mem_insert _ _) hy
      · have hp : c i * p.1 < a i := not_le.1 fun hp => hy (mem_insert_of_mem _ ⟨p, hp, rfl⟩)
        exact ⟨p, ⟨hp, mem_univ _⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hs (q : ℝ × S) : q ∈ (w i).source := (h i).source_eq ▸ mem_univ q
      refine ⟨mem_insert_of_mem _ (mem_image_of_mem _ (mem_univ p)), ?_⟩
      rintro (hx | ⟨q, hq, hqp⟩)
      · exact (h i).notMem (hx ▸ (w i).map_source (hs p))
      · obtain rfl := (w i).injOn (hs q) (hs p) hqp
        exact (show c i * q.1 < a i from hp.1).not_ge hq
  have h2 : IsConnected {t : ℝ | c i * t < a i} :=
    ⟨⟨(a i - 1) / c i, by simp [mul_div_cancel₀ _ (hc i)]⟩,
      (convex_halfSpace_lt (IsLinearMap.isLinearMap_smul (c i)) (a i)).isPreconnected⟩
  rw [h1]
  exact (h2.prod isConnected_univ).image _ ((w i).continuousOn.mono fun p _ =>
    (h i).source_eq ▸ mem_univ p)

end IsCapped

end FurtherProofs.Orbifold
