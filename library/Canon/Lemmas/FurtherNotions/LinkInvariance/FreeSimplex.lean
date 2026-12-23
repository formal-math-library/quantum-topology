/-
Free codimension-one simplices of combinatorial balls and spheres.
-/
import Canon.Lemmas.FurtherNotions.LinkInvariance.BallSphereLink
import Canon.Lemmas.SimplicialComplex.OnFinsuppLink
import Canon.Lemmas.SimplicialComplex.Points

/-!
# Free codimension-one simplices

A set `u` of `m` points is free in a complex of dimension `m` when exactly one `m`-simplex of the
complex contains it.

* `FurtherNotions.LinkInvariance.existsUnique_face_iff_link`: freeness can be read off in the link of a
  part of `u`.
* `FurtherNotions.LinkInvariance.exists_free_of_isCombinatorialBall`: a combinatorial `m`-ball has a
  free set.
* `FurtherNotions.LinkInvariance.not_free_of_isCombinatorialSphere`: a combinatorial `m`-sphere has
  none.
-/

open Finset Finsupp

namespace FurtherNotions.LinkInvariance

open Geometry Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Dimension zero -/

/-- A combinatorial `0`-ball consists of one point. -/
theorem exists_space_eq_singleton {K : SimplicialComplex ℝ E} (hK : K.IsCombinatorialBall 0) :
    ∃ a, K.space = {a} := by
  obtain ⟨e⟩ := hK
  have h0 : Finsupp.single 0 1 ∈ (SimplicialComplex.stdSimplex 0).space :=
    (mem_space_onFinsupp_iff_support _ _).2 ⟨fun i => by rw [single_apply]; split <;> norm_num,
      coordSum_single 0 1, support_nonempty_iff.2 (single_ne_zero.2 one_ne_zero)⟩
  have hsub : Subsingleton (SimplicialComplex.stdSimplex 0).space := by
    refine ⟨fun x y => Subtype.ext (Finsupp.ext fun i => ?_)⟩
    have h : ∀ z ∈ (SimplicialComplex.stdSimplex 0).space, z i = 1 := fun z hz => by
      have h1 := ((mem_space_onFinsupp_iff_support _ z).1 hz).2.1
      rwa [coordSum_eq_sum (s := univ) fun i hi => absurd (mem_univ i) hi, Fin.sum_univ_one,
        ← Fin.fin_one_eq_zero i] at h1
    rw [h x x.2, h y y.2]
  refine ⟨e.toEquiv.symm ⟨_, h0⟩, Set.eq_singleton_iff_unique_mem.2 ⟨(e.toEquiv.symm _).2,
    fun x hx => ?_⟩⟩
  exact congrArg Subtype.val (e.toEquiv.injective (hsub.elim (e.toEquiv ⟨x, hx⟩) _))

/-- A combinatorial `0`-sphere has finitely many points, and more than one. -/
theorem finite_and_nontrivial_space {K : SimplicialComplex ℝ E} (hK : K.IsCombinatorialSphere 0) :
    K.space.Finite ∧ K.space.Nontrivial := by
  obtain ⟨e⟩ := hK
  have hmem : ∀ i : Fin 2, Finsupp.single i 1 ∈ (stdSimplexBoundary 1).space := fun i =>
    (mem_space_onFinsupp_iff_support _ _).2 ⟨fun j => by rw [single_apply]; split <;> norm_num,
      coordSum_single i 1, by
        rw [support_single _ one_ne_zero]
        exact ⟨singleton_nonempty i, by revert i; decide⟩⟩
  have hfin : (stdSimplexBoundary 1).space.Finite := by
    refine Set.not_infinite.1 fun h => ?_
    obtain ⟨s, hs, p, hp, q, hq, hpq⟩ := (infinite_space_iff_exists_mem_faces_ne
      (finite_faces_onFinsupp _)).1 h
    exact hpq (card_le_one.1 (stdSimplexBoundary.card_le_of_mem_faces hs) p hp q hq)
  refine ⟨Set.finite_coe_iff.1 (@Finite.of_equiv _ _ hfin.to_subtype e.toEquiv.symm),
    _, (e.toEquiv.symm ⟨_, hmem 0⟩).2, _, (e.toEquiv.symm ⟨_, hmem 1⟩).2, fun h => ?_⟩
  have h01 := congrArg Subtype.val (e.toEquiv.symm.injective (Subtype.ext h))
  exact absurd (single_one_injective h01) (by decide)

variable [DecidableEq E]

/-- The simplices with `s.card + (k + 1)` vertices that contain `u ⊇ s` correspond to the simplices
with `k + 1` vertices of the link of `s` that contain `u \ s`; so there is exactly one of the former
exactly when there is one of the latter. -/
theorem existsUnique_face_iff_link {K : SimplicialComplex ℝ E} {s u : Finset E} (hsu : s ⊆ u)
    (k : ℕ) :
    (∃! w, w ∈ K.faces ∧ u ⊆ w ∧ w.card = s.card + (k + 1)) ↔
      ∃! w, w ∈ (K.link s).faces ∧ u \ s ⊆ w ∧ w.card = k + 1 := by
  have hto : ∀ w, w ∈ K.faces ∧ u ⊆ w ∧ w.card = s.card + (k + 1) →
      w \ s ∈ (K.link s).faces ∧ u \ s ⊆ w \ s ∧ (w \ s).card = k + 1 := by
    rintro w ⟨hw, huw, hcard⟩
    have hsw := hsu.trans huw
    have hc : (w \ s).card = k + 1 := by rw [card_sdiff_of_subset hsw]; omega
    refine ⟨⟨K.down_closed hw sdiff_subset (card_pos.1 (by omega)), disjoint_sdiff, ?_⟩,
      sdiff_subset_sdiff huw subset_rfl, hc⟩
    rwa [union_sdiff_of_subset hsw]
  have hfrom : ∀ w, w ∈ (K.link s).faces ∧ u \ s ⊆ w ∧ w.card = k + 1 →
      s ∪ w ∈ K.faces ∧ u ⊆ s ∪ w ∧ (s ∪ w).card = s.card + (k + 1) := by
    rintro w ⟨hw, huw, hcard⟩
    exact ⟨hw.2.2, sdiff_le_iff.1 huw, by rw [card_union_of_disjoint hw.2.1, hcard]⟩
  constructor
  · rintro ⟨w, hw, huniq⟩
    refine ⟨w \ s, hto w hw, fun w' hw' => ?_⟩
    rw [← huniq _ (hfrom w' hw'), union_sdiff_cancel_left hw'.1.2.1]
  · rintro ⟨w, hw, huniq⟩
    refine ⟨s ∪ w, hfrom w hw, fun w' hw' => ?_⟩
    rw [← huniq _ (hto w' hw'), union_sdiff_of_subset (hsu.trans hw'.2.1)]

/-- **A sphere has no free simplex** of codimension one. -/
theorem not_free_of_isCombinatorialSphere {m : ℕ} {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialSphere m) {u : Finset E} (hu : u.card = m) :
    ¬ ∃! w, w ∈ K.faces ∧ u ⊆ w ∧ w.card = m + 1 := by
  induction m generalizing K u with
  | zero =>
    rintro ⟨w, -, huniq⟩
    obtain ⟨hfin, a, ha, b, hb, hab⟩ := finite_and_nontrivial_space hK
    have hmem : ∀ x ∈ K.space, {x} = w := fun x hx => huniq {x}
      ⟨faces_eq_image_singleton_of_finite_space hfin ▸ Set.mem_image_of_mem _ hx,
        card_eq_zero.1 hu ▸ empty_subset _, card_singleton x⟩
    exact hab (singleton_injective ((hmem a ha).trans (hmem b hb).symm))
  | succ m ih =>
    intro h
    obtain ⟨v, hv⟩ := card_pos.1 (m.succ_pos.trans_eq hu.symm)
    have hvu := singleton_subset_iff.2 hv
    obtain ⟨w, ⟨hw, huw, -⟩, -⟩ := id h
    have hvK : {v} ∈ K.faces := K.down_closed hw (hvu.trans huw) (singleton_nonempty v)
    refine ih (isCombinatorialSphere_link hK hvK) (u := u \ {v}) ?_
      ((existsUnique_face_iff_link hvu m).1 ?_)
    · rw [card_sdiff_of_subset hvu, hu, card_singleton]
      rfl
    · rwa [card_singleton, add_comm 1]

/-- **A ball has a free simplex** of codimension one. By induction there is one in the link of a
point of the boundary after the stellar subdivision at the point; its union with the carrier of the
point is free in the ball. -/
theorem exists_free_of_isCombinatorialBall {m : ℕ} {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialBall m) :
    ∃ u : Finset E, u.card = m ∧ ∃! w, w ∈ K.faces ∧ u ⊆ w ∧ w.card = m + 1 := by
  induction m generalizing K with
  | zero =>
    obtain ⟨a, ha⟩ := exists_space_eq_singleton hK
    have hfaces := faces_eq_image_singleton_of_finite_space (ha ▸ Set.finite_singleton a)
    rw [ha, Set.image_singleton] at hfaces
    exact ⟨∅, card_empty, {a}, ⟨hfaces ▸ Set.mem_singleton _, empty_subset _, card_singleton a⟩,
      fun w hw => by rw [hfaces] at hw; exact hw.1⟩
  | succ m ih =>
    obtain ⟨l, hl, hball⟩ := exists_isCombinatorialBall_link_starring hK
    obtain ⟨u, hu, w, hw, huniq⟩ := ih hball
    simp only [mem_faces_link_starring_iff] at hw huniq
    obtain ⟨⟨-, hlw, hwl⟩, huw, hwcard⟩ := hw
    obtain ⟨a, hal, haw⟩ := not_subset.1 hlw
    have hau : a ∉ u := fun h => haw (huw h)
    -- every vertex of the carrier other than `a` is in `u`
    have hsub : l.support ⊆ insert a u := by
      intro b hb
      by_contra hbu
      rw [mem_insert, not_or] at hbu
      have key : ∀ x ∈ l.support, ∀ y ∈ l.support, x ∉ u → y ∉ u → y ≠ x →
          insert x u = w := fun x hx y hy hxu hyu hyx => by
        refine huniq _ ⟨⟨insert_nonempty _ _, fun h => ?_, ?_⟩, subset_insert _ _, ?_⟩
        · exact (mem_insert.1 (h hy)).elim hyx hyu
        · exact K.down_closed hwl (union_subset (insert_subset (mem_union_right _ hx)
            (huw.trans subset_union_left)) subset_union_right) ⟨x, by simp⟩
        · rw [card_insert_of_notMem hxu, hu]
      exact haw (key a hal b hb hau hbu.2 hbu.1 ▸ mem_insert_self a u)
    refine ⟨insert a u, by rw [card_insert_of_notMem hau, hu], insert a w, ⟨?_, ?_, ?_⟩, ?_⟩
    · refine K.down_closed hwl (insert_subset (mem_union_right _ hal) subset_union_left)
        (insert_nonempty _ _)
    · exact insert_subset_insert a huw
    · rw [card_insert_of_notMem haw, hwcard]
    · rintro w' ⟨hw', huw', hcard'⟩
      have haw' : a ∈ w' := huw' (mem_insert_self a u)
      rw [← huniq (w'.erase a) ⟨⟨?_, fun h => notMem_erase a w' (h hal), ?_⟩, ?_, ?_⟩,
        insert_erase haw']
      · rw [← card_pos, card_erase_of_mem haw', hcard']
        omega
      · exact K.down_closed hw' (union_subset (erase_subset _ _) (hsub.trans huw'))
          ⟨a, mem_union_right _ hal⟩
      · exact subset_erase.2 ⟨(subset_insert a u).trans huw', hau⟩
      · rw [card_erase_of_mem haw', hcard']
        rfl

end FurtherNotions.LinkInvariance
