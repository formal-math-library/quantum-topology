/-
Relative framed links whose centre lines join the same ends.
-/
import Canon.Lemmas.Skein.Relative.CoreMatch
import Canon.Lemmas.Skein.Relative.EndNormal.Junction

/-!
# Matched ends

The centre lines of two relative framed links may join the same ends of framed points.  Then the
rectangles of the second can be numbered and directed like those of the first.

## Main results

* `FurtherTheorems.GraphLikeBasis.connectedComponentIn_inter_regionBoundary`: the two ends of the
  component of a centre line.
* `FurtherTheorems.GraphLikeBasis.exists_matched_ends`: the rectangles with the ends of the first.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.KRel

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {k n m n' m' : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}

/-- The centre line of a rectangle is a component of the centre lines. -/
theorem connectedComponentIn_relCoreSet (h : IsRelLinkParam I N ξ b a) {j : Fin m} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (relCoreSet b a) (a j (s, 0)) = (fun s => a j (s, 0)) '' Icc 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcore : (fun s => a j (s, 0)) '' Icc (0 : ℝ) 1 ⊆
      connectedComponentIn (relCoreSet b a) (a j (s, 0)) :=
    (isPreconnected_Icc.image _ (h.continuousOn_arcCore j)).subset_connectedComponentIn
      ⟨s, hs, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact Or.inr ⟨j, s, hs.1, hs.2, rfl⟩)
  refine Subset.antisymm (fun y hy => ?_) hcore
  obtain ⟨R, hR, hd, hsub⟩ := h.exists_isClosed_rest j
  have hyK : y ∈ relCoreSet b a := connectedComponentIn_subset _ _ hy
  have hyj : y ∈ a j '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    by_contra hyn
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (F := relCoreSet b a) (x := a j (s, 0))) _ R
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.2.2.1 j).continuousOn).isClosed
      hR ((connectedComponentIn_subset _ _).trans ((relCoreSet_subset b a).trans hsub))
      ⟨_, hcore ⟨s, hs, rfl⟩, (s, 0), ⟨hs, h0⟩, rfl⟩
      ⟨y, hy, (hsub (relCoreSet_subset b a hyK)).resolve_left hyn⟩
    exact disjoint_left.1 hd hz hz'
  obtain ⟨p, hp, rfl⟩ := hyj
  rcases hyK with ⟨i, t, ht⟩ | ⟨j', t, ht0, ht1, ht⟩
  · exact absurd ht (h.2.2.2.2.2.1 i j t 0 (by simp) p hp)
  · obtain ⟨rfl, rfl⟩ := h.2.2.2.2.1 j' j (t, 0) ⟨⟨ht0, ht1⟩, h0⟩ p hp ht
    exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

/-- The component of the centre line of a rectangle has the two ends of the rectangle. -/
theorem connectedComponentIn_inter_regionBoundary (h : IsRelLinkParam I N ξ b a) {j : Fin m} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    connectedComponentIn (relCoreSet b a) (a j (s, 0)) ∩ regionBoundary I N =
      {a j (0, 0), a j (1, 0)} := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [connectedComponentIn_relCoreSet h hs]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, ht, rfl⟩, hb⟩
    rcases (h.2.2.2.2.2.2.1 j (t, 0) ⟨ht, h0⟩).2.1 hb with rfl | rfl <;> simp
  · rintro _ (rfl | rfl)
    · exact ⟨⟨0, by simp, rfl⟩, (h.2.2.2.2.2.2.1 j (0, 0) ⟨by simp, h0⟩).2.2 (Or.inl rfl)⟩
    · exact ⟨⟨1, by simp, rfl⟩, (h.2.2.2.2.2.2.1 j (1, 0) ⟨by simp, h0⟩).2.2 (Or.inr rfl)⟩

/-- A link has no closed bands if every component of its centre lines has an end. -/
theorem eq_zero_of_forall_inter_nonempty (h : IsRelLinkParam I N ξ b a)
    (hc : ∀ x ∈ relCoreSet b a,
      (connectedComponentIn (relCoreSet b a) x ∩ regionBoundary I N).Nonempty) : n = 0 := by
  refine Nat.eq_zero_of_not_pos fun hn => ?_
  have hx : b ⟨0, hn⟩ (0, 0) ∈ relCoreSet b a := Or.inl ⟨_, 0, rfl⟩
  obtain ⟨y, hy, hyb⟩ := hc _ hx
  rcases connectedComponentIn_subset _ _ hy with ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩
  · exact (mem_diff_regionBoundary_iff.2 ⟨h.2.1 i s 0 (by simp), h.1.2.2.2.2 i s 0 (by simp)⟩).2 hyb
  · have h1 := mem_connectedComponentIn hx
    rw [connectedComponentIn_eq hy, connectedComponentIn_relCoreSet h ⟨hs0, hs1⟩] at h1
    obtain ⟨t, ht, he⟩ := h1
    exact h.2.2.2.2.2.1 _ j 0 0 (by simp) (t, 0) ⟨ht, by norm_num, by norm_num⟩ he.symm

/-- **Matched ends.**  If the centre lines of two relative framed links join the same ends, then the
second has rectangles with the ends of those of the first. -/
theorem exists_matched_ends (hξ : ∀ i i', ξ i 0 = ξ i' 0 → i = i') (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N ξ b' a')
    (hc : ∀ x ∈ regionBoundary I N, connectedComponentIn (relCoreSet b a) x ∩ regionBoundary I N =
      connectedComponentIn (relCoreSet b' a') x ∩ regionBoundary I N) :
    ∃ a'' : Fin m → ℝ × ℝ → W, IsRelLinkParam I N ξ b' a'' ∧ arcSet a'' = arcSet a' ∧
      ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a'' j (0, t) = a j (0, t) ∧ a'' j (1, t) = a j (1, t) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hp : ∀ j, ∃ j', ({a j (0, 0), a j (1, 0)} : Set W) = {a' j' (0, 0), a' j' (1, 0)} := by
    intro j
    have h1 := hc _ ((h.2.2.2.2.2.2.1 j (0, 0) ⟨by simp, h0⟩).2.2 (Or.inl rfl))
    rw [connectedComponentIn_inter_regionBoundary h (by simp)] at h1
    obtain ⟨i, _, hi⟩ := h.2.2.2.2.2.2.2.1 j
    obtain ⟨j', hj'⟩ := h'.2.2.2.2.2.2.2.2 i
    have h2 := (hi 0 h0).1
    rw [neg_zero] at h2
    rw [← h2] at hj'
    refine ⟨j', h1.trans ?_⟩
    rcases hj' with hj' | hj' <;>
      rw [← hj', connectedComponentIn_inter_regionBoundary h' (by simp)]
  choose τ hτ using hp
  have hr : ∀ j, ∃ r, a' (τ j) (rectFlip r (0, 0)) = a j (0, 0) ∧
      a' (τ j) (rectFlip r (1, 0)) = a j (1, 0) := by
    intro j
    rcases pair_eq_pair_iff.1 (hτ j) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, by simp [h1, h2]⟩
    · exact ⟨true, by simp [h1, h2]⟩
  choose r hr using hr
  have hm : ∀ s ∈ ({0, 1} : Set ℝ), (s, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by rcases hs with rfl | rfl <;> simp, h0⟩
  have hτb : Bijective τ := by
    refine ⟨fun j j' he => ?_, fun j' => ?_⟩
    · have h1 : a j (0, 0) ∈ ({a j' (0, 0), a j' (1, 0)} : Set W) := by
        rw [hτ j', ← he, ← hτ j]
        exact Or.inl rfl
      rcases h1 with h1 | h1 <;> exact (h.2.2.2.2.1 j j' _ (hm _ (by simp)) _ (hm _ (by simp)) h1).1
    · obtain ⟨i, _, hi⟩ := h'.2.2.2.2.2.2.2.1 j'
      obtain ⟨j, hj⟩ := h.2.2.2.2.2.2.2.2 i
      have h1 : a' j' (0, 0) ∈ ({a' (τ j) (0, 0), a' (τ j) (1, 0)} : Set W) := by
        rw [← hτ j, (hi 0 h0).1, neg_zero]
        exact hj.imp Eq.symm Eq.symm
      refine ⟨j, ?_⟩
      rcases h1 with h1 | h1 <;>
        exact (h'.2.2.2.2.1 j' (τ j) _ (hm _ (by simp)) _ (hm _ (by simp)) h1).1.symm
  let e := Equiv.ofBijective τ hτb
  have hp : IsRelLinkParam I N ξ b' fun j p => a' (τ j) (rectFlip (r j) p) :=
    (h'.rectFlip fun j' => r (e.symm j')).of_rectMaps e (σ := id) injective_id h'.1.1
      (fun i => by
        have h3 := h'.1.isAnnulusIn_thinBand i one_pos le_rfl
        rwa [thinBand_one] at h3)
      (ρ := fun _ => id) (fun _ => contDiff_id) (fun _ _ hp => hp) (fun _ => injOn_id _)
      (fun _ p _ => by
        rw [fderiv_id]
        exact injective_id)
      (fun _ _ _ _ => rfl) fun j p _ => by simp [e]
  refine ⟨_, hp, ?_, fun j => ?_⟩
  · rw [← arcSet_rectFlip a' fun j' => r (e.symm j')]
    ext x
    refine Iff.trans (exists_congr fun j => ?_) e.surjective.exists.symm
    simp only [e.symm_apply_apply]
    exact Iff.rfl
  · obtain ⟨i₀, i₁, hi⟩ := h.2.2.2.2.2.2.2.1 j
    obtain ⟨i₀', i₁', hi'⟩ := hp.2.2.2.2.2.2.2.1 j
    obtain ⟨h1, h2⟩ := hi 0 h0
    obtain ⟨h1', h2'⟩ := hi' 0 h0
    rw [neg_zero] at h1 h1'
    obtain rfl := hξ _ _ (h1.symm.trans ((hr j).1.symm.trans h1'))
    obtain rfl := hξ _ _ (h2.symm.trans ((hr j).2.symm.trans h2'))
    exact fun t ht => ⟨(hi' t ht).1.trans (hi t ht).1.symm, (hi' t ht).2.trans (hi t ht).2.symm⟩

end FurtherTheorems.GraphLikeBasis
