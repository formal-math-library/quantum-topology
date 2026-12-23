/-
Upward arcs after an isotopy relative to the boundary and after a twist.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.TwistMap
import Canon.Lemmas.FloerLinks.GrigsbyNi.UpArcs

/-!
# Upward tangles under isotopies and twists

An isotopy fixing the boundary carries the arcs of an upward tangle without closed components to
arcs that again join the bottom to the top, and the twist of the cylinder keeps upward arcs.

## Main results

* `FloerLinks.GrigsbyNi.Seam.exists_upward`: the image may be parametrised upwards.
-/

open Knot Set
open scoped ContDiff

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam

variable {n : ℕ}

/-- After an isotopy fixing the boundary every arc has ends in both discs. -/
theorem height_ends_ne {T T' : BalancedTangle n 0} (hT : T.IsUpwardOriented)
    (h : T.IsotopicRelBoundary T') (j : Fin n) : (T'.arc j 0).2 ≠ (T'.arc j 1).2 := by
  classical
  obtain ⟨H, hH, hdiff, -, hfix, himg⟩ := h
  set f : ℂ × ℝ → ℂ × ℝ := fun x => H (x, 1)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨hfs, -, g, -, -, hinv⟩ := hdiff 1 h1
  have hmem : ∀ (i : Fin n), ∀ s ∈ Icc (0 : ℝ) 1, T.arc i s ∈ cylinder := fun i s hs => by
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact endDiscs_subset_cylinder (T.arc_zero_mem i)
    rcases hs.2.eq_or_lt with rfl | hs1
    · exact endDiscs_subset_cylinder (T.arc_one_mem i)
    · exact ⟨Metric.ball_subset_closedBall (T.arc_mem_openCylinder i s ⟨hs0, hs1⟩).1,
        Ioo_subset_Icc_self (T.arc_mem_openCylinder i s ⟨hs0, hs1⟩).2⟩
  have hend : ∀ p ∈ endDiscs, f p = p := fun p hp =>
    hfix 1 h1 p ⟨endDiscs_subset_cylinder hp, fun ho => notMem_endDiscs_of_mem_openCylinder ho hp⟩
  rw [BalancedTangle.carrier_eq_iUnion, BalancedTangle.carrier_eq_iUnion] at himg
  -- the first end of `j` comes from an end of an arc `i`
  have hj0 : T'.arc j 0 ∈ ⋃ k, T'.arc k '' Icc (0 : ℝ) 1 := mem_iUnion.2 ⟨j, 0, h0, rfl⟩
  rw [← himg] at hj0
  obtain ⟨x, hx, hxe⟩ := hj0
  obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
  have hse : T.arc i s = T'.arc j 0 :=
    hinv.1.injOn (hmem i s hs) (endDiscs_subset_cylinder (T'.arc_zero_mem j))
      (hxe.trans (hend _ (T'.arc_zero_mem j)).symm)
  have hs01 : s = 0 ∨ s = 1 := by
    by_contra hne
    rw [not_or] at hne
    exact notMem_endDiscs_of_mem_openCylinder (T.arc_mem_openCylinder i s
      ⟨hs.1.lt_of_ne (Ne.symm hne.1), hs.2.lt_of_ne hne.2⟩) (hse ▸ T'.arc_zero_mem j)
  -- the image of the arc `i` lies on the arc `j`
  set S := (fun t => f (T.arc i t)) '' Icc (0 : ℝ) 1
  have hSc : IsPreconnected S := isPreconnected_Icc.image _
    (hfs.continuousOn.comp (T.arc_contDiff i).continuous.continuousOn fun t ht => hmem i t ht)
  have hSsub : S ⊆ T'.arc j '' Icc (0 : ℝ) 1 ∪ ⋃ (k) (_ : k ≠ j), T'.arc k '' Icc (0 : ℝ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have : f (T.arc i t) ∈ ⋃ k, T'.arc k '' Icc (0 : ℝ) 1 :=
      himg ▸ mem_image_of_mem f (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    by_cases hkj : k = j
    · exact .inl (hkj ▸ hk)
    · exact .inr (mem_iUnion₂.2 ⟨k, hkj, hk⟩)
  have hclosed : ∀ k, IsClosed (T'.arc k '' Icc (0 : ℝ) 1) := fun k =>
    (isCompact_Icc.image (T'.arc_contDiff k).continuous).isClosed
  have hdisj : T'.arc j '' Icc (0 : ℝ) 1 ∩ (⋃ (k) (_ : k ≠ j), T'.arc k '' Icc (0 : ℝ) 1) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨t, ht, rfl⟩, hk⟩
    obtain ⟨k, hkj, t', ht', he⟩ := mem_iUnion₂.1 hk
    exact hkj (T'.arc_injective k j t' ht' t ht he).1
  have hsub : S ⊆ T'.arc j '' Icc (0 : ℝ) 1 := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hSc _ _ (hclosed j)
      (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ => hclosed k) hSsub
      (by rw [hdisj, inter_empty]) with h' | h'
    · exact h'
    · have hin : T'.arc j 0 ∈ S := ⟨s, hs, hxe⟩
      exact absurd (Set.mem_inter (mem_image_of_mem (T'.arc j) h0) (h' hin))
        (by rw [hdisj]; exact notMem_empty _)
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := by rcases hs01 with rfl | rfl <;> norm_num
  obtain ⟨r, hr, hre⟩ := hsub ⟨1 - s, hs', rfl⟩
  have hother : T.arc i (1 - s) ∈ endDiscs := by
    rcases hs01 with rfl | rfl
    · simpa using T.arc_one_mem i
    · simpa using T.arc_zero_mem i
  change T'.arc j r = f (T.arc i (1 - s)) at hre
  rw [hend _ hother] at hre
  have hne : (T.arc i s).2 ≠ (T.arc i (1 - s)).2 := by
    rcases hs01 with rfl | rfl <;> simp [(hT i).1, (hT i).2]
  rw [← hse]
  rcases hr.1.eq_or_lt with rfl | hr0
  · exact absurd (congrArg Prod.snd (hse.trans hre)) hne
  rcases hr.2.eq_or_lt with rfl | hr1
  · rwa [hre]
  · exact absurd (hre ▸ hother)
      (notMem_endDiscs_of_mem_openCylinder (T'.arc_mem_openCylinder j r ⟨hr0, hr1⟩))

/-- **After an isotopy fixing the boundary the arcs may be directed upwards.** -/
theorem exists_upward {T T' : BalancedTangle n 0} (hT : T.IsUpwardOriented)
    (h : T.IsotopicRelBoundary T') :
    ∃ S : BalancedTangle n 0, S.IsUpwardOriented ∧ S.carrier = T'.carrier := by
  classical
  set φ : Fin n → ℝ → ℝ := fun j t => if (T'.arc j 0).2 = 0 then t else 1 - t with hφ
  have hcases : ∀ j, ((T'.arc j 0).2 = 0 ∧ (T'.arc j 1).2 = 1) ∨
      ((T'.arc j 0).2 = 1 ∧ (T'.arc j 1).2 = 0) := by
    intro j
    have hne := height_ends_ne hT h j
    rcases (T'.arc_zero_mem j).2 with e0 | e0 <;> rcases (T'.arc_one_mem j).2 with e1 | e1
    · exact absurd (e0.trans e1.symm) hne
    · exact .inl ⟨e0, e1⟩
    · exact .inr ⟨e0, e1⟩
    · exact absurd (e0.trans e1.symm) hne
  have hφe : ∀ j, (φ j = id ∧ (T'.arc j 0).2 = 0 ∧ (T'.arc j 1).2 = 1) ∨
      ((φ j = fun t => 1 - t) ∧ (T'.arc j 0).2 = 1 ∧ (T'.arc j 1).2 = 0) := fun j => by
    rcases hcases j with ⟨a, b⟩ | ⟨a, b⟩
    · exact .inl ⟨funext fun t => by simp [hφ, a], a, b⟩
    · exact .inr ⟨funext fun t => by simp [hφ, a], a, b⟩
  have hmaps : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, φ j t ∈ Icc (0 : ℝ) 1 := fun j t ht => by
    rcases hφe j with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact ht
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ha : IsUpSystem fun j t => T'.arc j (φ j t) := by
    refine ⟨fun j => ?_, fun i j t ht t' ht' he =>
      (T'.arc_injective i j _ (hmaps i t ht) _ (hmaps j t' ht') he).1⟩
    rcases hφe j with ⟨e, a, b⟩ | ⟨e, a, b⟩ <;> simp only [e, id]
    · refine ⟨T'.arc_contDiff j, T'.arc_deriv_ne_zero j,
        fun t ht t' ht' he => (T'.arc_injective j j t ht t' ht' he).2, T'.arc_mem_openCylinder j,
        ⟨mem_ball_zero_iff.1 (T'.arc_zero_mem j).1, a⟩,
        ⟨mem_ball_zero_iff.1 (T'.arc_one_mem j).1, b⟩, ?_⟩
      rintro t (rfl | rfl)
      exacts [T'.arc_zero_transverse j, T'.arc_one_transverse j]
    · have hd : ∀ t, deriv (fun x => T'.arc j (1 - x)) t = -deriv (T'.arc j) (1 - t) := fun t =>
        deriv_comp_const_sub (f := T'.arc j) 1 t
      refine ⟨(T'.arc_contDiff j).comp (contDiff_const.sub contDiff_id),
        fun t ht => by
          rw [hd, neg_ne_zero]
          exact T'.arc_deriv_ne_zero j _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun t ht t' ht' he => ?_, fun t ht => T'.arc_mem_openCylinder j _
          ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        ⟨by simpa using mem_ball_zero_iff.1 (T'.arc_one_mem j).1, by simpa using b⟩,
        ⟨by simpa using mem_ball_zero_iff.1 (T'.arc_zero_mem j).1, by simpa using a⟩, ?_⟩
      · have := (T'.arc_injective j j (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (1 - t')
          ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ he).2
        linarith
      · rintro t (rfl | rfl) <;> rw [hd, Prod.snd_neg, neg_ne_zero]
        · simpa using T'.arc_one_transverse j
        · simpa using T'.arc_zero_transverse j
  refine ⟨ha.tangle, fun j => ⟨(ha.arc j).zero.2, (ha.arc j).one.2⟩, ?_⟩
  simp only [BalancedTangle.carrier_eq_iUnion]
  refine iUnion_congr fun j => ?_
  change (fun t => T'.arc j (φ j t)) '' Icc (0 : ℝ) 1 = _
  rcases hφe j with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
  · rfl
  · rw [← image_image (T'.arc j) (fun t => 1 - t), image_const_sub_Icc, sub_self, sub_zero]

end FloerLinks.GrigsbyNi.Seam
