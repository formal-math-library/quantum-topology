/-
Codes of circles that keep apart are codes of loops.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Surface

/-!
# The curves of the arcs of a code

When the circles and loops of a code keep apart, an arc lies on one of them.  So both its ends
are ends on that curve, and a code with small faces is one of loops.

## Main results

* `arc_curve`: the two ends of an arc are on one curve.
* `isLoopCode_of_isCurveSystem`: a code with small faces is one of loops.
* `up_edge_of_isCurveSystem`: an arc of a β-circle stays on it.
-/

open Set Metric Filter Topology Function HeegaardFloer BorderedFloer BorderedFloer.CodeGluing

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

variable {M : Type*} [TopologicalSpace M] {g m : ℕ} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph (univ : Set M) ℂ} {w : M}
  (h : IsBorderedCodeAt univ a b l p₀ edge low up P pt c w) (hsys : IsCurveSystem a b l)
  {d : Fin m × ZMod 4} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
  (hy : (flatChart (c d.1)).symm ((r : ℂ) * Complex.I ^ d.2.val) ∉ range pt)

include h hsys hr hy

/-- An end on an α-curve through its crossing is an end of that curve. -/
theorem alphaLabel_eq_of_mem {k : Fin g ⊕ Fin 2}
    (hk : (flatChart (c d.1)).symm ((r : ℂ) * Complex.I ^ d.2.val) ∈ range (Sum.elim a l k))
    (hp : pt d.1 ∈ range (Sum.elim a l k)) :
    IsAlphaEnd p₀ d ∧ alphaLabel p₀ low d = k := by
  set y := (flatChart (c d.1)).symm ((r : ℂ) * Complex.I ^ d.2.val)
  have hax := (h.2.2.1 d.1).2.2 _ (mul_I_pow_mem_ball hr.1 hr.2 d.2)
  by_cases hd : d.1 = p₀
  · rw [if_pos hd, if_pos hd] at hax
    rw [hd, h.1.2.1] at hp
    refine ⟨Or.inl hd, ?_⟩
    rw [alphaLabel, if_pos hd]
    -- the end is on the loop of its axis, which is the curve
    have hyl : y ∈ range (l (if d.2 = 0 ∨ d.2 = 2 then 0 else 1)) := by
      split_ifs with hj
      · exact hax.1.2 ((im_eq_zero_and_re_eq_zero r d.2).1 hj)
      · exact hax.2.1.2 ((im_eq_zero_and_re_eq_zero r d.2).2 hj)
    exact hsys.eq_of_mem (k := .inr _) hyl hk fun e =>
      hy ⟨p₀, h.1.2.1.trans e.symm⟩
  · rw [if_neg hd, if_neg hd] at hax
    have him := hax.1.1 (mem_alphaCurves hk)
    have hj : d.2 = 0 ∨ d.2 = 2 := by
      by_contra hj
      have hre := (im_eq_zero_and_re_eq_zero r d.2).2 hj
      have hz : (r : ℂ) * Complex.I ^ d.2.val = 0 := Complex.ext hre him
      simp [hr.1.ne'] at hz
    obtain ⟨hne, -⟩ := pt_mem_inter h hd
    refine ⟨Or.inr hj, ?_⟩
    rw [alphaLabel, if_neg hd]
    exact hsys.eq_of_mem (h.2.1 d.1 hd).1 hp hne

omit hy in
/-- An end on a β-circle through its crossing is an end of that circle. -/
theorem up_eq_of_mem {j : Fin (g + 1)}
    (hk : (flatChart (c d.1)).symm ((r : ℂ) * Complex.I ^ d.2.val) ∈ range (b j))
    (hp : pt d.1 ∈ range (b j)) :
    ¬IsAlphaEnd p₀ d ∧ up d.1 = j := by
  have hax := (h.2.2.1 d.1).2.2 _ (mul_I_pow_mem_ball hr.1 hr.2 d.2)
  have hd : d.1 ≠ p₀ := fun e => h.1.2.2.1 (e ▸ mem_iUnion.2 ⟨j, hp⟩)
  rw [if_neg hd, if_neg hd] at hax
  have hre := hax.2.1.1 (mem_iUnion.2 ⟨j, hk⟩)
  refine ⟨fun hA => ?_, ?_⟩
  · have him := (im_eq_zero_and_re_eq_zero r d.2).1 (hA.resolve_left hd)
    have hz : (r : ℂ) * Complex.I ^ d.2.val = 0 := Complex.ext hre him
    simp [hr.1.ne'] at hz
  · by_contra hne
    exact disjoint_left.1 (hsys.beta_disjoint hne) (h.2.1 d.1 hd).2 hp

omit hr hy

variable [T2Space M]

/-- **The two ends of an arc are on one curve**: an α-curve or a β-circle. -/
theorem arc_curve (d : Fin m × ZMod 4) :
    (∃ k, (IsAlphaEnd p₀ d ∧ alphaLabel p₀ low d = k) ∧
      IsAlphaEnd p₀ (edge d) ∧ alphaLabel p₀ low (edge d) = k) ∨
    ∃ j, (¬IsAlphaEnd p₀ d ∧ up d.1 = j) ∧ ¬IsAlphaEnd p₀ (edge d) ∧ up (edge d).1 = j := by
  obtain ⟨η, hη, hmid, hstart, hend⟩ := exists_arc h d
  set F : (Fin g ⊕ Fin 2) ⊕ Fin (g + 1) → Circle → M := Sum.elim (Sum.elim a l) b
  have hemb : ∀ k, IsEmbedding (F k) := by
    rintro ((i | s) | j)
    exacts [hsys.alpha i, hsys.loop s, hsys.beta j]
  -- the curves meet at crossings only
  have hmeet : ∀ k j, range (Sum.elim a l k) ∩ range (b j) ⊆ range pt := fun k j y hy =>
    (h.1.2.2.2 y).2 (Or.inr ⟨mem_alphaCurves hy.1, mem_iUnion.2 ⟨j, hy.2⟩⟩)
  have hF : Pairwise fun k k' => range (F k) ∩ range (F k') ⊆ range pt := by
    rintro (k | j) (k' | j') hne y hy
    · refine (h.1.2.2.2 y).2 (Or.inl (by_contra fun h0 => hne ?_))
      rw [hsys.eq_of_mem hy.1 hy.2 h0]
    · exact hmeet k j' hy
    · exact hmeet k' j ⟨hy.2, hy.1⟩
    · exact absurd hy.2 (disjoint_left.1 (hsys.beta_disjoint fun e => hne (by rw [e])) hy.1)
  obtain ⟨k, hk⟩ := exists_range_subset hemb hF
    (isPreconnected_Ioo.image η (hη.mono Ioo_subset_Icc_self)) (by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, (hmid ht).2⟩
      rcases (hmid ht).1 with hA | hB
      · obtain ⟨k, hk⟩ := exists_mem_alphaCurves hA
        exact mem_iUnion.2 ⟨.inl k, hk⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hB
        exact mem_iUnion.2 ⟨.inr j, hj⟩)
    ((nonempty_Ioo.2 one_pos).image η)
  -- each end starts on that curve
  have hends : ∀ {e : Fin m × ZMod 4} {θ : ℝ → M}, StartsAlong (flatChart (c e.1)) e.2 θ →
      MapsTo θ (Ioo 0 1) (range (F k) \ range pt) →
      pt e.1 ∈ range (F k) ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
        (flatChart (c e.1)).symm ((r : ℂ) * Complex.I ^ e.2.val) ∈ range (F k) \ range pt := by
    intro e θ hθ hmaps
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), θ t ∈ range (F k) \ range pt :=
      mem_of_superset (Ioo_mem_nhdsGT one_pos) hmaps
    refine ⟨(isCompact_range (hemb k).continuous).isClosed.mem_of_tendsto
      (flatChart_symm_zero h e.1 ▸ hθ.1) (hev.mono fun _ ht => ht.1), ?_⟩
    obtain ⟨t, ⟨r, hr, hrt⟩, ht⟩ := (hθ.2.and hev).exists
    exact ⟨r, hr, hrt ▸ ht⟩
  obtain ⟨hp, r, hr, hy⟩ := hends hstart fun t ht =>
    ⟨hk (mem_image_of_mem η ht), (hmid ht).2⟩
  obtain ⟨hp', r', hr', hy'⟩ := hends hend fun t ht => by
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
    exact ⟨hk (mem_image_of_mem η ht'), (hmid ht').2⟩
  rcases k with k | j
  · exact Or.inl ⟨k, alphaLabel_eq_of_mem h hsys hr hy.2 hy.1 hp,
      alphaLabel_eq_of_mem h hsys hr' hy'.2 hy'.1 hp'⟩
  · exact Or.inr ⟨j, up_eq_of_mem h hsys hr hy.1 hp,
      up_eq_of_mem h hsys hr' hy'.1 hp'⟩

/-- **A code with small faces of circles that keep apart is one of loops.** -/
theorem isLoopCode_of_isCurveSystem (hs : HasSmallFaces p₀ edge P) :
    IsLoopCode p₀ edge low P where
  edge_edge d := (h.2.2.2.2.2.1 d).1
  edge_ne d := (h.2.2.2.2.2.1 d).2.1
  isAlphaEnd_edge d hA := by
    rcases arc_curve h hsys d with ⟨k, -, he, -⟩ | ⟨j, hd, -⟩
    exacts [he, absurd hA hd.1]
  alphaLabel_edge d hA := by
    rcases arc_curve h hsys d with ⟨k, hd, -, he⟩ | ⟨j, hd, -⟩
    exacts [he.trans hd.2.symm, absurd hA hd.1]
  faceNext_mem := faceNext_mem h
  base_mem := (h.2.2.2.2.2.2.2 (p₀, 0)).2 h.2.2.2.2.2.2.1
  hasSmallFaces := hs

/-- **An arc of a β-circle stays on it.** -/
theorem up_edge_of_isCurveSystem (d : Fin m × ZMod 4) (hA : ¬IsAlphaEnd p₀ d) :
    up (edge d).1 = up d.1 := by
  rcases arc_curve h hsys d with ⟨k, hd, -⟩ | ⟨j, hd, -, he⟩
  exacts [absurd hd.1 hA, he.trans hd.2.symm]

end FloerTheory.BorderedUniqueness.Stabilised

end
