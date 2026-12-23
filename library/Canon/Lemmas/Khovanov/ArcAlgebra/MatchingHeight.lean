import Canon.Lemmas.Khovanov.ArcAlgebra.MatchingNesting

/-!
# The height order on crossingless matchings

The height of a matching at a point counts the arcs over the gap after it.  For two matchings
without nested arcs of the first on a common circle the height of the first is at most that of the
second.  Ordering the matchings by the total height gives the order used to build the union of
Khovanov's tori `S_a` one at a time: the part of `S_a` met by the earlier tori is the union of
the diagonals of the directly nested pairs of arcs of `a`.

## Main definitions

* `NoncrossingMatching.height g p`: the number of arcs over the gap after `p`.
* `NoncrossingMatching.totalHeight g`: the sum of the heights.

## Main results

* `NoncrossingMatching.height_le`: the comparison of heights.
* `NoncrossingMatching.eq_of_height_eq`: the heights determine the matching.
* `NoncrossingMatching.IsParentArc.totalHeight_unnest_lt`: reconnecting lowers the total height.
* `NoncrossingMatching.exists_isParentArc_of_totalHeight_le`: a function constant on the arcs of
  `a` and of another matching that is not higher takes one value on two directly nested arcs.
-/

namespace NoncrossingMatching

variable {α : Type*} [LinearOrder α] [Fintype α] {a b g : α → α}

/-- The number of arcs of `g` over the gap after the point `p`. -/
def height (g : α → α) (p : α) : ℕ :=
  (Finset.univ.filter fun q => q ≤ p ∧ p < g q).card

/-- The sum of the heights of a matching. -/
def totalHeight (g : α → α) : ℕ :=
  ∑ p, height g p

/-- If no two nested arcs of `a` share a circle of `a` and `b`, the height of `a` is at most that
of `b`. -/
theorem height_le (ha : IsNoncrossing a) (hb : IsNoncrossing b)
    (hflat : ∀ x u, x < u → u < a u → a u < a x → ¬circleSetoid a b x u) (p : α) :
    height a p ≤ height b p := by
  classical
  -- a circle with an arc of `a` over the gap has an arc of `b` over it
  have hex : ∀ q, q ≤ p → p < a q →
      ∃ r, (r ≤ p ∧ p < b r) ∧ circleSetoid a b q r := by
    intro q hq hq'
    by_contra hno
    simp only [not_exists, not_and, and_imp] at hno
    set C := (circlePoints a b q).filter (· ≤ p) with hC
    have hevenb : Even C.card := by
      refine even_card_of_closed hb.1 hb.2.1 C fun r hr => ?_
      obtain ⟨hrC, hrp⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨circlePoints_right_closed hrC, ?_⟩
      exact not_lt.mp fun h => hno r hrp h (mem_circlePoints.mp hrC)
    have hevena : Even (C.erase q).card := by
      refine even_card_of_closed ha.1 ha.2.1 _ fun r hr => ?_
      obtain ⟨hrq, hrC'⟩ := Finset.mem_erase.mp hr
      obtain ⟨hrC, hrp⟩ := Finset.mem_filter.mp hrC'
      refine Finset.mem_erase.mpr ⟨fun e => absurd hrp (not_le.mpr ?_),
        Finset.mem_filter.mpr ⟨circlePoints_left_closed hrC, ?_⟩⟩
      · rw [← ha.1 r, e]; exact hq'
      · by_contra hlt
        rw [not_le] at hlt
        have hrel := mem_circlePoints.mp hrC
        rcases lt_or_gt_of_ne hrq with hlt' | hlt'
        · exact hflat r q hlt' (hq.trans_lt hq')
            (ha.mapsTo_Ioo hlt' (hq.trans_lt hlt)).2 (Setoid.symm' _ hrel)
        · exact hflat q r hlt' (hrp.trans_lt hlt) (ha.mapsTo_Ioo hlt' (hrp.trans_lt hq')).2 hrel
    have hqC : q ∈ C := Finset.mem_filter.mpr ⟨mem_circlePoints.mpr (Setoid.refl' _ q), hq⟩
    rw [← Finset.card_erase_add_one hqC, Nat.even_add_one] at hevenb
    exact hevenb hevena
  choose r hr hrel using hex
  refine Finset.card_le_card_of_injOn
    (fun q => if h : q ≤ p ∧ p < a q then r q h.1 h.2 else q) ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    rw [dif_pos hq]
    exact hr q hq.1 hq.2
  · intro q hq q' hq' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq hq'
    simp only [dif_pos hq, dif_pos hq'] at he
    by_contra hne
    have hqq' : circleSetoid a b q q' :=
      Setoid.trans' _ (hrel q hq.1 hq.2) (he ▸ Setoid.symm' _ (hrel q' hq'.1 hq'.2))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hflat q q' hlt (hq'.1.trans_lt hq'.2) (ha.mapsTo_Ioo hlt (hq'.1.trans_lt hq.2)).2 hqq'
    · exact hflat q' q hlt (hq.1.trans_lt hq.2) (ha.mapsTo_Ioo hlt (hq.1.trans_lt hq'.2)).2
        (Setoid.symm' _ hqq')

/-- The points up to `p` are the left ends of arcs over the gap after `p` and twice the right
ends up to `p`. -/
theorem card_le_eq (hg : IsNoncrossing g) (p : α) :
    (Finset.univ.filter fun q => q ≤ p).card =
      height g p + 2 * (Finset.univ.filter fun q => q ≤ p ∧ g q < q).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun q => q ≤ p)
    (fun q => p < g q)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hT : ∀ q ∈ (Finset.univ.filter fun q => q ≤ p ∧ ¬p < g q),
      g q ∈ Finset.univ.filter fun q => q ≤ p ∧ ¬p < g q := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq ⊢
    rw [hg.1]
    exact ⟨hq.2, hq.1⟩
  have hclose : Finset.univ.filter (fun q => q ≤ p ∧ g q < q) =
      (Finset.univ.filter fun q => q ≤ p ∧ ¬p < g q).filter fun q => g q < q := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => ⟨⟨h.1, h.2.le.trans h.1⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hopen : ((Finset.univ.filter fun q => q ≤ p ∧ ¬p < g q).filter fun q => ¬g q < q) =
      ((Finset.univ.filter fun q => q ≤ p ∧ ¬p < g q).filter fun q => g q < q).image g := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hq, hlt⟩
      exact ⟨g q, ⟨Finset.mem_filter.mp (hT q (Finset.mem_filter.mpr hq)),
        by rw [hg.1]; exact (hg.lt_or_gt q).resolve_right hlt⟩, hg.1 q⟩
    · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
      exact ⟨Finset.mem_filter.mp (hT y (Finset.mem_filter.mpr hy)),
        by rw [hg.1]; exact not_lt.mpr hlt.le⟩
  have hsplit' := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q => q ≤ p ∧ ¬p < g q) (fun q => g q < q)
  rw [hopen, Finset.card_image_of_injective _ (Function.LeftInverse.injective hg.1),
    ← hclose] at hsplit'
  unfold height
  omega

/-- Two non-crossing perfect matchings with the same heights are equal. -/
theorem eq_of_height_eq (ha : IsNoncrossing a) (hb : IsNoncrossing b)
    (h : ∀ p, height a p = height b p) : a = b := by
  classical
  have hcount : ∀ p, (Finset.univ.filter fun q => q ≤ p ∧ a q < q).card =
      (Finset.univ.filter fun q => q ≤ p ∧ b q < q).card := fun p => by
    have e1 := card_le_eq ha p
    have e2 := card_le_eq hb p
    have := h p
    omega
  have hend : ∀ p, a p < p ↔ b p < p := by
    intro p
    induction p using WellFoundedLT.induction with
    | ind p ih =>
    have hlt : (Finset.univ.filter fun q => q < p ∧ a q < q) =
        Finset.univ.filter fun q => q < p ∧ b q < q := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hq => ⟨hq.1, (ih q hq.1).mp hq.2⟩, fun hq => ⟨hq.1, (ih q hq.1).mpr hq.2⟩⟩
    have hsplit : ∀ g : α → α, (Finset.univ.filter fun q => q ≤ p ∧ g q < q).card =
        (Finset.univ.filter fun q => q < p ∧ g q < q).card + if g p < p then 1 else 0 := by
      intro g
      by_cases hp : g p < p
      · rw [if_pos hp, ← Finset.card_insert_of_notMem (a := p)
          (s := Finset.univ.filter fun q => q < p ∧ g q < q) (by simp)]
        congr 1
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        refine ⟨fun hq => hq.1.eq_or_lt.imp_right fun e => ⟨e, hq.2⟩, ?_⟩
        rintro (rfl | hq)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨hq.1.le, hq.2⟩
      · rw [if_neg hp, add_zero]
        congr 1
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hq => ⟨hq.1.lt_of_ne fun e => hp (e ▸ hq.2), hq.2⟩,
          fun hq => ⟨hq.1.le, hq.2⟩⟩
    have := hcount p
    rw [hsplit a, hsplit b, hlt] at this
    by_cases h1 : a p < p <;> by_cases h2 : b p < p <;> simp [h1, h2] at this ⊢
  have hclose : ∀ q, a q < q → a q = b q := by
    intro q
    induction q using WellFoundedLT.induction with
    | ind q ih =>
    intro hq
    have hq' : b q < q := (hend q).mp hq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hnot : ¬a (b q) < b q := fun e => by
        have e' := (hend (b q)).mp e
        rw [hb.1] at e'
        exact absurd hq' (not_lt.mpr e'.le)
      have hin := ha.mapsTo_Ioo hlt (by rw [ha.1]; exact hq')
      rw [ha.1] at hin
      have hopen : b q < a (b q) := (ha.lt_or_gt (b q)).resolve_right hnot
      have e := ih (a (b q)) hin.2 (by rw [ha.1]; exact hopen)
      rw [ha.1] at e
      exact hin.2.ne (by simpa [hb.1] using congrArg b e.symm)
    · have hnot : ¬b (a q) < a q := fun e => by
        have e' := (hend (a q)).mpr e
        rw [ha.1] at e'
        exact absurd hq (not_lt.mpr e'.le)
      have hin := hb.mapsTo_Ioo hlt (by rw [hb.1]; exact hq)
      rw [hb.1] at hin
      have hopen : a q < b (a q) := (hb.lt_or_gt (a q)).resolve_right hnot
      have hc : a (b (a q)) < b (a q) := (hend _).mpr (by rw [hb.1]; exact hopen)
      have e := ih (b (a q)) hin.2 hc
      rw [hb.1] at e
      exact hin.2.ne (by simpa [ha.1] using congrArg a e)
  funext q
  rcases ha.lt_or_gt q with hq | hq
  · have e := hclose (a q) (by rwa [ha.1])
    rw [ha.1] at e
    conv_rhs => rw [e, hb.1]
  · exact hclose q hq

variable {x u : α}

/-- Reconnecting a directly nested pair of arcs strictly lowers the total height. -/
theorem IsParentArc.totalHeight_unnest_lt (hg : IsNoncrossing g) (h : IsParentArc g x u) :
    totalHeight (unnest g x u) < totalHeight g := by
  have hg' := h.isNoncrossing_unnest hg
  have hflat : ∀ y z, y < z → z < unnest g x u z → unnest g x u z < unnest g x u y →
      ¬circleSetoid (unnest g x u) g y z := by
    intro y z hyz hz hzy hrel
    -- the circles are the four reconnected ends and the pairs of the other arcs
    have hfour : ∀ {i j}, circleSetoid (unnest g x u) g i j →
        (i ≠ x ∧ i ≠ u ∧ i ≠ g u ∧ i ≠ g x) → j = i ∨ j = g i := by
      intro i j hij
      suffices h' : ((i ≠ x ∧ i ≠ u ∧ i ≠ g u ∧ i ≠ g x) ∨ (j ≠ x ∧ j ≠ u ∧ j ≠ g u ∧ j ≠ g x)) →
          j = i ∨ j = g i from fun hi => h' (Or.inl hi)
      induction hij with
      | rel p q hpq =>
        intro hd
        rcases hpq with rfl | rfl
        · rcases unnest_cases g x u p with rfl | rfl | rfl | rfl | ⟨d1, d2, d3, d4⟩
          · simp [unnest_left] at hd
          · simp [h.unnest_inner] at hd
          · simp [h.unnest_innerRight] at hd
          · simp [h.unnest_right] at hd
          · exact Or.inr (unnest_other d1 d2 d3 d4)
        · exact Or.inr rfl
      | refl => exact fun _ => Or.inl rfl
      | symm p q _ ih =>
        intro hd
        rcases ih hd.symm with e | e
        · exact Or.inl e.symm
        · exact Or.inr (by rw [e, hg.1])
      | trans p q r _ _ ih1 ih2 =>
        intro hd
        have hmid : q ≠ x ∧ q ≠ u ∧ q ≠ g u ∧ q ≠ g x := by
          rcases hd with hd | hd
          · rcases ih1 (Or.inl hd) with rfl | rfl
            · exact hd
            · refine ⟨fun e => hd.2.2.2 (by rw [← e, hg.1]), fun e => hd.2.2.1 (by rw [← e, hg.1]),
                fun e => hd.2.1 (by simpa [hg.1] using congrArg g e),
                fun e => hd.1 (by simpa [hg.1] using congrArg g e)⟩
          · rcases ih2 (Or.inr hd) with e | e
            · exact e ▸ hd
            · refine ⟨fun e' => hd.2.2.2 (by rw [e, e']), fun e' => hd.2.2.1 (by rw [e, e']),
                fun e' => hd.2.1 (by rw [e, e', hg.1]), fun e' => hd.1 (by rw [e, e', hg.1])⟩
        rcases ih1 (Or.inr hmid) with e1 | e1 <;> rcases ih2 (Or.inl hmid) with e2 | e2
        · exact Or.inl (e2.trans e1)
        · exact Or.inr (by rw [e2, e1])
        · exact Or.inr (e2.trans e1)
        · exact Or.inl (by rw [e2, e1, hg.1])
    rcases unnest_cases g x u y with ey | ey | ey | ey | ⟨d1, d2, d3, d4⟩
    · rw [ey, unnest_left] at hzy
      rw [ey] at hyz
      rcases unnest_cases g x u z with ez | ez | ez | ez | ⟨c1, c2, c3, c4⟩
      · exact hyz.ne' ez
      · rw [ez, h.unnest_inner] at hz; exact absurd h.left_lt (not_lt.mpr hz.le)
      · rw [ez, h.unnest_innerRight] at hzy
        exact absurd (h.inner_lt.trans h.right_lt) (not_lt.mpr hzy.le)
      · rw [ez, h.unnest_right] at hzy; exact absurd h.inner_lt (not_lt.mpr hzy.le)
      · rcases hfour (Setoid.symm' _ hrel) ⟨c1, c2, c3, c4⟩ with e | e
        · exact c1 (e.symm.trans ey)
        · exact c4 (by rw [← hg.1 z, ← e, ey])
    · rw [ey, h.unnest_inner] at hzy
      rw [ey] at hyz
      exact absurd ((hyz.trans hz).trans hzy) (not_lt.mpr h.left_lt.le)
    · rw [ey, h.unnest_innerRight] at hzy
      rw [ey] at hyz
      rcases unnest_cases g x u z with ez | ez | ez | ez | ⟨c1, c2, c3, c4⟩
      · exact absurd (h.left_lt.trans h.inner_lt) (not_lt.mpr (ez ▸ hyz).le)
      · exact absurd h.inner_lt (not_lt.mpr (ez ▸ hyz).le)
      · exact hyz.ne' ez
      · rw [ez, h.unnest_right] at hz; exact absurd h.right_lt (not_lt.mpr hz.le)
      · rcases hfour (Setoid.symm' _ hrel) ⟨c1, c2, c3, c4⟩ with e | e
        · exact c3 (e.symm.trans ey)
        · exact c2 (by rw [← hg.1 z, ← e, ey, hg.1])
    · rw [ey, h.unnest_right] at hzy
      rw [ey] at hyz
      exact absurd ((hyz.trans hz).trans hzy) (not_lt.mpr h.right_lt.le)
    · rcases hfour hrel ⟨d1, d2, d3, d4⟩ with e | e
      · exact hyz.ne' e
      · have : unnest g x u y = g y := unnest_other d1 d2 d3 d4
        rw [← e] at this
        exact (hz.trans hzy).ne' this
  refine lt_of_le_of_ne (Finset.sum_le_sum fun p _ => height_le hg' hg hflat p) fun e => ?_
  have heq := (Finset.sum_eq_sum_iff_of_le fun p _ => height_le hg' hg hflat p).mp e
  have := congrFun (eq_of_height_eq hg' hg fun p => heq p (Finset.mem_univ p)) x
  rw [unnest_left] at this
  exact (h.inner_lt.trans h.right_lt).ne this

omit [Fintype α] in
/-- A function constant on the arcs of `g` is constant on those of the reconnected matching if
and only if it takes one value on the two arcs. -/
theorem IsParentArc.constant_unnest_iff {X : Type*} {f : α → X} (h : IsParentArc g x u)
    (hf : ∀ i, f (g i) = f i) : (∀ i, f (unnest g x u i) = f i) ↔ f x = f u := by
  constructor
  · intro h'
    have := h' x
    rw [unnest_left] at this
    exact this.symm
  · intro he z
    rcases unnest_cases g x u z with rfl | rfl | rfl | rfl | ⟨d1, d2, d3, d4⟩
    · rw [unnest_left, he]
    · rw [h.unnest_inner, he]
    · rw [h.unnest_innerRight, hf, hf, he]
    · rw [h.unnest_right, hf, hf, he]
    · rw [unnest_other d1 d2 d3 d4, hf]

/-- Let `b` be a matching other than `a` whose total height is not larger.  A function that is
constant on the arcs of both takes one value on two arcs of `a` with one directly around the
other. -/
theorem exists_isParentArc_of_totalHeight_le (ha : IsNoncrossing a) (hb : IsNoncrossing b)
    (hne : b ≠ a) (hle : totalHeight b ≤ totalHeight a) {X : Type*} {f : α → X}
    (hfa : ∀ i, f (a i) = f i) (hfb : ∀ i, f (b i) = f i) :
    ∃ x u, IsParentArc a x u ∧ f x = f u := by
  by_contra hno
  have hflat : ∀ x u, x < u → u < a u → a u < a x → ¬circleSetoid a b x u := by
    intro x u h1 h2 h3 h4
    obtain ⟨x', u', hp, hr⟩ := exists_isParentArc_rel ha hb h1 h2 h3 h4
    exact hno ⟨x', u', hp, apply_eq_of_circleSetoid hfa hfb hr⟩
  have hh := height_le ha hb hflat
  have heq := (Finset.sum_eq_sum_iff_of_le fun p _ => hh p).mp
    (le_antisymm (Finset.sum_le_sum fun p _ => hh p) hle)
  exact hne (eq_of_height_eq ha hb fun p => heq p (Finset.mem_univ p)).symm

end NoncrossingMatching
