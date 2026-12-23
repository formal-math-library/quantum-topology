import Canon.Lemmas.Khovanov.ArcAlgebra.MatchingParity

/-!
# Nested arcs in one circle of two matchings

Two non-crossing perfect matchings `a` and `b` of the same points, drawn below and above the
line, form disjoint circles.  If a circle contains two nested arcs of `a`, then some circle
contains an arc of `a` and the arc directly around it.  A directly nested pair of arcs can be
replaced by two neighbouring arcs.

## Main definitions

* `NoncrossingMatching.circleSetoid a b`: two points lie on one circle of `a` and `b`.
* `NoncrossingMatching.IsParentArc g x u`: the arc at the left end `x` lies directly around the
  arc at the left end `u`.
* `NoncrossingMatching.unnest g x u`: the matching with these two arcs reconnected side by side.

## Main results

* `NoncrossingMatching.exists_isParentArc_rel`: nested arcs on one circle give directly nested
  arcs on one circle.
* `NoncrossingMatching.IsParentArc.eq`: an arc has at most one arc directly around it.
* `NoncrossingMatching.IsParentArc.isNoncrossing_unnest`: the reconnected matching is
  non-crossing.
-/

namespace NoncrossingMatching

variable {α : Type*} [LinearOrder α] {a b g : α → α}

/-- Two points are on one circle of the matchings `a` and `b` when arcs of `a` and of `b` connect
them. -/
def circleSetoid (a b : α → α) : Setoid α :=
  Relation.EqvGen.setoid fun i j => a i = j ∨ b i = j

omit [LinearOrder α] in
/-- A point is on the circle of its partner in the first matching. -/
theorem circleSetoid_left (a b : α → α) (i : α) : circleSetoid a b i (a i) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

omit [LinearOrder α] in
/-- A point is on the circle of its partner in the second matching. -/
theorem circleSetoid_right (a b : α → α) (i : α) : circleSetoid a b i (b i) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

omit [LinearOrder α] in
/-- A function that is constant on the arcs of two matchings is constant on their circles. -/
theorem apply_eq_of_circleSetoid {X : Type*} {f : α → X} (ha : ∀ i, f (a i) = f i)
    (hb : ∀ i, f (b i) = f i) {i j : α} (h : circleSetoid a b i j) : f i = f j := by
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact (ha x).symm
    · exact (hb x).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The arc of `g` with left end `x` lies directly around the arc with left end `u`: it contains
it, and no third arc lies between them. -/
structure IsParentArc (g : α → α) (x u : α) : Prop where
  /-- The outer arc starts first. -/
  left_lt : x < u
  /-- The inner point is the left end of its arc. -/
  inner_lt : u < g u
  /-- The outer arc ends last. -/
  right_lt : g u < g x
  /-- No arc lies strictly between the two. -/
  minimal : ∀ w, x < w → w < u → g u < g w → ¬g w < g x

/-- An arc has at most one arc directly around it. -/
theorem IsParentArc.eq (hg : IsNoncrossing g) {x x' u : α} (h : IsParentArc g x u)
    (h' : IsParentArc g x' u) : x = x' := by
  wlog hlt : x ≤ x' generalizing x x'
  · exact (this h' h (le_of_lt (not_le.mp hlt))).symm
  by_contra hne
  have hxx' : x < x' := lt_of_le_of_ne hlt hne
  exact h.minimal x' hxx' h'.left_lt h'.right_lt
    (hg.mapsTo_Ioo hxx' (h'.left_lt.trans (h.inner_lt.trans h.right_lt))).2

/-- The matching obtained from `g` by replacing the nested arcs `(x, g x)` and `(u, g u)` by the
arcs `(x, u)` and `(g u, g x)`. -/
def unnest (g : α → α) (x u : α) : α → α := fun z =>
  if z = x then u else if z = u then x else if z = g u then g x else if z = g x then g u else g z

variable {x u : α}

/-- The reconnected matching sends the outer left end to the inner left end. -/
theorem unnest_left : unnest g x u x = u := by simp [unnest]

/-- The reconnected matching sends the inner left end to the outer left end. -/
theorem IsParentArc.unnest_inner (h : IsParentArc g x u) : unnest g x u u = x := by
  simp [unnest, h.left_lt.ne']

/-- The reconnected matching sends the inner right end to the outer right end. -/
theorem IsParentArc.unnest_innerRight (h : IsParentArc g x u) :
    unnest g x u (g u) = g x := by
  simp [unnest, (h.left_lt.trans h.inner_lt).ne', h.inner_lt.ne']

/-- The reconnected matching sends the outer right end to the inner right end. -/
theorem IsParentArc.unnest_right (h : IsParentArc g x u) : unnest g x u (g x) = g u := by
  simp [unnest, (h.left_lt.trans (h.inner_lt.trans h.right_lt)).ne',
    (h.inner_lt.trans h.right_lt).ne', h.right_lt.ne']

/-- Away from the four ends the reconnected matching is the given one. -/
theorem unnest_other {z : α} (h1 : z ≠ x) (h2 : z ≠ u) (h3 : z ≠ g u) (h4 : z ≠ g x) :
    unnest g x u z = g z := by
  simp [unnest, h1, h2, h3, h4]

omit [LinearOrder α] in
/-- A point is one of the four ends or is left alone by the reconnection. -/
theorem unnest_cases (g : α → α) (x u z : α) :
    z = x ∨ z = u ∨ z = g u ∨ z = g x ∨ (z ≠ x ∧ z ≠ u ∧ z ≠ g u ∧ z ≠ g x) := by
  tauto

/-- Reconnecting a directly nested pair of arcs gives a non-crossing perfect matching. -/
theorem IsParentArc.isNoncrossing_unnest (hg : IsNoncrossing g) (h : IsParentArc g x u) :
    IsNoncrossing (unnest g x u) := by
  obtain ⟨h1, h2, h3⟩ := id hg
  have hxu := h.left_lt
  have hu := h.inner_lt
  have hux := h.right_lt
  refine ⟨fun z => ?_, fun z => ?_, fun y z hyz hz hz' => ?_⟩
  · rcases unnest_cases g x u z with rfl | rfl | rfl | rfl | ⟨d1, d2, d3, d4⟩
    · rw [unnest_left, h.unnest_inner]
    · rw [h.unnest_inner, unnest_left]
    · rw [h.unnest_innerRight, h.unnest_right]
    · rw [h.unnest_right, h.unnest_innerRight]
    · rw [unnest_other d1 d2 d3 d4, unnest_other ?_ ?_ ?_ ?_, h1]
      · exact fun e => d4 (by rw [← e, h1])
      · exact fun e => d3 (by rw [← e, h1])
      · exact fun e => d2 (by simpa [h1] using congrArg g e)
      · exact fun e => d1 (by simpa [h1] using congrArg g e)
  · rcases unnest_cases g x u z with rfl | rfl | rfl | rfl | ⟨d1, d2, d3, d4⟩
    · rw [unnest_left]; exact hxu.ne'
    · rw [h.unnest_inner]; exact hxu.ne
    · rw [h.unnest_innerRight]; exact hux.ne'
    · rw [h.unnest_right]; exact hux.ne
    · rw [unnest_other d1 d2 d3 d4]; exact h2 z
  · -- a point under the outer arc but not under the inner one is matched on its own side
    have hout : ∀ {p : α}, x < p → p < g x → p ≠ u → p ≠ g u →
        ¬(u < p ∧ p < g u) → ((p < u → g p < u) ∧ (g u < p → g u < g p)) := by
      intro p hxp hpx hpu hpu' hout'
      have hp := hg.mapsTo_Ioo hxp hpx
      refine ⟨fun hlt => ?_, fun hlt => ?_⟩
      · by_contra hle
        have hne : g p ≠ u := fun e => hpu' (by rw [← e, h1])
        have hup : u < g p := lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hne)
        have hup' : g u < g p := by
          by_contra hle'
          have hne' : g p ≠ g u := fun e => hpu (by simpa [h1] using congrArg g e)
          have := hg.mapsTo_Ioo hup (lt_of_le_of_ne (not_lt.mp hle') hne')
          rw [h1] at this
          exact absurd this.1 (not_lt.mpr hlt.le)
        exact h.minimal p hxp hlt hup' hp.2
      · by_contra hle
        have hne' : g p ≠ g u := fun e => hpu (by simpa [h1] using congrArg g e)
        have hgp : g p < g u := lt_of_le_of_ne (not_lt.mp hle) hne'
        have hgp' : g p < u := by
          by_contra hle'
          have hne : g p ≠ u := fun e => hpu' (by rw [← e, h1])
          have := hg.mapsTo_Ioo (lt_of_le_of_ne (not_lt.mp hle') (Ne.symm hne)) hgp
          rw [h1] at this
          exact absurd this.2 (not_lt.mpr hlt.le)
        exact h.minimal (g p) hp.1 hgp' (by rwa [h1]) (by rwa [h1])
    -- no arc of the reconnected matching interlaces one of the new arcs
    rcases unnest_cases g x u y with e | e | e | e | ⟨c1, c2, c3, c4⟩
    · rw [e] at hyz hz'
      rw [e, unnest_left] at hz
      rw [unnest_left] at hz'
      have hzx : z < g x := hz.trans (hu.trans hux)
      rw [unnest_other hyz.ne' hz.ne (hz.trans hu).ne hzx.ne] at hz'
      exact absurd ((hout hyz hzx hz.ne (hz.trans hu).ne fun e => absurd e.1
        (not_lt.mpr hz.le)).1 hz) (not_lt.mpr hz'.le)
    · rw [e] at hyz
      rw [e, h.unnest_inner] at hz
      exact absurd (hxu.trans hyz) (not_lt.mpr hz.le)
    · rw [e] at hyz hz'
      rw [e, h.unnest_innerRight] at hz
      rw [h.unnest_innerRight] at hz'
      have hxz : x < z := (hxu.trans hu).trans hyz
      rw [unnest_other hxz.ne' (hu.trans hyz).ne' hyz.ne' hz.ne] at hz'
      exact absurd (hg.mapsTo_Ioo hxz hz).2 (not_lt.mpr hz'.le)
    · rw [e] at hyz
      rw [e, h.unnest_right] at hz
      exact absurd (hux.trans hyz) (not_lt.mpr hz.le)
    · rw [unnest_other c1 c2 c3 c4] at hz hz'
      rcases unnest_cases g x u z with e | e | e | e | ⟨d1, d2, d3, d4⟩
      · rw [e, unnest_left] at hz'
        rw [e] at hyz hz
        have hlt' : g y < g x := hz'.trans (hu.trans hux)
        exact h3 y x hyz hz hlt'
      · rw [e, h.unnest_inner] at hz'
        rw [e] at hz
        exact absurd ((hxu.trans' hz').trans_le' hz.le) (lt_irrefl _)
      · rw [e, h.unnest_innerRight] at hz'
        rw [e] at hyz hz
        have hxy : x < y := by
          by_contra hle
          exact h3 y x (lt_of_le_of_ne (not_lt.mp hle) c1) ((hxu.trans hu).trans hz) hz'
        have hgy : g y < g x := hz'
        have hyx : y < g x := hyz.trans hux
        by_cases hin : u < y
        · exact absurd (hg.mapsTo_Ioo hin hyz).2 (not_lt.mpr hz.le)
        · have hyu : y < u := lt_of_le_of_ne (not_lt.mp hin) c2
          exact absurd ((hout hxy hyx c2 c3 fun e => absurd e.1 (not_lt.mpr hyu.le)).1 hyu)
            (not_lt.mpr (hu.trans hz).le)
      · rw [e, h.unnest_right] at hz'
        rw [e] at hz
        exact absurd ((hux.trans' hz').trans_le' hz.le) (lt_irrefl _)
      · rw [unnest_other d1 d2 d3 d4] at hz'
        exact h3 y z hyz hz hz'

variable [Fintype α]

/-- The points on the circle of `i`. -/
noncomputable def circlePoints (a b : α → α) (i : α) : Finset α := by
  classical exact Finset.univ.filter fun j => circleSetoid a b i j

omit [LinearOrder α] in
/-- A point belongs to the circle of `i` exactly if arcs connect it with `i`. -/
theorem mem_circlePoints {i j : α} : j ∈ circlePoints a b i ↔ circleSetoid a b i j := by
  simp [circlePoints]

omit [LinearOrder α] in
/-- A circle is closed under the first matching. -/
theorem circlePoints_left_closed {i j : α} (h : j ∈ circlePoints a b i) :
    a j ∈ circlePoints a b i :=
  mem_circlePoints.mpr (Setoid.trans' _ (mem_circlePoints.mp h) (circleSetoid_left a b j))

omit [LinearOrder α] in
/-- A circle is closed under the second matching. -/
theorem circlePoints_right_closed {i j : α} (h : j ∈ circlePoints a b i) :
    b j ∈ circlePoints a b i :=
  mem_circlePoints.mpr (Setoid.trans' _ (mem_circlePoints.mp h) (circleSetoid_right a b j))

omit [Fintype α] in
/-- Along a circle that avoids a set closed under both matchings, the parity of the number of
points of the set to the left is constant. -/
theorem parity_eq_of_circleSetoid (ha : IsNoncrossing a) (hb : IsNoncrossing b) (S : Finset α)
    (hSa : ∀ i ∈ S, a i ∈ S) (hSb : ∀ i ∈ S, b i ∈ S) {i j : α} (h : circleSetoid a b i j) :
    (i ∈ S ↔ j ∈ S) ∧
      (i ∉ S → (S.filter (· < i)).card % 2 = (S.filter (· < j)).card % 2) := by
  induction h with
  | rel p q h =>
    rcases h with rfl | rfl
    · exact ⟨⟨hSa p, fun h => by simpa [ha.1] using hSa _ h⟩,
        fun hp => ha.card_filter_lt_parity S hSa hp⟩
    · exact ⟨⟨hSb p, fun h => by simpa [hb.1] using hSb _ h⟩,
        fun hp => hb.card_filter_lt_parity S hSb hp⟩
  | refl => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun h => (ih.2 fun h' => h (ih.1.mp h')).symm⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun h => (ih1.2 h).trans (ih2.2 fun h' => h (ih1.1.mpr h'))⟩

/-- If two nested arcs of `a` lie on one circle of `a` and `b`, then some circle contains two
arcs of `a` with one directly around the other. -/
theorem exists_isParentArc_rel (ha : IsNoncrossing a) (hb : IsNoncrossing b) {x u : α}
    (hxu : x < u) (hu : u < a u) (hux : a u < a x) (hrel : circleSetoid a b x u) :
    ∃ x' u', IsParentArc a x' u' ∧ circleSetoid a b x' u' := by
  classical
  -- induction on the arcs between the two
  suffices key : ∀ n, ∀ x u, x < u → u < a u → a u < a x → circleSetoid a b x u →
      (Finset.univ.filter fun w => x < w ∧ w < u ∧ a u < a w ∧ a w < a x).card = n →
      ∃ x' u', IsParentArc a x' u' ∧ circleSetoid a b x' u' from key _ x u hxu hu hux hrel rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x u hxu hu hux hrel hn
  set K := Finset.univ.filter fun w => x < w ∧ w < u ∧ a u < a w ∧ a w < a x with hK
  rcases K.eq_empty_or_nonempty with he | ⟨w, hw⟩
  · refine ⟨x, u, ⟨hxu, hu, hux, fun w h1 h2 h3 h4 => ?_⟩, hrel⟩
    exact Finset.notMem_empty w (he ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1, h2, h3, h4⟩)
  have hwK := (Finset.mem_filter.mp hw).2
  have hsub : ∀ p q, x ≤ p → q ≤ u → a u ≤ a q → a p ≤ a x → (∃ r ∈ K, r = p ∨ r = q) →
      (Finset.univ.filter fun z => p < z ∧ z < q ∧ a q < a z ∧ a z < a p).card < n := by
    intro p q h1 h2 h3 h4 ⟨r, hr, hrpq⟩
    rw [← hn]
    refine Finset.card_lt_card ⟨fun z hz => ?_, fun hss => ?_⟩
    · obtain ⟨-, e1, e2, e3, e4⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, h1.trans_lt e1, e2.trans_le h2,
        h3.trans_lt e3, e4.trans_le h4⟩
    · obtain ⟨-, e1, e2, -, -⟩ := Finset.mem_filter.mp (hss hr)
      rcases hrpq with rfl | rfl
      · exact lt_irrefl _ e1
      · exact lt_irrefl _ e2
  by_cases hwx : circleSetoid a b x w
  · exact ih _ (hsub x w le_rfl hwK.2.1.le hwK.2.2.1.le le_rfl ⟨w, hw, Or.inr rfl⟩) x w hwK.1
      (hwK.2.1.trans (hu.trans hwK.2.2.1)) hwK.2.2.2 hwx rfl
  set S := circlePoints a b w with hS
  have hxS : x ∉ S := fun h => hwx (Setoid.symm' _ (mem_circlePoints.mp h))
  have hpar := (parity_eq_of_circleSetoid ha hb S (fun _ => circlePoints_left_closed)
    (fun _ => circlePoints_right_closed) hrel).2 hxS
  -- the circle of `w` meets the interval between `x` and `u` an even number of times
  have hsplit : S.filter (· < u) = S.filter (· < x) ∪ S.filter (fun q => x < q ∧ q < u) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hq, hlt⟩
      rcases lt_trichotomy q x with h | h | h
      · exact Or.inl ⟨hq, h⟩
      · exact absurd (h ▸ hq) hxS
      · exact Or.inr ⟨hq, h, hlt⟩
    · rintro (⟨hq, h⟩ | ⟨hq, -, h⟩)
      · exact ⟨hq, h.trans hxu⟩
      · exact ⟨hq, h⟩
  have hdisj : Disjoint (S.filter (· < x)) (S.filter fun q => x < q ∧ q < u) :=
    Finset.disjoint_left.mpr fun q h1 h2 =>
      absurd (Finset.mem_filter.mp h2).2.1 (not_lt.mpr (Finset.mem_filter.mp h1).2.le)
  rw [hsplit, Finset.card_union_of_disjoint hdisj] at hpar
  have hclosed : ∀ q, x < q → q < u → ¬(a u < a q ∧ a q < a x) → x < a q ∧ a q < u := by
    intro q hxq hqu hnot
    have hq := ha.mapsTo_Ioo hxq ((hqu.trans hu).trans hux)
    refine ⟨hq.1, ?_⟩
    by_contra hle
    have hne : a q ≠ u := fun e => (hqu.trans hu).ne (by rw [← e, ha.1])
    have hne' : a q ≠ a u := fun e => hqu.ne (by simpa [ha.1] using congrArg a e)
    have hle' : a q < a u := by
      by_contra h
      exact hnot ⟨lt_of_le_of_ne (not_lt.mp h) hne'.symm, hq.2⟩
    exact ha.2.2 q u hqu (lt_of_le_of_ne (not_lt.mp hle) hne.symm) hle'
  obtain ⟨r, hr⟩ := even_card_of_closed ha.1 ha.2.1
    (S.filter fun q => (x < q ∧ q < u) ∧ ¬(a u < a q ∧ a q < a x)) <| by
      intro q hq
      obtain ⟨hqS, ⟨h1, h2⟩, h3⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨circlePoints_left_closed hqS, hclosed q h1 h2 h3, ?_⟩
      rw [ha.1]
      exact fun h => absurd (h2.trans hu) (not_lt.mpr h.1.le)
  have hkey : (S.filter fun q => x < q ∧ q < u).card =
      (S.filter fun q => (x < q ∧ q < u) ∧ (a u < a q ∧ a q < a x)).card +
      (S.filter fun q => (x < q ∧ q < u) ∧ ¬(a u < a q ∧ a q < a x)).card := by
    rw [← Finset.card_filter_add_card_filter_not (fun q => a u < a q ∧ a q < a x),
      Finset.filter_filter, Finset.filter_filter]
  have heven : Even (S.filter fun q => (x < q ∧ q < u) ∧ (a u < a q ∧ a q < a x)).card := by
    rw [Nat.even_iff]
    omega
  -- so a second arc between them lies on the circle of `w`
  obtain ⟨w', hw', hne⟩ : ∃ w' ∈ S.filter (fun q => (x < q ∧ q < u) ∧ (a u < a q ∧ a q < a x)),
      w' ≠ w := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have hsingle : S.filter (fun q => (x < q ∧ q < u) ∧ (a u < a q ∧ a q < a x)) = {w} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_circlePoints.mpr (Setoid.refl' _ w), ⟨hwK.1, hwK.2.1⟩, hwK.2.2⟩, hall⟩
    rw [hsingle, Finset.card_singleton] at heven
    exact Nat.not_even_one heven
  obtain ⟨hw'S, ⟨h1, h2⟩, h3, h4⟩ := Finset.mem_filter.mp hw'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hn' := (ha.mapsTo_Ioo hlt ((hwK.2.1.trans hu).trans h3)).2
    exact ih _ (hsub w' w h1.le hwK.2.1.le hwK.2.2.1.le h4.le ⟨w, hw, Or.inr rfl⟩) w' w hlt
      (hwK.2.1.trans (hu.trans hwK.2.2.1)) hn' (Setoid.symm' _ (mem_circlePoints.mp hw'S)) rfl
  · have hn' := (ha.mapsTo_Ioo hlt ((h2.trans hu).trans hwK.2.2.1)).2
    exact ih _ (hsub w w' hwK.1.le h2.le h3.le hwK.2.2.2.le ⟨w, hw, Or.inl rfl⟩) w w' hlt
      (h2.trans (hu.trans h3)) hn' (mem_circlePoints.mp hw'S) rfl

end NoncrossingMatching
