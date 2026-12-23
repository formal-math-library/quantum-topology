import Canon.Topology.Knot.Khovanov.Adequate.Diagram

/-!
# The edges of a plane diagram

The edges of a plane diagram are the components of its picture with the crossings removed.  This
file shows that the edges at the crossings are the arcs of the components between consecutive
crossings: an arc of a component from one crossing to the next is open and closed in the picture
with the crossings removed, so it is an edge.  Hence an edge comes in at one branch of a crossing
only and goes out at one branch only, an edge that comes in at a crossing goes out at a crossing,
and every branch has its two legs.

## Main results

* `Khovanov.PlaneDiagram.mk_eq_mk_arc_iff`: an arc between two crossings through no crossing is
  an edge.
* `Khovanov.PlaneDiagram.LegOn.toFun_eq_of_neg_one`, `Khovanov.PlaneDiagram.LegOn.toFun_eq_of_one`:
  an edge comes in along one branch of a crossing only, and goes out along one branch only.
* `Khovanov.PlaneDiagram.LegOn.exists_legOn_one`, `Khovanov.PlaneDiagram.LegOn.exists_legOn_neg_one`:
  the other end of an edge at a crossing is at the crossing before, respectively after, on the
  component.
* `Khovanov.PlaneDiagram.prev_crossing_unique`, `Khovanov.PlaneDiagram.next_crossing_unique`: the
  crossing before and the crossing after a crossing on a component are determined.
* `Khovanov.PlaneDiagram.exists_legOn_one`, `Khovanov.PlaneDiagram.exists_legOn_neg_one`: the legs
  of a branch.
* `Khovanov.PlaneDiagram.countable_edge`: a plane diagram has countably many edges.
* `Khovanov.PlaneDiagram.IsCrossing.crossingSign_ne_zero`: the sign of a crossing is `±1`.
-/

noncomputable section

namespace Khovanov.PlaneDiagram

open Set

variable {D : PlaneDiagram}

/-- A leg of a plane diagram lies on one edge only. -/
theorem LegOn.unique {D : PlaneDiagram} {i : Fin D.n} {p : ℝ} {e : SignType} {E E' : D.Edge}
    (h : D.LegOn i p e E) (h' : D.LegOn i p e E') : E = E' := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  have hm : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨_, h1⟩ := h (min δ δ' / 2) ⟨by positivity, by linarith [min_le_left δ δ']⟩
  obtain ⟨_, h2⟩ := h' (min δ δ' / 2) ⟨by positivity, by linarith [min_le_right δ δ']⟩
  exact h1.symm.trans h2

/-- Points of a set `S` that lie in a preconnected subset of `S` lie in one connected component
of `S`. -/
theorem connectedComponents_mk_eq_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S T : Set X} (hT : IsPreconnected T) (hTS : T ⊆ S) {p q : X} (hp : p ∈ T) (hq : q ∈ T) :
    ConnectedComponents.mk (⟨p, hTS hp⟩ : S) = ConnectedComponents.mk ⟨q, hTS hq⟩ := by
  rw [ConnectedComponents.coe_eq_coe']
  have hT' : IsPreconnected ((Subtype.val : S → X) ⁻¹' T) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hTS]
    exact hT
  exact hT'.subset_connectedComponent (show (⟨q, hTS hq⟩ : S) ∈ _ from hq) hp

/-- The plane projection of a component of a plane diagram is continuous. -/
theorem continuous_proj (D : PlaneDiagram) (i : Fin D.n) :
    Continuous fun t => (D.toFun i t).1 :=
  continuous_fst.comp (D.smooth i).continuous

/-- A component of a plane diagram takes the same value at parameters that differ by an
integer. -/
theorem toFun_add_int (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) (k : ℤ) :
    D.toFun i (t + k) = D.toFun i t := by
  have h := (D.periodic i).int_mul k t
  rwa [mul_one] at h

/-- A point of the picture that is not a crossing has one point of the diagram over it only. -/
theorem toFun_eq_of_not_mem_crossings {i j : Fin D.n} {s t : ℝ}
    (h : (D.toFun i s).1 = (D.toFun j t).1) (hx : (D.toFun i s).1 ∉ D.crossings) :
    D.toFun i s = D.toFun j t := by
  by_contra hne
  exact hx ⟨i, j, s, t, rfl, h.symm, hne⟩

/-- The parameters of a component at which it passes through a crossing form a closed set. -/
theorem isClosed_crossingParams (D : PlaneDiagram) (i : Fin D.n) :
    IsClosed {t | (D.toFun i t).1 ∈ D.crossings} :=
  D.finite.isClosed.preimage (D.continuous_proj i)

/-- An arc of a component between two crossings that passes through no crossing is open and
closed in the picture with the crossings removed. -/
theorem isClopen_arc {j : Fin D.n} {a b : ℝ}
    (ha' : (D.toFun j a).1 ∈ D.crossings) (hb' : (D.toFun j b).1 ∈ D.crossings) :
    IsClopen ((Subtype.val : ↥(D.image \ D.crossings) → ℝ × ℝ) ⁻¹'
      ((fun t => (D.toFun j t).1) '' Ioo a b)) := by
  constructor
  · -- closed: the arc is the trace of the compact arc with its ends
    have hK : IsClosed ((fun t => (D.toFun j t).1) '' Icc a b) :=
      (isCompact_Icc.image (D.continuous_proj j)).isClosed
    have : (Subtype.val : ↥(D.image \ D.crossings) → ℝ × ℝ) ⁻¹'
        ((fun t => (D.toFun j t).1) '' Ioo a b) =
        Subtype.val ⁻¹' ((fun t => (D.toFun j t).1) '' Icc a b) := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
        · rintro rfl
          exact hx.2 ha'
        · rintro rfl
          exact hx.2 hb'
    rw [this]
    exact hK.preimage continuous_subtype_val
  · -- open: the rest of the picture is the trace of a compact set
    have hK : IsClosed ((⋃ i ∈ {i : Fin D.n | i ≠ j}, (fun t => (D.toFun i t).1) '' Icc 0 1) ∪
        (fun t => (D.toFun j t).1) '' Icc b (a + 1)) := by
      refine IsClosed.union ?_ (isCompact_Icc.image (D.continuous_proj j)).isClosed
      exact (Set.toFinite _).isClosed_biUnion fun i _ =>
        (isCompact_Icc.image (D.continuous_proj i)).isClosed
    have : (Subtype.val : ↥(D.image \ D.crossings) → ℝ × ℝ) ⁻¹'
        ((fun t => (D.toFun j t).1) '' Ioo a b) =
        (Subtype.val ⁻¹' ((⋃ i ∈ {i : Fin D.n | i ≠ j}, (fun t => (D.toFun i t).1) '' Icc 0 1) ∪
        (fun t => (D.toFun j t).1) '' Icc b (a + 1)))ᶜ := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_image, mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq,
        exists_prop, not_or, not_exists, not_and]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have key : ∀ (i : Fin D.n) (t : ℝ), (D.toFun i t).1 = (D.toFun j s).1 →
            i = j ∧ ∃ k : ℤ, t = s + k := by
          intro i t h
          have h3 := toFun_eq_of_not_mem_crossings h.symm hx.2
          obtain ⟨hji, k, hk⟩ := D.eq j i s t h3
          exact ⟨hji.symm, k, hk⟩
        refine ⟨fun i hi t _ h => hi (key i t h).1, fun t ht h => ?_⟩
        obtain ⟨-, k, rfl⟩ := key j t h
        rcases le_or_gt k 0 with hk | hk
        · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk
          linarith [ht.1, hs.2]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith [ht.2, hs.1]
      · rintro ⟨h1, h2⟩
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
        obtain ⟨t, rfl⟩ := hi
        by_cases hij : i = j
        · subst hij
          -- move the parameter into `[a, a + 1)`
          set t' := t - ⌊t - a⌋ with ht'
          have e : D.toFun i t' = D.toFun i t := by
            rw [ht', sub_eq_add_neg, ← Int.cast_neg]
            exact D.toFun_add_int i t _
          have h0 : a ≤ t' := by
            have := Int.floor_le (t - a)
            rw [ht']; linarith
          have h1' : t' < a + 1 := by
            have := Int.lt_floor_add_one (t - a)
            rw [ht']; linarith
          by_cases htb : t' < b
          · have hne : t' ≠ a := by
              rintro h
              apply hx.2
              show (D.toFun i t).1 ∈ D.crossings
              rw [← e, h]
              exact ha'
            exact ⟨t', ⟨lt_of_le_of_ne h0 (Ne.symm hne), htb⟩, congrArg Prod.fst e⟩
          · exact absurd (congrArg Prod.fst e) (h2 t' ⟨not_lt.1 htb, h1'.le⟩)
        · exfalso
          have e : D.toFun i (Int.fract t) = D.toFun i t := by
            rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg]
            exact D.toFun_add_int i t _
          exact h1 i hij (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
            (congrArg Prod.fst e)
    rw [this]
    exact (hK.preimage continuous_subtype_val).isOpen_compl

/-- The points of the components of a plane diagram lie in its picture. -/
theorem proj_mem_image (D : PlaneDiagram) (i : Fin D.n) (t : ℝ) : (D.toFun i t).1 ∈ D.image :=
  mem_iUnion.2 ⟨i, t, rfl⟩

/-- An arc of a component between two crossings that passes through no crossing is an edge: a
point of the picture off the crossings lies on the edge of a point of the arc exactly when it lies
on the arc. -/
theorem mk_eq_mk_arc_iff {j : Fin D.n} {a b : ℝ}
    (ha' : (D.toFun j a).1 ∈ D.crossings) (hb' : (D.toFun j b).1 ∈ D.crossings)
    (hab : ∀ t ∈ Ioo a b, (D.toFun j t).1 ∉ D.crossings) {s : ℝ} (hs : s ∈ Ioo a b)
    (x : ↥(D.image \ D.crossings)) :
    ConnectedComponents.mk x =
        ConnectedComponents.mk ⟨(D.toFun j s).1, D.proj_mem_image j s, hab s hs⟩ ↔
      x.1 ∈ (fun t => (D.toFun j t).1) '' Ioo a b := by
  constructor
  · intro h
    exact (isClopen_arc ha' hb').connectedComponent_subset
      (show (D.toFun j s).1 ∈ (fun t => (D.toFun j t).1) '' Ioo a b from ⟨s, hs, rfl⟩)
      (ConnectedComponents.coe_eq_coe'.1 h)
  · intro h
    have hT : IsPreconnected ((fun t => (D.toFun j t).1) '' Ioo a b) :=
      isPreconnected_Ioo.image _ (D.continuous_proj j).continuousOn
    have hTS : (fun t => (D.toFun j t).1) '' Ioo a b ⊆ D.image \ D.crossings := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨D.proj_mem_image j t, hab t ht⟩
    exact connectedComponents_mk_eq_of_isPreconnected hT hTS h ⟨s, hs, rfl⟩

/-- The leg in the direction of the orientation at the start of an arc through no crossing lies
on the edge of the points of the arc. -/
theorem legOn_one_of_arc {j : Fin D.n} {a b : ℝ}
    (hab : ∀ t ∈ Ioo a b, (D.toFun j t).1 ∉ D.crossings) {s : ℝ} (hs : s ∈ Ioo a b) :
    D.LegOn j a 1 (ConnectedComponents.mk ⟨(D.toFun j s).1, D.proj_mem_image j s, hab s hs⟩) := by
  have hT : IsPreconnected ((fun t => (D.toFun j t).1) '' Ioo a b) :=
    isPreconnected_Ioo.image _ (D.continuous_proj j).continuousOn
  have hTS : (fun t => (D.toFun j t).1) '' Ioo a b ⊆ D.image \ D.crossings := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨D.proj_mem_image j t, hab t ht⟩
  refine ⟨b - a, by linarith [hs.1, hs.2], fun δ hδ => ?_⟩
  have hm : a + ((1 : SignType) : ℝ) * δ ∈ Ioo a b := by
    rw [SignType.coe_one, one_mul]
    exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  exact ⟨⟨D.proj_mem_image j _, hab _ hm⟩,
    connectedComponents_mk_eq_of_isPreconnected hT hTS ⟨_, hm, rfl⟩ ⟨s, hs, rfl⟩⟩

/-- The leg against the orientation at the end of an arc through no crossing lies on the edge of
the points of the arc. -/
theorem legOn_neg_one_of_arc {j : Fin D.n} {a b : ℝ}
    (hab : ∀ t ∈ Ioo a b, (D.toFun j t).1 ∉ D.crossings) {s : ℝ} (hs : s ∈ Ioo a b) :
    D.LegOn j b (-1)
      (ConnectedComponents.mk ⟨(D.toFun j s).1, D.proj_mem_image j s, hab s hs⟩) := by
  have hT : IsPreconnected ((fun t => (D.toFun j t).1) '' Ioo a b) :=
    isPreconnected_Ioo.image _ (D.continuous_proj j).continuousOn
  have hTS : (fun t => (D.toFun j t).1) '' Ioo a b ⊆ D.image \ D.crossings := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨D.proj_mem_image j t, hab t ht⟩
  refine ⟨b - a, by linarith [hs.1, hs.2], fun δ hδ => ?_⟩
  have hm : b + ((-1 : SignType) : ℝ) * δ ∈ Ioo a b := by
    rw [SignType.coe_neg_one]
    exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  exact ⟨⟨D.proj_mem_image j _, hab _ hm⟩,
    connectedComponents_mk_eq_of_isPreconnected hT hTS ⟨_, hm, rfl⟩ ⟨s, hs, rfl⟩⟩

/-- The parameters of a component near a given one, other than it, are not parameters of
crossings: the projection of a component is an immersion and the crossings are finitely many. -/
theorem eventually_not_mem_crossings (D : PlaneDiagram) (j : Fin D.n) (q : ℝ) :
    ∀ᶠ t in nhdsWithin q {q}ᶜ, (D.toFun j t).1 ∉ D.crossings := by
  have hd : HasDerivAt (fun t => (D.toFun j t).1) (deriv (fun t => (D.toFun j t).1) q) q :=
    (((D.smooth j).fst).differentiable (by simp)).differentiableAt.hasDerivAt
  exact hd.eventually_notMem (D.deriv_ne_zero j q) D.crossings
    fun h => (Set.Infinite.of_accPt h) D.finite

/-- Around every parameter of a component there is an interval with no parameter of a crossing
other than the given one. -/
theorem exists_pos_forall_not_mem_crossings (D : PlaneDiagram) (j : Fin D.n) (q : ℝ) :
    ∃ δ > 0, ∀ t, t ≠ q → |t - q| < δ → (D.toFun j t).1 ∉ D.crossings := by
  have h := D.eventually_not_mem_crossings j q
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun t ht htq => h (by rwa [Real.dist_eq]) ht⟩

/-- Before a parameter of a crossing on a component there is a last parameter of a crossing,
at most one turn before. -/
theorem exists_prev_crossing {j : Fin D.n} {q : ℝ} (hq : (D.toFun j q).1 ∈ D.crossings) :
    ∃ a, a < q ∧ q ≤ a + 1 ∧ (D.toFun j a).1 ∈ D.crossings ∧
      ∀ t ∈ Ioo a q, (D.toFun j t).1 ∉ D.crossings := by
  obtain ⟨δ, hδ, h⟩ := D.exists_pos_forall_not_mem_crossings j q
  have hS : IsCompact ({t | (D.toFun j t).1 ∈ D.crossings} ∩ Icc (q - 1) (q - min δ 1)) :=
    isCompact_Icc.inter_left (D.isClosed_crossingParams j)
  have hne : ({t | (D.toFun j t).1 ∈ D.crossings} ∩ Icc (q - 1) (q - min δ 1)).Nonempty := by
    refine ⟨q - 1, ?_, le_rfl, by linarith [min_le_right δ 1]⟩
    show (D.toFun j (q - 1)).1 ∈ D.crossings
    have e : D.toFun j (q - 1) = D.toFun j q := by
      have := D.toFun_add_int j q (-1)
      rwa [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at this
    rw [e]
    exact hq
  obtain ⟨a, ⟨haP, ha1, ha2⟩, hmax⟩ := hS.exists_isGreatest hne
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨a, by linarith, by linarith, haP, fun t ht htP => ?_⟩
  by_cases htq : t ≤ q - min δ 1
  · have := hmax ⟨htP, by linarith [ht.1], htq⟩
    linarith [ht.1]
  · refine h t ht.2.ne ?_ htP
    rw [abs_lt]
    exact ⟨by linarith [min_le_left δ 1], by linarith [ht.2]⟩

/-- After a parameter of a crossing on a component there is a first parameter of a crossing,
at most one turn after. -/
theorem exists_next_crossing {j : Fin D.n} {q : ℝ} (hq : (D.toFun j q).1 ∈ D.crossings) :
    ∃ b, q < b ∧ b ≤ q + 1 ∧ (D.toFun j b).1 ∈ D.crossings ∧
      ∀ t ∈ Ioo q b, (D.toFun j t).1 ∉ D.crossings := by
  obtain ⟨δ, hδ, h⟩ := D.exists_pos_forall_not_mem_crossings j q
  have hS : IsCompact ({t | (D.toFun j t).1 ∈ D.crossings} ∩ Icc (q + min δ 1) (q + 1)) :=
    isCompact_Icc.inter_left (D.isClosed_crossingParams j)
  have hne : ({t | (D.toFun j t).1 ∈ D.crossings} ∩ Icc (q + min δ 1) (q + 1)).Nonempty := by
    refine ⟨q + 1, ?_, by linarith [min_le_right δ 1], le_rfl⟩
    show (D.toFun j (q + 1)).1 ∈ D.crossings
    have e : D.toFun j (q + 1) = D.toFun j q := by
      have := D.toFun_add_int j q 1
      rwa [Int.cast_one] at this
    rw [e]
    exact hq
  obtain ⟨b, ⟨hbP, hb1, hb2⟩, hmin⟩ := hS.exists_isLeast hne
  have hm : 0 < min δ 1 := lt_min hδ one_pos
  refine ⟨b, by linarith, by linarith, hbP, fun t ht htP => ?_⟩
  by_cases htq : q + min δ 1 ≤ t
  · have := hmin ⟨htP, htq, by linarith [ht.2]⟩
    linarith [ht.2]
  · refine h t ht.1.ne' ?_ htP
    rw [abs_lt]
    exact ⟨by linarith [ht.1], by linarith [min_le_left δ 1]⟩

/-- The edge of the leg against the orientation at a crossing is the arc of the component from
the crossing before. -/
theorem LegOn.exists_arc_of_neg_one {j : Fin D.n} {q : ℝ} {E : D.Edge} (h : D.LegOn j q (-1) E)
    (hq : (D.toFun j q).1 ∈ D.crossings) :
    ∃ a, a < q ∧ (D.toFun j a).1 ∈ D.crossings ∧ (∀ t ∈ Ioo a q, (D.toFun j t).1 ∉ D.crossings) ∧
      ∀ x : ↥(D.image \ D.crossings),
        ConnectedComponents.mk x = E ↔ x.1 ∈ (fun t => (D.toFun j t).1) '' Ioo a q := by
  obtain ⟨a, ha, -, haP, hab⟩ := exists_prev_crossing hq
  have hs : (a + q) / 2 ∈ Ioo a q := ⟨by linarith, by linarith⟩
  refine ⟨a, ha, haP, hab, fun x => ?_⟩
  rw [h.unique (legOn_neg_one_of_arc hab hs)]
  exact mk_eq_mk_arc_iff haP hq hab hs x

/-- The edge of the leg along the orientation at a crossing is the arc of the component to the
crossing after. -/
theorem LegOn.exists_arc_of_one {j : Fin D.n} {q : ℝ} {E : D.Edge} (h : D.LegOn j q 1 E)
    (hq : (D.toFun j q).1 ∈ D.crossings) :
    ∃ b, q < b ∧ (D.toFun j b).1 ∈ D.crossings ∧ (∀ t ∈ Ioo q b, (D.toFun j t).1 ∉ D.crossings) ∧
      ∀ x : ↥(D.image \ D.crossings),
        ConnectedComponents.mk x = E ↔ x.1 ∈ (fun t => (D.toFun j t).1) '' Ioo q b := by
  obtain ⟨b, hb, -, hbP, hab⟩ := exists_next_crossing hq
  have hs : (q + b) / 2 ∈ Ioo q b := ⟨by linarith, by linarith⟩
  refine ⟨b, hb, hbP, hab, fun x => ?_⟩
  rw [h.unique (legOn_one_of_arc hab hs)]
  exact mk_eq_mk_arc_iff hq hbP hab hs x

/-- An edge comes in at one crossing along one branch only: two branches at crossings whose legs
against the orientation lie on one edge are the same point of the diagram. -/
theorem LegOn.toFun_eq_of_neg_one {j j' : Fin D.n} {q q' : ℝ} {E : D.Edge}
    (h : D.LegOn j q (-1) E) (h' : D.LegOn j' q' (-1) E)
    (hq : (D.toFun j q).1 ∈ D.crossings) (hq' : (D.toFun j' q').1 ∈ D.crossings) :
    D.toFun j q = D.toFun j' q' := by
  obtain ⟨a, ha, -, hab, hE⟩ := h.exists_arc_of_neg_one hq
  obtain ⟨a', ha', -, hab', hE'⟩ := h'.exists_arc_of_neg_one hq'
  have hs : (a + q) / 2 ∈ Ioo a q := ⟨by linarith, by linarith⟩
  obtain ⟨s', hs', e⟩ := (hE' ⟨(D.toFun j ((a + q) / 2)).1, D.proj_mem_image j _, hab _ hs⟩).1
    ((hE _).2 ⟨_, hs, rfl⟩)
  obtain ⟨rfl, k, hk⟩ := D.eq j' j s' ((a + q) / 2)
    (toFun_eq_of_not_mem_crossings e (hab' s' hs'))
  have e1 : D.toFun j' (q' + k) = D.toFun j' q' := D.toFun_add_int j' q' k
  have e2 : D.toFun j' (q - k) = D.toFun j' q := by
    have := D.toFun_add_int j' q (-k)
    rwa [Int.cast_neg, ← sub_eq_add_neg] at this
  rcases lt_trichotomy q (q' + k) with hlt | heq | hgt
  · exact absurd (by rw [e2]; exact hq)
      (hab' (q - k) ⟨by linarith [hs'.1, hs.2], by linarith⟩)
  · rw [heq, e1]
  · exact absurd (by rw [e1]; exact hq')
      (hab (q' + k) ⟨by linarith [hs.1, hs'.2], hgt⟩)

/-- An edge goes out at one crossing along one branch only: two branches at crossings whose legs
along the orientation lie on one edge are the same point of the diagram. -/
theorem LegOn.toFun_eq_of_one {j j' : Fin D.n} {q q' : ℝ} {E : D.Edge}
    (h : D.LegOn j q 1 E) (h' : D.LegOn j' q' 1 E)
    (hq : (D.toFun j q).1 ∈ D.crossings) (hq' : (D.toFun j' q').1 ∈ D.crossings) :
    D.toFun j q = D.toFun j' q' := by
  obtain ⟨b, hb, -, hab, hE⟩ := h.exists_arc_of_one hq
  obtain ⟨b', hb', -, hab', hE'⟩ := h'.exists_arc_of_one hq'
  have hs : (q + b) / 2 ∈ Ioo q b := ⟨by linarith, by linarith⟩
  obtain ⟨s', hs', e⟩ := (hE' ⟨(D.toFun j ((q + b) / 2)).1, D.proj_mem_image j _, hab _ hs⟩).1
    ((hE _).2 ⟨_, hs, rfl⟩)
  obtain ⟨rfl, k, hk⟩ := D.eq j' j s' ((q + b) / 2)
    (toFun_eq_of_not_mem_crossings e (hab' s' hs'))
  have e1 : D.toFun j' (q' + k) = D.toFun j' q' := D.toFun_add_int j' q' k
  have e2 : D.toFun j' (q - k) = D.toFun j' q := by
    have := D.toFun_add_int j' q (-k)
    rwa [Int.cast_neg, ← sub_eq_add_neg] at this
  rcases lt_trichotomy q (q' + k) with hlt | heq | hgt
  · exact absurd (by rw [e1]; exact hq')
      (hab (q' + k) ⟨hlt, by linarith [hs.2, hs'.1]⟩)
  · rw [heq, e1]
  · exact absurd (by rw [e2]; exact hq)
      (hab' (q - k) ⟨by linarith, by linarith [hs'.2, hs.1]⟩)

/-- An edge that comes in at a crossing goes out at the crossing before it on the component. -/
theorem LegOn.exists_legOn_one {j : Fin D.n} {q : ℝ} {E : D.Edge} (h : D.LegOn j q (-1) E)
    (hq : (D.toFun j q).1 ∈ D.crossings) :
    ∃ a, a < q ∧ (D.toFun j a).1 ∈ D.crossings ∧
      (∀ t ∈ Ioo a q, (D.toFun j t).1 ∉ D.crossings) ∧ D.LegOn j a 1 E := by
  obtain ⟨a, ha, -, haP, hab⟩ := exists_prev_crossing hq
  have hs : (a + q) / 2 ∈ Ioo a q := ⟨by linarith, by linarith⟩
  refine ⟨a, ha, haP, hab, ?_⟩
  rw [h.unique (legOn_neg_one_of_arc hab hs)]
  exact legOn_one_of_arc hab hs

/-- An edge that goes out at a crossing comes in at the crossing after it on the component. -/
theorem LegOn.exists_legOn_neg_one {j : Fin D.n} {q : ℝ} {E : D.Edge} (h : D.LegOn j q 1 E)
    (hq : (D.toFun j q).1 ∈ D.crossings) :
    ∃ b, q < b ∧ (D.toFun j b).1 ∈ D.crossings ∧
      (∀ t ∈ Ioo q b, (D.toFun j t).1 ∉ D.crossings) ∧ D.LegOn j b (-1) E := by
  obtain ⟨b, hb, -, hbP, hab⟩ := exists_next_crossing hq
  have hs : (q + b) / 2 ∈ Ioo q b := ⟨by linarith, by linarith⟩
  refine ⟨b, hb, hbP, hab, ?_⟩
  rw [h.unique (legOn_one_of_arc hab hs)]
  exact legOn_neg_one_of_arc hab hs

/-- The crossing before a crossing on a component is determined. -/
theorem prev_crossing_unique {j : Fin D.n} {a a' q : ℝ} (ha : a < q) (ha' : a' < q)
    (haP : (D.toFun j a).1 ∈ D.crossings) (haP' : (D.toFun j a').1 ∈ D.crossings)
    (hab : ∀ t ∈ Ioo a q, (D.toFun j t).1 ∉ D.crossings)
    (hab' : ∀ t ∈ Ioo a' q, (D.toFun j t).1 ∉ D.crossings) : a = a' := by
  rcases lt_trichotomy a a' with h | h | h
  · exact absurd haP' (hab a' ⟨h, ha'⟩)
  · exact h
  · exact absurd haP (hab' a ⟨h, ha⟩)

/-- The crossing after a crossing on a component is determined. -/
theorem next_crossing_unique {j : Fin D.n} {b b' q : ℝ} (hb : q < b) (hb' : q < b')
    (hbP : (D.toFun j b).1 ∈ D.crossings) (hbP' : (D.toFun j b').1 ∈ D.crossings)
    (hab : ∀ t ∈ Ioo q b, (D.toFun j t).1 ∉ D.crossings)
    (hab' : ∀ t ∈ Ioo q b', (D.toFun j t).1 ∉ D.crossings) : b = b' := by
  rcases lt_trichotomy b b' with h | h | h
  · exact absurd hbP (hab' b ⟨hb, h⟩)
  · exact h
  · exact absurd hbP' (hab b' ⟨hb', h⟩)

/-- Every branch of a plane diagram has a leg along the orientation. -/
theorem exists_legOn_one (D : PlaneDiagram) (j : Fin D.n) (q : ℝ) : ∃ E, D.LegOn j q 1 E := by
  obtain ⟨δ, hδ, h⟩ := D.exists_pos_forall_not_mem_crossings j q
  have hab : ∀ t ∈ Ioo q (q + δ), (D.toFun j t).1 ∉ D.crossings := fun t ht =>
    h t ht.1.ne' (by rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact ⟨_, legOn_one_of_arc hab (s := q + δ / 2) ⟨by linarith, by linarith⟩⟩

/-- Every branch of a plane diagram has a leg against the orientation. -/
theorem exists_legOn_neg_one (D : PlaneDiagram) (j : Fin D.n) (q : ℝ) :
    ∃ E, D.LegOn j q (-1) E := by
  obtain ⟨δ, hδ, h⟩ := D.exists_pos_forall_not_mem_crossings j q
  have hab : ∀ t ∈ Ioo (q - δ) q, (D.toFun j t).1 ∉ D.crossings := fun t ht =>
    h t ht.2.ne (by rw [abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact ⟨_, legOn_neg_one_of_arc hab (s := q - δ / 2) ⟨by linarith, by linarith⟩⟩

/-- The legs of a branch are those of the same branch at another parameter. -/
theorem LegOn.of_toFun_eq {i j : Fin D.n} {p q : ℝ} {e : SignType} {E : D.Edge}
    (h : D.LegOn i p e E) (hpq : D.toFun i p = D.toFun j q) : D.LegOn j q e E := by
  obtain ⟨rfl, k, rfl⟩ := D.eq i j p q hpq
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun δ' hδ' => ?_⟩
  obtain ⟨hm, hE⟩ := h δ' hδ'
  have e1 : D.toFun i (p + k + e * δ') = D.toFun i (p + e * δ') := by
    rw [show p + (k : ℝ) + e * δ' = p + e * δ' + k by ring]
    exact D.toFun_add_int i _ k
  refine ⟨by rw [e1]; exact hm, ?_⟩
  rw [← hE]
  congr 1
  exact Subtype.ext (congrArg Prod.fst e1)

/-- At every crossing of a plane diagram there are an over branch and an under branch. -/
theorem exists_isCrossing_of_mem_crossings {x : ℝ × ℝ} (hx : x ∈ D.crossings) :
    ∃ i p j q, D.IsCrossing x i p j q :=
  have ⟨i, j, p, q, hp, hq, hpq⟩ := hx
  have hheight : (D.toFun i p).2 ≠ (D.toFun j q).2 := fun e =>
    hpq (Prod.ext (hp.trans hq.symm) e)
  (lt_or_gt_of_ne hheight).elim
    (fun h => ⟨j, q, i, p, hq, hp, h⟩) (fun h => ⟨i, p, j, q, hp, hq, h⟩)

/-- The sign of a crossing is not `0`: the two branches at a crossing are transverse. -/
theorem IsCrossing.crossingSign_ne_zero {x : ℝ × ℝ} {i j : Fin D.n} {p q : ℝ}
    (h : D.IsCrossing x i p j q) : D.crossingSign i p j q ≠ 0 := by
  refine sign_ne_zero.2 (D.transverse i j p q (h.1.trans h.2.1.symm) ?_)
  intro hpq
  exact h.2.2.ne' (congrArg Prod.snd hpq)

/-- A plane diagram has countably many edges: every edge has a point at a rational parameter. -/
instance countable_edge (D : PlaneDiagram) : Countable D.Edge := by
  have hsurj : Function.Surjective
      (fun p : {p : Fin D.n × ℚ // (D.toFun p.1 (p.2 : ℝ)).1 ∉ D.crossings} =>
        (ConnectedComponents.mk ⟨(D.toFun p.1.1 (p.1.2 : ℝ)).1, D.proj_mem_image _ _, p.2⟩ :
          D.Edge)) := by
    intro E
    obtain ⟨⟨x, hx, hx'⟩, rfl⟩ := ConnectedComponents.surjective_coe E
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨δ, hδ, h⟩ := D.exists_pos_forall_not_mem_crossings i t
    have hab : ∀ s ∈ Ioo (t - δ) (t + δ), (D.toFun i s).1 ∉ D.crossings := by
      intro s hs
      by_cases hst : s = t
      · rw [hst]; exact hx'
      · exact h s hst (by rw [abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
    have hT : IsPreconnected ((fun s => (D.toFun i s).1) '' Ioo (t - δ) (t + δ)) :=
      isPreconnected_Ioo.image _ (D.continuous_proj i).continuousOn
    have hTS : (fun s => (D.toFun i s).1) '' Ioo (t - δ) (t + δ) ⊆ D.image \ D.crossings := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨D.proj_mem_image i s, hab s hs⟩
    exact ⟨⟨(i, r), hab r ⟨hr1, hr2⟩⟩, connectedComponents_mk_eq_of_isPreconnected hT hTS
      ⟨r, ⟨hr1, hr2⟩, rfl⟩ ⟨t, ⟨by linarith, by linarith⟩, rfl⟩⟩
  exact hsurj.countable

end Khovanov.PlaneDiagram
