/-
Stackings of a link diagram and the arcs cut by a level.
-/
import Canon.Lemmas.LinkPoly.KauffmanDescent
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.Diagram.PlanarResolve

/-!
# Stackings and the arcs cut by a level

A stacking of a link diagram (`LinkPoly.KauffmanDescent.IsStacking`) gives a height to every
passage of a strand through a crossing.  A level `t` *cuts* an arc when one end of the arc has
height less than `t` and the other end has height at least `t`.  The two conditions on a
stacking, one local minimum along every component and components in disjoint layers, say together
that every level cuts at most two arcs.  Counting the arcs cut by a level is the way in which
the other files show that heights obtained from a stacking are again a stacking.

## Main statements

* `LinkPoly.KauffmanDescent.IsStacking.card_cutSet_le`: every level cuts at most two arcs of a
  stacked diagram.
* `LinkPoly.KauffmanDescent.isStacking_of_card_cutSet_le`: the converse, for a diagram without an
  arc joining the two sides of one passage.
* `Diagram.PD.IsPlanar.edge_ne_opp`: planar diagrams have no such arc.
* `LinkPoly.KauffmanDescent.IsStacking.resolve`: both smoothings of a crossing whose two passages
  are neighbours in height inherit the stacking of a planar diagram.
* `LinkPoly.KauffmanDescent.IsStacking.exists_flat`: on a planar diagram, a stacking is joined by
  exchanges of passages that are neighbours in height, through stackings, to a stacking in which
  no passage lies between the two ends of a given arc.
-/

namespace LinkPoly

namespace KauffmanDescent

open Diagram

variable {D : PD} {h : D.Dart → ℕ}

/-- The darts at the upper ends of the arcs that the level `t` cuts: the arc at such a dart comes
from a passage of height less than `t`, and the dart has height at least `t`. -/
def cutSet (D : PD) (h : D.Dart → ℕ) (t : ℕ) : Finset D.Dart :=
  Finset.univ.filter fun d => h (D.edge d) < t ∧ t ≤ h d

/-- Membership in the set of the upper ends of the arcs cut by a level. -/
theorem mem_cutSet {t : ℕ} {d : D.Dart} :
    d ∈ cutSet D h t ↔ h (D.edge d) < t ∧ t ≤ h d := by
  simp [cutSet]

/-- A level that separates two passages of one component cuts two arcs of this component. -/
theorem exists_mem_cutSet_of_lt_of_le (hopp : ∀ d, h (D.opp d) = h d) {d₁ d₂ : D.Dart}
    (hc : D.componentOf d₂ = D.componentOf d₁) {t : ℕ} (h1 : h d₁ < t) (h2 : t ≤ h d₂) :
    ∃ x y, x ≠ y ∧ x ∈ cutSet D h t ∧ y ∈ cutSet D h t ∧
      D.componentOf x = D.componentOf d₁ ∧ D.componentOf y = D.componentOf d₁ := by
  classical
  obtain ⟨o⟩ := D.nonempty_orientation
  -- an arc of the component is cut
  have hz : ∃ z, D.componentOf z = D.componentOf d₁ ∧ ¬ (h (D.edge z) < t ↔ h z < t) := by
    by_contra hcon
    push Not at hcon
    have key := D.eq_of_componentOf_eq (fun z => D.componentOf z = D.componentOf d₁ ∧ h z < t)
      (fun z => by
        by_cases hz : D.componentOf z = D.componentOf d₁
        · have := hcon z hz
          simp only [D.componentOf_edge, hz, true_and]
          exact propext this
        · simp only [D.componentOf_edge, hz, false_and])
      (fun z => by simp only [D.componentOf_opp, hopp]) hc
    have h3 : (D.componentOf d₂ = D.componentOf d₁ ∧ h d₂ < t) ↔
        (D.componentOf d₁ = D.componentOf d₁ ∧ h d₁ < t) := iff_of_eq key
    have := h3.2 ⟨rfl, h1⟩
    omega
  -- among the darts at which the strand leaves, as many arcs go up as down
  set T : Finset D.Dart :=
    Finset.univ.filter fun x => D.componentOf x = D.componentOf d₁ ∧ o.out x = true with hT
  have hcard : (T.filter fun x => t ≤ h (D.edge x)).card =
      (T.filter fun x => t ≤ h x).card := by
    apply Finset.card_bij (fun x _ => D.opp (D.edge x))
    · intro x hx
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [D.componentOf_opp, D.componentOf_edge]; exact hx.1.1
      · rw [o.out_opp, o.out_edge, hx.1.2]; rfl
      · rw [hopp]; exact hx.2
    · intro x _ y _ hxy
      have := congrArg D.opp hxy
      rw [D.opp_opp, D.opp_opp] at this
      have := congrArg D.edge this
      rwa [D.edge_edge, D.edge_edge] at this
    · intro y hy
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨D.edge (D.opp y), ?_, ?_⟩
      · simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [D.componentOf_edge, D.componentOf_opp]; exact hy.1.1
        · rw [o.out_edge, o.out_opp, hy.1.2]; rfl
        · rw [D.edge_edge, hopp]; exact hy.2
      · rw [D.edge_edge, D.opp_opp]
  have hup : ((T.filter fun x => t ≤ h (D.edge x)).filter fun x => t ≤ h x).card +
      ((T.filter fun x => t ≤ h (D.edge x)).filter fun x => ¬ t ≤ h x).card =
      (T.filter fun x => t ≤ h (D.edge x)).card :=
    Finset.card_filter_add_card_filter_not _
  have hdown : ((T.filter fun x => t ≤ h x).filter fun x => t ≤ h (D.edge x)).card +
      ((T.filter fun x => t ≤ h x).filter fun x => ¬ t ≤ h (D.edge x)).card =
      (T.filter fun x => t ≤ h x).card :=
    Finset.card_filter_add_card_filter_not _
  have hcomm : ((T.filter fun x => t ≤ h (D.edge x)).filter fun x => t ≤ h x) =
      ((T.filter fun x => t ≤ h x).filter fun x => t ≤ h (D.edge x)) := Finset.filter_comm _ _ _
  have heq : ((T.filter fun x => t ≤ h (D.edge x)).filter fun x => ¬ t ≤ h x).card =
      ((T.filter fun x => t ≤ h x).filter fun x => ¬ t ≤ h (D.edge x)).card := by
    rw [hcomm] at hup
    omega
  -- one of the two families is not empty, hence both
  obtain ⟨z, hzc, hz⟩ := hz
  have hne : ((T.filter fun x => t ≤ h (D.edge x)).filter fun x => ¬ t ≤ h x).Nonempty ∨
      ((T.filter fun x => t ≤ h x).filter fun x => ¬ t ≤ h (D.edge x)).Nonempty := by
    have hw : ∃ w, D.componentOf w = D.componentOf d₁ ∧ o.out w = true ∧
        ¬ (h (D.edge w) < t ↔ h w < t) := by
      by_cases hout : o.out z = true
      · exact ⟨z, hzc, hout, hz⟩
      · refine ⟨D.edge z, by rw [D.componentOf_edge]; exact hzc, ?_, ?_⟩
        · rw [o.out_edge]
          simpa using hout
        · rw [D.edge_edge]
          exact fun hh => hz hh.symm
    obtain ⟨w, hwc, hwo, hw⟩ := hw
    by_cases hwt : t ≤ h w
    · right
      refine ⟨w, ?_⟩
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨⟨hwc, hwo⟩, hwt⟩, ?_⟩
      intro hcon
      exact hw ⟨fun hh => by omega, fun hh => by omega⟩
    · left
      refine ⟨w, ?_⟩
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨⟨hwc, hwo⟩, ?_⟩, hwt⟩
      by_contra hcon
      exact hw ⟨fun _ => by omega, fun _ => by omega⟩
  have hboth : ((T.filter fun x => t ≤ h (D.edge x)).filter fun x => ¬ t ≤ h x).Nonempty ∧
      ((T.filter fun x => t ≤ h x).filter fun x => ¬ t ≤ h (D.edge x)).Nonempty := by
    rcases hne with hne | hne
    · refine ⟨hne, ?_⟩
      rw [← Finset.card_pos, ← heq, Finset.card_pos]
      exact hne
    · refine ⟨?_, hne⟩
      rw [← Finset.card_pos, heq, Finset.card_pos]
      exact hne
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hboth
  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  refine ⟨D.edge x, y, ?_, ?_, ?_, ?_, hy.1.1.1⟩
  · intro hxy
    have := o.out_edge x
    rw [hxy, hy.1.1.2, hx.1.1.2] at this
    simp at this
  · rw [mem_cutSet, D.edge_edge]
    exact ⟨by omega, hx.1.2⟩
  · rw [mem_cutSet]
    exact ⟨by omega, hy.1.2⟩
  · rw [D.componentOf_edge]
    exact hx.1.1.1

/-- A level that cuts at most two arcs cuts no other arc than two given ones. -/
theorem eq_or_eq_of_mem_cutSet {t : ℕ} (hcut : (cutSet D h t).card ≤ 2) {a b x : D.Dart}
    (ha : a ∈ cutSet D h t) (hb : b ∈ cutSet D h t) (hab : a ≠ b) (hx : x ∈ cutSet D h t) :
    x = a ∨ x = b := by
  by_contra hcon
  push Not at hcon
  have : 2 < (cutSet D h t).card :=
    Finset.two_lt_card_iff.mpr ⟨a, b, x, ha, hb, hx, hab, fun h' => hcon.1 h'.symm,
      fun h' => hcon.2 h'.symm⟩
  omega

/-- **Heights of which every level cuts at most two arcs are a stacking**, on a diagram without
an arc that joins the two sides of one passage. -/
theorem isStacking_of_card_cutSet_le (hD : ∀ d, D.edge d ≠ D.opp d)
    (hopp : ∀ d, h (D.opp d) = h d) (hinj : ∀ d d', h d = h d' → d' = d ∨ d' = D.opp d)
    (hcut : ∀ t, (cutSet D h t).card ≤ 2) : IsStacking D h := by
  have hne : ∀ d, h (D.edge d) ≠ h d := by
    intro d heq
    rcases hinj d (D.edge d) heq.symm with h' | h'
    · exact D.edge_ne d h'
    · exact hD d h'
  refine ⟨hopp, hinj, ?_, ?_⟩
  · intro d
    by_contra hcon
    simp only [not_or, not_lt, not_forall] at hcon
    obtain ⟨hc1, hc2, d', hd', hlt⟩ := hcon
    have h1 : h d < h (D.edge d) := lt_of_le_of_ne hc1 (hne d).symm
    have h2 : h d < h (D.edge (D.opp d)) := by
      have := hne (D.opp d)
      rw [hopp] at this
      exact lt_of_le_of_ne hc2 this.symm
    have m1 : D.edge d ∈ cutSet D h (h d + 1) := by
      rw [mem_cutSet, D.edge_edge]
      omega
    have m2 : D.edge (D.opp d) ∈ cutSet D h (h d + 1) := by
      rw [mem_cutSet, D.edge_edge, hopp]
      omega
    have hne12 : D.edge d ≠ D.edge (D.opp d) := by
      intro hh
      have := congrArg D.edge hh
      rw [D.edge_edge, D.edge_edge] at this
      exact D.opp_ne d this.symm
    -- the passages below `d` are joined among themselves
    have hP : ∀ x, h x < h d → h (D.edge x) < h d := by
      intro x hx
      by_contra hcon
      rcases Nat.eq_or_lt_of_not_lt hcon with heq | hgt
      · rcases hinj d (D.edge x) heq.symm with h' | h'
        · have := congrArg D.edge h'
          rw [D.edge_edge] at this
          rw [this] at hx
          omega
        · have := congrArg D.edge h'
          rw [D.edge_edge] at this
          rw [this] at hx
          omega
      · have m3 : D.edge x ∈ cutSet D h (h d + 1) := by
          rw [mem_cutSet, D.edge_edge]
          omega
        rcases eq_or_eq_of_mem_cutSet (hcut _) m1 m2 hne12 m3 with h' | h'
        · have := congrArg D.edge h'
          rw [D.edge_edge, D.edge_edge] at this
          rw [this] at hx
          omega
        · have := congrArg D.edge h'
          rw [D.edge_edge, D.edge_edge] at this
          rw [this, hopp] at hx
          omega
    have key := D.eq_of_componentOf_eq (fun x => h x < h d)
      (fun x => propext ⟨fun hx => by simpa [D.edge_edge] using hP _ hx, hP x⟩)
      (fun x => by simp only [hopp]) hd'
    have h3 : h d' < h d ↔ h d < h d := iff_of_eq key
    have := h3.1 (by omega)
    omega
  · intro d₁ d₂ d' hc hc' hlt
    by_contra hcon
    have hne' : h d' ≠ h d₂ := by
      intro heq
      rcases hinj d' d₂ heq with h' | h'
      · rw [h'] at hc
        exact hc' hc
      · rw [h', D.componentOf_opp] at hc
        exact hc' hc
    rcases lt_or_gt_of_ne (hne d') with hdn | hup
    · obtain ⟨x, y, hxy, hx, hy, hxc, hyc⟩ :=
        exists_mem_cutSet_of_lt_of_le hopp hc (t := h d') hlt (by omega)
      have hd'm : d' ∈ cutSet D h (h d') := mem_cutSet.2 ⟨hdn, le_rfl⟩
      rcases eq_or_eq_of_mem_cutSet (hcut _) hx hy hxy hd'm with h' | h'
      · rw [h'] at hc'
        exact hc' hxc
      · rw [h'] at hc'
        exact hc' hyc
    · obtain ⟨x, y, hxy, hx, hy, hxc, hyc⟩ :=
        exists_mem_cutSet_of_lt_of_le hopp hc (t := h d' + 1) (by omega) (by omega)
      have hd'm : D.edge d' ∈ cutSet D h (h d' + 1) := by
        rw [mem_cutSet, D.edge_edge]
        omega
      rcases eq_or_eq_of_mem_cutSet (hcut _) hx hy hxy hd'm with h' | h'
      · rw [← D.componentOf_edge, h'] at hc'
        exact hc' hxc
      · rw [← D.componentOf_edge, h'] at hc'
        exact hc' hyc

/-- **Every level cuts at most two arcs of a stacked diagram.** -/
theorem IsStacking.card_cutSet_le (hh : IsStacking D h) (t : ℕ) : (cutSet D h t).card ≤ 2 := by
  classical
  rcases (cutSet D h t).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he]
    simp
  -- all the arcs that are cut lie on one component
  have hcomp : ∀ x ∈ cutSet D h t, D.componentOf x = D.componentOf x₀ := by
    intro x hx
    by_contra hne
    have hx' := mem_cutSet.1 hx
    have hx₀' := mem_cutSet.1 hx₀
    have a1 := hh.separated (D.edge x₀) x₀ x (D.componentOf_edge x₀).symm
      (by rw [D.componentOf_edge]; exact hne) (by omega)
    have a2 := hh.separated (D.edge x) x x₀ (D.componentOf_edge x).symm
      (by rw [D.componentOf_edge]; exact fun h' => hne h'.symm) (by omega)
    omega
  have hx₀' := mem_cutSet.1 hx₀
  -- the darts of this component below the level
  set L : Finset D.Dart :=
    Finset.univ.filter fun d => D.componentOf d = D.componentOf x₀ ∧ h d < t with hL
  have hLne : L.Nonempty :=
    ⟨D.edge x₀, by simp only [hL, Finset.mem_filter, Finset.mem_univ, true_and]
                   exact ⟨D.componentOf_edge x₀, hx₀'.1⟩⟩
  obtain ⟨m, hmL, hmin⟩ := L.exists_min_image h hLne
  set G : Finset D.Dart := L.filter fun d => h (D.edge d) < h d with hG
  set G' : Finset D.Dart := L.filter fun d => h d < h (D.edge d) ∧ h (D.edge d) < t with hG'
  set C : Finset D.Dart := L.filter fun d => t ≤ h (D.edge d) with hC
  have hmemL : ∀ d, d ∈ L ↔ D.componentOf d = D.componentOf x₀ ∧ h d < t := by
    intro d
    simp only [hL, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : (cutSet D h t).card ≤ C.card := by
    apply Finset.card_le_card_of_injOn D.edge
    · intro x hx
      have hx' := mem_cutSet.1 hx
      simp only [hC, Finset.coe_filter, Set.mem_ofPred_eq, hmemL, D.componentOf_edge, D.edge_edge]
      exact ⟨⟨hcomp x hx, hx'.1⟩, hx'.2⟩
    · intro x _ y _ hxy
      have := congrArg D.edge hxy
      rwa [D.edge_edge, D.edge_edge] at this
  have h2 : G.card ≤ G'.card := by
    apply Finset.card_le_card_of_injOn D.edge
    · intro x hx
      simp only [hG, Finset.coe_filter, Set.mem_ofPred_eq, hmemL] at hx
      simp only [hG', Finset.coe_filter, Set.mem_ofPred_eq, hmemL, D.componentOf_edge,
        D.edge_edge]
      exact ⟨⟨hx.1.1, by omega⟩, hx.2, hx.1.2⟩
    · intro x _ y _ hxy
      have := congrArg D.edge hxy
      rwa [D.edge_edge, D.edge_edge] at this
  have h3 : C.card + G.card + G'.card ≤ L.card := by
    have d1 : Disjoint C G := by
      rw [Finset.disjoint_left]
      intro d hd hd'
      simp only [hC, hG, Finset.mem_filter, hmemL] at hd hd'
      omega
    have d2 : Disjoint (C ∪ G) G' := by
      rw [Finset.disjoint_left]
      intro d hd hd'
      simp only [hC, hG, hG', Finset.mem_union, Finset.mem_filter, hmemL] at hd hd'
      omega
    rw [← Finset.card_union_of_disjoint d1, ← Finset.card_union_of_disjoint d2]
    apply Finset.card_le_card
    intro d hd
    simp only [hC, hG, hG', Finset.mem_union, Finset.mem_filter] at hd
    rcases hd with (hd | hd) | hd
    · exact hd.1
    · exact hd.1
    · exact hd.1
  have h4 : L.card ≤ 2 * G.card + 2 := by
    have hsub : L ⊆ (G ∪ G.image D.opp) ∪ {m, D.opp m} := by
      intro d hd
      have hd' := (hmemL d).1 hd
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      by_cases hdm : h m = h d
      · right
        exact hh.injective m d hdm
      · left
        rcases hh.unimodal d with hu | hu | hu
        · left
          simp only [hG, Finset.mem_filter]
          exact ⟨hd, hu⟩
        · right
          refine ⟨D.opp d, ?_, D.opp_opp d⟩
          simp only [hG, Finset.mem_filter, hmemL, D.componentOf_opp, hh.opp]
          exact ⟨hd', hu⟩
        · exfalso
          have := hu m (((hmemL m).1 hmL).1.trans hd'.1.symm)
          have := hmin d hd
          omega
    calc L.card ≤ ((G ∪ G.image D.opp) ∪ {m, D.opp m}).card := Finset.card_le_card hsub
      _ ≤ (G ∪ G.image D.opp).card + ({m, D.opp m} : Finset D.Dart).card :=
          Finset.card_union_le _ _
      _ ≤ (G.card + (G.image D.opp).card) + 2 :=
          Nat.add_le_add (Finset.card_union_le _ _) Finset.card_le_two
      _ ≤ (G.card + G.card) + 2 := by
          have := Finset.card_image_le (s := G) (f := D.opp)
          omega
      _ = 2 * G.card + 2 := by ring
  omega

/-- The heights with the two values `p` and `q` exchanged. -/
def exchange (h : D.Dart → ℕ) (p q : ℕ) : D.Dart → ℕ :=
  fun d => Equiv.swap p q (h d)

/-- **One step of flattening an arc.**  Let every level cut at most two arcs, let the dart `a`
lie at the lower end of its arc, and let the passage of `m` be the next one above the passage of
`a`, still below the upper end of the arc.  After the heights of these two passages are exchanged,
every level still cuts at most two arcs. -/
theorem card_cutSet_exchange_le
    (hinj : ∀ d d', h d = h d' → d' = d ∨ d' = D.opp d)
    (hcut : ∀ t, (cutSet D h t).card ≤ 2) {a m : D.Dart}
    (h1 : h a < h m) (h2 : h m < h (D.edge a)) (hadj : ∀ d, ¬ (h a < h d ∧ h d < h m))
    (t : ℕ) :
    (cutSet D (exchange h (h a) (h m)) t).card ≤ 2 := by
  by_cases ht : h a < t ∧ t ≤ h m
  · -- the levels between the two passages
    have hsub : cutSet D (exchange h (h a) (h m)) t ⊆
        ((cutSet D h (h m + 1)).erase (D.edge a)) ∪ {D.opp a} := by
      intro d hd
      rw [mem_cutSet] at hd
      simp only [exchange] at hd
      rw [Finset.mem_union, Finset.mem_erase, mem_cutSet, Finset.mem_singleton]
      obtain ⟨hd1, hd2⟩ := hd
      have ha1 := hadj d
      have ha2 := hadj (D.edge d)
      by_cases hdp : h d = h a
      · right
        rcases hinj _ _ hdp.symm with h' | h'
        · exfalso
          subst h'
          rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hd1
          omega
        · rcases hinj a d hdp.symm with h'' | h''
          · exfalso
            subst h''
            rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hd1
            omega
          · exact h''
      · left
        have hdm : h m < h d := by
          by_contra hcon
          by_cases hdm' : h d = h m
          · rw [hdm', Equiv.swap_apply_right] at hd2
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hdp hdm'] at hd2
            omega
        refine ⟨?_, ?_, by omega⟩
        · rintro rfl
          rw [D.edge_edge, Equiv.swap_apply_left] at hd1
          omega
        · by_contra hcon
          rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hd1
          omega
    have hmem : D.edge a ∈ cutSet D h (h m + 1) := by
      rw [mem_cutSet, D.edge_edge]
      omega
    calc (cutSet D (exchange h (h a) (h m)) t).card
        ≤ (((cutSet D h (h m + 1)).erase (D.edge a)) ∪ {D.opp a}).card :=
          Finset.card_le_card hsub
      _ ≤ ((cutSet D h (h m + 1)).erase (D.edge a)).card + ({D.opp a} : Finset D.Dart).card :=
          Finset.card_union_le _ _
      _ ≤ 2 := by
          rw [Finset.card_erase_of_mem hmem, Finset.card_singleton]
          have := hcut (h m + 1)
          omega
  · -- the other levels cut the same arcs
    have heq : cutSet D (exchange h (h a) (h m)) t = cutSet D h t := by
      ext d
      rw [mem_cutSet, mem_cutSet]
      simp only [exchange]
      have key : ∀ x : ℕ, (Equiv.swap (h a) (h m) x < t ↔ x < t) := by
        intro x
        by_cases hx1 : x = h a
        · rw [hx1, Equiv.swap_apply_left]; omega
        · by_cases hx2 : x = h m
          · rw [hx2, Equiv.swap_apply_right]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      rw [key, ← not_lt, key, not_lt]
    rw [heq]
    exact hcut t

end KauffmanDescent

end LinkPoly

namespace Diagram

namespace PD

/-- **No arc of a planar diagram joins the two sides of one passage.** -/
theorem IsPlanar.edge_ne_opp {D : PD} (hD : D.IsPlanar) (d : D.Dart) : D.edge d ≠ D.opp d := by
  classical
  intro hd
  obtain ⟨o⟩ := D.nonempty_orientation
  have hd' : D.edge (D.opp d) = d := by rw [← hd, D.edge_edge]
  have hA_edge : ∀ x, (D.edge x = d ∨ D.edge x = D.opp d) ↔ (x = d ∨ x = D.opp d) := by
    intro x
    constructor
    · rintro (h' | h')
      · right
        rw [← hd, ← h', D.edge_edge]
      · left
        rw [← hd', ← h', D.edge_edge]
    · rintro (h' | h')
      · right
        rw [h', hd]
      · left
        rw [h', hd']
  have hA_opp : ∀ x, (D.opp x = d ∨ D.opp x = D.opp d) ↔ (x = d ∨ x = D.opp d) := by
    intro x
    constructor
    · rintro (h' | h')
      · right
        rw [← h', D.opp_opp]
      · left
        have := congrArg D.opp h'
        rwa [D.opp_opp, D.opp_opp] at this
    · rintro (h' | h')
      · right
        rw [h']
      · left
        rw [h', D.opp_opp]
  have key := hD.sum_sign_comm o (fun x => x = d ∨ x = D.opp d)
    (fun x => ¬ (x = d ∨ x = D.opp d)) hA_edge hA_opp (fun x => not_congr (hA_edge x))
    (fun x => not_congr (hA_opp x))
  have hmem : ∀ (c : D.Crossing) (j : ZMod 4),
      (((c, j) : D.Dart) = d ∨ (c, j) = D.opp d) ↔ (c = d.1 ∧ (j = d.2 ∨ j = d.2 + 2)) := by
    intro c j
    obtain ⟨y, i⟩ := d
    simp only [PD.opp, Prod.mk.injEq]
    tauto
  have hex : ∀ i : ZMod 4, ((0 = i ∨ 0 = i + 2) ∧ ¬ (1 = i ∨ 1 = i + 2)) ∨
      (¬ (0 = i ∨ 0 = i + 2) ∧ (1 = i ∨ 1 = i + 2)) := by decide
  have hsign := D.sign_eq_one_or o d.1
  rw [Finset.sum_filter, Finset.sum_filter] at key
  have e1 := Finset.sum_eq_single (s := Finset.univ) (f := fun c : D.Crossing =>
      if (((c, if D.oddOver c then 1 else 0) : D.Dart) = d ∨
          (c, if D.oddOver c then 1 else 0) = D.opp d) ∧
        ¬ (((c, if D.oddOver c then 0 else 1) : D.Dart) = d ∨
          (c, if D.oddOver c then 0 else 1) = D.opp d) then D.sign o c else 0) d.1
    (fun c _ hc => if_neg fun hcon => hc ((hmem c _).1 hcon.1).1)
    (fun hcon => absurd (Finset.mem_univ _) hcon)
  have e2 := Finset.sum_eq_single (s := Finset.univ) (f := fun c : D.Crossing =>
      if ¬ (((c, if D.oddOver c then 1 else 0) : D.Dart) = d ∨
          (c, if D.oddOver c then 1 else 0) = D.opp d) ∧
        (((c, if D.oddOver c then 0 else 1) : D.Dart) = d ∨
          (c, if D.oddOver c then 0 else 1) = D.opp d) then D.sign o c else 0) d.1
    (fun c _ hc => if_neg fun hcon => hc ((hmem c _).1 hcon.2).1)
    (fun hcon => absurd (Finset.mem_univ _) hcon)
  rw [e1, e2] at key
  simp only [hmem, true_and] at key
  rcases hex d.2 with h' | h' <;> cases hov : D.oddOver d.1 <;>
    simp only [hov, if_true, if_false, Bool.false_eq_true, h'.1, h'.2, not_true_eq_false,
      not_false_eq_true, and_self] at key <;> omega

end PD

end Diagram

namespace LinkPoly

namespace KauffmanDescent

open Diagram

variable {D : PD} {h : D.Dart → ℕ}

/-- The target of the heights inherited by a smoothing is the target of the heights. -/
theorem target_resolve (D : PD) (h : D.Dart → ℕ) (c : D.Crossing) (b : Bool)
    (x : (D.resolve c b).Crossing) :
    target (D.resolve c b) (h ∘ D.resolveDart c b) x = target D h (PD.skip c x) :=
  rfl

/-- **A smoothing of a crossing whose two passages are neighbours in height inherits the
stacking.**  On a planar diagram with a stacking, let the two passages through the crossing `c`
be neighbours in height.  Then the heights of the remaining passages are a stacking of both
smoothings of `c`. -/
theorem IsStacking.resolve (hD : D.IsPlanar) (hh : IsStacking D h) {c : D.Crossing}
    (hadj : IsAdjacent D h c) (b : Bool) :
    IsStacking (D.resolve c b) (h ∘ D.resolveDart c b) := by
  classical
  have hcut := hh.card_cutSet_le
  -- the heights of the darts at `c`
  have hc : ∀ d : D.Dart, d.1 = c → h d = h (c, 0) ∨ h d = h (c, 1) := by
    rintro ⟨c', i⟩ rfl
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 0 + 2 ∨ i = 1 + 2 := by decide
    rcases hi i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl (hh.opp (c', 0))
    · exact Or.inr (hh.opp (c', 1))
  have hc' : ∀ d : D.Dart, d.1 ≠ c → h d ≠ h (c, 0) ∧ h d ≠ h (c, 1) := by
    intro d hd
    constructor
    · intro heq
      rcases hh.injective _ _ heq with h' | h'
      · exact hd (congrArg Prod.fst h').symm
      · exact hd (congrArg Prod.fst h').symm
    · intro heq
      rcases hh.injective _ _ heq with h' | h'
      · exact hd (congrArg Prod.fst h').symm
      · exact hd (congrArg Prod.fst h').symm
  apply isStacking_of_card_cutSet_le (hD.resolve c b).edge_ne_opp
  · intro x
    exact hh.opp (D.resolveDart c b x)
  · intro x y hxy
    rcases hh.injective _ _ hxy with h' | h'
    · exact Or.inl (D.resolveDart_injective c b h')
    · exact Or.inr (D.resolveDart_injective c b h')
  · intro t
    -- the arcs of the smoothing, read on the darts of `D`
    have hmem : ∀ x, x ∈ cutSet (D.resolve c b) (h ∘ D.resolveDart c b) t ↔
        h (D.resolveEdge c b (D.resolveDart c b x)) < t ∧ t ≤ h (D.resolveDart c b x) := by
      intro x
      rw [mem_cutSet, Function.comp_apply, Function.comp_apply, D.resolveDart_edge]
    have hE : ∀ d : D.Dart, d.1 ≠ c → (D.edge d).1 ≠ c → D.resolveEdge c b d = D.edge d :=
      fun d hd hd' => D.resolveEdge_of_ne c b d hd hd'
    by_cases ht1 : t ≤ h (c, 0) ∧ t ≤ h (c, 1)
    · -- the level lies below the two passages: follow the arc from its lower end
      refine le_trans (Finset.card_le_card_of_injOn
        (fun x => D.edge (D.resolveEdge c b (D.resolveDart c b x))) ?_ ?_) (hcut t)
      · intro x hx
        have hx' := (hmem x).1 hx
        have hne := D.resolveEdge_fst_ne c b _ (D.resolveDart_fst_ne c b x)
        change D.edge (D.resolveEdge c b (D.resolveDart c b x)) ∈ cutSet D h t
        rw [mem_cutSet, D.edge_edge]
        refine ⟨hx'.1, ?_⟩
        by_cases hd : (D.edge (D.resolveEdge c b (D.resolveDart c b x))).1 = c
        · rcases hc _ hd with h' | h' <;> omega
        · rw [← hE _ hne hd, D.resolveEdge_involutive c b]
          exact hx'.2
      · intro x _ y _ hxy
        have h1 := congrArg D.edge hxy
        rw [D.edge_edge, D.edge_edge] at h1
        exact D.resolveDart_injective c b ((D.resolveEdge_involutive c b).injective h1)
    · by_cases ht2 : h (c, 0) < t ∧ h (c, 1) < t
      · -- the level lies above the two passages
        refine le_trans (Finset.card_le_card_of_injOn (D.resolveDart c b) ?_
          (fun x _ y _ hxy => D.resolveDart_injective c b hxy)) (hcut t)
        intro x hx
        have hx' := (hmem x).1 hx
        rw [Finset.mem_coe, mem_cutSet]
        refine ⟨?_, hx'.2⟩
        by_cases hd : (D.edge (D.resolveDart c b x)).1 = c
        · rcases hc _ hd with h' | h' <;> omega
        · rw [← hE _ (D.resolveDart_fst_ne c b x) hd]
          exact hx'.1
      · -- the level lies between the two passages
        refine le_trans (Finset.card_le_card_of_injOn (D.resolveDart c b) ?_
          (fun x _ y _ hxy => D.resolveDart_injective c b hxy))
          (hcut (max (h (c, 0)) (h (c, 1)) + 1))
        intro x hx
        have hx' := (hmem x).1 hx
        have hne := hc' _ (D.resolveDart_fst_ne c b x)
        have ha := hadj (D.resolveDart c b x)
        rw [Finset.mem_coe, mem_cutSet]
        refine ⟨?_, by omega⟩
        by_cases hd : (D.edge (D.resolveDart c b x)).1 = c
        · rcases hc _ hd with h' | h' <;> omega
        · rw [← hE _ (D.resolveDart_fst_ne c b x) hd]
          omega

/-- Exchanging two heights does not change the arcs cut by a level that does not separate the
two heights. -/
theorem cutSet_exchange_of_not_between {p q t : ℕ}
    (ht : ¬ (p < t ∧ t ≤ q) ∧ ¬ (q < t ∧ t ≤ p)) :
    cutSet D (exchange h p q) t = cutSet D h t := by
  ext d
  rw [mem_cutSet, mem_cutSet]
  simp only [exchange]
  have key : ∀ x : ℕ, (Equiv.swap p q x < t ↔ x < t) := by
    intro x
    by_cases hx1 : x = p
    · rw [hx1, Equiv.swap_apply_left]; omega
    · by_cases hx2 : x = q
      · rw [hx2, Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  rw [key, ← not_lt, key, not_lt]

/-- **One step of flattening an arc, from above.**  Let every level cut at most two arcs, let the
dart `a` lie at the upper end of its arc, and let the passage of `m` be the next one below the
passage of `a`, still above the lower end of the arc.  After the heights of these two passages
are exchanged, every level still cuts at most two arcs. -/
theorem card_cutSet_exchange_le_of_gt
    (hinj : ∀ d d', h d = h d' → d' = d ∨ d' = D.opp d)
    (hcut : ∀ t, (cutSet D h t).card ≤ 2) {a m : D.Dart}
    (h1 : h m < h a) (h2 : h (D.edge a) < h m) (hadj : ∀ d, ¬ (h m < h d ∧ h d < h a))
    (t : ℕ) :
    (cutSet D (exchange h (h a) (h m)) t).card ≤ 2 := by
  by_cases ht : h m < t ∧ t ≤ h a
  · have hsub : cutSet D (exchange h (h a) (h m)) t ⊆
        ((cutSet D h (h m)).erase a) ∪ {D.edge (D.opp a)} := by
      intro d hd
      rw [mem_cutSet] at hd
      simp only [exchange] at hd
      rw [Finset.mem_union, Finset.mem_erase, mem_cutSet, Finset.mem_singleton]
      obtain ⟨hd1, hd2⟩ := hd
      have ha1 := hadj d
      have ha2 := hadj (D.edge d)
      by_cases hdp : h (D.edge d) = h a
      · right
        rcases hinj _ _ hdp.symm with h' | h'
        · exfalso
          have hda : d = D.edge a := by rw [← h', D.edge_edge]
          rw [hda, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hd2
          omega
        · rw [← h', D.edge_edge]
      · left
        have hdm : h (D.edge d) < h m := by
          by_contra hcon
          by_cases hdm' : h (D.edge d) = h m
          · rw [hdm', Equiv.swap_apply_right] at hd1
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hdp hdm'] at hd1
            omega
        refine ⟨?_, hdm, ?_⟩
        · rintro rfl
          rw [Equiv.swap_apply_left] at hd2
          omega
        · by_contra hcon
          rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at hd2
          omega
    have hmem : a ∈ cutSet D h (h m) := by
      rw [mem_cutSet]
      omega
    calc (cutSet D (exchange h (h a) (h m)) t).card
        ≤ (((cutSet D h (h m)).erase a) ∪ {D.edge (D.opp a)}).card :=
          Finset.card_le_card hsub
      _ ≤ ((cutSet D h (h m)).erase a).card + ({D.edge (D.opp a)} : Finset D.Dart).card :=
          Finset.card_union_le _ _
      _ ≤ 2 := by
          rw [Finset.card_erase_of_mem hmem, Finset.card_singleton]
          have := hcut (h m)
          omega
  · rw [cutSet_exchange_of_not_between (by omega)]
    exact hcut t

/-- The heights `h'` are obtained from the heights `h` by exchanging the heights of two passages
that are neighbours in height, and both are stackings of the diagram. -/
def Exchange (D : PD) (h h' : D.Dart → ℕ) : Prop :=
  IsStacking D h ∧ IsStacking D h' ∧ ∃ p q : D.Dart,
    (∀ d, ¬ (h p < h d ∧ h d < h q) ∧ ¬ (h q < h d ∧ h d < h p)) ∧
      h' = fun d => Equiv.swap (h p) (h q) (h d)

/-- The heights along a chain of exchanges from a stacking form a stacking. -/
theorem isStacking_of_reflTransGen_exchange {h' : D.Dart → ℕ} (hh : IsStacking D h)
    (hch : Relation.ReflTransGen (Exchange D) h h') : IsStacking D h' := by
  cases hch with
  | refl => exact hh
  | tail _ hstep => exact hstep.2.1

/-- The two strands through a crossing have different heights in a stacking. -/
theorem IsStacking.apply_ne_apply_rot (hh : IsStacking D h) (x : D.Dart) :
    h x ≠ h (D.rot x) := by
  intro h'
  obtain ⟨c, i⟩ := x
  have key : ∀ j : ZMod 4, j + 1 ≠ j ∧ j + 1 ≠ j + 2 := by decide
  rcases hh.injective _ _ h' with h'' | h''
  · exact (key i).1 (congrArg Prod.snd h'')
  · exact (key i).2 (congrArg Prod.snd h'')

/-- Passages through different crossings have different heights in a stacking. -/
theorem IsStacking.apply_ne_of_fst_ne (hh : IsStacking D h) {x y : D.Dart} (hxy : x.1 ≠ y.1) :
    h x ≠ h y := by
  intro h'
  rcases hh.injective _ _ h' with h'' | h''
  · exact hxy (congrArg Prod.fst h'').symm
  · exact hxy (congrArg Prod.fst h'').symm

/-- Exchanging the heights of an end of an arc and of a neighbouring passage that lies between
the two ends of the arc gives a stacking, on a planar diagram. -/
theorem isStacking_exchange (hD : D.IsPlanar) (hh : IsStacking D h) {b m : D.Dart}
    (hadj : ∀ d, ¬ (h b < h d ∧ h d < h m) ∧ ¬ (h m < h d ∧ h d < h b))
    (hbm : (h b < h m ∧ h m < h (D.edge b)) ∨ (h (D.edge b) < h m ∧ h m < h b)) :
    IsStacking D (exchange h (h b) (h m)) := by
  apply isStacking_of_card_cutSet_le hD.edge_ne_opp
  · intro d
    simp only [KauffmanDescent.exchange, hh.opp]
  · intro d d' hdd'
    exact hh.injective d d' ((Equiv.swap (h b) (h m)).injective hdd')
  · intro t
    rcases hbm with hbm | hbm
    · exact card_cutSet_exchange_le hh.injective hh.card_cutSet_le hbm.1 hbm.2
        (fun d => (hadj d).1) t
    · exact card_cutSet_exchange_le_of_gt hh.injective hh.card_cutSet_le hbm.2 hbm.1
        (fun d => (hadj d).2) t

/-- Exchanging two values keeps the order of two numbers other than the first value that do not
lie strictly between the two values. -/
theorem swap_lt_swap_iff {p q x y : ℕ} (hx : x ≠ p) (hy : y ≠ p)
    (hxq : ¬ (p < x ∧ x < q) ∧ ¬ (q < x ∧ x < p))
    (hyq : ¬ (p < y ∧ y < q) ∧ ¬ (q < y ∧ y < p)) :
    Equiv.swap p q x < Equiv.swap p q y ↔ x < y := by
  by_cases hx' : x = q <;> by_cases hy' : y = q
  · subst hx' hy'
    simp
  · subst hx'
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy hy']
    omega
  · subst hy'
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx hx']
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne hx hx', Equiv.swap_apply_of_ne_of_ne hy hy']

/-- Flattening an arc by moving the passage of the dart `b`, by induction on the number of
passages between the two ends of the arc. -/
theorem IsStacking.exists_flat_aux (hD : D.IsPlanar) (b : D.Dart) :
    ∀ (N : ℕ) (h : D.Dart → ℕ), IsStacking D h →
      (Finset.univ.filter fun d => (h b < h d ∧ h d < h (D.edge b)) ∨
        (h (D.edge b) < h d ∧ h d < h b)).card ≤ N →
      ∃ h', Relation.ReflTransGen (Exchange D) h h' ∧
        (∀ d, ¬ (h' b < h' d ∧ h' d < h' (D.edge b)) ∧
          ¬ (h' (D.edge b) < h' d ∧ h' d < h' b)) ∧
        ∀ d d', h d ≠ h b → h d' ≠ h b → (h' d < h' d' ↔ h d < h d') := by
  classical
  intro N
  induction N with
  | zero =>
    intro h _ hcard
    refine ⟨h, Relation.ReflTransGen.refl, fun d => ?_, fun _ _ _ _ => Iff.rfl⟩
    have hemp := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    have hd : d ∉ (Finset.univ.filter fun d => (h b < h d ∧ h d < h (D.edge b)) ∨
        (h (D.edge b) < h d ∧ h d < h b)) := by
      rw [hemp]
      exact Finset.notMem_empty d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hd
    exact hd
  | succ N ih =>
    intro h hh hcard
    set B : Finset D.Dart := Finset.univ.filter fun d => (h b < h d ∧ h d < h (D.edge b)) ∨
        (h (D.edge b) < h d ∧ h d < h b) with hB
    have hmemB : ∀ d, d ∈ B ↔ (h b < h d ∧ h d < h (D.edge b)) ∨
        (h (D.edge b) < h d ∧ h d < h b) := by
      intro d
      simp only [hB, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases B.eq_empty_or_nonempty with hemp | hne
    · refine ⟨h, Relation.ReflTransGen.refl, fun d => ?_, fun _ _ _ _ => Iff.rfl⟩
      have hd : d ∉ B := by
        rw [hemp]
        exact Finset.notMem_empty d
      rw [hmemB, not_or] at hd
      exact hd
    · -- the passage between the two ends that is next to the passage of `b`
      have hm : ∃ m, ((h b < h m ∧ h m < h (D.edge b)) ∨
          (h (D.edge b) < h m ∧ h m < h b)) ∧
          ∀ d, ¬ (h b < h d ∧ h d < h m) ∧ ¬ (h m < h d ∧ h d < h b) := by
        by_cases hlt : h b < h (D.edge b)
        · obtain ⟨m, hmB, hmin⟩ := B.exists_min_image h hne
          have hmB' := (hmemB m).1 hmB
          refine ⟨m, hmB', fun d => ⟨fun hd => ?_, fun hd => by omega⟩⟩
          have := hmin d ((hmemB d).2 (Or.inl ⟨hd.1, by omega⟩))
          omega
        · obtain ⟨m, hmB, hmax⟩ := B.exists_max_image h hne
          have hmB' := (hmemB m).1 hmB
          refine ⟨m, hmB', fun d => ⟨fun hd => by omega, fun hd => ?_⟩⟩
          have := hmax d ((hmemB d).2 (Or.inr ⟨by omega, hd.2⟩))
          omega
      obtain ⟨m, hbm, hadj⟩ := hm
      have hh₁ := isStacking_exchange hD hh hadj hbm
      have hex : Exchange D h (exchange h (h b) (h m)) := ⟨hh, hh₁, b, m, hadj, rfl⟩
      have hb₁ : exchange h (h b) (h m) b = h m := Equiv.swap_apply_left _ _
      have he₁ : exchange h (h b) (h m) (D.edge b) = h (D.edge b) :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have hcard₁ : (Finset.univ.filter fun d =>
          (exchange h (h b) (h m) b < exchange h (h b) (h m) d ∧
            exchange h (h b) (h m) d < exchange h (h b) (h m) (D.edge b)) ∨
          (exchange h (h b) (h m) (D.edge b) < exchange h (h b) (h m) d ∧
            exchange h (h b) (h m) d < exchange h (h b) (h m) b)).card ≤ N := by
        have hsub : (Finset.univ.filter fun d =>
            (exchange h (h b) (h m) b < exchange h (h b) (h m) d ∧
              exchange h (h b) (h m) d < exchange h (h b) (h m) (D.edge b)) ∨
            (exchange h (h b) (h m) (D.edge b) < exchange h (h b) (h m) d ∧
              exchange h (h b) (h m) d < exchange h (h b) (h m) b)) ⊆ B.erase m := by
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb₁, he₁] at hd
          rw [Finset.mem_erase, hmemB]
          have hdm : h d ≠ h m := by
            intro heq
            have : exchange h (h b) (h m) d = h b := by
              simp only [KauffmanDescent.exchange, heq, Equiv.swap_apply_right]
            rw [this] at hd
            omega
          have hdb : h d ≠ h b := by
            intro heq
            have : exchange h (h b) (h m) d = h m := by
              simp only [KauffmanDescent.exchange, heq, Equiv.swap_apply_left]
            rw [this] at hd
            omega
          have hdd : exchange h (h b) (h m) d = h d := Equiv.swap_apply_of_ne_of_ne hdb hdm
          rw [hdd] at hd
          refine ⟨fun heq => hdm (by rw [heq]), ?_⟩
          omega
        have h1 := Finset.card_le_card hsub
        have hmB : m ∈ B := (hmemB m).2 hbm
        rw [Finset.card_erase_of_mem hmB] at h1
        omega
      obtain ⟨h', hchain, hadj', hord⟩ := ih _ hh₁ hcard₁
      refine ⟨h', Relation.ReflTransGen.head hex hchain, hadj', fun d d' hd hd' => ?_⟩
      have e1 : exchange h (h b) (h m) d ≠ exchange h (h b) (h m) b :=
        fun heq => hd ((Equiv.swap (h b) (h m)).injective heq)
      have e2 : exchange h (h b) (h m) d' ≠ exchange h (h b) (h m) b :=
        fun heq => hd' ((Equiv.swap (h b) (h m)).injective heq)
      rw [hord d d' e1 e2]
      exact swap_lt_swap_iff hd hd' (hadj d) (hadj d')

/-- **Flattening an arc.**  On a planar diagram with a stacking, the passage at the far end of
the arc at the dart `a` can be moved, by exchanges with the passage next to it in height, until
no passage lies between the two ends of the arc in height.  Every exchange gives a stacking, and
the order of the heights of the other passages is kept. -/
theorem IsStacking.exists_flat (hD : D.IsPlanar) (hh : IsStacking D h) (a : D.Dart) :
    ∃ h', Relation.ReflTransGen (Exchange D) h h' ∧
      (∀ d, ¬ (h' a < h' d ∧ h' d < h' (D.edge a)) ∧
        ¬ (h' (D.edge a) < h' d ∧ h' d < h' a)) ∧
      ∀ d d', h d ≠ h (D.edge a) → h d' ≠ h (D.edge a) →
        (h' d < h' d' ↔ h d < h d') := by
  obtain ⟨h', hc, hadj, hord⟩ := IsStacking.exists_flat_aux hD (D.edge a) _ h hh le_rfl
  rw [D.edge_edge] at hadj
  exact ⟨h', hc, fun d => ⟨(hadj d).2, (hadj d).1⟩, hord⟩

end KauffmanDescent

end LinkPoly
