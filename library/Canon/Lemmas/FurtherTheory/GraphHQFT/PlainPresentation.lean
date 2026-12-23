/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.DrawnGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightLabels

/-!
# Surgery presentations without coupons on the link

An upright graph with a surgery link that carries no coupons is drawn more simply.  A coupon can be
inserted in each component of the link, in a slot whose label is that of the component.

## Main definitions

* `FurtherTheory.GraphHQFT.PlainPresentation`: presentations without coupons on the link.

## Main results

* `FurtherTheory.GraphHQFT.PlainPresentation.isLaidOut`: the graph with the link and its coupons.
-/

open Set CategoryTheory TensorCat DefectTQFT Braid
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box spacePoint drawnPoint drawnCoupon drawnArc LiesAlong)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- A surgery presentation of an upright `G`-graph in which the link carries no coupons.  One slot
of each component of the link has the label of the component. -/
structure PlainPresentation (P : GGraph X x) where
  isUpright : P.graph.IsUpright
  /-- The number of components of the surgery link. -/
  components : ℕ
  /-- The surgery link. -/
  link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) components
  /-- The framing of the link. -/
  tube : Knot.Tube link.toSphere
  /-- The surgery map. -/
  surgery : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → P.space.W
  isSurgeryMap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) tube 0 1
    P.space.orientation.toOrientation surgery
  /-- A map in the homotopy class. -/
  map : P.mapClass.Rep
  /-- The map seen from the viewer. -/
  viewed : C(↥P.graph.supportᶜ, X)
  /-- The homotopy to it. -/
  homotopy : map.1.1.Homotopy viewed
  viewed_high : ∀ p : EuclideanSpace ℝ (Fin 3), 1 ≤ p 2 →
    ∀ h, viewed ⟨surgery (Knot.stereoInv p), h⟩ = x
  /-- The number of slots. -/
  slots : ℕ
  /-- The braid word. -/
  word : List (Fin (slots - 1) × Bool)
  /-- The tracks of the arcs and coupons. -/
  tracks : P.TrackSystem
  /-- The page of the coupons, from left to right: coupons, and labels of strands that pass. -/
  page : List (Fin P.graph.coupons ⊕ (G × (Fin P.graph.arcs ⊕ Fin components)))
  page_perm : (page.filterMap Sum.getLeft?).Perm (List.finRange P.graph.coupons)
  /-- The degrees of the arcs, along their tracks, and of the components of the link. -/
  degree : Fin P.graph.arcs ⊕ Fin components → G
  degree_arc : ∀ r, degree (.inl r) = GGraph.degree φ (tracks (.inl r)).2
  /-- The label of a slot. -/
  label : Fin slots → G × (Fin P.graph.arcs ⊕ Fin components)
  row_eq : pageLabels (fun c => GGraph.plainLabels φ tracks false (.inl c)) page = List.ofFn label
  wordRow_eq : wordRow degree word
    (pageLabels (fun c => GGraph.plainLabels φ tracks true (.inl c)) page) = List.ofFn label
  /-- A slot on each component of the link. -/
  componentSlot : Fin components → Fin slots
  label_componentSlot : ∀ i, label (componentSlot i) = (1, .inr i)
  link_eq : ∀ c (s : ℝ), link c s =
    spacePoint slots
      (drawnPoint word (componentSlot c)
        (Function.minimalPeriod (strandPerm word) (componentSlot c) * s))
      (Function.minimalPeriod (strandPerm word) (componentSlot c) * s)
  framing_eq : ∀ c, (tube.corePair c).sphereLinkingNumber 0 1 =
    ReshetikhinTuraev.linkingMatrix word
      (ReshetikhinTuraev.Component.mk word (componentSlot c))
      (ReshetikhinTuraev.Component.mk word (componentSlot c))
  /-- The slot at which an arc starts. -/
  slot : Fin P.graph.arcs → Fin slots
  /-- The number of turns of an arc. -/
  turns : Fin P.graph.arcs → ℕ
  slot_eq : ∀ c (i : Fin (P.graph.legs c false).length),
    (slot ((P.graph.legs c false).get i).1 : ℕ) =
    firstSlot (fun c => GGraph.plainLabels φ tracks (l := components) false (.inl c)) page c + i
  slot_end : ∀ c (i : Fin (P.graph.legs c true).length),
    ((strandPerm word ^ turns ((P.graph.legs c true).get i).1)
      (slot ((P.graph.legs c true).get i).1) : ℕ) =
    firstSlot (fun c => GGraph.plainLabels φ tracks (l := components) false (.inl c)) page c + i
  turns_pos : ∀ r, 0 < turns r
  slot_ne : ∀ r i, 0 < i → i < turns r → ∀ r', (strandPerm word ^ i) (slot r) ≠ slot r'
  cover : ∀ i : Fin slots, (∃ r, ∃ j < turns r, (strandPerm word ^ j) (slot r) = i) ∨
    ∃ c, (strandPerm word).SameCycle (componentSlot c) i
  coupon_eq : ∀ c, ∀ q ∈ box, P.graph.coupon c q =
    surgery (Knot.stereoInv (drawnCoupon slots
      (firstSlot (fun c => GGraph.plainLabels φ tracks (l := components) false (.inl c)) page c)
      (P.graph.legs c false).length q))
  arc_eq : ∀ r, ∀ q ∈ box,
    P.graph.arc r q = surgery (Knot.stereoInv (drawnArc word (slot r) (turns r) q))
  meridian : ∀ i : Fin slots, ∃ p : Path x x,
    LiesAlong viewed (fun s => surgery (Knot.stereoInv
      (spacePoint slots (slotLoop i s) (Real.pi / 2)))) p ∧
    φ (FundamentalGroup.Concat.mk p) = strandDegree degree (label i)
  track_eq : ∀ c, ∃ p : Path x (viewed (P.graph.copy (.inr c))),
    LiesAlong viewed (fun s => surgery (Knot.stereoInv (drawnCoupon slots
      (firstSlot (fun c => GGraph.plainLabels φ tracks (l := components) false (.inl c)) page c)
      (P.graph.legs c false).length (1 / 2, 1 / 2, 8 - 7 * s)))) p ∧
    ((tracks (.inr c)).2.map map.1.1).cast (map.1.2 _ (tracks (.inr c)).1.2).symm rfl =
      .mk (p.trans (homotopy.evalAt _).symm)

namespace PlainPresentation

variable {φ} {P : GGraph X x} (Q : PlainPresentation φ P)

theorem componentSlot_injective : Function.Injective Q.componentSlot := fun i j h => by
  have := congrArg Q.label h
  rw [Q.label_componentSlot, Q.label_componentSlot] at this
  simpa using this

theorem snd_mem_labels {top : Bool} {c : Fin P.graph.coupons}
    {a : G × (Fin P.graph.arcs ⊕ Fin Q.components)}
    (h : a ∈ GGraph.plainLabels φ Q.tracks top (.inl c)) (i : Fin Q.components) : a.2 ≠ .inr i := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
  simp

theorem mem_page (c : Fin P.graph.coupons) : .inl c ∈ Q.page := by
  obtain ⟨o, ho, h⟩ := List.mem_filterMap.1 (Q.page_perm.mem_iff.2 (List.mem_finRange c))
  exact Sum.getLeft?_eq_some_iff.1 h ▸ ho

/-- The coupons of an upright graph are as wide above as below: on the page the labels above the
coupons put each of them in the same slots as the labels below. -/
theorem firstSlot_top (c : Fin P.graph.coupons) :
    firstSlot (fun c => GGraph.plainLabels φ Q.tracks true (.inl c)) Q.page c =
      firstSlot (fun c => GGraph.plainLabels φ Q.tracks false (.inl c)) Q.page c :=
  firstSlot_congr (fun c => by simp [GGraph.plainLabels, (Q.isUpright.2 c).1]) Q.page c

/-- **The page with the coupons on the link.** -/
theorem exists_page : ∃ page : List ((Fin P.graph.coupons ⊕ Fin Q.components) ⊕
      (G × (Fin P.graph.arcs ⊕ Fin Q.components))),
    page.map (passLink fun i => (1, .inr i)) = Q.page ∧ (page.filterMap Sum.getLeft?).Nodup ∧
      (∀ c, .inl c ∈ page) ∧
      ∀ i, firstSlot (GGraph.plainLabels φ Q.tracks false) page (.inr i) = Q.componentSlot i := by
  obtain ⟨page, h, hn, h'⟩ := exists_linkPage (a := fun i => ((1 : G), Sum.inr i))
    (l := GGraph.plainLabels φ Q.tracks false) (fun _ => rfl) (s := fun i => Q.componentSlot i)
    (Fin.val_injective.comp Q.componentSlot_injective)
    (fun i c h => Q.snd_mem_labels h i rfl) Q.page 0
    (Q.page_perm.nodup_iff.2 (List.nodup_finRange _)) fun i _ _ => by
      rw [Q.row_eq, Nat.sub_zero]
      simp [Q.label_componentSlot]
  have hi (i : Fin Q.components) : .inl (.inr i) ∈ page :=
    (h' i).1.2 ⟨Nat.zero_le _, by rw [Q.row_eq, List.length_ofFn, zero_add]; exact Fin.isLt _⟩
  refine ⟨page, h, hn, ?_, fun i => by simpa using (h' i).2 (hi i)⟩
  rintro (c | i)
  · obtain ⟨((c' | i) | b), hb, e⟩ := List.mem_map.1 (h ▸ Q.mem_page c)
    · exact Sum.inl_injective e ▸ hb
    · cases e
    · cases e
  · exact hi i

/-- The labels of the link are the same below and above the coupons. -/
theorem getElem?_pageLabels_iff {κ β γ : Type*} {l l' : κ → List (β × γ)}
    (hl : ∀ c, (l c).length = (l' c).length) {b : γ} (h : ∀ c, ∀ a ∈ l c, a.2 ≠ b)
    (h' : ∀ c, ∀ a ∈ l' c, a.2 ≠ b) : ∀ (page : List (κ ⊕ (β × γ))) (p : ℕ),
      (pageLabels l page)[p]?.map Prod.snd = some b ↔
        (pageLabels l' page)[p]?.map Prod.snd = some b
  | [], p => Iff.rfl
  | .inl c :: r, p => by
    have key : ∀ {l : κ → List (β × γ)}, pageLabels l (.inl c :: r) = l c ++ pageLabels l r :=
      rfl
    rw [key, key]
    by_cases hp : p < (l c).length
    · rw [List.getElem?_append_left hp, List.getElem?_append_left (hl c ▸ hp)]
      simp only [Option.map_eq_some_iff]
      exact ⟨fun ⟨a, ha, e⟩ => (h c a (List.mem_of_getElem? ha) e).elim,
        fun ⟨a, ha, e⟩ => (h' c a (List.mem_of_getElem? ha) e).elim⟩
    · rw [List.getElem?_append_right (not_lt.1 hp),
        List.getElem?_append_right (hl c ▸ not_lt.1 hp), hl]
      exact getElem?_pageLabels_iff hl h h' r _
  | .inr a :: r, 0 => Iff.rfl
  | .inr a :: r, p + 1 => getElem?_pageLabels_iff hl h h' r p

section Row

variable {ι : Type} {d : ι → G}

theorem length_crossRow : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    (crossRow d i e r).length = r.length
  | 0, e, [] => by cases e <;> rfl
  | 0, e, [_] => by cases e <;> rfl
  | 0, e, _ :: _ :: _ => by cases e <;> rfl
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => congrArg (· + 1) (length_crossRow i e r)

theorem length_wordRow {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    (wordRow d w r).length = r.length
  | [], _ => rfl
  | _ :: w, r => (length_crossRow _ _ _).trans (length_wordRow w r)

/-- A crossing swaps the labels of its two strands. -/
theorem getElem?_crossRow_snd : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)) (p : ℕ),
    i + 1 < r.length →
      (crossRow d i e r)[p]?.map Prod.snd = r[Equiv.swap i (i + 1) p]?.map Prod.snd
  | 0, e, a :: b :: r, 0, _ => by cases e <;> simp [crossRow]
  | 0, e, a :: b :: r, 1, _ => by cases e <;> simp [crossRow]
  | 0, e, a :: b :: r, p + 2, _ => by
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    cases e <;> simp [crossRow]
  | i + 1, e, a :: r, 0, _ => by
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp [crossRow]
  | i + 1, e, a :: r, p + 1, h => by
    have hs : Equiv.swap (i + 1) (i + 1 + 1) (p + 1) = Equiv.swap i (i + 1) p + 1 := by
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    rw [hs]
    simpa [crossRow] using getElem?_crossRow_snd i e r p (by simpa using h)

/-- The labels of the row at the top of a word are those at the bottom, moved by the strands. -/
theorem getElem?_wordRow_snd {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    r.length = n → ∀ y : Fin n,
      (wordRow d w r)[y.val]?.map Prod.snd = r[(strandPerm w y).val]?.map Prod.snd
  | [], _, _, _ => rfl
  | a :: w, r, hr, y => by
    have ha : a.1.val + 1 < n := by omega
    rw [wordRow, getElem?_crossRow_snd _ _ _ _ (by rw [length_wordRow, hr]; exact ha),
      strandPerm_cons, Equiv.Perm.mul_apply]
    refine Eq.trans ?_ (getElem?_wordRow_snd w r hr (BraidGroup.adjSwap n a.1 y))
    refine congrArg (fun p => (wordRow d w r)[p]?.map Prod.snd) ?_
    exact Fin.val_injective.swap_apply (⟨a.1.val, by omega⟩ : Fin n) ⟨a.1.val + 1, ha⟩ y

end Row

/-- The strands of the link keep their labels. -/
theorem snd_label_strandPerm (i : Fin Q.components) (k : Fin Q.slots) :
    (Q.label (strandPerm Q.word k)).2 = .inr i ↔ (Q.label k).2 = .inr i := by
  have hl := congrArg List.length Q.wordRow_eq
  rw [length_wordRow, List.length_ofFn] at hl
  have h := getElem?_wordRow_snd (d := Q.degree) Q.word _ hl k
  have h' := getElem?_pageLabels_iff (l := fun c => GGraph.plainLabels φ Q.tracks false (.inl c))
    (l' := fun c => GGraph.plainLabels φ Q.tracks true (.inl c)) (b := Sum.inr i)
    (fun c => by simp [GGraph.plainLabels, (Q.isUpright.2 c).1])
    (fun c a ha => Q.snd_mem_labels ha i) (fun c a ha => Q.snd_mem_labels ha i) Q.page
    (strandPerm Q.word k)
  rw [← h, Q.wordRow_eq, Q.row_eq] at h'
  simpa using h'

theorem snd_label_of_sameCycle {i : Fin Q.components} {k : Fin Q.slots}
    (h : (strandPerm Q.word).SameCycle (Q.componentSlot i) k) : (Q.label k).2 = .inr i := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  induction m with
  | zero => simp [Q.label_componentSlot]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, snd_label_strandPerm]
    exact ih (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _))

/-- The arcs start from slots with their labels. -/
theorem snd_label_slot (r : Fin P.graph.arcs) : (Q.label (Q.slot r)).2 = .inl r := by
  obtain ⟨⟨c, i⟩, rfl⟩ := (Q.isUpright.legEquiv false).surjective r
  change (Q.label (Q.slot ((P.graph.legs c false).get i).1)).2 = .inl
    ((P.graph.legs c false).get i).1
  have h := getElem?_firstSlot (l := fun c => GGraph.plainLabels φ Q.tracks false (.inl c))
    (Q.mem_page c) (i := i) (by simp [GGraph.plainLabels])
  rw [← Q.slot_eq, Q.row_eq] at h
  have h := congrArg (Option.map Prod.snd) h
  simpa [GGraph.plainLabels] using h

/-- No component of the link goes through a slot at which an arc starts. -/
theorem not_sameCycle (i : Fin Q.components) (r : Fin P.graph.arcs) :
    ¬ (strandPerm Q.word).SameCycle (Q.componentSlot i) (Q.slot r) := fun h => by
  simpa [Q.snd_label_slot] using Q.snd_label_of_sameCycle h

theorem componentSlot_unique {i j : Fin Q.components}
    (h : (strandPerm Q.word).SameCycle (Q.componentSlot i) (Q.componentSlot j)) : i = j := by
  simpa [Q.label_componentSlot, eq_comm] using Q.snd_label_of_sameCycle h

/-- The page with the coupons on the link. -/
def couponPage : List ((Fin P.graph.coupons ⊕ Fin Q.components) ⊕
    (G × (Fin P.graph.arcs ⊕ Fin Q.components))) :=
  Q.exists_page.choose

theorem map_couponPage : Q.couponPage.map (passLink fun i => (1, .inr i)) = Q.page :=
  Q.exists_page.choose_spec.1

theorem nodup_couponPage : (Q.couponPage.filterMap Sum.getLeft?).Nodup :=
  Q.exists_page.choose_spec.2.1

theorem mem_couponPage (c : Fin P.graph.coupons ⊕ Fin Q.components) : .inl c ∈ Q.couponPage :=
  Q.exists_page.choose_spec.2.2.1 c

theorem firstSlot_inr (i : Fin Q.components) :
    firstSlot (GGraph.plainLabels φ Q.tracks false) Q.couponPage (.inr i) = Q.componentSlot i :=
  Q.exists_page.choose_spec.2.2.2 i

theorem firstSlot_inl (c : Fin P.graph.coupons) :
    firstSlot (GGraph.plainLabels φ Q.tracks false) Q.couponPage (.inl c) =
      firstSlot (fun c => GGraph.plainLabels φ Q.tracks false (.inl c)) Q.page c := by
  rw [← Q.map_couponPage]
  exact (firstSlot_passLink (fun _ => rfl) c Q.couponPage).symm

theorem pageLabels_couponPage (top : Bool) : pageLabels (GGraph.plainLabels φ Q.tracks top)
    Q.couponPage =
    pageLabels (fun c => GGraph.plainLabels φ Q.tracks top (.inl c)) Q.page := by
  rw [← Q.map_couponPage]
  exact (pageLabels_passLink (fun _ => rfl) Q.couponPage).symm

/-- The ends of the arcs on the coupons of the graph and of the link. -/
def legs : Fin P.graph.coupons ⊕ Fin Q.components → Bool →
    List ((Fin P.graph.arcs ⊕ Fin Q.components) × Bool)
  | .inl c, top => (P.graph.legs c top).map (Prod.map .inl id)
  | .inr i, top => [(.inr i, !top)]

theorem get_legs (c : Fin P.graph.coupons) (top : Bool) (i : Fin (Q.legs (.inl c) top).length) :
    (Q.legs (.inl c) top).get i =
      Prod.map .inl id ((P.graph.legs c top).get (i.cast (List.length_map _))) :=
  List.getElem_map _

theorem length_labels (top : Bool) (c : Fin P.graph.coupons ⊕ Fin Q.components) :
    (GGraph.plainLabels φ Q.tracks top c).length = (Q.legs c top).length := by
  cases c <;> simp [GGraph.plainLabels, legs]

/-- The slot at which an arc of the graph or a component of the link starts. -/
def start : Fin P.graph.arcs ⊕ Fin Q.components → Fin Q.slots :=
  Sum.elim Q.slot Q.componentSlot

/-- The number of turns of an arc of the graph or a component of the link. -/
def period : Fin P.graph.arcs ⊕ Fin Q.components → ℕ :=
  Sum.elim Q.turns fun i => Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot i)

/-- **The graph with the link and its coupons** is laid out. -/
theorem isLaidOut : IsLaidOut Q.word Q.legs
    (firstSlot (GGraph.plainLabels φ Q.tracks false) Q.couponPage) Q.start Q.period where
  exists_mem := by
    rintro (r | i) e
    · obtain ⟨c, hc⟩ := Q.isUpright.1 r e
      exact ⟨.inl c, List.mem_map.2 ⟨_, hc, rfl⟩⟩
    · exact ⟨.inr i, by simp [legs]⟩
  snd_eq := by
    rintro (c | i) top a ha
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact Q.isUpright.end_eq hb
    · rw [List.mem_singleton.1 ha]
  length_eq := by
    rintro (c | i)
    · simpa [legs] using (Q.isUpright.2 c).1
    · rfl
  length_pos := by
    rintro (c | i)
    · simpa [legs] using (Q.isUpright.2 c).2
    · exact one_pos
  first_add_le c := by
    have h := firstSlot_add_le (l := GGraph.plainLabels φ Q.tracks false) (Q.mem_couponPage c)
    rwa [pageLabels_couponPage, Q.row_eq, List.length_ofFn, length_labels] at h
  apart c c' h := by
    have h := firstSlot_apart (l := GGraph.plainLabels φ Q.tracks false) h (Q.mem_couponPage c)
      (Q.mem_couponPage c')
    rwa [length_labels, length_labels] at h
  slot_eq := by
    rintro (c | i) j
    · rw [firstSlot_inl, Q.get_legs]
      exact Q.slot_eq c _
    · obtain rfl : j = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
      exact (Q.firstSlot_inr i).symm
  slot_end := by
    rintro (c | i) j
    · rw [firstSlot_inl, Q.get_legs]
      exact Q.slot_end c _
    · obtain rfl : j = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 j.isLt)
      have h := Function.isPeriodicPt_minimalPeriod (strandPerm Q.word) (Q.componentSlot i)
      rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow] at h
      exact (congrArg Fin.val h).trans (Q.firstSlot_inr i).symm
  turns_pos := by
    rintro (r | i)
    · exact Q.turns_pos r
    · exact Function.minimalPeriod_pos_of_mem_periodicPts
        (Function.Injective.mem_periodicPts (strandPerm Q.word).injective _)
  slot_ne := by
    rintro (r | i) j h₀ h₁ (r' | i') h
    · exact Q.slot_ne r j h₀ h₁ r' h
    · exact Q.not_sameCycle i' r (Equiv.Perm.SameCycle.symm ⟨j, h⟩)
    · exact Q.not_sameCycle i r' ⟨j, h⟩
    · obtain rfl := Q.componentSlot_unique ⟨j, h⟩
      refine h₁.not_ge (Function.IsPeriodicPt.minimalPeriod_le h₀ ?_)
      rwa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]

end PlainPresentation

end FurtherTheory.GraphHQFT
