/-
The walk along an oriented diagram with some crossings smoothed, and its ascending states.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.MarkingSmooth
import Canon.LinkPoly.Conway

/-!
# The walk along a smoothed diagram and its ascending states

The state sum of the Conway polynomial runs over the sets `S` of crossings of an oriented diagram
for which the walk along the diagram, turning at the crossings of `S`, is ascending
(`LinkPoly.conway.IsAscending`).  This file puts the condition into a form in which crossings can
be changed and smoothed: the walk is a permutation of the darts, and a state is ascending when
the darts at which strands arrive carry a time that rises along the walk and at which, at every
crossing of the state, the over strand arrives before the under strand.

## Main definitions and results

* `LinkPoly.Descent.IsTime`: a time for a map, counted from a base point; two times for the same
  map order the points in the same way (`LinkPoly.Descent.IsTime.lt_iff`).
* `LinkPoly.Descent.walk`: the walk along the diagram with the crossings of a set smoothed, as a
  permutation of the darts.
* `LinkPoly.Descent.Asc`: the ascending states, in terms of times.
* `LinkPoly.Descent.isAscending_iff_asc`: they are the ascending states of the Conway polynomial.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open _root_.LinkPoly
open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD Equiv

section Time

variable {α : Type*}

/-- The function `T` is a time for the map `f` on the points with the property `I`, counted from
the point `i₀`: different points have different times, and the time rises from every point to its
image, unless the image is `i₀`. -/
def IsTime (f : α → α) (I : α → Prop) (i₀ : α) (T : α → ℕ) : Prop :=
  (∀ a b, I a → I b → T a = T b → a = b) ∧ ∀ a, I a → f a ≠ i₀ → T a < T (f a)

variable {f : α → α} {I : α → Prop} {i₀ : α}

/-- Different points have different times. -/
theorem IsTime.injective {T : α → ℕ} (hT : IsTime f I i₀ T) :
    ∀ a b, I a → I b → T a = T b → a = b :=
  hT.1

/-- The time rises from a point to its image, unless the image is the base point. -/
theorem IsTime.step {T : α → ℕ} (hT : IsTime f I i₀ T) :
    ∀ a, I a → f a ≠ i₀ → T a < T (f a) :=
  hT.2

/-- A time rises along the orbit of the base point until the orbit returns to the base point. -/
theorem IsTime.lt_iterate {T : α → ℕ} (hT : IsTime f I i₀ T) (hI : ∀ a, I a → I (f a))
    (hi₀ : I i₀) {j k : ℕ} (hjk : j < k) (hk : ∀ m, 0 < m → m ≤ k → f^[m] i₀ ≠ i₀) :
    T (f^[j] i₀) < T (f^[k] i₀) := by
  have hIk : ∀ m, I (f^[m] i₀) := by
    intro m
    induction m with
    | zero => exact hi₀
    | succ m ih => rw [Function.iterate_succ_apply']; exact hI _ ih
  induction k with
  | zero => omega
  | succ k ih =>
    have h1 : T (f^[k] i₀) < T (f^[k + 1] i₀) := by
      rw [Function.iterate_succ_apply']
      refine hT.step _ (hIk k) ?_
      rw [← Function.iterate_succ_apply' f k i₀]
      exact hk (k + 1) (by omega) le_rfl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | rfl
    · exact (ih h fun m hm hmk => hk m hm (by omega)).trans h1
    · exact h1

/-- Every point with the property `I` lies on the orbit of the base point of a time. -/
theorem IsTime.exists_iterate [Finite α] {T : α → ℕ} (hT : IsTime f I i₀ T)
    (hf : Function.Injective f) (hI : ∀ a, I a → I (f a)) {a : α} (ha : I a) :
    ∃ k, f^[k] i₀ = a := by
  by_contra hcon
  have hper := Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts a)
  have hPa := Function.isPeriodicPt_minimalPeriod f a
  -- the orbit of `a` never meets the base point
  have hne : ∀ m, f^[m] a ≠ i₀ := by
    intro m hm
    apply hcon
    refine ⟨(m + 1) * Function.minimalPeriod f a - m, ?_⟩
    have h1 : f^[(m + 1) * Function.minimalPeriod f a] a = a := (hPa.const_mul (m + 1)).eq
    have h2 : m ≤ (m + 1) * Function.minimalPeriod f a := by nlinarith
    rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel h2, h1]
  have hIk : ∀ m, I (f^[m] a) := by
    intro m
    induction m with
    | zero => exact ha
    | succ m ih => rw [Function.iterate_succ_apply']; exact hI _ ih
  have hgrow : ∀ m, T a + m ≤ T (f^[m] a) := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have h1 : T (f^[m] a) < T (f^[m + 1] a) := by
        rw [Function.iterate_succ_apply']
        refine hT.step _ (hIk m) ?_
        rw [← Function.iterate_succ_apply' f m a]
        exact hne (m + 1)
      omega
  have := hgrow (Function.minimalPeriod f a)
  rw [hPa.eq] at this
  omega

/-- Two times for the same map and the same base point order the points in the same way. -/
theorem IsTime.lt_iff [Finite α] {T T' : α → ℕ} (hT : IsTime f I i₀ T) (hT' : IsTime f I i₀ T')
    (hf : Function.Injective f) (hI : ∀ a, I a → I (f a)) (hi₀ : I i₀) {a b : α} (ha : I a)
    (hb : I b) : T a < T b ↔ T' a < T' b := by
  have hper := Function.minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts i₀)
  have key : ∀ {U : α → ℕ}, IsTime f I i₀ U → ∀ j k, j < Function.minimalPeriod f i₀ →
      k < Function.minimalPeriod f i₀ → (U (f^[j] i₀) < U (f^[k] i₀) ↔ j < k) := by
    intro U hU j k hj hk
    have hmin : ∀ n, ∀ m, 0 < m → m ≤ n → n < Function.minimalPeriod f i₀ → f^[m] i₀ ≠ i₀ :=
      fun n m hm hmn hn =>
        Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (by omega)
    constructor
    · intro h
      by_contra hjk
      rcases Nat.lt_or_ge k j with h' | h'
      · have := hU.lt_iterate hI hi₀ h' fun m hm hmj => hmin j m hm hmj hj
        omega
      · obtain rfl : j = k := by omega
        omega
    · exact fun h => hU.lt_iterate hI hi₀ h fun m hm hmk => hmin k m hm hmk hk
  obtain ⟨j, rfl⟩ := hT.exists_iterate hf hI ha
  obtain ⟨k, rfl⟩ := hT.exists_iterate hf hI hb
  rw [← Function.iterate_mod_minimalPeriod_eq (n := j),
    ← Function.iterate_mod_minimalPeriod_eq (n := k),
    key hT _ _ (Nat.mod_lt _ hper) (Nat.mod_lt _ hper),
    key hT' _ _ (Nat.mod_lt _ hper) (Nat.mod_lt _ hper)]

/-- If every point with the property `I` lies on the orbit of `i₀`, the number of steps from
`i₀` is a time. -/
theorem exists_isTime (hf : Function.Injective f) (h : ∀ a, I a → ∃ k, f^[k] i₀ = a) :
    ∃ T, IsTime f I i₀ T := by
  classical
  refine ⟨fun a => if ha : ∃ k, f^[k] i₀ = a then Nat.find ha else 0, ?_, ?_⟩
  · intro a b ha hb hab
    have h1 := h a ha
    have h2 := h b hb
    simp only [dif_pos h1, dif_pos h2] at hab
    rw [← Nat.find_spec h1, ← Nat.find_spec h2, hab]
  · intro a ha hne
    have h1 := h a ha
    have h2 : ∃ k, f^[k] i₀ = f a := ⟨Nat.find h1 + 1, by
      rw [Function.iterate_succ_apply', Nat.find_spec h1]⟩
    simp only [dif_pos h1, dif_pos h2]
    by_contra hcon
    rw [not_lt] at hcon
    have h3 := Nat.find_spec h2
    rcases Nat.eq_zero_or_pos (Nat.find h2) with h0 | hpos
    · rw [h0] at h3
      exact hne h3.symm
    · obtain ⟨m, hm⟩ : ∃ m, Nat.find h2 = m + 1 := ⟨Nat.find h2 - 1, by omega⟩
      rw [hm, Function.iterate_succ_apply'] at h3
      have := Nat.find_min' h1 (hf h3)
      omega

end Time

section Walk

variable {D : PD} (o : D.Orientation)

/-- The other dart of the same crossing with the same direction: the strands arrive at two
neighbouring darts of a crossing and leave at the two others. -/
def partner (d : D.Dart) : D.Dart :=
  if o.out (d.1, d.2 + 1) = o.out d then (d.1, d.2 + 1) else (d.1, d.2 - 1)

/-- The partner of a dart is a dart of the same crossing. -/
theorem partner_fst (d : D.Dart) : (partner o d).1 = d.1 := by
  unfold partner
  split_ifs <;> rfl

/-- A dart and its partner have the same direction. -/
theorem out_partner (d : D.Dart) : o.out (partner o d) = o.out d := by
  obtain ⟨c, i⟩ := d
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) → ∀ i,
      f (if f (i + 1) = f i then i + 1 else i - 1) = f i := by decide
  have h := key (fun j => o.out (c, j)) (fun j => o.out_opp (c, j)) i
  unfold partner
  simp only at h ⊢
  split_ifs with h1
  · rw [if_pos h1] at h
    exact h
  · rw [if_neg h1] at h
    exact h

/-- The partner of a dart is another dart. -/
theorem partner_ne (d : D.Dart) : partner o d ≠ d := by
  intro h
  have h' := congrArg Prod.snd h
  have key : ∀ i : ZMod 4, i + 1 ≠ i ∧ i - 1 ≠ i := by decide
  unfold partner at h'
  split_ifs at h'
  · exact (key d.2).1 h'
  · exact (key d.2).2 h'

/-- The partner of the partner of a dart is the dart. -/
theorem partner_partner (d : D.Dart) : partner o (partner o d) = d := by
  have h1 : partner o (partner o d) ≠ partner o d := partner_ne o _
  rcases eq_or_eq_of_out_eq o (z := d) (z' := partner o d) (w := partner o (partner o d))
    (partner_fst o d) ((partner_fst o _).trans (partner_fst o d)) (partner_ne o d).symm
    (out_partner o d) ((out_partner o _).trans (out_partner o d)) with h | h
  · exact h
  · exact absurd h h1

/-- A dart and its partner lie on different strands of their crossing. -/
theorem isOver_partner (d : D.Dart) : D.isOver (partner o d) = !D.isOver d := by
  unfold partner
  split_ifs
  · exact D.isOver_rot d.1 d.2
  · exact D.isOver_sub_one d.1 d.2

/-- A dart of the crossing of `d` with the direction of `d` is `d` or its partner. -/
theorem eq_or_eq_partner {d w : D.Dart} (hw : w.1 = d.1) (hwo : o.out w = o.out d) :
    w = d ∨ w = partner o d :=
  eq_or_eq_of_out_eq o (partner_fst o d) hw (partner_ne o d).symm (out_partner o d) hwo

/-- The passage through a crossing of the set `S` turns to the partner; the other darts are
kept. -/
def turn (S : Finset D.Crossing) (d : D.Dart) : D.Dart := if d.1 ∈ S then partner o d else d

/-- Turning twice leads back to the dart. -/
theorem turn_involutive (S : Finset D.Crossing) : Function.Involutive (turn o S) := by
  intro d
  unfold turn
  by_cases h : d.1 ∈ S
  · rw [if_pos h, if_pos (by rw [partner_fst]; exact h), partner_partner]
  · rw [if_neg h, if_neg h]

/-- The walk along the curve obtained from an oriented diagram by smoothing the crossings of a
set `S` along the orientation, as a permutation of the darts: from a dart at which a strand
arrives, turn to the other arriving strand if the crossing is in `S`, cross the crossing and
follow the arc to the dart at which it arrives next. -/
def walk (S : Finset D.Crossing) : Perm D.Dart := nextPass D * (turn_involutive o S).toPerm

/-- A step of the walk: turn, then pass to the next dart at which the strand arrives. -/
theorem walk_apply (S : Finset D.Crossing) (d : D.Dart) :
    walk o S d = nextPass D (turn o S d) := rfl

/-- At a crossing of the state the walk goes on along the other strand. -/
theorem walk_of_mem {S : Finset D.Crossing} {d : D.Dart} (h : d.1 ∈ S) :
    walk o S d = nextPass D (partner o d) := by
  rw [walk_apply, turn, if_pos h]

/-- At a crossing outside the state the walk goes straight on. -/
theorem walk_of_notMem {S : Finset D.Crossing} {d : D.Dart} (h : d.1 ∉ S) :
    walk o S d = nextPass D d := by
  rw [walk_apply, turn, if_neg h]

/-- The walk leads from a dart at which a strand arrives to a dart at which a strand arrives. -/
theorem out_walk (S : Finset D.Crossing) (d : D.Dart) : o.out (walk o S d) = o.out d := by
  rw [walk_apply, out_nextPass]
  unfold turn
  split_ifs
  · exact out_partner o d
  · rfl

/-- The walk stays on the darts at which strands arrive. -/
theorem out_iterate_walk (S : Finset D.Crossing) (d : D.Dart) (k : ℕ) :
    o.out ((walk o S)^[k] d) = o.out d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', out_walk, ih]

/-- The arc that leaves a crossing after a step of the walk of the Conway polynomial ends at the
next dart of the walk. -/
theorem edge_step (S : Finset D.Crossing) {d : D.Dart} (hd : o.out d = true) :
    D.edge (conway.step D o S d) = walk o S (D.edge d) ∧ o.out (conway.step D o S d) = true := by
  have he : o.out (D.edge d) = false := by rw [o.out_edge, hd]; rfl
  unfold conway.step
  by_cases hS : (D.edge d).1 ∈ S
  · rw [if_pos hS, walk_of_mem o hS, nextPass_apply]
    have hp : D.opp (partner o (D.edge d)) =
        if o.out ((D.edge d).1, (D.edge d).2 + 1) then ((D.edge d).1, (D.edge d).2 + 1)
        else ((D.edge d).1, (D.edge d).2 - 1) := by
      have key : ∀ i : ZMod 4, i - 1 + 2 = i + 1 ∧ i + 1 + 2 = i - 1 := by decide
      unfold partner
      rw [he]
      cases h : o.out ((D.edge d).1, (D.edge d).2 + 1)
      · rw [if_pos rfl, if_neg (by simp)]
        exact Prod.ext rfl (key _).2
      · rw [if_neg (by simp), if_pos rfl]
        exact Prod.ext rfl (key _).1
    rw [← hp]
    exact ⟨rfl, by rw [o.out_opp, out_partner, he]; rfl⟩
  · rw [if_neg hS, walk_of_notMem o hS, nextPass_apply]
    exact ⟨rfl, by rw [o.out_opp, he]; rfl⟩

/-- The arcs of the walk of the Conway polynomial end at the darts of the walk. -/
theorem edge_iterate_step (S : Finset D.Crossing) {b : D.Dart} (hb : o.out b = true)
    (k : ℕ) : D.edge ((conway.step D o S)^[k] b) = (walk o S)^[k] (D.edge b) ∧
      o.out ((conway.step D o S)^[k] b) = true := by
  induction k with
  | zero => exact ⟨rfl, hb⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.1]
    exact edge_step o S ih.2

/-- Half of the darts of an oriented diagram are darts at which a strand arrives. -/
theorem card_filter_out_eq_false :
    (Finset.univ.filter fun d : D.Dart => o.out d = false).card = 2 * D.numCrossings := by
  have h1 : (Finset.univ.filter fun d : D.Dart => o.out d = false).card =
      (Finset.univ.filter fun d : D.Dart => ¬ o.out d = false).card := by
    refine Finset.card_bij (fun d _ => D.opp d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨Finset.mem_univ _, by rw [o.out_opp, hd.2]; simp⟩
    · intro a _ b _ h
      rw [← D.opp_opp a, h, D.opp_opp]
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨D.opp b, ?_, D.opp_opp b⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [o.out_opp]
      cases h : o.out b
      · exact absurd h hb.2
      · rfl
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset D.Dart))
    (fun d : D.Dart => o.out d = false)
  have h3 : (Finset.univ : Finset D.Dart).card = D.numCrossings * 4 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  omega

/-- The set `S` of crossings is an ascending state of the oriented diagram `X` for the walk that
first arrives at the dart `i₀`: the darts at which strands arrive carry a time for the walk along
the curve with the crossings of `S` smoothed, counted from `i₀`, for which the over strand
arrives before the under strand at every crossing of `S`. -/
def Asc (X : Σ D : PD, D.Orientation) (S : Finset X.1.Crossing) (i₀ : X.1.Dart) : Prop :=
  ∃ T : X.1.Dart → ℕ, IsTime (walk X.2 S) (fun d => X.2.out d = false) i₀ T ∧
    ∀ i, X.2.out i = false → i.1 ∈ S → X.1.isOver i = true → T i < T (partner X.2 i)

/-- The two forms of the ascending states agree: the walk that starts on the arc leaving a
crossing at `b` first arrives at the other end of this arc. -/
theorem isAscending_iff_asc (S : Finset D.Crossing) {b : D.Dart} (hb : o.out b = true) :
    conway.IsAscending D o S b ↔ Asc ⟨D, o⟩ S (D.edge b) := by
  have hi₀ : o.out (D.edge b) = false := by rw [o.out_edge, hb]; rfl
  have hinj : Function.Injective (walk o S) := (walk o S).injective
  have hI : ∀ a : D.Dart, o.out a = false → o.out (walk o S a) = false :=
    fun a ha => (out_walk o S a).trans ha
  have hE : ∀ k, D.edge ((conway.step D o S)^[k] b) = (walk o S)^[k] (D.edge b) :=
    fun k => (edge_iterate_step o S hb k).1
  have hIk : ∀ k, o.out ((walk o S)^[k] (D.edge b)) = false :=
    fun k => (out_iterate_walk o S _ k).trans hi₀
  have hedge : ∀ {x y : D.Dart}, D.edge x = D.edge y → x = y := fun {x y} h => by
    rw [← D.edge_edge x, h, D.edge_edge]
  constructor
  · rintro ⟨h1, h2⟩
    have hmin : ∀ m, 0 < m → m < 2 * D.numCrossings → (walk o S)^[m] (D.edge b) ≠ D.edge b := by
      intro m hm hmN h
      rw [← hE] at h
      exact (h2 m hmN).1 hm (hedge h)
    have hdist : ∀ j k, j < k → k < 2 * D.numCrossings →
        (walk o S)^[j] (D.edge b) ≠ (walk o S)^[k] (D.edge b) := by
      intro j k hjk hk h
      have h' : (walk o S)^[j] (D.edge b) = (walk o S)^[j] ((walk o S)^[k - j] (D.edge b)) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hjk.le]
        exact h
      exact hmin (k - j) (by omega) (by omega) ((hinj.iterate j h').symm)
    -- every arriving dart is visited
    have himg : (Finset.range (2 * D.numCrossings)).image (fun k => (walk o S)^[k] (D.edge b)) =
        Finset.univ.filter fun d : D.Dart => o.out d = false := by
      apply Finset.eq_of_subset_of_card_le
      · intro d hd
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hd
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hIk k⟩
      · rw [card_filter_out_eq_false, Finset.card_image_of_injOn, Finset.card_range]
        intro j hj k hk h
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h' | h'
        · exact hdist j k h' (Finset.mem_range.1 hk) h
        · exact hdist k j h' (Finset.mem_range.1 hj) h.symm
    have hsurj : ∀ a : D.Dart, o.out a = false →
        ∃ k < 2 * D.numCrossings, (walk o S)^[k] (D.edge b) = a := by
      intro a ha
      have : a ∈ (Finset.range (2 * D.numCrossings)).image
          (fun k => (walk o S)^[k] (D.edge b)) := by
        rw [himg]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 this
      exact ⟨k, Finset.mem_range.1 hk, rfl⟩
    obtain ⟨T, hT⟩ := exists_isTime (I := fun d : D.Dart => o.out d = false) hinj
      fun a ha => let ⟨k, _, hk⟩ := hsurj a ha; ⟨k, hk⟩
    refine ⟨T, hT, ?_⟩
    intro i hi hiS hov
    obtain ⟨k, hk, hku⟩ := hsurj (partner o i) ((out_partner o i).trans hi)
    have hkS : (D.edge ((conway.step D o S)^[k] b)).1 ∈ S := by
      rw [hE, hku, partner_fst]
      exact hiS
    have hku' : D.isOver (D.edge ((conway.step D o S)^[k] b)) = false := by
      rw [hE, hku, isOver_partner, hov]
      rfl
    obtain ⟨j, hjk, hj⟩ := (h2 k hk).2 hkS hku'
    rw [hE, hE, hku, partner_fst] at hj
    have hji : (walk o S)^[j] (D.edge b) = i := by
      rcases eq_or_eq_partner o hj ((hIk j).trans hi.symm) with h | h
      · exact h
      · exact absurd (h.trans hku.symm) (hdist j k hjk hk)
    have hlt := hT.lt_iterate hI hi₀ hjk fun m hm hmk => hmin m hm (by omega)
    rw [hji, hku] at hlt
    exact hlt
  · rintro ⟨T, hT, hov⟩
    have hper := Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts (D.edge b))
    have hmin : ∀ m, 0 < m → m < Function.minimalPeriod (walk o S) (D.edge b) →
        (walk o S)^[m] (D.edge b) ≠ D.edge b := fun m hm hmP =>
      Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) hmP
    have hlt : ∀ j k, j < k → k < Function.minimalPeriod (walk o S) (D.edge b) →
        T ((walk o S)^[j] (D.edge b)) < T ((walk o S)^[k] (D.edge b)) := fun j k hjk hk =>
      hT.lt_iterate hI hi₀ hjk fun m hm hmk => hmin m hm (by omega)
    have hsurj : ∀ a : D.Dart, o.out a = false →
        ∃ k < Function.minimalPeriod (walk o S) (D.edge b), (walk o S)^[k] (D.edge b) = a := by
      intro a ha
      obtain ⟨k, rfl⟩ := hT.exists_iterate hinj hI ha
      exact ⟨k % Function.minimalPeriod (walk o S) (D.edge b), Nat.mod_lt _ hper,
        Function.iterate_mod_minimalPeriod_eq⟩
    -- the period is the number of arriving darts
    have hP : Function.minimalPeriod (walk o S) (D.edge b) = 2 * D.numCrossings := by
      rw [← card_filter_out_eq_false o]
      apply le_antisymm
      · rw [← Finset.card_range (Function.minimalPeriod (walk o S) (D.edge b))]
        refine Finset.card_le_card_of_injOn (fun k => (walk o S)^[k] (D.edge b)) ?_ ?_
        · intro k _
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hIk k⟩
        · intro j hj k hk h
          have hj' := Finset.mem_range.1 hj
          have hk' := Finset.mem_range.1 hk
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h' | h'
          · have := hlt j k h' hk'
            simp only at h
            rw [h] at this
            exact lt_irrefl _ this
          · have := hlt k j h' hj'
            simp only at h
            rw [h] at this
            exact lt_irrefl _ this
      · have hsub : (Finset.univ.filter fun d : D.Dart => o.out d = false) ⊆
            (Finset.range (Function.minimalPeriod (walk o S) (D.edge b))).image
              (fun k => (walk o S)^[k] (D.edge b)) := by
          intro a ha
          obtain ⟨k, hk, rfl⟩ := hsurj a (Finset.mem_filter.1 ha).2
          exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)
    rw [hP] at hmin hlt hsurj
    refine ⟨?_, fun k hk => ⟨fun hk0 h => ?_, fun hkS hku => ?_⟩⟩
    · apply hedge
      rw [hE, ← hP]
      exact Function.isPeriodicPt_minimalPeriod _ _
    · exact hmin k hk0 hk (by rw [← hE, h])
    · rw [hE] at hkS hku
      have hpo : o.out (partner o ((walk o S)^[k] (D.edge b))) = false :=
        (out_partner o _).trans (hIk k)
      have h1 := hov _ hpo (by rw [partner_fst]; exact hkS) (by rw [isOver_partner, hku]; rfl)
      rw [partner_partner] at h1
      obtain ⟨j, hj, hjp⟩ := hsurj _ hpo
      refine ⟨j, ?_, ?_⟩
      · by_contra hjk
        rw [← hjp] at h1
        rcases Nat.lt_or_eq_of_le (not_lt.1 hjk) with h' | h'
        · exact absurd (hlt k j h' hj) (not_lt.2 h1.le)
        · rw [h'] at h1
          exact lt_irrefl _ h1
      · rw [hE, hE, hjp, partner_fst]

end Walk

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
