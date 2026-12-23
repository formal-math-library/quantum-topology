/-
The actions of marked arcs along tracked Reidemeister moves of labelled codes.
-/
import Canon.Lemmas.Khovanov.Basepoint.Moves
import Canon.Lemmas.Khovanov.Basepoint.Slide
import Canon.Lemmas.Khovanov.MoveCubes
import Canon.Lemmas.Lee.TrackedMove

/-!
# Marked components along tracked moves

Two labelled codes are equivalent when an equivalence of their Khovanov homologies intertwines
the actions of any two arcs whose components carry the same label.  Where `2 = 0` it is enough to
have one pair of related arcs for each component, as the arcs of one component act alike.  Every
tracked move, and so every tracked chain, gives such an equivalence.

## Main definitions and results

* `KhovanovB.LabelEquiv R X Y`: the equivalence.
* `KhovanovB.labelEquiv_of_witnesses`: from one pair of arcs for each component, up to the
  components without crossings.
* `KhovanovB.labelEquiv_of_isTrackedStep`, `KhovanovB.labelEquiv_of_trackedChain`.
-/

namespace KhovanovB

open Diagram Diagram.PD Cancellation

variable {ι : Type*}

/-- The Khovanov homologies of two labelled codes are equivalent so that arcs on components of
one label act alike. -/
def LabelEquiv (R : Type*) [CommRing R] (X Y : LabelledCode ι) : Prop :=
  BasepointEquiv R X.code Y.code fun a b =>
    X.label (X.code.edgeComponent a) = Y.label (Y.code.edgeComponent b)

variable {R : Type*} [CommRing R] {X Y Z : LabelledCode ι}

/-- Every labelled code is equivalent to itself, in characteristic two. -/
theorem LabelEquiv.refl (R : Type*) [CommRing R] [CharP R 2] (X : LabelledCode ι) :
    LabelEquiv R X X :=
  ⟨LinearMap.id, LinearMap.id, fun _ => rfl, fun _ => rfl, fun z _ => by simp,
    fun z _ => by simp, fun _ _ h => h, fun _ _ h => h, fun j _ hz =>
      markMatrix_sub_mem_range_of_edgeComponent (X.label_injective j.2) hz⟩

/-- The relation is symmetric. -/
theorem LabelEquiv.symm (h : LabelEquiv R X Y) : LabelEquiv R Y X :=
  (BasepointEquiv.symm h).mono fun _ _ hab => hab.symm

/-- The relation is transitive, if the middle code uses the labels of the first. -/
theorem LabelEquiv.trans (h : LabelEquiv R X Y) (h' : LabelEquiv R Y Z)
    (hr : Set.range X.label = Set.range Y.label) : LabelEquiv R X Z := by
  refine (BasepointEquiv.trans h h').mono fun a c hac => ?_
  obtain ⟨C, hC⟩ : X.label (X.code.edgeComponent a) ∈ Set.range Y.label := hr ▸ Set.mem_range_self _
  obtain ⟨b, rfl⟩ := Y.code.isNumbering_edgeComponent.surjective C
  exact ⟨b, hC.symm, hC.trans hac⟩

variable [CharP R 2]

/-- **One pair of arcs for each component suffices.**  Related arcs intertwine; if every
component of `X` has an arc related to an arc of the component of `Y` with the same label, all
arcs with the same label act alike. -/
theorem labelEquiv_of_cover {rel : X.code.Edge → Y.code.Edge → Prop}
    (h : BasepointEquiv R X.code Y.code rel)
    (hcov : ∀ C, ∃ a b, rel a b ∧ X.code.edgeComponent a = C ∧
      Y.label (Y.code.edgeComponent b) = X.label C) : LabelEquiv R X Y := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hF, hG, hj⟩ := h
  refine ⟨f, g, hf, hg, hgf, hfg, hF, hG, fun j z hz => ?_⟩
  obtain ⟨⟨a, b⟩, hab⟩ := j
  obtain ⟨a₀, b₀, h₀, ha₀, hb₀⟩ := hcov (X.code.edgeComponent a)
  have hcb : Y.code.edgeComponent b₀ = Y.code.edgeComponent b :=
    Y.label_injective (hb₀.trans hab)
  obtain ⟨u, hu⟩ := markMatrix_sub_mem_range_of_edgeComponent ha₀.symm hz
  obtain ⟨v, hv⟩ := hj ⟨(a₀, b₀), h₀⟩ z hz
  obtain ⟨w, hw⟩ := markMatrix_sub_mem_range_of_edgeComponent (R := R) hcb
    (z := f z) (by rw [← hf, hz, map_zero])
  refine ⟨f u + v + w, ?_⟩
  rw [map_add, map_add, ← hf, hu, hv, hw, map_sub]
  abel

omit [CharP R 2] in
/-- Renumbering the components without crossings is an automorphism. -/
theorem basepointEquiv_perm_loops (D : PD) (σ : Equiv.Perm (Fin D.loops)) :
    BasepointEquiv R D D fun a' a => ∀ s,
      D.circleOf s a' = D.circleOf s (Sum.map id σ a) := by
  refine (basepointEquiv_of_relabel (R := R) (Equiv.refl _) (Sum.map id σ)
    (Sum.map_surjective.2 ⟨Function.surjective_id, σ.surjective⟩) (fun s z₁ z₂ => ?_)
    fun s c => Or.inl ⟨rfl, rfl⟩).mono fun a' a h s => h _
  show D.circleOf s z₁ = D.circleOf s z₂ ↔
    D.circleOf s (Sum.map id σ z₁) = D.circleOf s (Sum.map id σ z₂)
  rcases z₁ with ⟨⟨d₁⟩⟩ | l₁ <;> rcases z₂ with ⟨⟨d₂⟩⟩ | l₂
  · exact Iff.rfl
  · exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
  · exact iff_of_false Sum.inr_ne_inl Sum.inr_ne_inl
  · exact Sum.inr_injective.eq_iff.trans (σ.injective.eq_iff.symm.trans Sum.inr_injective.eq_iff.symm)

/-- **Witnesses up to the components without crossings.**  Suppose that every component of `X`
through a crossing has an arc related to an arc of the component of `Y` with the same label and
that the components without crossings have arcs related to arcs of different components of `Y`,
whose labels no component of `X` through a crossing carries.  A renumbering of these components
then gives an equivalence. -/
theorem labelEquiv_of_witnesses (hr : Set.range X.label = Set.range Y.label)
    {rel : X.code.Edge → Y.code.Edge → Prop} (h : BasepointEquiv R X.code Y.code rel)
    (hdart : ∀ d : X.code.Dart, ∃ a b, rel a b ∧
      X.code.edgeComponent a = X.code.componentOf d ∧
      Y.label (Y.code.edgeComponent b) = X.label (X.code.componentOf d))
    (g : Fin X.code.loops → Y.code.Edge) (hg : ∀ l, rel (Sum.inr l) (g l))
    (hinj : Function.Injective fun l => Y.code.edgeComponent (g l))
    (hdist : ∀ l d, Y.label (Y.code.edgeComponent (g l)) ≠ X.label (X.code.componentOf d)) :
    LabelEquiv R X Y := by
  have hlab : ∀ l, ∃ m, X.label (X.code.loopComponent m) =
      Y.label (Y.code.edgeComponent (g l)) := fun l => by
    obtain ⟨C, hC⟩ : Y.label (Y.code.edgeComponent (g l)) ∈ Set.range X.label :=
      hr ▸ Set.mem_range_self _
    rcases X.code.exists_eq_componentOf_or_loopComponent C with ⟨d, rfl⟩ | ⟨m, rfl⟩
    · exact absurd hC.symm (hdist l d)
    · exact ⟨m, hC⟩
  choose τ hτ using hlab
  have hτinj : Function.Injective τ := fun l l' hll =>
    hinj (Y.label_injective (by rw [← hτ l, ← hτ l', hll]))
  let σ : Equiv.Perm (Fin X.code.loops) :=
    Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτinj)
  refine labelEquiv_of_cover ((basepointEquiv_perm_loops (R := R) X.code σ).trans h) fun C => ?_
  rcases X.code.exists_eq_componentOf_or_loopComponent C with ⟨d, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := hdart d
    refine ⟨a, b, ⟨a, fun s => ?_, hab⟩, ha, hb⟩
    rcases a with q | l
    · rfl
    · exact absurd ha.symm (X.code.componentOf_ne_loopComponent d l)
  · obtain ⟨l, rfl⟩ := σ.surjective m
    exact ⟨Sum.inr (σ l), g l, ⟨Sum.inr l, fun _ => rfl, hg l⟩, rfl, (hτ l).symm⟩

/-- A component without crossings carries no label of a component through a crossing, if darts
with equal labels correspond. -/
theorem label_inr_ne {d : X.code.Dart} {d' : Y.code.Dart} (m : Fin Y.code.loops)
    (h : Y.dartLabel d' = X.dartLabel d) :
    Y.label (Y.code.edgeComponent (Sum.inr m)) ≠ X.label (X.code.componentOf d) := fun e =>
  Y.code.componentOf_ne_loopComponent d' m (Y.label_injective (h.trans e.symm))

/-- **A tracked relabelling.** -/
theorem labelEquiv_of_isoTracking (hr : Set.range X.label = Set.range Y.label)
    (h : IsoTracking X Y) : LabelEquiv R X Y := by
  obtain ⟨hl, e, r, hedge, hover, htrack⟩ := h
  have hiso : X.code.IsIsoVia Y.code e r := ⟨hl, hedge, hover⟩
  have hlab : ∀ d, Y.dartLabel (hiso.dartEquiv d) = X.dartLabel d := fun d =>
    congrArg Prod.snd (htrack d.1 d.2)
  refine labelEquiv_of_witnesses hr (basepointEquiv_of_relabel (R := R) e hiso.edgeMap
    hiso.edgeMap_surjective hiso.circleOf_edgeMap_eq_iff
    fun s c => hiso.circleOf_marked_cases s c).symm
    (fun d => ⟨X.code.edgeOf d, hiso.edgeMap (X.code.edgeOf d), fun _ => rfl, rfl, hlab d⟩)
    (fun l => Sum.inr (Fin.cast hiso.loops_eq l)) (fun l _ => rfl)
    (fun l l' hll => Fin.cast_injective _ (Sum.inr_injective hll))
    fun l d => label_inr_ne _ (hlab d)

section Erase

variable {cs : List Y.code.Crossing} {f : X.code.Crossing → Y.code.Crossing}
  {r : X.code.Crossing → ZMod 4}

/-- A dart all whose component lies at erased crossings carries no label of a dart of the smaller
code. -/
theorem label_ne_of_closed (hE : Y.code.ErasesVia cs X.code f r)
    (htrack : ∀ x i, Y.track (f x, i + r x) = X.track (x, i)) {u : Y.code.Dart}
    (hu : ∀ w, Y.code.componentOf w = Y.code.componentOf u → w.1 ∈ cs) (d : X.code.Dart) :
    Y.label (Y.code.edgeComponent (Y.code.edgeOf u)) ≠ X.label (X.code.componentOf d) := by
  intro e
  have h : Y.dartLabel (relabelDart f r d) = X.dartLabel d := congrArg Prod.snd (htrack d.1 d.2)
  have hc : Y.code.componentOf (relabelDart f r d) = Y.code.componentOf u :=
    Y.label_injective (h.trans e.symm)
  exact (hE.2.2.1 _).1 (hu _ hc) d.1 rfl

end Erase

/-- **A tracked first Reidemeister move.** -/
theorem labelEquiv_of_isTrackedMove_curl (hr : Set.range X.label = Set.range Y.label)
    {p : Bool × Bool} (h : IsTrackedMove (.inl p) X Y) : LabelEquiv R X Y := by
  obtain ⟨d, hd, -, -, f, r, hE, htrack⟩ := h
  obtain ⟨ext, φ, Z, hC, hφd, hφl, hφc, hne⟩ := exists_isCurl_of_erasesVia_relabelDart hd hE
  have hall : ∀ u v : Y.code.Dart, u.1 = d.1 → v.1 = d.1 →
      Y.code.componentOf u = Y.code.componentOf v := by
    have h01 : Y.code.componentOf (Y.code.rot d) = Y.code.componentOf d := by
      rw [← hd, Y.code.componentOf_edge]
    have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 1 + 2 := by decide
    have hd' : ∀ u : Y.code.Dart, u.1 = d.1 → Y.code.componentOf u = Y.code.componentOf d := by
      rintro ⟨c, j⟩ (rfl : c = d.1)
      rcases key d.2 j with rfl | rfl | rfl | rfl
      · rfl
      · exact h01
      · exact Y.code.componentOf_opp d
      · exact (Y.code.componentOf_opp (Y.code.rot d)).trans h01
    exact fun u v hu hv => (hd' u hu).trans (hd' v hv).symm
  obtain ⟨rep, hcl, hrinj⟩ := hE.exists_component_representatives (List.nodup_singleton d.1)
  have hidx : ∀ l : Fin X.code.loops, ¬ l.val < Y.code.loops →
      l.val - Y.code.loops < Y.code.closedStrands [d.1] := fun l hl => by
    have h1 := hE.1
    have h2 := l.isLt
    omega
  have hrep : ∀ i, (rep i).1 = d.1 := fun i =>
    List.mem_singleton.1 (hcl i _ (Linked.refl _ _ _))
  let g : Fin X.code.loops → Y.code.Edge := fun l =>
    if hl : l.val < Y.code.loops then Sum.inr ⟨l.val, hl⟩
    else Y.code.edgeOf (Y.code.opp d)
  have hg₁ : ∀ (l : Fin X.code.loops) (hl : l.val < Y.code.loops), g l = Sum.inr ⟨l.val, hl⟩ :=
    fun l hl => dif_pos hl
  have hg₂ : ∀ l : Fin X.code.loops, ¬ l.val < Y.code.loops → g l = Y.code.edgeOf (Y.code.opp d) :=
    fun l hl => dif_neg hl
  refine labelEquiv_of_witnesses hr (basepointEquiv_of_curl (R := R) hC).symm (fun x => ?_) g
    (fun l => ?_) (fun l l' hll => ?_) fun l x => ?_
  · refine ⟨X.code.edgeOf x, Y.code.edgeOf (relabelDart f r x), ⟨fun hW => ?_, fun s =>
      (hφd s x).symm⟩, rfl, congrArg Prod.snd (htrack x.1 x.2)⟩
    have hκ : f x.1 ≠ d.1 := (hE.2.2.1 d.1).1 (List.mem_singleton.2 rfl) x.1
    rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff (D := Y.code) (relabelDart f r x) d).1 hW
      with h1 | h1
    · exact hκ (congrArg Prod.fst h1).symm
    · have h2 : relabelDart f r x = Y.code.rot d := by rw [← hd, h1, Y.code.edge_edge]
      exact hκ (congrArg Prod.fst h2)
  · by_cases hl : l.val < Y.code.loops
    · rw [hg₁ l hl]
      exact ⟨fun hW => Sum.inr_ne_inl hW, fun s => by rw [hφl l hl]⟩
    · rw [hg₂ l hl]
      exact ⟨hne, fun s => (hφc l hl s).symm⟩
  · by_cases hl : l.val < Y.code.loops <;> by_cases hl' : l'.val < Y.code.loops <;>
      simp only [hg₁, hg₂, hl, hl', not_false_eq_true] at hll
    · exact Fin.ext (Fin.mk.inj
        (Sum.inr_injective hll : (⟨l.val, hl⟩ : Fin Y.code.loops) = ⟨l'.val, hl'⟩))
    · exact absurd hll Sum.inr_ne_inl
    · exact absurd hll Sum.inl_ne_inr
    · have := hrinj ⟨_, hidx l hl⟩ ⟨_, hidx l' hl'⟩
        ((componentOf_eq_iff_linked _ _ _).1 (hall _ _ (hrep _) (hrep _)))
      have := Fin.mk.inj this
      exact Fin.ext (by omega)
  · by_cases hl : l.val < Y.code.loops
    · rw [hg₁ l hl]
      exact label_inr_ne (d' := relabelDart f r x) _ (congrArg Prod.snd (htrack x.1 x.2))
    · rw [hg₂ l hl]
      refine label_ne_of_closed hE htrack (fun w hw => ?_) x
      refine hcl ⟨_, hidx l hl⟩ w ((componentOf_eq_iff_linked _ _ _).1 ?_)
      exact (hall _ (Y.code.opp d) (hrep _) rfl).trans hw.symm

/-- **A tracked second Reidemeister move.** -/
theorem labelEquiv_of_isTrackedMove_bigon (hr : Set.range X.label = Set.range Y.label)
    {p : Bool × Bool} (h : IsTrackedMove (.inr (.inl p)) X Y) : LabelEquiv R X Y := by
  obtain ⟨a, b, hne, hab, hba, hoa, hob, -, -, f, r, hE, htrack⟩ := h
  obtain ⟨u, hu, hcl, hinj⟩ := exists_bigon_representatives hne hE
  have hcs : ([a.1, b.1] : List Y.code.Crossing).Nodup := by simp [hne]
  have hidx : ∀ l : Fin X.code.loops, ¬ l.val < Y.code.loops →
      l.val - Y.code.loops < Y.code.closedStrands [a.1, b.1] := fun l hl => by
    have h1 := hE.1
    have h2 := l.isLt
    omega
  have hlt : ∀ i : Fin (Y.code.closedStrands [a.1, b.1]),
      Y.code.loops + i.val < X.code.loops := fun i => by
    have h1 := hE.1
    have h2 := i.isLt
    omega
  have hrep := hE.closed_representatives hcs (fun i => u ⟨Y.code.loops + i.val, hlt i⟩)
    (fun i w hw => by
      rcases hcl ⟨Y.code.loops + i.val, hlt i⟩ (Nat.le_add_right _ _) w
        ((componentOf_eq_iff_linked _ _ _).2 (Linked.symm hw)) with h1 | h1 <;> simp [h1])
    (fun i i' hl => Fin.ext (Nat.add_left_cancel (Fin.mk.inj
      (hinj ⟨Y.code.loops + i.val, hlt i⟩ ⟨Y.code.loops + i'.val, hlt i'⟩
        (Nat.le_add_right _ _) (Nat.le_add_right _ _) ((componentOf_eq_iff_linked _ _ _).2 hl)))))
  obtain ⟨a', b', W, A, B, ext, φ, hB, hF, hFa, hFb, hcases, hW, hφd, hφl, hφc, -⟩ :=
    exists_isBigon_face_of_erasesVia Y.code.isPlanar hne hab hba (by rw [hoa, hob]; decide) hE
      _ hrep
  have hea : Y.code.edge a = Y.code.rot b := by rw [← hba, Y.code.edge_edge]
  have heb : Y.code.edge b = Y.code.rot a := by rw [← hab, Y.code.edge_edge]
  -- the arc at a dart off the two sides is outside the bigon
  have hout : ∀ v : Y.code.Dart, v ≠ a → v ≠ Y.code.rot a → v ≠ b → v ≠ Y.code.rot b →
      Y.code.edgeOf v ∉ W := by
    intro v h1 h2 h3 h4 hv
    rcases hW _ hv with h5 | h5
    · rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff (D := Y.code) v a).1 h5 with h6 | h6
      · exact h1 h6.symm
      · exact h4 (by rw [← hea, h6, Y.code.edge_edge])
    · rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff (D := Y.code) v b).1 h5 with h6 | h6
      · exact h3 h6.symm
      · exact h2 (by rw [← heb, h6, Y.code.edge_edge])
  let g : Fin X.code.loops → Y.code.Edge := fun l =>
    if hl : l.val < Y.code.loops then Sum.inr ⟨l.val, hl⟩ else Y.code.edgeOf (u l)
  have hg₁ : ∀ (l : Fin X.code.loops) (hl : l.val < Y.code.loops), g l = Sum.inr ⟨l.val, hl⟩ :=
    fun l hl => dif_pos hl
  have hg₂ : ∀ l : Fin X.code.loops, ¬ l.val < Y.code.loops → g l = Y.code.edgeOf (u l) :=
    fun l hl => dif_neg hl
  refine labelEquiv_of_witnesses hr
    (basepointEquiv_of_bigon (R := R) hB hF hFa hFb hcases).symm (fun x => ?_) g
    (fun l => ?_) (fun l l' hll => ?_) fun l x => ?_
  · have hκa : f x.1 ≠ a.1 := (hE.2.2.1 a.1).1 (by simp) x.1
    have hκb : f x.1 ≠ b.1 := (hE.2.2.1 b.1).1 (by simp) x.1
    exact ⟨X.code.edgeOf x, Y.code.edgeOf (relabelDart f r x),
      ⟨hout _ (fun e => hκa (congrArg Prod.fst e)) (fun e => hκa (congrArg Prod.fst e :))
        (fun e => hκb (congrArg Prod.fst e)) (fun e => hκb (congrArg Prod.fst e :)),
      fun s => (hφd s x).symm⟩, rfl, congrArg Prod.snd (htrack x.1 x.2)⟩
  · by_cases hl : l.val < Y.code.loops
    · rw [hg₁ l hl]
      refine ⟨fun hx => ?_, fun s => by rw [hφl l hl]⟩
      rcases hW _ hx with h1 | h1 <;> exact Sum.inr_ne_inl h1
    · rw [hg₂ l hl]
      obtain ⟨h1, h2, h3, h4⟩ := hu l (Nat.le_of_not_lt hl)
      refine ⟨hout _ h1 h2 h3 h4, fun s => ?_⟩
      have hul : u ⟨Y.code.loops + (l.val - Y.code.loops), hlt ⟨_, hidx l hl⟩⟩ = u l :=
        congrArg u (Fin.ext (by show Y.code.loops + (l.val - Y.code.loops) = l.val; omega))
      have h5 := hφc l hl (hidx l hl) s
      rw [hul, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h4,
        Equiv.swap_apply_of_ne_of_ne h1 h2] at h5
      exact h5.symm
  · by_cases hl : l.val < Y.code.loops <;> by_cases hl' : l'.val < Y.code.loops <;>
      simp only [hg₁, hg₂, hl, hl', not_false_eq_true] at hll
    · exact Fin.ext (Fin.mk.inj
        (Sum.inr_injective hll : (⟨l.val, hl⟩ : Fin Y.code.loops) = ⟨l'.val, hl'⟩))
    · exact absurd hll Sum.inr_ne_inl
    · exact absurd hll Sum.inl_ne_inr
    · exact hinj l l' (Nat.le_of_not_lt hl) (Nat.le_of_not_lt hl') hll
  · by_cases hl : l.val < Y.code.loops
    · rw [hg₁ l hl]
      exact label_inr_ne (d' := relabelDart f r x) _ (congrArg Prod.snd (htrack x.1 x.2))
    · rw [hg₂ l hl]
      refine label_ne_of_closed hE htrack (fun w hw => ?_) x
      rcases hcl l (Nat.le_of_not_lt hl) w hw with h1 | h1 <;> simp [h1]

/-- **A tracked third Reidemeister move.** -/
theorem labelEquiv_of_isTrackedMove_triangle (hr : Set.range X.label = Set.range Y.label)
    {p : Bool × Bool × Bool} (h : IsTrackedMove (.inr (.inr p)) X Y) : LabelEquiv R X Y := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hoa, hoc, -, -, -, hiso⟩ := h
  have hov : ¬ (X.code.isOver a = X.code.isOver b ∧ X.code.isOver b = X.code.isOver c) := by
    rintro ⟨e1, e2⟩
    rw [← e1, hoa, hoc] at e2
    exact Bool.noConfusion e2
  obtain ⟨hl, e, r, hedge, hover, htrack⟩ := hiso
  have hT : KhovanovR3.IsTriangle X.code a b c := ⟨hab, hbc, hac, h₁, h₂, h₃⟩
  have hiso : (X.code.conjEdge (X.code.trianglePerm a b c)).IsIsoVia Y.code e r :=
    ⟨hl, hedge, hover⟩
  have hF := KhovanovR3.isFlipVia_of_conjEdge hT rfl hiso
  have hfib : ∀ y₁ y₂, KhovanovR3.outerEdge X.code a b c y₁ =
      KhovanovR3.outerEdge X.code a b c y₂ ↔
      KhovanovR3.flipOuterEdge (a := a) (b := b) (c := c) hiso.dartEquiv hl y₁ =
        KhovanovR3.flipOuterEdge (D := X.code) hiso.dartEquiv hl y₂ := by
    rintro (⟨d₁, -⟩ | i) (⟨d₂, -⟩ | j)
    · dsimp only [KhovanovR3.outerEdge, KhovanovR3.flipOuterEdge, Sum.elim]
      rw [ReidemeisterII.edgeOf_eq_edgeOf_iff, ReidemeisterII.edgeOf_eq_edgeOf_iff]
      refine or_congr (hiso.dartEquiv.injective.eq_iff.trans
        (X.code.trianglePerm a b c).injective.eq_iff).symm ?_
      rw [hF.edge, KhovanovR3.flipEdge, KhovanovR3.trianglePerm_trianglePerm hT]
      exact (hiso.dartEquiv.injective.eq_iff.trans
        (X.code.trianglePerm a b c).injective.eq_iff).symm
    · exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
    · exact iff_of_false Sum.inr_ne_inl Sum.inr_ne_inl
    · dsimp only [KhovanovR3.outerEdge, KhovanovR3.flipOuterEdge, Sum.elim]
      exact Sum.inr_injective.eq_iff.trans
        ((Fin.cast_injective hl).eq_iff.symm.trans Sum.inr_injective.eq_iff.symm)
  have hlab₀ : ∀ v : X.code.Dart, Y.dartLabel (hiso.dartEquiv v) = X.dartLabel v := fun v =>
    congrArg Prod.snd (htrack v.1 v.2)
  have hlab : ∀ d, Y.dartLabel (hiso.dartEquiv (X.code.trianglePerm a b c d)) = X.dartLabel d := by
    intro d
    have h := hlab₀ (X.code.trianglePerm a b c d)
    unfold LabelledCode.dartLabel at h ⊢
    rw [LinkPoly.KauffmanDescent.componentOf_trianglePerm hab hbc hac h₁ h₂ h₃ d] at h
    exact h
  -- arcs at darts off the sides are off both triangles
  have hV : ∀ d : X.code.Dart, ¬ KhovanovR3.IsInner a b c d →
      X.code.edgeOf d ∉ KhovanovR3.innerEdges X.code a b c := by
    rintro d hd ⟨d', hd', he⟩
    rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff d d').1 he with rfl | rfl
    · exact hd hd'
    · exact hd ((KhovanovR3.isInner_edge_iff hT d).1 hd')
  have hW : ∀ d : X.code.Dart, ¬ KhovanovR3.IsInner a b c d →
      Y.code.edgeOf (hiso.dartEquiv (X.code.trianglePerm a b c d)) ∉
        KhovanovR3.innerEdges Y.code (hiso.dartEquiv (X.code.opp a)) (hiso.dartEquiv (X.code.opp b))
          (hiso.dartEquiv (X.code.opp c)) := by
    have hin : ∀ v, KhovanovR3.IsInner (hiso.dartEquiv (X.code.opp a))
        (hiso.dartEquiv (X.code.opp b)) (hiso.dartEquiv (X.code.opp c))
        (hiso.dartEquiv (X.code.trianglePerm a b c v)) ↔ KhovanovR3.IsInner a b c v := fun v =>
      hF.isInner_iff hT v
    rintro d hd ⟨d', hd', he⟩
    rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff _ d').1 he with rfl | rfl
    · exact hd ((hin d).1 hd')
    · have e' : Y.code.edge (hiso.dartEquiv (X.code.trianglePerm a b c d)) =
          hiso.dartEquiv (X.code.trianglePerm a b c (X.code.edge d)) := by
        rw [hF.edge, KhovanovR3.flipEdge, KhovanovR3.trianglePerm_trianglePerm hT]
      rw [e'] at hd'
      exact hd ((KhovanovR3.isInner_edge_iff hT d).1 ((hin _).1 hd'))
  refine labelEquiv_of_witnesses hr
    (basepointEquiv_of_triangle (R := R) hT hF hl hov hfib).symm (fun d => ?_)
    (fun l => Sum.inr (Fin.cast hl l)) (fun l => ?_)
    (fun l l' hll => Fin.cast_injective _ (Sum.inr_injective hll))
    fun l d => label_inr_ne _ (hlab d)
  · obtain ⟨d', hd', hcomp⟩ : ∃ d', ¬ KhovanovR3.IsInner a b c d' ∧
        X.code.componentOf d' = X.code.componentOf d := by
      by_cases hd : KhovanovR3.IsInner a b c d
      · exact ⟨X.code.opp d, KhovanovR3.not_isInner_opp hT hd, X.code.componentOf_opp d⟩
      · exact ⟨d, hd, rfl⟩
    exact ⟨X.code.edgeOf d', Y.code.edgeOf (hiso.dartEquiv (X.code.trianglePerm a b c d')),
      ⟨hV d' hd', hW d' hd', Sum.inl ⟨d', hd'⟩, rfl, rfl⟩, hcomp,
      (hlab d').trans (congrArg X.label hcomp)⟩
  · exact ⟨fun ⟨_, _, he⟩ => Sum.inr_ne_inl he, fun ⟨_, _, he⟩ => Sum.inr_ne_inl he,
      Sum.inr l, rfl, rfl⟩

/-- **A tracked step.** -/
theorem labelEquiv_of_isTrackedStep (h : IsTrackedStep X Y) : LabelEquiv R X Y := by
  obtain ⟨-, -, hr, hiso | ⟨τ, hm | hm⟩⟩ := h
  · exact labelEquiv_of_isoTracking hr hiso
  · rcases τ with p | p | p
    · exact labelEquiv_of_isTrackedMove_curl hr hm
    · exact labelEquiv_of_isTrackedMove_bigon hr hm
    · exact labelEquiv_of_isTrackedMove_triangle hr hm
  · refine LabelEquiv.symm ?_
    rcases τ with p | p | p
    · exact labelEquiv_of_isTrackedMove_curl hr.symm hm
    · exact labelEquiv_of_isTrackedMove_bigon hr.symm hm
    · exact labelEquiv_of_isTrackedMove_triangle hr.symm hm

/-- **A tracked chain**, which keeps the set of labels. -/
theorem labelEquiv_of_trackedChain (h : TrackedChain X Y) :
    LabelEquiv R X Y ∧ Set.range X.label = Set.range Y.label := by
  induction h with
  | refl => exact ⟨LabelEquiv.refl R X, rfl⟩
  | tail _ hstep ih =>
    exact ⟨ih.1.trans (labelEquiv_of_isTrackedStep hstep) ih.2, ih.2.trans hstep.2.2.1⟩

end KhovanovB
