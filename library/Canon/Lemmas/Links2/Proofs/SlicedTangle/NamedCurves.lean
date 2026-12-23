import Canon.Lemmas.Links2.Proofs.SlicedTangle.Isotopy
import Canon.Lemmas.Links2.Proofs.SlicedTangle.Segments

/-!
# Diagrams whose closed curves have names

The strands of a sliced diagram without coupons may carry names, so that each name is the colour of
exactly one closed curve and the arcs have none. Isotopy keeps this property: a diagram has it when
each name occurs and the strands cannot be marked so that a name has both marks or a strand without
a name has a mark other than that of the boundary, and a marking can be taken through a move.

## Main definitions

* `Published2.Links.SlicedTangle.HasNamedCurves`

## Main results

* `Published2.Links.SlicedTangle.hasNamedCurves_iff_of_equivalent`
-/

namespace Published2.Links.SlicedTangle

open Canon (TangleEnd)
open Canon.SlicedTangle (Generator Slice NoCoupon IsPath PlainMove recolour)

universe u u'

section Moves

variable {κ : Type u} {κ' : Type u'} {s t S T T' l r : List (TangleEnd κ)}
  {B C m m' : List (Slice κ (NoCoupon κ))} {k : κ}

/-- The colours of the top line of a path occur. -/
theorem occurs_tgt (h : IsPath s B S) {a : TangleEnd κ} (ha : a ∈ S) : Occurs s B a.1 := by
  obtain rfl | ⟨x, hx, rfl⟩ := h.eq_or_exists_tgt
  · exact .inl ⟨a, ha, rfl⟩
  · exact .inr ⟨x, hx, a, ha, rfl⟩

/-- The colours of two words, one after the other. -/
theorem occurs_append (h : IsPath s B S) : Occurs s (B ++ C) k ↔ Occurs s B k ∨ Occurs S C k := by
  constructor
  · rintro (h' | ⟨x, hx, h'⟩)
    · exact .inl (.inl h')
    · exact (List.mem_append.1 hx).imp (fun hx => .inr ⟨x, hx, h'⟩) fun hx => .inr ⟨x, hx, h'⟩
  · rintro ((h' | ⟨x, hx, h'⟩) | ⟨a, ha, rfl⟩ | ⟨x, hx, h'⟩)
    · exact .inl h'
    · exact .inr ⟨x, List.mem_append_left _ hx, h'⟩
    · exact (occurs_tgt h ha).imp_right fun ⟨x, hx, h'⟩ => ⟨x, List.mem_append_left _ hx, h'⟩
    · exact .inr ⟨x, List.mem_append_right _ hx, h'⟩

/-- A move between two lines keeps the colours that occur. -/
theorem occurs_of_plainMove (mv : PlainMove m m') (h : IsPath s m t) (h' : IsPath s m' t) :
    Occurs (l ++ (s ++ r)) (m.map (Slice.whisker · l r) ++ C) k ↔
      Occurs (l ++ (s ++ r)) (m'.map (Slice.whisker · l r) ++ C) k := by
  have hc := Canon.SlicedTangle.coloursFrom_of_plainMove mv h
  suffices ∀ {u v : List (Slice κ (NoCoupon κ))}, (∀ x ∈ u, x ∈ m ++ m') → IsPath s u t →
      IsPath s v t → Occurs (l ++ (s ++ r)) (u.map (Slice.whisker · l r) ++ C) k →
      Occurs (l ++ (s ++ r)) (v.map (Slice.whisker · l r) ++ C) k from
    ⟨this (fun x => List.mem_append_left _) h h', this (fun x => List.mem_append_right _) h' h⟩
  intro u v hu hp hq
  rw [occurs_append (hp.whisker l r), occurs_append (hq.whisker l r)]
  rintro ((h' | ⟨x, hx, a, ha, rfl⟩) | h')
  · exact .inl (.inl h')
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [Slice.tgt_whisker, List.mem_append, List.mem_append] at ha
    have key : ∀ b ∈ l ++ (s ++ r) ++ (l ++ (t ++ r)), b.1 = a.1 →
        Occurs (l ++ (s ++ r)) (v.map (Slice.whisker · l r)) a.1 ∨ Occurs (l ++ (t ++ r)) C a.1 :=
      fun b hb e => (List.mem_append.1 hb).imp (fun hb => .inl ⟨b, hb, e⟩) fun hb => .inl ⟨b, hb, e⟩
    rcases ha with ha | ha | ha
    · exact key a (by simp [ha]) rfl
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 (hc y (hu y hy) a ha)
      exact key b (by simp only [List.mem_append] at hb ⊢; tauto) e
    · exact key a (by simp [ha]) rfl
  · exact .inr h'

/-- The ends of a move between two lines: it fits between the same two windows on both sides. -/
theorem exists_window (mv : PlainMove m m' ∨ PlainMove m' m)
    (hm : IsPath S (m.map (Slice.whisker · l r)) T)
    (hm' : IsPath S (m'.map (Slice.whisker · l r)) T') :
    ∃ a b, IsPath a m b ∧ IsPath a m' b ∧ S = l ++ (a ++ r) ∧ T = l ++ (b ++ r) := by
  rcases mv with mv | mv
  · exact Canon.SlicedTangle.plainMove_window mv hm hm'
  · obtain ⟨a, b, ha', ha, rfl, rfl⟩ := Canon.SlicedTangle.plainMove_window mv hm' hm
    exact ⟨a, b, ha, ha', rfl, hm.tgt_unique (ha.whisker l r)⟩

/-- A move inside a diagram keeps the colours that occur. -/
theorem occurs_iff_of_plainMove (mv : PlainMove m m' ∨ PlainMove m' m)
    (h : IsPath s (B ++ (m.map (Slice.whisker · l r) ++ C)) t)
    (h' : IsPath s (B ++ (m'.map (Slice.whisker · l r) ++ C)) t) :
    Occurs s (B ++ (m.map (Slice.whisker · l r) ++ C)) k ↔
      Occurs s (B ++ (m'.map (Slice.whisker · l r) ++ C)) k := by
  obtain ⟨S, hB, h₁⟩ := Canon.SlicedTangle.isPath_append_iff.1 h
  obtain ⟨T, hm, -⟩ := Canon.SlicedTangle.isPath_append_iff.1 h₁
  obtain ⟨S', hB', h₁'⟩ := Canon.SlicedTangle.isPath_append_iff.1 h'
  obtain rfl := hB.tgt_unique hB'
  obtain ⟨T', hm', -⟩ := Canon.SlicedTangle.isPath_append_iff.1 h₁'
  obtain ⟨a, b, ha, ha', rfl, rfl⟩ := exists_window mv hm hm'
  rw [occurs_append hB, occurs_append hB]
  exact or_congr_right (mv.elim (occurs_of_plainMove · ha ha')
    fun mv => (occurs_of_plainMove mv ha' ha).symm)

/-- A lift of a diagram along a change of colours, taken through a move: the other diagram has a
lift with the same ends in which the same colours occur. -/
theorem exists_lift_of_plainMove {f : κ' → κ} (mv : PlainMove m m' ∨ PlainMove m' m)
    (h : IsPath s (B ++ (m.map (Slice.whisker · l r) ++ C)) t)
    (h' : IsPath s (B ++ (m'.map (Slice.whisker · l r) ++ C)) t) {s₁ t₁ : List (TangleEnd κ')}
    {v : List (Slice κ' (NoCoupon κ'))} (hs : s₁.map (Prod.map f _root_.id) = s)
    (hv : IsPath s₁ v t₁) (hf : recolour f v = B ++ (m.map (Slice.whisker · l r) ++ C)) :
    ∃ v', IsPath s₁ v' t₁ ∧ recolour f v' = B ++ (m'.map (Slice.whisker · l r) ++ C) ∧
      ∀ k, Occurs s₁ v k ↔ Occurs s₁ v' k := by
  obtain ⟨S, hB, h₁⟩ := Canon.SlicedTangle.isPath_append_iff.1 h
  obtain ⟨T, hm, hC⟩ := Canon.SlicedTangle.isPath_append_iff.1 h₁
  obtain ⟨S', hB', h₁'⟩ := Canon.SlicedTangle.isPath_append_iff.1 h'
  obtain rfl := hB.tgt_unique hB'
  obtain ⟨T', hm', hC'⟩ := Canon.SlicedTangle.isPath_append_iff.1 h₁'
  obtain ⟨a, b, ha, ha', rfl, rfl⟩ := exists_window mv hm hm'
  obtain ⟨vB, v, rfl, hfB, hf⟩ := List.map_eq_append_iff.1 hf
  obtain ⟨vM, vC, rfl, hfM, hfC⟩ := List.map_eq_append_iff.1 hf
  obtain ⟨S₁, hvB, h₂⟩ := Canon.SlicedTangle.isPath_append_iff.1 hv
  obtain ⟨T₁, hvM, hvC⟩ := Canon.SlicedTangle.isPath_append_iff.1 h₂
  have hS : S₁.map (Prod.map f _root_.id) = l ++ (a ++ r) :=
    (hfB ▸ hs ▸ hvB.colourStrands f : IsPath s B _).tgt_unique hB
  obtain ⟨l₁, S₁, rfl, hl, hS⟩ := List.map_eq_append_iff.1 hS
  obtain ⟨a₁, r₁, rfl, ha₁, hr⟩ := List.map_eq_append_iff.1 hS
  obtain ⟨u, b₁, hu, hfu, rfl, rfl⟩ :=
    Canon.SlicedTangle.exists_lift_whisker ha l r hvM hfM rfl hl ha₁ hr
  obtain ⟨u', hfu', hu', mv'⟩ : ∃ u', recolour f u' = m' ∧ IsPath a₁ u' b₁ ∧
      (PlainMove u u' ∨ PlainMove u' u) := by
    rcases mv with mv | mv
    · obtain ⟨u', h₁, h₂, h₃⟩ :=
        (Canon.SlicedTangle.exists_lift_plainMove mv ha ha' ha₁ hu).1 hfu
      exact ⟨u', h₁, h₂, .inl h₃⟩
    · obtain ⟨u', h₁, h₂, h₃⟩ :=
        (Canon.SlicedTangle.exists_lift_plainMove mv ha' ha ha₁ hu).2 hfu
      exact ⟨u', h₁, h₂, .inr h₃⟩
  refine ⟨vB ++ (u'.map (Slice.whisker · l₁ r₁) ++ vC), hvB.append ((hu'.whisker l₁ r₁).append hvC),
    ?_, fun k => ?_⟩
  · have : (u'.map (Slice.whisker · l₁ r₁)).map (Slice.colourStrands f) =
        m'.map (Slice.whisker · l r) := by
      rw [← hfu', ← hl, ← hr]
      simp [recolour, Function.comp_def, Canon.SlicedTangle.Slice.colourStrands_whisker]
    rw [recolour, List.map_append, List.map_append, this]
    exact congrArg₂ _ hfB (congrArg _ hfC)
  · rw [occurs_append hvB, occurs_append hvB]
    refine or_congr_right ?_
    rcases mv' with mv' | mv'
    · exact occurs_of_plainMove mv' hu hu'
    · exact (occurs_of_plainMove mv' hu' hu).symm

end Moves

section Names

variable {ι : Type u} {s t : List (TangleEnd (Option ι))}
  {w : List (Slice (Option ι) (NoCoupon (Option ι)))}

/-- Each name is the colour of exactly one closed curve and of nothing else, and no closed curve is
without a name. -/
def HasNamedCurves (w : List (Slice (Option ι) (NoCoupon (Option ι)))) : Prop :=
  (∀ i, ∃ l, IsClosedCurve w (some i) l ∧ ∀ a σ, wordSegment w a = some σ → σ.1 = some i → a ∈ l) ∧
    ∀ l, ¬ IsClosedCurve w none l

/-- Named curves in terms of marks: each name occurs, and if the strands are marked so that those
with an end on the boundary have the mark `false`, then no strand without a name has the mark `true`
and no name has both marks. -/
theorem hasNamedCurves_iff (h : IsPath s w t) (hst : ∀ a ∈ s ++ t, a.1 = none) :
    HasNamedCurves w ↔ (∀ i, Occurs s w (some i)) ∧ ∀ v,
      IsPath (s.map (markEnd false)) v (t.map (markEnd false)) → recolour Prod.fst v = w →
        ¬ Occurs (s.map (markEnd false)) v (none, true) ∧
          ∀ i, ¬ (Occurs (s.map (markEnd false)) v (some i, true) ∧
            Occurs (s.map (markEnd false)) v (some i, false)) := by
  constructor
  · rintro ⟨hi, hn⟩
    refine ⟨fun i => ?_, fun v hv hw => ⟨fun ho => ?_, fun i ho => ?_⟩⟩
    · obtain ⟨l, ⟨hl, -, hl', -⟩, -⟩ := hi i
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
      obtain ⟨σ, hσ, e⟩ := hl' a ha
      exact e ▸ occurs_of_wordSegment h hσ
    · obtain ⟨a, σ, ha, e⟩ := exists_wordSegment ho (by simp [markEnd])
      obtain ⟨l, hal, hnd, hl, hc⟩ := exists_closedCurve hv ha (by
        rw [e, ← List.map_append]; simp [markEnd])
      refine hn l ⟨List.ne_nil_of_mem hal, hnd, fun b hb => ?_, hc.imp fun b c hbc => ?_⟩
      · obtain ⟨τ, hτ, e'⟩ := hl b hb
        refine ⟨_, by rw [← hw, wordSegment_recolour, hτ]; rfl, ?_⟩
        exact congrArg Prod.fst (e'.trans e)
      · rw [← hw]
        exact (meets_recolour _).2 hbc
    · obtain ⟨l, ⟨-, -, -, hc⟩, hl⟩ := hi i
      have hs : ∀ b, ∀ a ∈ s.map (markEnd false), a.1 ≠ (some i, b) := by
        intro b a ha e
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        have := hst c (List.mem_append_left _ hc)
        simp [markEnd, this] at e
      obtain ⟨a, σ, ha, e⟩ := exists_wordSegment ho.1 (hs true)
      obtain ⟨a', σ', ha', e'⟩ := exists_wordSegment ho.2 (hs false)
      have mem : ∀ {a σ b}, wordSegment v a = some σ → σ.1 = (some i, b) → a ∈ l := by
        intro a σ b ha e
        refine hl a _ (by rw [← hw, wordSegment_recolour, ha]; rfl) (congrArg Prod.fst e)
      have hc' : ((l ++ l.take 1).map fun a => (wordSegment v a).map Prod.fst).IsChain (· = ·) := by
        refine (List.isChain_map _).2 (hc.imp fun a b hab => ?_)
        rw [← hw] at hab
        have hab := (meets_recolour _).1 hab
        obtain ⟨σ, τ, hσ, hτ, -⟩ := id hab
        rw [hσ, hτ]
        exact congrArg some (hab.colour_eq hv hσ hτ)
      have := hc'.pairwise.forall_of_forall (fun _ _ => rfl)
        (List.mem_map_of_mem (List.mem_append_left _ (mem ha e)))
        (List.mem_map_of_mem (List.mem_append_left _ (mem ha' e')))
      simp [ha, ha', e, e'] at this
  · rintro ⟨ho, hm⟩
    have hne : ∀ i : ι, ∀ a ∈ s ++ t, a.1 ≠ some i := fun i a ha e => by simp [hst a ha] at e
    refine ⟨fun i => ?_, fun l hl => ?_⟩
    · obtain ⟨a, σ, ha, e⟩ := exists_wordSegment (ho i) fun a ha =>
        hne i a (List.mem_append_left _ ha)
      obtain ⟨l, hal, hnd, hl, hc⟩ := exists_closedCurve h ha (e ▸ hne i)
      have hl' : IsClosedCurve w (some i) l := ⟨List.ne_nil_of_mem hal, hnd, e ▸ hl, hc⟩
      refine ⟨l, hl', fun b τ hb hτ => ?_⟩
      obtain ⟨v, hv, hw, hv'⟩ := hl'.exists_mark h
      by_contra hbl
      have h₁ := hv' a σ ha
      have h₂ := hv' b τ hb
      rw [e, decide_eq_true hal] at h₁
      rw [hτ, decide_eq_false hbl] at h₂
      exact (hm v hv hw).2 i ⟨h₁, h₂⟩
    · obtain ⟨v, hv, hw, hv'⟩ := hl.exists_mark h
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl.1
      obtain ⟨σ, hσ, e⟩ := hl.2.2.1 a ha
      have h₁ := hv' a σ hσ
      rw [e, decide_eq_true ha] at h₁
      exact (hm v hv hw).1 h₁

/-- A move keeps the property of having named curves. -/
theorem hasNamedCurves_of_plainMove (hst : ∀ a ∈ s ++ t, a.1 = none)
    {B C m m' : List (Slice (Option ι) (NoCoupon (Option ι)))} {l r : List (TangleEnd (Option ι))}
    (mv : PlainMove m m' ∨ PlainMove m' m)
    (h : IsPath s (B ++ (m.map (Slice.whisker · l r) ++ C)) t)
    (h' : IsPath s (B ++ (m'.map (Slice.whisker · l r) ++ C)) t)
    (hn : HasNamedCurves (B ++ (m.map (Slice.whisker · l r) ++ C))) :
    HasNamedCurves (B ++ (m'.map (Slice.whisker · l r) ++ C)) := by
  have hmark : ∀ s : List (TangleEnd (Option ι)),
      (s.map (markEnd false)).map (Prod.map Prod.fst _root_.id) = s := fun s => by
    simp [markEnd, Function.comp_def]
  rw [hasNamedCurves_iff h hst] at hn
  rw [hasNamedCurves_iff h' hst]
  refine ⟨fun i => (occurs_iff_of_plainMove mv h h').1 (hn.1 i), fun v hv hw => ?_⟩
  obtain ⟨v', hv', hw', ho⟩ := exists_lift_of_plainMove (f := Prod.fst) mv.symm h' h (hmark s) hv hw
  simp only [ho]
  exact hn.2 v' hv' hw'

/-- **Isotopic diagrams have named curves alike.** -/
theorem hasNamedCurves_iff_of_equivalent (hst : ∀ a ∈ s ++ t, a.1 = none)
    {D D' : Canon.SlicedTangle (Option ι) (NoCoupon (Option ι)) s t}
    (h : Canon.SlicedTangle.Equivalent D D') :
    HasNamedCurves D.slices ↔ HasNamedCurves D'.slices := by
  induction h with
  | rel D D' h =>
    obtain ⟨B, C, m, m', l, r, h, e, e'⟩ := h
    have hD := D.isPath
    have hD' := D'.isPath
    rw [e] at hD ⊢
    rw [e'] at hD' ⊢
    have mv := PlainMove.turaev (isotopyMove_iff.1 h)
    exact ⟨hasNamedCurves_of_plainMove hst (.inl mv) hD hD',
      hasNamedCurves_of_plainMove hst (.inr mv) hD' hD⟩
  | refl D => exact .rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

end Names

end Published2.Links.SlicedTangle
