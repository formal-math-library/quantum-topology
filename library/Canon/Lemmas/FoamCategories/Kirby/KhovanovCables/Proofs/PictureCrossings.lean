/-
The crossings of a link that runs along parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ParallelPicture
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StrandParameters

/-!
# Crossings of pictures of parallels

A framed tangle diagram without ends is read off a plane diagram, and a drawn link runs along
parallels of the curves of this diagram.  Then each crossing of the drawn link is a crossing of two
parallels in exactly one layer.

## Main definitions

* `FoamCat.IsMeeting`: the crossing of two parallels of the strands that cross in a layer.

## Main results

* `FoamCat.IsParallelPicture.existsUnique_isMeeting`: each crossing is one of these.
-/

noncomputable section

open Diagram Set KhRTwo

namespace Diagram

variable {r : ℕ} {D : PlaneDiagram r} {i i' j j' : Fin r} {a b a' b' : ℝ}

/-- The first parameter of a crossing may be shifted by periods. -/
theorem PlaneDiagram.IsCrossingParam.of_sameParam (h : D.IsCrossingParam i i' a b)
    (hp : SameParam j i a' a) : D.IsCrossingParam j i' a' b := by
  refine ⟨?_, fun h' => h.2 (hp.symm.trans h')⟩
  obtain ⟨rfl, k, hk⟩ := hp
  rw [← h.1, show a' = a + k * (2 * Real.pi) by linarith]
  exact (D.periodic j).int_mul k a

/-- Parallels that meet near crossings run near the same crossing, and at the same level if near the
same branch of it. -/
theorem IsFamilyGrid.eq_of_parallel_eq {z : Fin r → ℝ → ℝ} {ε δ : ℝ} (hg : IsFamilyGrid D z ε δ)
    (h : D.IsCrossingParam i i' a b) (h' : D.IsCrossingParam j j' a' b') {s s' θ θ' : ℝ}
    (hs : |s| ≤ ε) (hs' : |s'| ≤ ε) (hθ : |θ - a| < δ) (hθ' : |θ' - a'| < δ)
    (heq : parallel (D i) s θ = parallel (D j) s' θ') :
    D i a = D j a' ∧ (SameParam i j a a' → s = s') := by
  have hsep : ∀ {i i' j' : Fin r} {a b a' b' θ : ℝ}, D.IsCrossingParam i i' a b →
      D.IsCrossingParam i j' a' b' → |θ - a| < δ → |θ - a'| < δ → a = a' := by
    intro i i' j' a b a' b' θ h h' h1 h2
    by_contra hne
    have h3 := hg.separated _ _ _ _ _ _ _ h h' hne
    have h4 := abs_sub_le a θ a'
    rw [abs_sub_comm a θ] at h4
    linarith [hg.δ_pos]
  rcases hg.complete _ _ _ _ _ _ hs hs' heq with ⟨rfl, rfl, k, hk⟩ | ⟨c, d, hcd, hc, hd⟩
  · have hp : SameParam i i (a' + k * (2 * Real.pi)) a' := ⟨rfl, k, by ring⟩
    have e := hsep h (h'.of_sameParam hp) hθ (by
      rwa [show θ - (a' + k * (2 * Real.pi)) = θ' - a' by linarith])
    refine ⟨?_, fun _ => rfl⟩
    rw [e]
    exact (D.periodic i).int_mul k a'
  · obtain rfl := hsep h hcd hθ hc
    obtain rfl := hsep h' hcd.symm hθ' hd
    exact ⟨hcd.1, fun hp => absurd hp hcd.2⟩

end Diagram

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ ε : ℝ}

/-- **The crossing `c` of the drawn link is that of two parallels** in the layer `j`: the parallel
number `a` from the left of the first strand there and that number `b` of the second one. -/
def IsMeeting (S : StrandParameters T D δ) (Z : Canon.DrawnDiagram) (m : Fin r → ℕ)
    (lev : Fin r → ℕ → ℝ) (j a b : ℕ) (c : Fin Z.diagram.numCrossings) : Prop :=
  ∃ (p q : List (TangleStrand r)) (y y' : TangleStrand r) (o : Bool) (i i' : Fin r) (θ θ' : ℝ),
    T.layers[j]? = some (p, .inr (.inr (.inr (y, y', o))), q) ∧ y.1 = some i ∧ y'.1 = some i' ∧
      a < m i ∧ b < m i' ∧ |θ - (S.cross j).1| < δ ∧ |θ' - (S.cross j).2| < δ ∧
      parallel (D i) (lev i (laneIndex (m i) y.2 a)) θ =
        parallel (D i') (lev i' (laneIndex (m i') y'.2 b)) θ' ∧
      Z.drawing.crossingPoint c = (parallel (D i) (lev i (laneIndex (m i) y.2 a)) θ 0,
        parallel (D i) (lev i (laneIndex (m i) y.2 a)) θ 1)

/-- The slots of the crossing `c`, anticlockwise from `s` on, lie on the two parallels that meet
there, the first one on that of the first strand of the layer before the crossing. -/
def IsMeetingSlot (S : StrandParameters T D δ) (Z : Canon.DrawnDiagram) (z : Fin r → ℝ → ℝ)
    (m : Fin r → ℕ) (lev : Fin r → ℕ → ℝ) (c : Fin Z.diagram.numCrossings) (s : Fin 4) : Prop :=
  ∀ (j : ℕ) (p q : List (TangleStrand r)) (up up' o : Bool) (i i' : Fin r) (a b : ℕ) (θ θ' : ℝ),
    T.layers[j]? = some (p, .inr (.inr (.inr ((some i, up), (some i', up'), o))), q) →
      a < m i → b < m i' → |θ - (S.cross j).1| < δ → |θ' - (S.cross j).2| < δ →
      parallel (D i) (lev i (laneIndex (m i) up a)) θ =
        parallel (D i') (lev i' (laneIndex (m i') up' b)) θ' →
      Z.drawing.crossingPoint c = (parallel (D i) (lev i (laneIndex (m i) up a)) θ 0,
        parallel (D i) (lev i (laneIndex (m i) up a)) θ 1) →
      HasSlots Z (parallelTrack D z m lev i up θ a) (parallelTrack D z m lev i' up' θ' b) c s

namespace IsParallelPicture

variable {Z : Canon.DrawnDiagram} {z : Fin r → ℝ → ℝ} {m : Fin r → ℕ} {lev : Fin r → ℕ → ℝ}
  {G : Fin r → ℕ → Set ℝ} (h : IsParallelPicture Z D z ε δ m lev G) (S : StrandParameters T D δ)
include h

theorem eq_of_lev_eq {i : Fin r} {a b : ℕ} (ha : a < m i) (hb : b < m i) (he : lev i a = lev i b) :
    a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd he (h.lev_lt i a b h1 hb).ne'
  · exact h1
  · exact absurd he (h.lev_lt i b a h1 ha).ne

theorem eq_of_laneIndex {i : Fin r} {a b : ℕ} {up : Bool} (ha : a < m i) (hb : b < m i)
    (he : lev i (laneIndex (m i) up a) = lev i (laneIndex (m i) up b)) : a = b := by
  have h1 := h.eq_of_lev_eq (laneIndex_lt up ha) (laneIndex_lt up hb) he
  rw [← laneIndex_laneIndex up ha, h1, laneIndex_laneIndex up hb]

omit h in
/-- Parallels that meet near a crossing of the diagram are those of a layer. -/
theorem isMeeting_of_parallel_eq {j : ℕ} {p q : List (TangleStrand r)} {y y' : TangleStrand r}
    {o : Bool}
    (hl : T.layers[j]? = some (p, .inr (.inr (.inr (y, y', o))), q)) {i i' : Fin r} {a b : ℝ}
    (hab : D.IsCrossingParam i i' a b) {i₁ : Fin r} (hy : y.1 = some i₁)
    (hp : SameParam i₁ i (S.cross j).1 a) {n n' : ℕ} (hn : n < m i) (hn' : n' < m i') {θ θ' : ℝ}
    (hθ : |θ - a| < δ) (hθ' : |θ' - b| < δ)
    (he : parallel (D i) (lev i n) θ = parallel (D i') (lev i' n') θ')
    {c : Fin Z.diagram.numCrossings}
    (hc : Z.drawing.crossingPoint c = planePoint (ribbonPoint D z i (lev i n) θ)) :
    IsMeeting S Z m lev j (laneIndex (m i) y.2 n) (laneIndex (m i') y'.2 n') c := by
  obtain ⟨k, k', hk, hk', hcr, -⟩ := S.crossing j _ _ _ _ _ hl
  obtain rfl : k = i₁ := Option.some_injective _ (hk.symm.trans hy)
  obtain ⟨rfl, u, hu⟩ := hcr.sameParam (hab.of_sameParam hp)
  obtain ⟨rfl, t, ht⟩ := hp
  have h1 : parallel (D k) (lev k n) (θ + t * (2 * Real.pi)) = parallel (D k) (lev k n) θ :=
    (parallel_periodic (D.periodic k) _).int_mul t θ
  have h2 : parallel (D k') (lev k' n') (θ' + u * (2 * Real.pi)) = parallel (D k') (lev k' n') θ' :=
    (parallel_periodic (D.periodic k') _).int_mul u θ'
  refine ⟨p, q, y, y', o, k, k', θ + t * (2 * Real.pi), θ' + u * (2 * Real.pi), hl, hk, hk',
    laneIndex_lt _ hn, laneIndex_lt _ hn', ?_, ?_, ?_, ?_⟩
  · rwa [show θ + t * (2 * Real.pi) - (S.cross j).1 = θ - a by linarith]
  · rwa [show θ' + u * (2 * Real.pi) - (S.cross j).2 = θ' - b by linarith]
  · rw [laneIndex_laneIndex _ hn, laneIndex_laneIndex _ hn', h1, h2, he]
  · rw [laneIndex_laneIndex _ hn, h1, hc]
    rfl

/-- **Each crossing of the drawn link is that of two parallels in one layer.** -/
theorem existsUnique_isMeeting (c : Fin Z.diagram.numCrossings) :
    ∃! p : ℕ × ℕ × ℕ, IsMeeting S Z m lev p.1 p.2.1 p.2.2 c := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · set P : Bool → EuclideanSpace ℝ (Fin 3) := fun b =>
      Z.link.curve (Z.drawing.strand (c, b)).1 (Z.drawing.strand (c, b)).2
    have hP : ∀ b, P b ∈ Z.link.image := fun b => mem_iUnion.2 ⟨_, _, rfl⟩
    have hPc : ∀ b, planePoint (P b) = Z.drawing.crossingPoint c := fun b =>
      shadow_strand Z.drawing (c, b)
    obtain ⟨i, s, θ, hs, hi, hG⟩ := h.exists_eq_ribbonPoint (hP true)
    obtain ⟨i', s', θ', hs', hi', hG'⟩ := h.exists_eq_ribbonPoint (hP false)
    have he := planePoint_ribbonPoint_eq_iff.1
      ((congrArg planePoint hi).trans ((hPc true).trans ((hPc false).symm.trans
        (congrArg planePoint hi'.symm))))
    rcases h.grid.complete _ _ _ _ _ _ hs hs' he with ⟨rfl, hp⟩ | ⟨a, b, hab, ha, hb⟩
    · have h1 := h.ribbonPoint_eq_of_sameParam s hp
      have h2 := Z.drawing.higher c
      rw [hi, hi'] at h1
      exact absurd (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h1) h2.ne'
    obtain ⟨n, hn, rfl⟩ := hG fun n => h.notMem_of_abs_sub_le hab ha.le n
    obtain ⟨n', hn', rfl⟩ := hG' fun n => h.notMem_of_abs_sub_le hab.symm hb.le n
    obtain ⟨j, ⟨p, y, y', o, q, i₁, hl, hy, hj⟩, -⟩ := S.existsUnique _ _ _ _ hab
    rcases D.no_triple hj hab.1 with hp | hp | hp
    · exact ⟨(_, _, _), isMeeting_of_parallel_eq S hl hab hy hp hn hn' ha hb he
        ((hPc true).symm.trans (by rw [← hi]))⟩
    · exact absurd hp hab.2
    · exact ⟨(_, _, _), isMeeting_of_parallel_eq S hl hab.symm hy hp hn' hn hb ha he.symm
        ((hPc false).symm.trans (by rw [← hi']))⟩
  · rintro ⟨j, a, b⟩ ⟨j₁, a₁, b₁⟩
      ⟨p, q, y, y', o, i, i', θ, θ', hl, hy, hy', ha, hb, hθ, hθ', he, hc⟩
      ⟨p₁, q₁, y₁, y₁', o₁, i₁, i₁', θ₁, θ₁', hl₁, hy₁, hy₁', ha₁, hb₁, hθ₁, hθ₁', he₁, hc₁⟩
    obtain ⟨k, k', hk, hk', hcr, -⟩ := S.crossing j _ _ _ _ _ hl
    obtain ⟨k₁, k₁', hk₁, hk₁', hcr₁, -⟩ := S.crossing j₁ _ _ _ _ _ hl₁
    obtain rfl : k = i := Option.some_injective _ (hk.symm.trans hy)
    obtain rfl : k' = i' := Option.some_injective _ (hk'.symm.trans hy')
    obtain rfl : k₁ = i₁ := Option.some_injective _ (hk₁.symm.trans hy₁)
    obtain rfl : k₁' = i₁' := Option.some_injective _ (hk₁'.symm.trans hy₁')
    have h1 := (planePoint_ribbonPoint_eq_iff (z := z)).1 (hc.symm.trans hc₁)
    obtain ⟨e1, e2⟩ := h.grid.eq_of_parallel_eq hcr hcr₁ (h.abs_le _ _ (laneIndex_lt _ ha))
      (h.abs_le _ _ (laneIndex_lt _ ha₁)) hθ hθ₁ h1
    obtain ⟨-, e4⟩ := h.grid.eq_of_parallel_eq hcr.symm hcr₁.symm (h.abs_le _ _ (laneIndex_lt _ hb))
      (h.abs_le _ _ (laneIndex_lt _ hb₁)) hθ' hθ₁' (he.symm.trans (h1.trans he₁))
    obtain rfl : j = j₁ := (S.existsUnique _ _ _ _ hcr).unique ⟨p, y, y', o, q, k, hl, hy, rfl⟩
      ⟨p₁, y₁, y₁', o₁, q₁, k₁, hl₁, hy₁, e1.symm⟩
    have hl' := Option.some_injective _ (hl.symm.trans hl₁)
    simp only [Prod.mk.injEq, Sum.inr.injEq] at hl'
    obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := hl'
    obtain rfl : k = k₁ := Option.some_injective _ (hy.symm.trans hy₁)
    obtain rfl : k' = k₁' := Option.some_injective _ (hy'.symm.trans hy₁')
    exact Prod.ext rfl (Prod.ext (h.eq_of_laneIndex ha ha₁ (e2 ⟨rfl, 0, by simp⟩))
      (h.eq_of_laneIndex hb hb₁ (e4 ⟨rfl, 0, by simp⟩)))

/-- The parallels of two strands that cross in a layer have one crossing. -/
theorem eq_of_isMeeting {j a b : ℕ} {c c' : Fin Z.diagram.numCrossings}
    (hc : IsMeeting S Z m lev j a b c) (hc' : IsMeeting S Z m lev j a b c') : c = c' := by
  obtain ⟨p, q, y, y', o, i, i', θ, θ', hl, hy, hy', ha, hb, hθ, hθ', he, hc⟩ := hc
  obtain ⟨p₁, q₁, y₁, y₁', o₁, i₁, i₁', θ₁, θ₁', hl₁, hy₁, hy₁', -, -, hθ₁, hθ₁', he₁, hc₁⟩ := hc'
  have hl' := Option.some_injective _ (hl.symm.trans hl₁)
  simp only [Prod.mk.injEq, Sum.inr.injEq] at hl'
  obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := hl'
  obtain rfl : i = i₁ := Option.some_injective _ (hy.symm.trans hy₁)
  obtain rfl : i' = i₁' := Option.some_injective _ (hy'.symm.trans hy₁')
  obtain ⟨k, k', hk, hk', hcr, -⟩ := S.crossing j _ _ _ _ _ hl
  obtain rfl : k = i := Option.some_injective _ (hk.symm.trans hy)
  obtain rfl : k' = i' := Option.some_injective _ (hk'.symm.trans hy')
  have h1 := (h.grid.existsUnique _ _ _ _ hcr _ _ (h.abs_le _ _ (laneIndex_lt _ ha))
    (h.abs_le _ _ (laneIndex_lt _ hb))).unique (y₁ := (θ, θ')) (y₂ := (θ₁, θ₁')) ⟨hθ, hθ', he⟩
      ⟨hθ₁, hθ₁', he₁⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ |>.mp h1
  exact crossingPoint_injective Z.drawing (hc.trans hc₁.symm)

omit h in
/-- The crossing of two parallels in a layer, if there is one. -/
def _root_.FoamCat.meetingAt (S : StrandParameters T D δ) (Z : Canon.DrawnDiagram) (m : Fin r → ℕ)
    (lev : Fin r → ℕ → ℝ) (j a b : ℕ) : Option (Fin Z.diagram.numCrossings) :=
  open Classical in if hc : ∃ c, IsMeeting S Z m lev j a b c then some hc.choose else none

theorem meetingAt_eq_some_iff {j a b : ℕ} {c : Fin Z.diagram.numCrossings} :
    meetingAt S Z m lev j a b = some c ↔ IsMeeting S Z m lev j a b c := by
  unfold meetingAt
  split_ifs with hc
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ hc.choose_spec, fun h' => h.eq_of_isMeeting S hc.choose_spec h'⟩
  · exact ⟨fun e => absurd e (by simp), fun h' => absurd ⟨c, h'⟩ hc⟩

/-- **Each crossing has such slots.** -/
theorem exists_isMeetingSlot (c : Fin Z.diagram.numCrossings) :
    ∃ s, IsMeetingSlot S Z z m lev c s := by
  have : Nonempty (CodeArc Z.diagram) := ⟨codeArc _ (.inl (c, 0))⟩
  obtain ⟨⟨j, a, b⟩, hc, huniq⟩ := h.existsUnique_isMeeting S c
  obtain ⟨p, q, ⟨_, up⟩, ⟨_, up'⟩, o, i, i', θ, θ', hl, rfl, rfl, ha, hb, hθ, hθ', he, hc⟩ := hc
  obtain ⟨k, k', hk, hk', hcr, hdet, ho, -⟩ := S.crossing j _ _ _ _ _ hl
  obtain rfl : i = k := Option.some_injective _ hk
  obtain rfl : i' = k' := Option.some_injective _ hk'
  have hu := h.grid.existsUnique _ _ _ _ hcr _ _ (h.abs_le _ _ (laneIndex_lt up ha))
    (h.abs_le _ _ (laneIndex_lt up' hb))
  obtain ⟨_, _, -, -, h1⟩ := h.exists_arcGrid hcr up up' o hdet ho
  obtain ⟨c₁, θ₁, θ₁', e1, e2, e3, e4, ⟨s, hs⟩, -⟩ := h1 a ha b hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.unique (y₁ := (θ, θ')) (y₂ := (θ₁, θ₁')) ⟨hθ, hθ', he⟩
    ⟨e1, e2, e3⟩)
  obtain rfl : c = c₁ := crossingPoint_injective Z.drawing (hc.trans e4.symm)
  refine ⟨s, fun j₂ p₂ q₂ up₂ up₂' o₂ i₂ i₂' a₂ b₂ θ₂ θ₂' hl₂ ha₂ hb₂ hθ₂ hθ₂' he₂ hc₂ => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ : j₂ = j ∧ a₂ = a ∧ b₂ = b := by
    simpa using huniq (j₂, a₂, b₂)
      ⟨p₂, q₂, _, _, o₂, i₂, i₂', θ₂, θ₂', hl₂, rfl, rfl, ha₂, hb₂, hθ₂, hθ₂', he₂, hc₂⟩
  have hl' := Option.some_injective _ (hl.symm.trans hl₂)
  simp only [Prod.mk.injEq, Sum.inr.injEq, Option.some.injEq] at hl'
  obtain ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.unique (y₁ := (θ, θ')) (y₂ := (θ₂, θ₂')) ⟨hθ, hθ', he⟩
    ⟨hθ₂, hθ₂', he₂⟩)
  exact hs

end IsParallelPicture

end FoamCat

end
