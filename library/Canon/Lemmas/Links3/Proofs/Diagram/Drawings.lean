import Canon.Bridge.Proofs.Knot.Movie.Frame

/-!
# Codes placed on the diagrams of links

`Canon.LinkDiagram.Visits` places the two strands through every crossing of a code on a link of
period one, and `Canon.LinkDiagram.Drawing` also names the component of every free circle.  The
official notions place the darts of an official code on a plane diagram: `Diagram.PD.IsMarking`,
with `Diagram.PD.Presents` for the existence of a placement, and `Knot.Frame`, which also names
the component of every loop.  For the translation `Diagram.PD.toLinkDiagram` of an oriented
official code and a link with a plane diagram, the two placements are the same data: only the
parameters of the darts are kept up to whole turns.

## Main results

* `Published3.Links.isMarking_iff_exists_visits`, `presents_iff_nonempty_visits`: placements of the
  strands are markings.
* `Published3.Links.exists_frame_toDrawing_eq`, `toDrawing_eq_toDrawing_iff`: drawings are frames,
  up to whole turns of the parameters.
-/

noncomputable section

open scoped Manifold
open Real Set Diagram Diagram.PD

namespace Published3.Links

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ}

/-- A component carries no strand of a placement exactly when its curve passes through no
crossing. -/
theorem forall_strand_ne_iff (hD : D.IsProjectionOf L)
    (V : (P.toLinkDiagram o).Visits L.toPeriodOne) (i : Fin n) :
    (∀ x, ((V.strand x).1 : Fin n) ≠ i) ↔ ∀ θ, D i θ ∉ D.crossings := by
  refine ⟨fun h θ hθ => ?_, fun h x hx => h (2 * π * (V.strand x).2) ?_⟩
  · rw [← D.apply_eq_of_sameParam (sameParam_fract i θ)] at hθ
    obtain ⟨x, hx⟩ := (V.mem_range (i, Int.fract (θ / (2 * π)))).2
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (isDoublePoint_toPeriodOne_iff hD _ _).2 hθ⟩
    exact h x (congrArg Prod.fst hx)
  · have h' := (isDoublePoint_toPeriodOne_iff hD _ _).1
      ((V.mem_range (V.strand x)).1 ⟨x, rfl⟩).2
    rwa [← show (V.strand x).1 = i from hx]

/-- The component and the parameter of the strand through every dart, in a placement of the
strands on a link, mark the code on the diagram of the link. -/
theorem isMarking_of_visits (hD : D.IsProjectionOf L)
    (V : (P.toLinkDiagram o).Visits L.toPeriodOne)
    (hV : ∀ d : P.Dart, V.strand (d.1, P.isOver d) = (comp d, Int.fract (par d / (2 * π))))
    (hpar : ∀ d, par (P.opp d) = par d) : P.IsMarking o D comp par := by
  let S : P.Crossing × Bool → Fin n × ℝ := V.strand
  have hover : ∀ d : P.Dart, P.isOver (P.opp d) = P.isOver d := by
    have key : ∀ (b : Bool) (i : ZMod 4), (decide (i + 2 = 1 ∨ i + 2 = 3) == b) =
        (decide (i = 1 ∨ i = 3) == b) := by decide
    rintro ⟨c, i⟩
    rw [opp, isOver_eq, isOver_eq]
    exact key _ i
  have hcomp : ∀ d, comp (P.opp d) = comp d := fun d => by
    have h := hV (P.opp d)
    rw [hover] at h
    exact congrArg Prod.fst (h.symm.trans (hV d))
  have hsame : ∀ d : P.Dart, SameParam (S (d.1, P.isOver d)).1 (comp d)
      (2 * π * (S (d.1, P.isOver d)).2) (par d) := fun d => by
    rw [show S (d.1, P.isOver d) = _ from hV d]; exact sameParam_fract _ _
  have hI : ∀ x, (S x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((V.mem_range (S x)).1 ⟨x, rfl⟩).1
  have hne : ∀ c : P.Crossing, P.isOver (c, 1) = !P.isOver (c, 0) := fun c => by
    simpa using P.isOver_rot c 0
  have hpt : ∀ (c : P.Crossing) (a b : ZMod 4),
      D (comp (c, a)) (par (c, a)) = D (comp (c, b)) (par (c, b)) := by
    intro c a b
    have key : ∀ s t : Bool, L.toPeriodOne.shadow (S (c, s)).1 (S (c, s)).2 =
        L.toPeriodOne.shadow (S (c, t)).1 (S (c, t)).2 := by
      intro s t
      cases s <;> cases t
      exacts [rfl, (V.meets c).symm, V.meets c, rfl]
    have h := (shadow_eq_shadow_iff hD).1 (key (P.isOver (c, a)) (P.isOver (c, b)))
    exact (D.apply_eq_of_sameParam (hsame (c, a))).symm.trans
      (h.trans (D.apply_eq_of_sameParam (hsame (c, b))))
  have hinj : ∀ d d' : P.Dart, SameParam (comp d) (comp d') (par d) (par d') →
      (d.1, P.isOver d) = (d'.1, P.isOver d') := fun d d' h =>
    V.injective (eq_of_sameParam_two_pi_mul (hI _) (hI _)
      (((hsame d).trans h).trans (hsame d').symm))
  have hnot : ∀ c : P.Crossing,
      ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)) := fun c h => by
    have h' : P.isOver (c, 0) = P.isOver (c, 1) := congrArg Prod.snd (hinj _ _ h)
    rw [hne c] at h'
    exact (Bool.eq_not_self _).1 h'
  have hz : ∀ d : P.Dart, L.toPeriodOne.curve (S (d.1, P.isOver d)).1 (S (d.1, P.isOver d)).2 2 =
      L (comp d) (par d) 2 := fun d =>
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2)
      (PlaneDiagram.link_apply_eq_of_sameParam L (hsame d))
  have hcross : ∀ c : P.Crossing, D (comp (c, 0)) (par (c, 0)) ∈ D.crossings := fun c =>
    ⟨_, _, _, _, rfl, hpt c 1 0, hnot c⟩
  have hrange : ∀ (i : Fin n) (t : ℝ), D i t ∈ D.crossings →
      ∃ d, SameParam (comp d) i (par d) t := fun i t h => by
    have h' : D i (2 * π * Int.fract (t / (2 * π))) ∈ D.crossings := by
      rwa [D.apply_eq_of_sameParam (sameParam_fract i t)]
    obtain ⟨⟨c, b⟩, hx⟩ := (V.mem_range (i, Int.fract (t / (2 * π)))).2
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (isDoublePoint_toPeriodOne_iff hD _ _).2 h'⟩
    obtain ⟨a, rfl⟩ : ∃ a : ZMod 4, P.isOver (c, a) = b := by
      by_cases h : P.isOver (c, 0) = b
      · exact ⟨0, h⟩
      · exact ⟨1, by rw [hne c]; revert h; cases b <;> cases P.isOver (c, 0) <;> decide⟩
    refine ⟨(c, a), (hsame (c, a)).symm.trans ?_⟩
    rw [show S (((c, a) : P.Dart).1, P.isOver (c, a)) = _ from hx]
    exact sameParam_fract i t
  have hside : ∀ c : P.Crossing, P.isOver (c, 1) = true ∧ P.isOver (c, 0) = false ∨
      P.isOver (c, 1) = false ∧ P.isOver (c, 0) = true := fun c => by
    rw [hne c]; cases P.isOver (c, 0) <;> decide
  refine ⟨fun d => ⟨hcomp d, hpar d⟩, fun c => ⟨hpt c 0 1, hnot c⟩, fun c => ?_, fun c => ?_,
    ⟨fun c _ => hcross _, fun c _ c' _ h => ?_, fun x hx => ?_⟩, fun d hd => ?_, ?_⟩
  · have hc := V.higher c
    have h₀ := hz (c, 0)
    have h₁ := hz (c, 1)
    rw [hD.2 _ _ _ _ (hpt c 1 0) fun h => hnot c h.symm]
    rcases hside c with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h'] at h₀ <;> rw [h] at h₁ <;>
      rw [← h₀, ← h₁]
    · exact iff_of_true h hc
    · exact iff_of_false (fun h'' => Bool.false_ne_true (h.symm.trans h'')) hc.asymm
  · have hc : P.isPositiveAt o c = true ↔ 0 < planeDet
        (deriv (D (S (c, true)).1) (2 * π * (S (c, true)).2))
        (deriv (D (S (c, false)).1) (2 * π * (S (c, false)).2)) := by
      have h := planeCross_deriv_shadow hD (S (c, true)).1 (S (c, false)).1 (S (c, true)).2
        (S (c, false)).2
      exact (V.positive c).trans ((iff_of_eq (congrArg (0 < ·) h)).trans
        (mul_pos_iff_of_pos_left (by positivity)))
    have h₀ := D.deriv_eq_of_sameParam (hsame (c, 0))
    have h₁ := D.deriv_eq_of_sameParam (hsame (c, 1))
    have hdet := D.planeDet_deriv_ne_zero (hpt c 0 1) (hnot c)
    have hodd : P.oddOver c = P.isOver (c, 1) := rfl
    rw [isPositiveAt, hodd] at hc
    rcases hside c with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h'] at h₀ <;> rw [h] at h₁ hc <;>
      rw [h₀, h₁] at hc
    · rw [show planeDet (deriv (D (comp (c, 1))) (par (c, 1))) (deriv (D (comp (c, 0)))
          (par (c, 0))) = -planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
          (deriv (D (comp (c, 1))) (par (c, 1))) by simp only [planeDet]; ring, Left.neg_pos_iff,
        ← not_le, hdet.symm.le_iff_lt] at hc
      rw [← not_iff_not, ← hc]
      cases o.out (c, 0) <;> cases o.out (c, 1) <;> decide
    · rw [← hc]
      cases o.out (c, 0) <;> cases o.out (c, 1) <;> decide
  · rcases D.sameParam_or_sameParam (hpt c 0 1) h.symm (hnot c) with h' | h'
    · exact (congrArg Prod.fst (hinj (c', 0) (c, 0) h')).symm
    · exact (congrArg Prod.fst (hinj (c', 0) (c, 1) h')).symm
  · obtain ⟨i, j, s, t, hs, ht, hst⟩ := id hx
    obtain ⟨d, hd⟩ := hrange i s (hs ▸ hx)
    exact ⟨d.1, mem_univ _, (hpt d.1 0 d.2).trans ((D.apply_eq_of_sameParam hd).trans hs)⟩
  · obtain ⟨(c' : P.Crossing), b', hedge, hc', δ, hδ, -, ⟨k, hk⟩, hfree⟩ :=
      V.next d.1 (P.isOver d)
    have hslot : P.slotDart o (d.1, (P.toLinkDiagram o).outSlot d.1 (P.isOver d)) = d := by
      obtain ⟨⟨c, s⟩, rfl⟩ := (P.slotDart o).surjective d
      refine congrArg _ (Prod.ext rfl ?_)
      rw [out_slotDart] at hd
      rw [isOver_slotDart]
      have key : ∀ (p : Bool) (s : Fin 4), (![false, p, true, !p] : Fin 4 → Bool) s = true →
          (if decide (s = 1 ∨ s = 3) = true then (if p = true then 1 else 3) else 2) = s := by
        decide
      exact key _ s hd
    have hedge' : P.edge d = P.slotDart o (c', (P.toLinkDiagram o).inSlot c' b') := by
      have h := P.slotDart_toLinkDiagram_edge o
        (d.1, (P.toLinkDiagram o).outSlot d.1 (P.isOver d))
      rw [hslot] at h
      exact h.symm.trans (congrArg (P.slotDart o) hedge)
    have hin : ((P.edge d).1, P.isOver (P.edge d)) = (c', b') := by
      rw [hedge', isOver_slotDart]
      refine Prod.ext rfl ?_
      have key : ∀ (p b : Bool), decide ((if b = true then (if p = true then (3 : Fin 4) else 1)
          else 0) = 1 ∨ (if b = true then (if p = true then (3 : Fin 4) else 1) else 0) = 3) =
          b := by decide
      exact key _ b'
    have he := hsame (P.edge d)
    rw [hin] at he
    obtain ⟨hd₁, k₁, hk₁⟩ := hsame d
    obtain ⟨he₁, k₂, hk₂⟩ := he
    have hπ : 2 * π ≠ 0 := by positivity
    refine ⟨2 * π * δ, by positivity, ⟨he₁.symm.trans (Eq.trans hc' hd₁), k₁ - k₂ - k, ?_⟩,
      fun θ hθ hθ' => ?_⟩
    · have hk' : (S (d.1, P.isOver d)).2 + δ = (S (c', b')).2 + k := hk
      push_cast
      linear_combination hk₁ - hk₂ - 2 * π * hk'
    · refine hfree ((S (d.1, P.isOver d)).2 + θ / (2 * π)) ⟨?_, ?_⟩
        ((isDoublePoint_toPeriodOne_iff hD _ _).2 ?_)
      · exact lt_add_of_pos_right _ (div_pos hθ.1 (by positivity))
      · exact add_lt_add_of_le_of_lt le_rfl ((div_lt_iff₀' (by positivity)).2 hθ.2)
      · refine (congrArg (· ∈ D.crossings) (D.apply_eq_of_sameParam (i := (S (d.1, P.isOver d)).1)
          (j := comp d) ⟨hd₁, k₁, ?_⟩)).mpr hθ'
        rw [mul_add, mul_div_cancel₀ _ hπ]
        linear_combination hk₁
  · rw [show P.loops = _ from V.free]
    exact Nat.card_congr (Equiv.subtypeEquivRight (forall_strand_ne_iff hD V))

/-- **Placements are markings.**  Let `D` be the plane diagram of a link.  The functions `comp` and
`par` mark an oriented code on `D` exactly when the two darts of every strand have one parameter
and there is a placement of the strands on the link of period one in which the strand through each
dart `d` lies on the component `comp d` at the parameter `par d`, up to whole turns. -/
theorem isMarking_iff_exists_visits (hD : D.IsProjectionOf L) :
    P.IsMarking o D comp par ↔ (∀ d, par (P.opp d) = par d) ∧
      ∃ V : (P.toLinkDiagram o).Visits L.toPeriodOne,
        ∀ d : P.Dart, V.strand (d.1, P.isOver d) = (comp d, Int.fract (par d / (2 * π))) := by
  refine ⟨fun hm => ⟨fun d => (hm.1 d).2, ?_⟩,
    fun ⟨hpar, V, hV⟩ => isMarking_of_visits hD V hV hpar⟩
  obtain ⟨strand, hstrand, hs⟩ := hm.exists_isProjectionVia hD
  exact ⟨⟨hD.isGeneric_toPeriodOne, strand, hs.1, hs.2.1, fun c => (hs.2.2.1 c).1,
    fun c => (hs.2.2.1 c).2.1, fun c => (hs.2.2.1 c).2.2, hs.2.2.2.1, hs.2.2.2.2⟩, hstrand⟩

/-- The component and the parameter, in one turn, of the strand through a dart. -/
theorem isMarking_strand (hD : D.IsProjectionOf L)
    (V : (P.toLinkDiagram o).Visits L.toPeriodOne) :
    P.IsMarking o D (fun d => (V.strand (d.1, P.isOver d)).1)
      (fun d => 2 * π * (V.strand (d.1, P.isOver d)).2) := by
  refine isMarking_of_visits hD V (fun d => Prod.ext rfl ?_) fun d => ?_
  · have h := ((V.mem_range (V.strand (d.1, P.isOver d))).1 ⟨_, rfl⟩).1
    rw [mul_div_cancel_left₀ _ (by positivity)]
    exact (Int.fract_eq_self.2 h).symm
  · have key : ∀ (b : Bool) (i : ZMod 4), (decide (i + 2 = 1 ∨ i + 2 = 3) == b) =
        (decide (i = 1 ∨ i = 3) == b) := by decide
    have h : P.isOver (P.opp d) = P.isOver d := by
      obtain ⟨c, i⟩ := d
      rw [opp, isOver_eq, isOver_eq]
      exact key _ i
    rw [h]
    rfl

/-- **Placements are markings.**  An oriented code is read off the plane diagram of a link exactly
when the strands through its crossings can be placed on the link of period one. -/
theorem presents_iff_nonempty_visits (hD : D.IsProjectionOf L) :
    P.Presents o D ↔ Nonempty ((P.toLinkDiagram o).Visits L.toPeriodOne) :=
  ⟨fun ⟨_, _, hm⟩ => let ⟨_, V, _⟩ := (isMarking_iff_exists_visits hD).1 hm; ⟨V⟩,
    fun ⟨V⟩ => ⟨_, _, isMarking_strand hD V⟩⟩

/-- Drawings with the same strands and the same free circles are equal. -/
theorem drawing_ext {E : Canon.LinkDiagram} {M : Canon.Link} {V V' : E.Drawing M}
    (h : V.strand = V'.strand)
    (h' : ∀ k, ((V.freeCircle k).1 : Fin M.numComponents) = (V'.freeCircle k).1) : V = V' := by
  obtain ⟨⟨_, s, _, _, _, _, _, _, _⟩, f⟩ := V
  obtain ⟨⟨_, s', _, _, _, _, _, _, _⟩, f'⟩ := V'
  obtain rfl : s = s' := h
  obtain rfl : f = f' := Equiv.ext fun k => Subtype.ext (h' k)
  rfl

/-- **Drawings are frames.**  Every drawing of an oriented code on a link with the plane diagram `D`
is the drawing of a frame that shows the code on this link and this diagram. -/
theorem exists_frame_toDrawing_eq (hD : D.IsProjectionOf L)
    (V : (P.toLinkDiagram o).Drawing L.toPeriodOne) :
    ∃ (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (hm : P.IsMarking o D comp par)
      (loop : Fin P.loops ≃ {i : Fin n // ∀ θ, D i θ ∉ D.crossings}),
      (Knot.Frame.mk (X := ⟨P, o⟩) n L D hD comp par hm loop).toDrawing = V := by
  refine ⟨_, _, isMarking_strand hD V.toVisits, V.freeCircle.trans
    (Equiv.subtypeEquivRight (forall_strand_ne_iff hD V.toVisits)), drawing_ext ?_ fun k => rfl⟩
  funext ⟨c, b⟩
  have hb : P.isOver (P.slotDart o (c, if b then 1 else 0)) = b := by
    rw [isOver_slotDart]; cases b <;> rfl
  have h := ((V.mem_range (V.strand (c, b))).1 ⟨_, rfl⟩).1
  refine Prod.ext (congrArg (fun b' => (V.strand (c, b')).1) hb)
    ((congrArg (fun b' => Int.fract (2 * π * (V.strand (c, b')).2 / (2 * π))) hb).trans ?_)
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact Int.fract_eq_self.2 h

/-- **Drawings are frames.**  Two frames that show an oriented code on one link and one diagram have
the same drawing exactly when they put the darts on the same components, at parameters that
differ by whole turns, and the loops on the same components. -/
theorem toDrawing_eq_toDrawing_iff (hD : D.IsProjectionOf L) {comp comp' : P.Dart → Fin n}
    {par par' : P.Dart → ℝ} (hm : P.IsMarking o D comp par) (hm' : P.IsMarking o D comp' par')
    (loop loop' : Fin P.loops ≃ {i : Fin n // ∀ θ, D i θ ∉ D.crossings}) :
    (Knot.Frame.mk (X := ⟨P, o⟩) n L D hD comp par hm loop).toDrawing =
        (Knot.Frame.mk (X := ⟨P, o⟩) n L D hD comp' par' hm' loop').toDrawing ↔
      (∀ d, SameParam (comp d) (comp' d) (par d) (par' d)) ∧ loop = loop' := by
  set F := Knot.Frame.mk (X := ⟨P, o⟩) n L D hD comp par hm loop
  set F' := Knot.Frame.mk (X := ⟨P, o⟩) n L D hD comp' par' hm' loop'
  constructor
  · intro h
    refine ⟨fun d => ?_, Equiv.ext fun k => Subtype.ext ?_⟩
    · have h₁ := F.sameParam_strand d
      rw [h] at h₁
      exact h₁.symm.trans (F'.sameParam_strand d)
    · exact congrArg (fun V : (P.toLinkDiagram o).Drawing L.toPeriodOne =>
        ((V.freeCircle k).1 : Fin n)) h
  · rintro ⟨h, rfl⟩
    refine drawing_ext (funext fun x => Prod.ext (h _).1 (Int.fract_eq_fract.2 ?_)) fun k => rfl
    obtain ⟨-, k, hk⟩ := h (P.slotDart o (x.1, if x.2 then 1 else 0))
    exact ⟨k, by rw [← sub_div]; exact (div_eq_iff (by positivity)).2 hk⟩

end Published3.Links
