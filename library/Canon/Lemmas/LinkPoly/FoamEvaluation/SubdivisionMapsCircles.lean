/-
The surfaces and circles of a coloured straight foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamSubdivision
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneCircles

/-!
# Surfaces and circles in straight foams

In the straight foam of a subdivision the surfaces selected by one pigment or by exactly one of
two are annuli over closed curves, and the circles of two pigments are the upright lines over the
points of the web at which the pigments part: at a new point they do not.

* `GlFoam.IsCurveSelection`: a condition on pigments that selects closed curves in every web.
* `GlFoam.IsSubdivision.parted_pullback`: where the pigments part in a subdivision.
* `GlFoam.IsSubdivision.eulerChar_straight_select`, `GlFoam.IsSubdivision.straight_circleEdge_iff`:
  the surfaces and the circles.
-/

namespace GlFoam

open Triangulation FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}

open Classical in
/-- The condition on pigments selects, in every coloured web, segments with as many ends as there
are of them, and does not select the segments without pigment. -/
def IsCurveSelection (S : Finset (Fin N) → Prop) : Prop :=
  ¬ S ∅ ∧ ∀ (Δ : PlaneWeb) (γ : Fin Δ.numEdges → Finset (Fin N)), Δ.IsColouring γ →
    Δ.eulerOf (Finset.univ.filter fun e => S (γ e)) = 0

/-- One of two pigments without the other selects closed curves. -/
theorem isCurveSelection_bichrome (i j : Fin N) :
    IsCurveSelection fun s : Finset (Fin N) => ¬ (i ∈ s ↔ j ∈ s) := by
  refine ⟨by simp, fun Δ γ hγ => ?_⟩
  convert Δ.eulerOf_bichrome hγ i j using 4

/-- One pigment selects closed curves. -/
theorem isCurveSelection_monochrome (i : Fin N) :
    IsCurveSelection fun s : Finset (Fin N) => i ∈ s := by
  classical
  refine ⟨by simp, fun Δ γ hγ => ?_⟩
  set S := Finset.univ.filter fun e => i ∈ γ e with hS
  have himg : S.image Δ.tail = S.image Δ.head := by
    ext p
    simp only [hS, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨e, hi, he⟩ => let ⟨f, hf, hi'⟩ := (hγ.2.2.2 p i).2 ⟨e, he, hi⟩; ⟨f, hi', hf⟩,
      fun ⟨e, hi, he⟩ => let ⟨f, hf, hi'⟩ := (hγ.2.2.2 p i).1 ⟨e, he, hi⟩; ⟨f, hi', hf⟩⟩
  have hinj : Set.InjOn Δ.head S := fun e he f hf h => by
    simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at he hf
    by_contra hne
    exact Finset.disjoint_left.1 (hγ.2.1 e f hne h) he hf
  suffices ((S.image Δ.tail ∪ S.image Δ.head).card : ℤ) - S.card = 0 by
    rw [PlaneWeb.eulerOf]
    convert this using 8
  rw [himg, Finset.union_self, Finset.card_image_of_injOn hinj, sub_self]

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

/-- In a subdivision the pigments part at the points at which they part in the web. -/
theorem parted_pullback (γ : Fin Γ.numEdges → Finset (Fin N)) (p : ℝ × ℝ) (i j : Fin N) :
    Parted (Γ'.coloursAt (γ ∘ parent) p) i j ↔ Parted (Γ.coloursAt γ p) i j := by
  have old : ∀ {e : Fin Γ.numEdges} (_ : Γ.tail e = p ∨ Γ.head e = p) (f : Fin Γ'.numEdges),
      (Γ'.tail f = p ∨ Γ'.head f = p) → Γ.tail (parent f) = p ∨ Γ.head (parent f) = p :=
    fun he f => Or.imp (h.ends_role he f).1 (h.ends_role he f).2
  constructor
  · rintro ⟨⟨_, ⟨f, hf, rfl⟩, hfi⟩, ⟨_, ⟨g, hg, rfl⟩, hgj⟩⟩
    simp only [Function.comp_apply] at hfi hgj
    have hne : parent f ≠ parent g := fun e => hgj.2 (e ▸ hfi.1)
    have mem : ∀ k, (Γ'.tail k = p ∨ Γ'.head k = p) →
        p ∈ segment ℝ (Γ'.tail k) (Γ'.head k) := fun k hk => by
      rcases hk with rfl | rfl
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    have he : Γ.tail (parent f) = p ∨ Γ.head (parent f) = p :=
      (h.mem_ends_of_parent_ne hne (mem f hf) (mem g hg)).1.imp Eq.symm
        fun e => (Set.mem_singleton_iff.1 e).symm
    exact ⟨⟨_, ⟨_, he, rfl⟩, hfi⟩, ⟨_, ⟨_, old he g hg, rfl⟩, hgj⟩⟩
  · have piece : ∀ e, (Γ.tail e = p ∨ Γ.head e = p) →
        γ e ∈ Γ'.coloursAt (γ ∘ parent) p := fun e he => by
      obtain ⟨f, hf, hfp⟩ := h.exists_piece_at he
      exact ⟨f, hfp, congrArg γ hf⟩
    rintro ⟨⟨_, ⟨e, he, rfl⟩, hei⟩, ⟨_, ⟨e', he', rfl⟩, hej⟩⟩
    exact ⟨⟨_, piece e he, hei⟩, ⟨_, piece e' he', hej⟩⟩

section Straight

variable (c : Colouring N (h.straightFoam false)) {γ : Fin Γ.numEdges → Finset (Fin N)}
  (hγ : Γ.IsColouring γ) (hc : ∀ u, c.pigments (subdivisionCell Γ Γ' u) =
    γ (fanSegment Γ Γ' parent (cellFan Γ Γ' parent u)))

include hγ hc in
open Classical in
/-- The surfaces that a curve selection cuts out of a straight foam are annuli. -/
theorem eulerChar_straight_select {S : Finset (Fin N) → Prop} (hS : IsCurveSelection S) :
    eulerChar (h.straightFoam false).vertex (Finset.univ.filter fun t => S (c.pigments t)) = 0 := by
  have ends : ∀ (Δ : PlaneWeb) (δ : Fin Δ.numEdges → Finset (Fin N)), Δ.IsColouring δ →
      (fanEnds Δ false (Finset.univ.filter fun e => S (δ e))).card =
        (Finset.univ.filter fun e => S (δ e)).card := fun Δ δ hδ => by
    have := hS.2 Δ δ hδ
    rw [PlaneWeb.eulerOf] at this
    rw [fanEnds, Finset.union_comm]
    show (Finset.image Δ.tail _ ∪ Finset.image Δ.head _).card = _
    omega
  refine Eq.trans (congrArg _ (Finset.ext fun t => ?_))
    (h.eulerChar_straight_walls (rev := false) _ (ends Γ γ hγ) ?_)
  · obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    refine Iff.trans (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) ?_
    refine Iff.trans (Iff.of_eq (congrArg S (hc u))) ?_
    refine Iff.trans ?_ (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).symm
    erw [Finset.mem_filter, Equiv.symm_apply_apply]
    exact (and_iff_right (Finset.mem_univ _)).symm
  · simpa using ends Γ' _ (h.isColouring_comp hγ)

omit h in
/-- A side of a rim that is not upright is along segments with one parent. -/
theorem fanSegment_eq_of_level {u v : SubdivisionCell Γ Γ'}
    (hu : (rimTail Γ Γ' false u).1 ≠ (rimHead Γ Γ' false u).1)
    (huv : s(rimTail Γ Γ' false v, rimHead Γ Γ' false v) =
      s(rimTail Γ Γ' false u, rimHead Γ Γ' false u)) :
    fanSegment Γ Γ' parent (cellFan Γ Γ' parent v) =
      fanSegment Γ Γ' parent (cellFan Γ Γ' parent u) := by
  have hinj := (subdivisionLevel_ne (rev := false)).1
  rcases u with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;>
    rcases v with ⟨b, y⟩ | ⟨b, y⟩ | ⟨b, y⟩ | b <;> (try fin_cases x) <;> (try fin_cases y) <;>
    simp [rimTail, rimHead, cellFan, fanSegment, hinj.eq_iff, fan_ends_eq_iff] at hu huv ⊢
  all_goals first | exact huv | rw [huv]

omit h in
/-- An upright side of a rim stands over an end of a segment, from one level to the next. -/
theorem exists_upright {u : SubdivisionCell Γ Γ'}
    (hu : (rimTail Γ Γ' false u).1 = (rimHead Γ Γ' false u).1) :
    ∃ l : Fin 3, s(rimTail Γ Γ' false u, rimHead Γ Γ' false u) =
      s(((rimTail Γ Γ' false u).1, subdivisionLevel false l.castSucc),
        ((rimTail Γ Γ' false u).1, subdivisionLevel false l.succ)) := by
  rcases u with ⟨e, x⟩ | ⟨e, x⟩ | ⟨e, x⟩ | e <;> (try fin_cases x) <;>
    simp [rimTail, rimHead, (fan_ends Γ false _).1, (fan_ends Γ' false _).1,
      (fan_ends Γ false _).1.symm, (fan_ends Γ' false _).1.symm] at hu
  · exact ⟨0, by simp [rimTail, rimHead]⟩
  · exact ⟨0, by simp [rimTail, rimHead, Sym2.eq_swap]⟩
  · exact ⟨2, by simp [rimTail, rimHead, Sym2.eq_swap]⟩
  · exact ⟨2, by simp [rimTail, rimHead]⟩
  · exact ⟨1, by simp [rimTail, rimHead]⟩
  · exact ⟨1, by simp [rimTail, rimHead, Sym2.eq_swap]⟩

omit h in
/-- The segments of the fans along an upright edge are those of the web, or of the subdivision in
the highest layer, at its point. -/
theorem upright_segment (p : ℝ × ℝ) (l : Fin 3) (e : Fin Γ.numEdges) :
    (∃ v : SubdivisionCell Γ Γ', fanSegment Γ Γ' parent (cellFan Γ Γ' parent v) = e ∧
      s(rimTail Γ Γ' false v, rimHead Γ Γ' false v) =
        s((p, subdivisionLevel false l.castSucc), (p, subdivisionLevel false l.succ))) ↔
    if l = 2 then ∃ f, parent f = e ∧ (Γ'.tail f = p ∨ Γ'.head f = p)
      else Γ.tail e = p ∨ Γ.head e = p := by
  have hinj := (subdivisionLevel_ne (rev := false)).1
  constructor
  · rintro ⟨v, rfl, hv⟩
    rcases v with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> (try fin_cases x) <;> fin_cases l <;>
      simp [rimTail, rimHead, cellFan, fanSegment, hinj.eq_iff, fanStart, fanFinish] at hv ⊢
    all_goals first
      | exact Or.inl hv | exact Or.inr hv
      | exact ⟨a, rfl, Or.inl hv⟩ | exact ⟨a, rfl, Or.inr hv⟩
  · intro hp
    fin_cases l <;> simp at hp
    · rcases hp with rfl | rfl
      · exact ⟨.inl (e, 1), rfl, by simp [rimTail, rimHead, fanFinish]⟩
      · exact ⟨.inl (e, 3), rfl, by simp [rimTail, rimHead, fanStart, Sym2.eq_swap]⟩
    · rcases hp with rfl | rfl
      · exact ⟨.inr (.inr (.inl (e, 1))), rfl, by simp [rimTail, rimHead, fanFinish]⟩
      · exact ⟨.inr (.inr (.inl (e, 2))), rfl,
          by simp [rimTail, rimHead, fanStart, Sym2.eq_swap]⟩
    · obtain ⟨f, rfl, rfl | rfl⟩ := hp
      · exact ⟨.inr (.inl (f, 3)), rfl, by simp [rimTail, rimHead, fanFinish]⟩
      · exact ⟨.inr (.inl (f, 1)), rfl, by simp [rimTail, rimHead, fanStart, Sym2.eq_swap]⟩

include hc in
/-- The pigments along a side of a rim. -/
theorem colours_rim (u : SubdivisionCell Γ Γ') :
    {S | ∃ x ∈ sidesAlong (h.straightFoam false).vertex (subdivisionCell Γ Γ' u, 0),
      c.pigments x.1 = S} =
    {S | ∃ v, s(rimTail Γ Γ' false v, rimHead Γ Γ' false v) =
        s(rimTail Γ Γ' false u, rimHead Γ Γ' false u) ∧
      γ (fanSegment Γ Γ' parent (cellFan Γ Γ' parent v)) = S} := by
  ext S
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, rfl, hv⟩ := (mem_sidesAlong_rim u x).1 hx
    exact ⟨v, hv, (hc v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, (mem_sidesAlong_rim u _).2 ⟨v, rfl, hv⟩, hc v⟩

include hc in
/-- **The circles of a straight foam** stand over the points at which the pigments part. -/
theorem straight_circleEdge_iff (i j : Fin N) (ε : Sym2 ((ℝ × ℝ) × ℝ)) :
    (∃ s, c.IsCircleSide i j s ∧ edge (h.straightFoam false).vertex s = ε) ↔
      ∃ (p : ℝ × ℝ) (l : Fin 3), Parted (Γ.coloursAt γ p) i j ∧
        ε = s((p, subdivisionLevel false l.castSucc), (p, subdivisionLevel false l.succ)) := by
  have upright : ∀ (p : ℝ × ℝ) (l : Fin 3) (u : SubdivisionCell Γ Γ'),
      s(rimTail Γ Γ' false u, rimHead Γ Γ' false u) =
        s((p, subdivisionLevel false l.castSucc), (p, subdivisionLevel false l.succ)) →
      (Parted {S | ∃ x ∈ sidesAlong (h.straightFoam false).vertex (subdivisionCell Γ Γ' u, 0),
        c.pigments x.1 = S} i j ↔ Parted (Γ.coloursAt γ p) i j) := by
    intro p l u hu
    rw [h.colours_rim c hc, hu]
    by_cases hl : l = 2
    · rw [← h.parted_pullback γ p i j]
      refine iff_of_eq (congrArg (fun T => Parted T i j) (Set.ext fun S => ?_))
      constructor
      · rintro ⟨v, hv, rfl⟩
        have := (upright_segment (parent := parent) p l _).1 ⟨v, rfl, hv⟩
        rw [if_pos hl] at this
        obtain ⟨f, hf, hfp⟩ := this
        exact ⟨f, hfp, congrArg γ hf⟩
      · rintro ⟨f, hf, rfl⟩
        obtain ⟨v, hv, hve⟩ := (upright_segment (parent := parent) p l (parent f)).2
          (by rw [if_pos hl]; exact ⟨f, rfl, hf⟩)
        exact ⟨v, hve, congrArg γ hv⟩
    · refine iff_of_eq (congrArg (fun T => Parted T i j) (Set.ext fun S => ?_))
      constructor
      · rintro ⟨v, hv, rfl⟩
        have := (upright_segment (parent := parent) p l _).1 ⟨v, rfl, hv⟩
        rw [if_neg hl] at this
        exact ⟨_, this, rfl⟩
      · rintro ⟨e, he, rfl⟩
        obtain ⟨v, hv, hve⟩ := (upright_segment (parent := parent) p l e).2
          (by rw [if_neg hl]; exact he)
        exact ⟨v, hve, congrArg γ hv⟩
  constructor
  · rintro ⟨⟨t, k⟩, hs, rfl⟩
    obtain ⟨u, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    have hP := (c.exists_circleSide_iff _).1 ⟨_, hs, rfl⟩
    obtain rfl : k = 0 := by
      by_contra hk
      obtain ⟨s', hset, hne, -⟩ := h.spoke_pair (rev := false) u hk
      have hb : IsBinding (subdivisionVertex Γ Γ' parent false) (subdivisionCell Γ Γ' u, k) :=
        hs.1.1
      rw [IsBinding, hset, Finset.card_pair hne] at hb
      omega
    by_cases hu : (rimTail Γ Γ' false u).1 = (rimHead Γ Γ' false u).1
    · obtain ⟨l, hl⟩ := exists_upright hu
      exact ⟨_, l, (upright _ l u hl).1 hP,
        (congrArg₂ (fun a b => s(a, b)) (rimSide_ends u).1 (rimSide_ends u).2).trans hl⟩
    · rw [h.colours_rim c hc] at hP
      obtain ⟨⟨_, ⟨v, hv, rfl⟩, hvi, -⟩, ⟨_, ⟨w, hw, rfl⟩, -, hwi⟩⟩ := hP
      rw [fanSegment_eq_of_level hu hw] at hwi
      rw [fanSegment_eq_of_level hu hv] at hvi
      exact absurd hvi hwi
  · rintro ⟨p, l, hp, rfl⟩
    obtain ⟨⟨_, ⟨e, he, rfl⟩, -⟩, -⟩ := id hp
    obtain ⟨u, -, hu⟩ : ∃ v : SubdivisionCell Γ Γ', fanSegment Γ Γ' parent
        (cellFan Γ Γ' parent v) = e ∧ s(rimTail Γ Γ' false v, rimHead Γ Γ' false v) =
          s((p, subdivisionLevel false l.castSucc), (p, subdivisionLevel false l.succ)) := by
      refine (upright_segment p l e).2 ?_
      by_cases hl : l = 2
      · rw [if_pos hl]; exact h.exists_piece_at he
      · rw [if_neg hl]; exact he
    obtain ⟨s, hs, hse⟩ := (c.exists_circleSide_iff _).2 ((upright p l u hu).2 hp)
    exact ⟨s, hs, hse.trans
      ((congrArg₂ (fun a b => s(a, b)) (rimSide_ends u).1 (rimSide_ends u).2).trans hu)⟩

end Straight

end IsSubdivision

end GlFoam
