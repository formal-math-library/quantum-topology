/-
The edges of the straight foam of a subdivision.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamData
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEdges

/-!
# The edges of the straight foam of a subdivision

A spoke has the two triangles of its fan at an end of the rim, a level side of a rim in the middle
two opposite ones of one thickness, and an upright side those of the segments at its point.

* `GlFoam.IsSubdivision.exists_rim_succ`, `GlFoam.IsSubdivision.rim_inj`: the rim of a fan closes.
* `GlFoam.IsSubdivision.edgeShape`: every edge is that of a foam.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges} {rev : Bool}

/-- The thickness of a fan. -/
def fanThickness (Γ Γ' : PlaneWeb) : SubdivisionFan Γ Γ' → ℕ
  | .inl e => Γ.thickness e
  | .inr (.inl e) => Γ'.thickness e
  | .inr (.inr e) => Γ.thickness e

/-- A cell is that of its side along the rim. -/
theorem rimSide_ends (i : SubdivisionCell Γ Γ') :
    tail (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' i, 0) = rimTail Γ Γ' rev i ∧
      head (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' i, 0) = rimHead Γ Γ' rev i := by
  simp only [tail, head, subdivisionVertex_cell]
  exact ⟨rfl, rfl⟩

namespace IsSubdivision

variable (h : IsSubdivision Γ Γ' parent)

include h

/-- The label of a triangle is the thickness of its fan. -/
theorem label_eq (i : SubdivisionCell Γ Γ') :
    subdivisionLabel Γ Γ' (subdivisionCell Γ Γ' i) =
      fanThickness Γ Γ' (cellFan Γ Γ' parent i) := by
  simp only [subdivisionLabel, Equiv.symm_apply_apply]
  rcases i with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  exacts [rfl, rfl, rfl, h.thickness_eq e]

/-- In a fan the sides of the rim follow each other. -/
theorem exists_rim_succ (i : SubdivisionCell Γ Γ') : ∃ j,
    cellFan Γ Γ' parent j = cellFan Γ Γ' parent i ∧ rimTail Γ Γ' rev j = rimHead Γ Γ' rev i := by
  rcases i with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · exact ⟨.inl (e, j + 1), rfl, rfl⟩
  · exact ⟨.inr (.inl (e, j + 1)), rfl, rfl⟩
  · fin_cases j
    · exact ⟨.inr (.inr (.inl (e, 1))), rfl, rfl⟩
    · obtain ⟨f, hf, he⟩ : ∃ f, parent f = e ∧ fanFinish Γ' rev f = fanFinish Γ rev e := by
        cases rev
        exacts [h.exists_first e, h.exists_last e]
      refine ⟨.inr (.inr (.inr f)), by simp [cellFan, hf], ?_⟩
      simp [rimTail, rimHead, he]
    · exact ⟨.inr (.inr (.inl (e, 0))), rfl, rfl⟩
  · by_cases hs : fanStart Γ' rev e = fanStart Γ rev (parent e)
    · exact ⟨.inr (.inr (.inl (parent e, 2))), rfl, by simp [rimTail, rimHead, hs]⟩
    · obtain ⟨f, hf, he⟩ : ∃ f, parent f = parent e ∧ fanFinish Γ' rev f = fanStart Γ' rev e := by
        cases rev
        exacts [h.exists_tail_eq e hs, h.exists_head_eq e hs]
      exact ⟨.inr (.inr (.inr f)), by simp [cellFan, hf], by simp [rimTail, rimHead, he]⟩

omit h in
/-- The sides of a rim of one fan, other than the pieces, begin and end at different points. -/
theorem rim_inj_frame {e : Fin Γ.numEdges} {j j' : Fin 3} :
    (rimTail Γ Γ' rev (.inr (.inr (.inl (e, j)))) = rimTail Γ Γ' rev (.inr (.inr (.inl (e, j')))) →
      j = j') ∧
    (rimHead Γ Γ' rev (.inr (.inr (.inl (e, j)))) = rimHead Γ Γ' rev (.inr (.inr (.inl (e, j')))) →
      j = j') := by
  have hab := (fan_ends Γ rev e).1
  have hinj := (subdivisionLevel_ne (rev := rev)).1
  constructor <;> fin_cases j <;> fin_cases j' <;>
    simp [rimTail, rimHead, hinj.eq_iff, hab, hab.symm]

/-- Sides of the rim of one fan that begin or end together are one. -/
theorem rim_inj {i j : SubdivisionCell Γ Γ'}
    (hf : cellFan Γ Γ' parent i = cellFan Γ Γ' parent j)
    (he : rimTail Γ Γ' rev i = rimTail Γ Γ' rev j ∨ rimHead Γ Γ' rev i = rimHead Γ Γ' rev j) :
    i = j := by
  have hinj := (subdivisionLevel_ne (rev := rev)).1
  have key : ∀ (f : Fin Γ'.numEdges) (k : Fin 3),
      rimTail Γ Γ' rev (.inr (.inr (.inr f))) ≠
          rimTail Γ Γ' rev (.inr (.inr (.inl (parent f, k)))) ∧
        rimHead Γ Γ' rev (.inr (.inr (.inr f))) ≠
          rimHead Γ Γ' rev (.inr (.inr (.inl (parent f, k)))) := by
    intro f k
    obtain ⟨h0, hlt, h1⟩ := h.along_lt f
    obtain ⟨e0, e1⟩ := Γ.along_ends (parent f)
    fin_cases k <;> refine ⟨?_, ?_⟩ <;> simp [rimTail, rimHead, hinj.eq_iff]
    all_goals
      intro e
      cases rev <;> simp only [fanStart, fanFinish, cond_true, cond_false] at e <;>
        simp only [e] at h0 hlt h1 <;> linarith
  have corners : ∀ (f : SubdivisionCell Γ Γ' → (ℝ × ℝ) × ℝ),
      f = rimTail Γ Γ' rev ∨ f = rimHead Γ Γ' rev → f i = f j → i = j := by
    intro f hfun he
    rcases i with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> rcases j with ⟨b, y⟩ | ⟨b, y⟩ | ⟨b, y⟩ | b <;>
      simp only [cellFan, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hf <;> try subst hf
    · have hab := (fan_ends Γ rev a).1
      rcases hfun with rfl | rfl <;> fin_cases x <;> fin_cases y <;>
        simp [rimTail, rimHead, hinj.eq_iff, hab, hab.symm] at he ⊢
    · have hab := (fan_ends Γ' rev a).1
      rcases hfun with rfl | rfl <;> fin_cases x <;> fin_cases y <;>
        simp [rimTail, rimHead, hinj.eq_iff, hab, hab.symm] at he ⊢
    · rcases hfun with rfl | rfl
      · rw [rim_inj_frame.1 he]
      · rw [rim_inj_frame.2 he]
    · rcases hfun with rfl | rfl
      · exact absurd he.symm (key b x).1
      · exact absurd he.symm (key b x).2
    · rcases hfun with rfl | rfl
      · exact absurd he (key a y).1
      · exact absurd he (key a y).2
    · suffices a = b by rw [this]
      rcases hfun with rfl | rfl <;> simp [rimTail, rimHead] at he
      · cases rev
        exacts [h.tail_unique (by simpa using hf) he, h.head_unique (by simpa using hf) he]
      · cases rev
        exacts [h.head_unique (by simpa using hf) he, h.tail_unique (by simpa using hf) he]
  exact he.elim (corners _ (Or.inl rfl)) (corners _ (Or.inr rfl))

omit h in
/-- The sides along the edge of a side of a rim are sides of rims. -/
theorem mem_sidesAlong_rim (i : SubdivisionCell Γ Γ') (x : Fin (subdivisionSize Γ Γ') × Fin 3) :
    x ∈ sidesAlong (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' i, 0) ↔
      ∃ j, x = (subdivisionCell Γ Γ' j, 0) ∧ s(rimTail Γ Γ' rev j, rimHead Γ Γ' rev j) =
        s(rimTail Γ Γ' rev i, rimHead Γ Γ' rev i) := by
  simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    obtain ⟨t, k⟩ := x
    obtain ⟨j, rfl⟩ := (subdivisionCell Γ Γ').surjective t
    have hs : edge (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' i, 0) =
        s(rimTail Γ Γ' rev i, rimHead Γ Γ' rev i) := by
      rw [edge, (rimSide_ends i).1, (rimSide_ends i).2]
    rw [hs] at hx
    obtain ⟨n₁, n₂⟩ := fanApex_ne_rim (rev := rev) (cellFan Γ Γ' parent j) i
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · exact ⟨j, rfl, by rwa [edge, (rimSide_ends j).1, (rimSide_ends j).2] at hx⟩
    all_goals
      simp only [edge, tail, head, subdivisionVertex_cell, Sym2.eq_iff] at hx
      simp at hx
      tauto
  · rintro ⟨j, rfl, hj⟩
    simp only [edge, (rimSide_ends i).1, (rimSide_ends i).2, (rimSide_ends j).1,
      (rimSide_ends j).2, hj]

/-- A spoke of a fan has the two triangles at its end of the rim. -/
theorem spoke_pair (i : SubdivisionCell Γ Γ') {k : Fin 3} (hk : k ≠ 0) :
    ∃ s', sidesAlong (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' i, k) =
        {(subdivisionCell Γ Γ' i, k), s'} ∧ (subdivisionCell Γ Γ' i, k) ≠ s' ∧
      tail (subdivisionVertex Γ Γ' parent rev) s' =
        head (subdivisionVertex Γ Γ' parent rev) (subdivisionCell Γ Γ' i, k) ∧
      subdivisionLabel Γ Γ' s'.1 = subdivisionLabel Γ Γ' (subdivisionCell Γ Γ' i) := by
  classical
  set V := subdivisionVertex Γ Γ' parent rev with hV
  set C := subdivisionCell Γ Γ'
  -- an outgoing and an incoming spoke at one corner
  have pair : ∀ a b, cellFan Γ Γ' parent b = cellFan Γ Γ' parent a →
      rimTail Γ Γ' rev b = rimHead Γ Γ' rev a →
      sidesAlong V (C a, 1) = {(C a, 1), (C b, 2)} ∧ tail V (C b, 2) = head V (C a, 1) ∧
        tail V (C a, 1) = head V (C b, 2) := by
    intro a b hf hc
    refine ⟨?_, ?_, ?_⟩
    · ext x
      obtain ⟨t, l⟩ := x
      obtain ⟨c, rfl⟩ := C.surjective t
      simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, C.injective.eq_iff]
      simp only [edge, tail, head, hV, C, subdivisionVertex_cell]
      constructor
      · intro hx
        obtain ⟨n₁, n₂⟩ := fanApex_ne_rim (rev := rev) (cellFan Γ Γ' parent a) c
        obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
        all_goals simp at hx
        · tauto
        · rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
          · exact Or.inl ⟨h.rim_inj (fanApex_injective e₂) (Or.inr e₁), rfl⟩
          · exact absurd e₁.symm n₂
        · rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
          · exact absurd e₂.symm n₁
          · exact Or.inr ⟨h.rim_inj ((fanApex_injective e₁).trans hf.symm)
              (Or.inl (e₂.trans hc.symm)), rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · simp [hf, hc, Sym2.eq_swap]
    · simp [tail, head, hV, C, subdivisionVertex_cell, hf]
    · simp [tail, head, hV, C, subdivisionVertex_cell, hc]
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · obtain ⟨b, hf, hc⟩ := h.exists_rim_succ (rev := rev) i
    obtain ⟨hs, ht, -⟩ := pair i b hf hc
    exact ⟨_, hs, by simp, ht, by rw [h.label_eq, h.label_eq, hf]⟩
  · -- the side before is found by counting
    let succ : SubdivisionCell Γ Γ' → SubdivisionCell Γ Γ' :=
      fun a => (h.exists_rim_succ (rev := rev) a).choose
    have hsucc := fun a => (h.exists_rim_succ (rev := rev) a).choose_spec
    have hinj : Function.Injective succ := fun a b e => by
      refine h.rim_inj (rev := rev) ((hsucc a).1.symm.trans ((congrArg _ e).trans (hsucc b).1))
        (Or.inr ?_)
      exact (hsucc a).2.symm.trans ((congrArg _ e).trans (hsucc b).2)
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj i
    obtain ⟨hf, hc⟩ := hsucc a
    rw [show (h.exists_rim_succ (rev := rev) a).choose = i from ha] at hf hc
    obtain ⟨hs, -, ht⟩ := pair a i hf hc
    refine ⟨(C a, 1), ?_, by simp, ht, by rw [h.label_eq, h.label_eq, hf]⟩
    rw [sidesAlong_eq_of_mem (s := (C a, 1)) (by rw [hs]; simp), hs, Finset.pair_comm]

/-- A level side of a rim in the middle has one opposite side. -/
theorem edgeShape_pair {i j : SubdivisionCell Γ Γ'} (hne : i ≠ j)
    (ht : rimTail Γ Γ' rev j = rimHead Γ Γ' rev i) (hh : rimHead Γ Γ' rev j = rimTail Γ Γ' rev i)
    (hl : fanThickness Γ Γ' (cellFan Γ Γ' parent j) = fanThickness Γ Γ' (cellFan Γ Γ' parent i))
    (hall : ∀ c, s(rimTail Γ Γ' rev c, rimHead Γ Γ' rev c) =
      s(rimTail Γ Γ' rev i, rimHead Γ Γ' rev i) → c = i ∨ c = j) :
    EdgeShape (subdivisionVertex Γ Γ' parent rev) (subdivisionLabel Γ Γ')
      (subdivisionCell Γ Γ' i, 0) := by
  refine Or.inr (Or.inl ⟨(subdivisionCell Γ Γ' j, 0), ?_, by simp [hne], ?_, ?_⟩)
  · ext x
    rw [mem_sidesAlong_rim, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨c, rfl, hc⟩
      rcases hall c hc with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨i, rfl, rfl⟩, ⟨j, rfl, by rw [ht, hh, Sym2.eq_swap]⟩]
  · rw [(rimSide_ends j).1, (rimSide_ends i).2, ht]
  · rw [h.label_eq, h.label_eq, hl]

/-- An upright side has the walls of the segments at its point. -/
theorem edgeShape_upright (Δ : PlaneWeb) (u : Fin Δ.numEdges → SubdivisionFan Γ Γ')
    (c : Fin Δ.numEdges → Bool → SubdivisionCell Γ Γ') {zl zh zc : ℝ} (hz : zl ≠ zh)
    (hfan : ∀ e b, cellFan Γ Γ' parent (c e b) = u e)
    (hinj : ∀ e e' b b', c e b = c e' b' → e = e')
    (hstart : ∀ e, rimTail Γ Γ' rev (c e true) = (fanStart Δ rev e, zh) ∧
      rimHead Γ Γ' rev (c e true) = (fanStart Δ rev e, zl))
    (hfinish : ∀ e, rimTail Γ Γ' rev (c e false) = (fanFinish Δ rev e, zl) ∧
      rimHead Γ Γ' rev (c e false) = (fanFinish Δ rev e, zh))
    (hapex : ∀ e, fanApex Γ Γ' rev (u e) = (Δ.segmentMiddle e, zc))
    (hth : ∀ e, fanThickness Γ Γ' (u e) = Δ.thickness e)
    (hall : ∀ i p, s(rimTail Γ Γ' rev i, rimHead Γ Γ' rev i) = s((p, zl), (p, zh)) →
      ∃ e b, i = c e b)
    (e : Fin Δ.numEdges) (b : Bool) :
    EdgeShape (subdivisionVertex Γ Γ' parent rev) (subdivisionLabel Γ Γ')
      (subdivisionCell Γ Γ' (c e b), 0) := by
  classical
  set p : ℝ × ℝ := cond b (fanStart Δ rev e) (fanFinish Δ rev e) with hp
  set side : Fin Δ.numEdges → Fin (subdivisionSize Γ Γ') × Fin 3 := fun a =>
    (subdivisionCell Γ Γ' (c a (decide (fanStart Δ rev a = p))), 0) with hside
  have hthrough : ∀ a, a ∈ Δ.segmentsThrough p ↔
      fanStart Δ rev a = p ∨ fanFinish Δ rev a = p := by
    intro a
    cases rev <;> simp [PlaneWeb.mem_segmentsThrough, fanStart, fanFinish, or_comm]
  have hedge : ∀ a ∈ Δ.segmentsThrough p,
      s(rimTail Γ Γ' rev (c a (decide (fanStart Δ rev a = p))),
        rimHead Γ Γ' rev (c a (decide (fanStart Δ rev a = p)))) = s((p, zl), (p, zh)) := by
    intro a ha
    by_cases hs : fanStart Δ rev a = p
    · rw [decide_eq_true hs, (hstart a).1, (hstart a).2, hs, Sym2.eq_swap]
    · rw [decide_eq_false hs, (hfinish a).1, (hfinish a).2, ((hthrough a).1 ha).resolve_left hs]
  have hb : decide (fanStart Δ rev e = p) = b := by
    cases b
    · exact decide_eq_false (fan_ends Δ rev e).1
    · exact decide_eq_true rfl
  have he : e ∈ Δ.segmentsThrough p := by
    rw [hthrough]; cases b <;> simp [hp]
  have main : EdgeShape (subdivisionVertex Γ Γ' parent rev) (subdivisionLabel Γ Γ') (side e) := by
    refine edgeShape_vertical Δ (z₀ := cond rev zh zl) (z₁ := cond rev zl zh) (zc := zc)
      (by cases rev; exacts [hz, hz.symm]) side
      (fun a a' ha => hinj _ _ _ _ ((subdivisionCell Γ Γ').injective (congrArg Prod.fst ha)))
      ?_ ?_ (fun a _ => ?_) (fun a _ => ?_) (fun a ha => ?_) he
    · intro a ha
      cases rev
      · have hs : fanStart Δ false a ≠ p := fun e => Δ.tail_ne_head a (ha.trans e.symm)
        simp only [hside, decide_eq_false hs, (rimSide_ends _).1, (rimSide_ends _).2,
          (hfinish a).1, (hfinish a).2, cond_false]
        simp [fanFinish, ha]
      · simp only [hside, decide_eq_true (show fanStart Δ true a = p from ha), (rimSide_ends _).1,
          (rimSide_ends _).2, (hstart a).1, (hstart a).2, cond_true]
        simp [fanStart, ha]
    · intro a ha
      cases rev
      · simp only [hside, decide_eq_true (show fanStart Δ false a = p from ha), (rimSide_ends _).1,
          (rimSide_ends _).2, (hstart a).1, (hstart a).2, cond_false]
        simp [fanStart, ha]
      · have hs : fanStart Δ true a ≠ p := fun e => Δ.tail_ne_head a (e.trans ha.symm)
        simp only [hside, decide_eq_false hs, (rimSide_ends _).1, (rimSide_ends _).2,
          (hfinish a).1, (hfinish a).2, cond_true]
        simp [fanFinish, ha]
    · simp only [hside, subdivisionVertex_cell]
      show fanApex Γ Γ' rev (cellFan Γ Γ' parent _) = _
      rw [hfan, hapex]
      rfl
    · simp only [hside, h.label_eq, hfan, hth]
    · ext x
      simp only [hside, mem_sidesAlong_rim, Finset.mem_image]
      constructor
      · rintro ⟨j, rfl, hj⟩
        rw [hedge a ha] at hj
        obtain ⟨a', b', rfl⟩ := hall j p hj
        cases b'
        · rw [(hfinish a').1, (hfinish a').2, Sym2.eq_iff] at hj
          have hp : fanFinish Δ rev a' = p := by simp [hz, hz.symm] at hj; tauto
          have hs : fanStart Δ rev a' ≠ p := fun e => (fan_ends Δ rev a').1 (e.trans hp.symm)
          exact ⟨a', (hthrough a').2 (Or.inr hp), by rw [decide_eq_false hs]⟩
        · rw [(hstart a').1, (hstart a').2, Sym2.eq_iff] at hj
          have hp : fanStart Δ rev a' = p := by simp [hz, hz.symm] at hj; tauto
          exact ⟨a', (hthrough a').2 (Or.inl hp), by rw [decide_eq_true hp]⟩
      · rintro ⟨a', ha', rfl⟩
        exact ⟨_, rfl, (hedge a' ha').trans (hedge a ha).symm⟩
  simpa [hside, hb] using main

omit h in
/-- A boundary side of a rim. -/
theorem edgeShape_boundary {i : SubdivisionCell Γ Γ'} {z : ℝ} (hz : z = 0 ∨ z = 1)
    (hi : (rimTail Γ Γ' rev i).2 = z ∧ (rimHead Γ Γ' rev i).2 = z)
    (hall : ∀ c, s(rimTail Γ Γ' rev c, rimHead Γ Γ' rev c) =
      s(rimTail Γ Γ' rev i, rimHead Γ Γ' rev i) → c = i) :
    EdgeShape (subdivisionVertex Γ Γ' parent rev) (subdivisionLabel Γ Γ')
      (subdivisionCell Γ Γ' i, 0) := by
  refine Or.inl ⟨Finset.card_eq_one.2 ⟨(subdivisionCell Γ Γ' i, 0), ?_⟩, ?_⟩
  · refine Finset.eq_singleton_iff_unique_mem.2 ⟨self_mem_sidesAlong _, fun x hx => ?_⟩
    obtain ⟨c, rfl, hc⟩ := (mem_sidesAlong_rim i x).1 hx
    rw [hall c hc]
  · simp only [(rimSide_ends i).1, (rimSide_ends i).2]
    rcases hz with rfl | rfl
    exacts [Or.inl hi, Or.inr hi]

/-- Every edge of the straight foam of a subdivision is that of a foam. -/
theorem edgeShape (s : Fin (subdivisionSize Γ Γ') × Fin 3) :
    EdgeShape (subdivisionVertex Γ Γ' parent rev) (subdivisionLabel Γ Γ') s := by
  obtain ⟨t, k⟩ := s
  obtain ⟨i, rfl⟩ := (subdivisionCell Γ Γ').surjective t
  obtain rfl | hk : k = 0 ∨ k ≠ 0 := em _
  swap
  · exact Or.inr (Or.inl (h.spoke_pair i hk))
  have hinj := (subdivisionLevel_ne (rev := rev)).1
  have hbd : ∀ k : Fin 4, k = 0 ∨ k = 3 →
      subdivisionLevel rev k = 0 ∨ subdivisionLevel rev k = 1 := by
    intro k hk
    rcases hk with rfl | rfl <;> cases rev <;> norm_num [subdivisionLevel]
  rcases i with ⟨e, j⟩ | ⟨e, j⟩ | ⟨e, j⟩ | e
  · have wall : ∀ b, EdgeShape (subdivisionVertex Γ Γ' parent rev) (subdivisionLabel Γ Γ')
        (subdivisionCell Γ Γ' (.inl (e, cond b 3 1)), 0) := by
      intro b
      refine h.edgeShape_upright Γ (fun a => .inl a) (fun a b => .inl (a, cond b 3 1))
        (hinj.ne (show (0 : Fin 4) ≠ 1 by decide)) (fun _ _ => rfl) (by simp) (fun a => ⟨rfl, rfl⟩)
        (fun a => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) ?_ e b
      intro i p hi
      rcases i with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> try fin_cases x
      all_goals simp [rimTail, rimHead, hinj.eq_iff] at hi ⊢
    fin_cases j
    · refine edgeShape_boundary (hbd 0 (Or.inl rfl)) ⟨rfl, rfl⟩ fun c hc => ?_
      rcases c with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> try fin_cases x
      all_goals simp [rimTail, rimHead, hinj.eq_iff] at hc ⊢
      exact Γ.eq_of_ends (Sym2.eq_iff.2 (by cases rev <;> simpa [fanStart, fanFinish, and_comm,
        or_comm] using hc))
    · exact wall false
    · refine h.edgeShape_pair (j := .inr (.inr (.inl (e, 0)))) (by simp) rfl rfl rfl
        fun c hc => ?_
      rcases c with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> try fin_cases x
      all_goals simp [rimTail, rimHead, hinj.eq_iff] at hc ⊢
      all_goals
        exact Γ.eq_of_ends (Sym2.eq_iff.2 (by cases rev <;> simpa [fanStart, fanFinish, and_comm,
          or_comm] using hc))
    · exact wall true
  · have wall : ∀ b, EdgeShape (subdivisionVertex Γ Γ' parent rev) (subdivisionLabel Γ Γ')
        (subdivisionCell Γ Γ' (.inr (.inl (e, cond b 1 3))), 0) := by
      intro b
      refine h.edgeShape_upright Γ' (fun a => .inr (.inl a))
        (fun a b => .inr (.inl (a, cond b 1 3)))
        (hinj.ne (show (2 : Fin 4) ≠ 3 by decide)) (fun _ _ => rfl) (by simp) (fun a => ⟨rfl, rfl⟩)
        (fun a => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) ?_ e b
      intro i p hi
      rcases i with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> try fin_cases x
      all_goals simp [rimTail, rimHead, hinj.eq_iff] at hi ⊢
    fin_cases j
    · refine edgeShape_boundary (hbd 3 (Or.inr rfl)) ⟨rfl, rfl⟩ fun c hc => ?_
      rcases c with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> try fin_cases x
      all_goals simp [rimTail, rimHead, hinj.eq_iff] at hc ⊢
      exact Γ'.eq_of_ends (Sym2.eq_iff.2 (by cases rev <;> simpa [fanStart, fanFinish, and_comm,
        or_comm] using hc))
    · exact wall true
    · refine h.edgeShape_pair (j := .inr (.inr (.inr e))) (by simp) rfl rfl
        (h.thickness_eq e).symm fun c hc => ?_
      rcases c with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> try fin_cases x
      all_goals simp [rimTail, rimHead, hinj.eq_iff] at hc ⊢
      all_goals
        exact Γ'.eq_of_ends (Sym2.eq_iff.2 (by cases rev <;> simpa [fanStart, fanFinish, and_comm,
          or_comm] using hc))
    · exact wall false
  · have wall : ∀ b, EdgeShape (subdivisionVertex Γ Γ' parent rev) (subdivisionLabel Γ Γ')
        (subdivisionCell Γ Γ' (.inr (.inr (.inl (e, cond b 2 1)))), 0) := by
      intro b
      refine h.edgeShape_upright Γ (fun a => .inr (.inr a))
        (fun a b => .inr (.inr (.inl (a, cond b 2 1))))
        (hinj.ne (show (1 : Fin 4) ≠ 2 by decide)) (fun _ _ => rfl) (by simp) (fun a => ⟨rfl, rfl⟩)
        (fun a => ⟨rfl, rfl⟩) (fun _ => rfl) (fun _ => rfl) ?_ e b
      intro i p hi
      rcases i with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> try fin_cases x
      all_goals simp [rimTail, rimHead, hinj.eq_iff] at hi ⊢
    fin_cases j
    · refine h.edgeShape_pair (j := .inl (e, 2)) (by simp) rfl rfl rfl fun c hc => ?_
      rcases c with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> try fin_cases x
      all_goals simp [rimTail, rimHead, hinj.eq_iff] at hc ⊢
      all_goals
        exact Γ.eq_of_ends (Sym2.eq_iff.2 (by cases rev <;> simpa [fanStart, fanFinish, and_comm,
          or_comm] using hc))
    · exact wall false
    · exact wall true
  · refine h.edgeShape_pair (j := .inr (.inl (e, 2))) (by simp) rfl rfl (h.thickness_eq e)
      fun c hc => ?_
    rcases c with ⟨a, x⟩ | ⟨a, x⟩ | ⟨a, x⟩ | a <;> try fin_cases x
    all_goals simp [rimTail, rimHead, hinj.eq_iff] at hc ⊢
    all_goals
      exact Γ'.eq_of_ends (Sym2.eq_iff.2 (by cases rev <;> simpa [fanStart, fanFinish, and_comm,
        or_comm] using hc))

end IsSubdivision

end GlFoam
