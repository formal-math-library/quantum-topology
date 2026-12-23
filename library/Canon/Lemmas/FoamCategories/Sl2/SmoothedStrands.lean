/-
The strands of a sliced link diagram and their leaders.
-/
import Canon.Lemmas.Diagram.SlicedEnds
import Canon.Lemmas.Diagram.SlicedDarts
import Canon.Lemmas.BorderedKnot.StateSum.Reach
import Canon.Lemmas.FoamCategories.Sl2.SlicedShift

/-!
# The strands of a sliced link diagram

Every strand of a sliced link diagram passes a maximum, it is not followed in both directions by
one walk, and a strand without crossings is that of one leader without crossings, followed in one
of the two directions.  So the arcs of every sliced link diagram pair the ends at its crossings.

## Main results

* `FoamCat.not_leads_cross`: no walk follows a strand in both directions.
* `FoamCat.edgeFun_pairing`: the arcs pair the ends at crossings.
* `FoamCat.exists_freeLeader`, `FoamCat.freeLeader_unique`: the leaders of the strands without
  crossings.
-/

namespace FoamCat

open Diagram Sliced Function
open BorderedKnot.StateSum (Reaches)

variable {w : List (List Elementary)} {g h z : ℕ × Bool × ℕ}

/-- The strand followed from `g` enters a piece at `h`. -/
def Leads (w : List (List Elementary)) (g h : ℕ × Bool × ℕ) : Prop :=
  ∃ k, (Sliced.next w)^[k] g = h

/-- Every end is on its own strand. -/
theorem Leads.refl (g : ℕ × Bool × ℕ) : Leads w g g := ⟨0, rfl⟩

/-- Following a strand further stays on it. -/
theorem Leads.trans (h₁ : Leads w g h) (h₂ : Leads w h z) : Leads w g z := by
  obtain ⟨k, rfl⟩ := h₁
  obtain ⟨l, rfl⟩ := h₂
  exact ⟨l + k, iterate_add_apply ..⟩

/-- A strand followed from an end passes only through ends. -/
theorem Leads.isEnd (hw : IsSliced w 0 0) (hg : IsEnd w g) (hl : Leads w g h) : IsEnd w h := by
  obtain ⟨k, rfl⟩ := hl
  exact hg.iterate_next hw k

/-- Strands close up. -/
theorem Leads.symm (hw : IsSliced w 0 0) (hg : IsEnd w g) (hl : Leads w g h) : Leads w h g := by
  obtain ⟨k, rfl⟩ := hl
  obtain ⟨p, hp, -, hper⟩ := hg.exists_period hw
  refine ⟨p * k - k, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hp), iterate_mul]
  exact iterate_fixed hper k

/-- Seen from the neighbouring rows a strand is followed backwards. -/
theorem Leads.cross (hw : IsSliced w 0 0) (hg : IsEnd w g) (hl : Leads w g h) :
    Leads w (Sliced.cross h) (Sliced.cross g) := by
  obtain ⟨k, rfl⟩ := hl
  refine ⟨k, ?_⟩
  rw [hg.iterate_next_cross_iterate_next hw k k le_rfl, Nat.sub_self, iterate_zero, id]

/-- The other end of a piece is on the strand followed backwards. -/
theorem leads_exit_cross (hw : IsSliced w 0 0) (hg : IsEnd w g) :
    Leads w (Sliced.exit w g) (Sliced.cross g) := by
  have h := Leads.cross hw hg ⟨1, rfl⟩
  rwa [iterate_one, show Sliced.cross (Sliced.next w g) = Sliced.exit w g from
    hg.exit.cross_cross hw] at h

/-- The strand of a piece joins two different ends. -/
theorem exit_ne_self (hg : IsEnd w g) : Sliced.exit w g ≠ g := by
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hg.exists_piece
  obtain ⟨j, side, a⟩ := g
  obtain rfl : a = simpleEnds s₁ side + loc := ha
  rw [exit_eq w j s₁ s₂ e hrow side loc hloc]
  cases e <;> cases side <;>
    simp [Elementary.ends, Elementary.through, Prod.ext_iff] at hloc ⊢ <;> omega

/-- **No walk follows a strand in both directions.** -/
theorem not_leads_cross (hw : IsSliced w 0 0) (hg : IsEnd w g) :
    ¬ Leads w g (Sliced.cross g) := by
  rintro ⟨k, hk⟩
  have key : ∀ i ≤ k, (Sliced.next w)^[i] g = Sliced.cross ((Sliced.next w)^[k - i] g) := by
    intro i hi
    have h := hg.iterate_next_cross_iterate_next hw k i hi
    rwa [hk, hg.cross_cross hw] at h
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · have h := key i (by omega)
    rw [show 2 * i - i = i by omega] at h
    have h₁ := congrArg (fun x => x.2.1) h
    revert h₁
    generalize (Sliced.next w)^[i] g = y
    obtain ⟨j, b, a⟩ := y
    cases b <;> simp [Sliced.cross]
  · have h := key i (by omega)
    rw [show 2 * i + 1 - i = i + 1 by omega, iterate_succ_apply'] at h
    refine exit_ne_self (hg.iterate_next hw i) ?_
    conv_rhs => rw [h]
    exact ((hg.iterate_next hw i).exit.cross_cross hw).symm

/-- A strand that leads to one meeting a crossing meets a crossing. -/
theorem Leads.meets (hl : Leads w g h) (hm : Reaches w h) : Reaches w g := by
  obtain ⟨k, rfl⟩ := hl
  obtain ⟨l, hl⟩ := hm
  exact ⟨l + k, by rwa [iterate_add_apply]⟩

/-- A strand that meets a crossing has a first one. -/
theorem exists_firstCross_of_reaches (hm : Reaches w g) : ∃ D, FirstCross w g D := by
  classical
  exact ⟨_, Nat.find hm, fun i hi => by simpa using Nat.find_min hm hi, Nat.find_spec hm, rfl⟩

/-- A strand with a first crossing meets a crossing. -/
theorem meets_of_firstCross {D : ℕ × Bool × ℕ} (h : FirstCross w g D) : Reaches w g := by
  obtain ⟨k, -, hk, -⟩ := h
  exact ⟨k, hk⟩

/-- A strand meets a crossing in both directions. -/
theorem reaches_of_cross (hw : IsSliced w 0 0) (hg : IsEnd w g)
    (hm : Reaches w (Sliced.cross g)) : Reaches w g := by
  obtain ⟨D, hD⟩ := (exists_firstCross_of_reaches hm)
  exact meets_of_firstCross ((hD.reverse hw hg _).1
    (firstCross_walk hw (hD.isEnd hw (hg.cross hw)) hD.isCrossEnd_eq))

/-- The arc from a dart. -/
theorem firstCross_edgeFun (hw : IsSliced w 0 0)
    (d : Fin ((dartEnds w).length / 4) × ZMod 4) :
    FirstCross w (Sliced.cross (dartEnd w d)) (dartEnd w (edgeFun w d)) := by
  obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
  rw [dartEnd_edgeFun hw]
  exact firstCross_walk hw hD hDc

/-- **The arcs of a sliced link diagram pair the ends at crossings.** -/
theorem edgeFun_pairing (hw : IsSliced w 0 0) :
    (∀ d, edgeFun w (edgeFun w d) = d) ∧ ∀ d, edgeFun w d ≠ d := by
  refine ⟨fun d => dartEnd_injective ?_, fun d h => ?_⟩ <;>
    obtain ⟨hD, hDc⟩ := mem_dartEnds_iff.mp (dartEnd_mem d)
  · exact ((firstCross_edgeFun hw d).reverse hw hD _).1 (firstCross_edgeFun hw (edgeFun w d))
      |>.unique (firstCross_self hDc)
  · obtain ⟨k, -, -, hk⟩ := firstCross_edgeFun hw d
    rw [h] at hk
    exact not_leads_cross hw hD (Leads.symm hw (hD.cross hw) ⟨k, hk⟩)

/-- The left end of a maximum and the other end of it. -/
theorem exit_of_isMaxEnd (hg : IsEnd w g) (hmax : isMaxEnd w g = true) :
    Sliced.exit w g = (g.1, false, g.2.2 + 1) := by
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hg.exists_piece
  obtain ⟨j, side, a⟩ := g
  obtain rfl : a = simpleEnds s₁ side + loc := ha
  rw [isMaxEnd, pieceAt_eq w j s₁ s₂ e hrow side loc hloc] at hmax
  rw [exit_eq w j s₁ s₂ e hrow side loc hloc]
  split at hmax
  · next h =>
    obtain ⟨-, rfl, rfl⟩ := by simpa using h
    cases side <;> simp [Elementary.ends, Elementary.through] at hloc ⊢
  · simp at hmax

/-- **Every strand passes a maximum**, in one of the two directions: at its highest point. -/
theorem exists_maxEnd_leads (hw : IsSliced w 0 0) (hg : IsEnd w g) :
    ∃ l, IsEnd w l ∧ isMaxEnd w l = true ∧ (Leads w g l ∨ Leads w g (Sliced.exit w l)) := by
  classical
  have hex : ∃ j, ∃ z, Leads w g z ∧ z.1 = j := ⟨_, g, .refl g, rfl⟩
  obtain ⟨z, hz, hzj⟩ := Nat.find_spec hex
  have hmin : ∀ y, Leads w g y → z.1 ≤ y.1 := fun y hy =>
    hzj ▸ Nat.find_min' hex ⟨y, hy, rfl⟩
  have hze := hz.isEnd hw hg
  have hout : (Sliced.exit w z).2.1 = false := by
    by_contra hs
    rw [Bool.not_eq_false] at hs
    have h₁ := hmin (Sliced.next w z) (hz.trans ⟨1, rfl⟩)
    have ho := hze.exit.isOuter hw
    simp only [isOuter, hs, if_true, decide_eq_false_iff_not] at ho
    simp only [Sliced.next, Sliced.cross, hs, if_true] at h₁
    have : (Sliced.exit w z).1 = z.1 := rfl
    omega
  have hin : z.2.1 = false := by
    by_contra hs
    rw [Bool.not_eq_false] at hs
    obtain ⟨p, hp, -, hper⟩ := hze.exists_period hw
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [iterate_succ_apply'] at hper
    have h₁ := hmin _ (hz.trans ⟨q, rfl⟩)
    have h₂ : ((Sliced.next w)^[q] z).1 =
        (Sliced.exit w ((Sliced.next w)^[q] z)).1 := rfl
    rw [h₂] at h₁
    have hy : Sliced.cross (Sliced.exit w ((Sliced.next w)^[q] z)) = z := hper
    revert h₁ hy
    generalize Sliced.exit w ((Sliced.next w)^[q] z) = y
    obtain ⟨j, b, a⟩ := y
    rintro h₁ rfl
    cases b <;> simp [Sliced.cross] at h₁ hs
  obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hze.exists_piece
  obtain ⟨j, side, a⟩ := z
  obtain rfl : side = false := hin
  obtain rfl : a = simpleEnds s₁ false + loc := ha
  rw [exit_eq w j s₁ s₂ e hrow false loc hloc] at hout
  obtain rfl : e = .max := by
    cases e <;> simp [Elementary.ends, Elementary.through] at hout hloc ⊢
  have hl : IsEnd w (j, false, simpleEnds s₁ false + 0) :=
    isEnd_of_piece hrow false (Nat.succ_pos 1)
  have hmax : isMaxEnd w (j, false, simpleEnds s₁ false + 0) = true := by
    rw [isMaxEnd, pieceAt_eq w j s₁ s₂ _ hrow false 0 (Nat.succ_pos 1)]
    rfl
  refine ⟨_, hl, hmax, ?_⟩
  rcases (show loc = 0 ∨ loc = 1 by simp [Elementary.ends] at hloc; omega) with rfl | rfl
  · exact Or.inl hz
  · refine Or.inr ?_
    rwa [exit_of_isMaxEnd hl hmax]

/-- What `leadersAux` finds. -/
theorem leadersAux_spec : ∀ (gs acc : List (ℕ × Bool × ℕ)),
    acc.Pairwise (fun g' g => onOrbit w g' g = false) →
      (leadersAux w gs acc).Pairwise (fun g' g => onOrbit w g' g = false) ∧
      acc ⊆ leadersAux w gs acc ∧ leadersAux w gs acc ⊆ acc ++ gs ∧
      ∀ g ∈ gs, onOrbit w g g = true → ∃ g' ∈ leadersAux w gs acc, onOrbit w g' g = true
  | [], acc, h => ⟨h, fun _ h => h, by simp [leadersAux], by simp⟩
  | x :: gs, acc, h => by
    rw [leadersAux]
    by_cases hx : (acc.any fun g' => onOrbit w g' x) = true
    · rw [if_pos hx]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := leadersAux_spec gs acc h
      refine ⟨h₁, h₂, fun y hy => ?_, fun y hy hy' => ?_⟩
      · have := h₃ hy
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
      · rcases List.mem_cons.1 hy with rfl | hy
        · obtain ⟨g', hg', he⟩ := List.any_eq_true.1 hx
          exact ⟨g', h₂ hg', he⟩
        · exact h₄ y hy hy'
    · rw [if_neg hx]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := leadersAux_spec gs (acc ++ [x])
        (List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, fun a ha b hb => by
          obtain rfl := List.mem_singleton.1 hb
          by_contra hne
          exact hx (List.any_eq_true.2 ⟨a, ha, by simpa using hne⟩)⟩)
      refine ⟨h₁, fun y hy => h₂ (List.mem_append_left _ hy), fun y hy => ?_, fun y hy hy' => ?_⟩
      · have := h₃ hy
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        tauto
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨y, h₂ (by simp), hy'⟩
        · exact h₄ y hy hy'

/-- A walk lists the ends to which the strand leads. -/
theorem mem_orbit_iff_leads (hw : IsSliced w 0 0) (hg : IsEnd w g) :
    h ∈ orbit w g ↔ Leads w g h := by
  constructor
  · intro hh
    obtain ⟨m, horb, -⟩ := exists_orbit_eq_iterate hw hg
    rw [horb] at hh
    obtain ⟨i, -, rfl⟩ := List.mem_iterate.1 hh
    exact ⟨i, rfl⟩
  · intro hl
    obtain ⟨k, hk⟩ := hl.symm hw hg
    exact mem_orbit_of_iterate hw (hl.isEnd hw hg) hk

/-- The leaders without crossings. -/
theorem mem_freeLeaders (hw : IsSliced w 0 0) (hg : g ∈ freeLeaders w) :
    IsEnd w g ∧ isMaxEnd w g = true ∧ ¬ Reaches w g := by
  obtain ⟨hg, hfree⟩ := List.mem_filter.1 hg
  have h := (leadersAux_spec _ [] List.Pairwise.nil).2.2.1 hg
  rw [List.nil_append, List.mem_filter, mem_allEnds_iff_isEnd] at h
  refine ⟨h.1, h.2, fun ⟨k, hk⟩ => ?_⟩
  rw [List.all_eq_true] at hfree
  simpa [hk] using hfree _ ((mem_orbit_iff_leads hw h.1).2 ⟨k, rfl⟩)

/-- One end of a strand, in the direction `e`. -/
def dirEnd (e : Bool) (g : ℕ × Bool × ℕ) : ℕ × Bool × ℕ := if e then Sliced.cross g else g

/-- **Every strand without crossings is that of a leader without crossings**, in one of the two
directions. -/
theorem exists_freeLeader (hw : IsSliced w 0 0) (hg : IsEnd w g) (hfree : ¬ Reaches w g) :
    ∃ (i : Fin (freeLeaders w).length) (e : Bool), Leads w (freeLeaders w)[i.1] (dirEnd e g) := by
  obtain ⟨l, hl, hlmax, hgl⟩ := exists_maxEnd_leads hw hg
  have hmem : l ∈ (allEnds w).filter (isMaxEnd w) :=
    List.mem_filter.2 ⟨mem_allEnds_iff_isEnd.2 hl, hlmax⟩
  obtain ⟨h₁, -, h₃, h₄⟩ :=
    leadersAux_spec (w := w) ((allEnds w).filter (isMaxEnd w)) [] List.Pairwise.nil
  obtain ⟨l', hl', hon⟩ := h₄ l hmem (by
    rw [onOrbit, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (hl.orbit_closed hw).2.2.2.2)
  have hl'e : IsEnd w l' := by
    have := h₃ hl'
    rw [List.nil_append] at this
    exact mem_allEnds_iff_isEnd.1 (List.mem_of_mem_filter this)
  have hback : ∀ y, Leads w g y → Leads w l' (Sliced.exit w y) → Leads w l' (dirEnd true g) :=
    fun y hy hy' => hy'.trans ((leads_exit_cross hw (hy.isEnd hw hg)).trans (hy.cross hw hg))
  have hdir : ∃ e, Leads w l' (dirEnd e g) := by
    simp only [onOrbit, Bool.or_eq_true, decide_eq_true_eq, mem_orbit_iff_leads hw hl'e,
      ← exit_of_isMaxEnd hl hlmax] at hon
    rcases hgl with hgl | hgl <;> rcases hon with hon | hon
    · exact ⟨false, hon.trans (hgl.symm hw hg)⟩
    · exact ⟨true, hback l hgl hon⟩
    · exact ⟨true, hback _ hgl (by rwa [hl.exit_exit])⟩
    · exact ⟨false, hon.trans (hgl.symm hw hg)⟩
  obtain ⟨e, he⟩ := hdir
  have hfree' : l' ∈ freeLeaders w := by
    refine List.mem_filter.2 ⟨hl', List.all_eq_true.2 fun x hx => ?_⟩
    by_contra hc
    have hm : Reaches w (dirEnd e g) := (he.symm hw hl'e).meets
      (((mem_orbit_iff_leads hw hl'e).1 hx).meets ⟨0, by simpa using hc⟩)
    cases e
    · exact hfree hm
    · exact hfree (reaches_of_cross hw hg hm)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfree'
  exact ⟨⟨i, hi⟩, e, he⟩

/-- **The leader and the direction are unique.** -/
theorem freeLeader_unique (hw : IsSliced w 0 0) (hg : IsEnd w g)
    {i i' : Fin (freeLeaders w).length} {e e' : Bool}
    (hi : Leads w (freeLeaders w)[i.1] (dirEnd e g))
    (hi' : Leads w (freeLeaders w)[i'.1] (dirEnd e' g)) : i = i' ∧ e = e' := by
  have hend : ∀ j : Fin (freeLeaders w).length, IsEnd w (freeLeaders w)[j.1] ∧
      isMaxEnd w (freeLeaders w)[j.1] = true := fun j =>
    ⟨(mem_freeLeaders hw (List.getElem_mem j.2)).1, (mem_freeLeaders hw (List.getElem_mem j.2)).2.1⟩
  have hlt : ∀ j j' : Fin (freeLeaders w).length, j.1 < j'.1 →
      ¬ Leads w (freeLeaders w)[j.1] (freeLeaders w)[j'.1] ∧
        ¬ Leads w (freeLeaders w)[j.1] (Sliced.exit w (freeLeaders w)[j'.1]) := by
    intro j j' hjj
    have h := List.pairwise_iff_getElem.1 (List.Pairwise.filter
      (fun g => (orbit w g).all fun x => !isCrossEnd w x)
      (leadersAux_spec ((allEnds w).filter (isMaxEnd w)) [] List.Pairwise.nil).1)
      j.1 j'.1 j.2 j'.2 hjj
    simp only [onOrbit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    rw [exit_of_isMaxEnd (hend j').1 (hend j').2]
    exact ⟨fun hh => h.1 ((mem_orbit_iff_leads hw (hend j).1).2 hh),
      fun hh => h.2 ((mem_orbit_iff_leads hw (hend j).1).2 hh)⟩
  have hcross : ∀ j j' : Fin (freeLeaders w).length,
      Leads w (freeLeaders w)[j.1] (Sliced.cross (freeLeaders w)[j'.1]) →
      Leads w (freeLeaders w)[j.1] (Sliced.exit w (freeLeaders w)[j'.1]) := fun j j' hh =>
    hh.trans ((leads_exit_cross hw (hend j').1).symm hw (hend j').1.exit)
  by_cases hee : e = e'
  · subst hee
    have hh := hi.trans (hi'.symm hw (hend i').1)
    have hh' := hi'.trans (hi.symm hw (hend i).1)
    rcases lt_trichotomy i.1 i'.1 with h | h | h
    · exact absurd hh (hlt i i' h).1
    · exact ⟨Fin.ext h, rfl⟩
    · exact absurd hh' (hlt i' i h).1
  · have hdir : Sliced.cross (dirEnd e' g) = dirEnd e g := by
      cases e <;> cases e' <;> simp_all [dirEnd, hg.cross_cross hw]
    have hflip : ∀ {a b : ℕ × Bool × ℕ}, IsEnd w a → Leads w a b →
        Leads w (Sliced.cross b) (Sliced.cross a) := fun ha hab => hab.cross hw ha
    have hh : Leads w (freeLeaders w)[i.1] (Sliced.cross (freeLeaders w)[i'.1]) := by
      refine hi.trans ?_
      rw [← hdir]
      exact hflip (hend i').1 hi'
    rcases lt_trichotomy i.1 i'.1 with h | h | h
    · exact absurd (hcross i i' hh) (hlt i i' h).2
    · obtain rfl : i = i' := Fin.ext h
      exact absurd hh (not_leads_cross hw (hend i).1)
    · have hh' := hflip (hend i).1 hh
      rw [(hend i').1.cross_cross hw] at hh'
      exact absurd (hcross i' i hh') (hlt i' i h).2

end FoamCat
