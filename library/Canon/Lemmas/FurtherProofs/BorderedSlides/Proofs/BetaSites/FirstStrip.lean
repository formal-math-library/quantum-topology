/-
Tracked faces out of a strip with open ends.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Sided

/-!
# The first tracked faces

Beyond an end of a strip the second circle is pushed along the first one, across the next alpha
edge.  This cuts off a square, which the strip gets as a further face.  If the first circle meets a
marked face, then this is repeated until marked faces are beyond both ends, and the faces of the
strip are tracked.

## Main results

* `FurtherProofs.BorderedSlides.IsStrip.lengthen`: the longer strip.
* `FurtherProofs.BorderedSlides.IsStripClass.exists_tracking`: from strips to tracked faces.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice
open FurtherProofs.BorderedNice

namespace FurtherProofs.BorderedSlides

open Tracking (pokeSide)

attribute [local implicit_reducible] SquareMap.push LineMap.poke

section Strip

variable {M : SquareMap} {inside onI onJ : M.Dart → Prop} {u v x : M.Dart}

/-- Two edges on one side of a beta line are separated by one crossing. -/
theorem fA_mem_side_sB (x : M.Dart) : M.fA x ∈ M.side (M.sB x) :=
  Relation.ReflTransGen.tail (.single (.inl (M.sB_sB x).symm)) (.inr rfl)

/-- One edge of an unmarked face is pushed across another one. -/
theorem canPush_of_sameFace {t a : M.Dart} (hp : M.parity a = !M.parity t) (ht : ¬ M.marked t)
    (hs : M.SameFace t a) : M.CanPush t fun _ : Fin 1 => a where
  parity_eq _ := hp
  separated i j hij := absurd (Fin.ext (by omega)) hij
  not_marked := ht
  not_marked_near _ e := ht (hs.marked_iff.2 e)
  not_marked_far i := i.elim0

/-- The edge beyond an end of a strip is pushed across the next alpha edge. -/
theorem canPush_beyond (hm : ¬ M.marked x) :
    M.CanPush (M.sA x) fun _ : Fin 1 => M.sA (M.sB x) :=
  canPush_of_sameFace (by simp) (fun e => hm ((M.marked_sA x).1 e))
    (sameFace_sA_right.2 ((sameFace_sA x).symm.trans (sameFace_sB x)))

/-- The darts of a square. -/
theorem eq_of_sameFace_of_square (hu : M.sB (M.sA u) = M.sA (M.sB u)) {y : M.Dart}
    (hy : M.SameFace u y) : y = u ∨ y = M.sA u ∨ y = M.sB u ∨ y = M.sA (M.sB u) := by
  change y ∈ ({u, M.sA u, M.sB u, M.sA (M.sB u)} : Set M.Dart)
  refine hy.mem_of_closed ?_ (by simp)
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [by simp, by simp [hu], by simp, ⟨by simp, by rw [← hu]; simp⟩]

/-- A strip read from its other end. -/
theorem IsStrip.symm (hs : IsStrip M inside onI onJ u v) : IsStrip M inside onI onJ v u := by
  have : Std.Symm fun x y => y = M.sB x ∨ y = M.fA x :=
    ⟨fun a b => by rintro (rfl | rfl) <;> simp⟩
  have hu : u ∈ M.side v := Relation.ReflTransGen.stdSymm.symm _ _ hs.mem_side
  exact
    { hs with
      exists_side := fun x hx =>
        let ⟨y, hy, hxy⟩ := hs.exists_side x hx
        ⟨y, Relation.ReflTransGen.trans hu hy, hxy⟩
      beyond := fun x hx => by have := hs.beyond x hx; tauto
      inside_fst := hs.inside_snd
      onI_fst := hs.onI_snd
      onJ_fst := hs.onJ_snd
      mem_side := hu
      inside_snd := hs.inside_fst
      onI_snd := hs.onI_fst
      onJ_snd := hs.onJ_fst }

/-- **A strip gets a further face**: a square beyond one of its ends. -/
theorem IsStrip.extend (hs : IsStrip M inside onI onJ (M.fA x) v) (hm : ¬ M.marked x)
    (hx : M.sB (M.sA x) = M.sA (M.sB x)) :
    IsOpenStrip M (fun y => inside y ∨ M.SameFace x y) onI onJ (M.sB x) v := by
  have hI : onI x := (hs.onI_fA x).1 hs.onI_fst
  have hJ : onJ (M.sA x) := (hs.onJ_fA _).1 (M.sA_fA x ▸ hs.onJ_fst)
  have hside := fA_mem_side_sB x
  exact
    { hs with
      inside_sA := fun y => or_congr (hs.inside_sA y) sameFace_sA_right
      inside_sB := fun y => or_congr (hs.inside_sB y) sameFace_sB_right
      not_marked := fun y hy => hy.elim (hs.not_marked y) fun e => e.marked_iff.not.1 hm
      onI_or_onJ := by
        rintro y (hy | hy)
        · exact hs.onI_or_onJ y hy
        · rcases eq_of_sameFace_of_square hx hy with rfl | rfl | rfl | rfl
          exacts [.inl hI, .inr hJ, .inl ((hs.onI_sB x).2 hI), .inr (hx ▸ (hs.onJ_sB _).2 hJ)]
      exists_side := by
        rintro y (hy | hy)
        · obtain ⟨z, hz, hyz⟩ := hs.exists_side y hy
          exact ⟨z, hside.trans hz, hyz⟩
        · exact ⟨_, .refl, hy.symm.trans (sameFace_sB x)⟩
      beyond := by
        rintro y (hy | hy)
        · rcases hs.beyond y hy with e | rfl | rfl | e
          · exact .inl (.inl e)
          · exact .inl (.inr ((M.fA_fA x).symm ▸ .refl x))
          · exact .inl (.inr (by rw [M.sA_fA, M.fA_fA]; exact sameFace_sA x))
          · exact .inr (.inr (.inr e))
        · rcases eq_of_sameFace_of_square hx hy with rfl | rfl | rfl | rfl
          · exact .inl (.inl hs.inside_fst)
          · exact .inl (.inl (M.sA_fA x ▸ (hs.inside_sA _).2 hs.inside_fst))
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inl rfl))
      inside_fst := .inr (sameFace_sB x)
      onI_fst := (hs.onI_sB x).2 hI
      onJ_fst := hx ▸ (hs.onJ_sB _).2 hJ
      mem_side := hside.trans hs.mem_side
      inside_snd := .inl hs.inside_snd
      exists_core := ⟨M.fA x, .inl hs.inside_fst, .inr ((M.fA_fA x).symm ▸ .refl x), hs.onI_fst,
        hs.onJ_fst⟩ }

/-- **A strip gets longer** by a finger of the second circle along the first one. -/
theorem IsStrip.lengthen (hs : IsStrip M inside onI onJ (M.fA x) v) (hx : ¬ inside x)
    (hfar : ¬ inside (M.fA (M.sB x))) (h : M.CanPush (M.sA x) fun _ : Fin 1 => M.sA (M.sB x)) :
    IsOpenStrip (poked h) (fun y => pokeInside h inside y ∨ (poked h).SameFace (.inl x) y)
      (pokeSide h onI) (pokeSide h onJ) (.inl (M.sB x)) (.inl v) := by
  have hI : onI x := (hs.onI_fA x).1 hs.onI_fst
  have hJ : onJ (M.sA x) := (hs.onJ_fA _).1 (M.sA_fA x ▸ hs.onJ_fst)
  -- the finger is off the strip
  have hs' := hs.poke h (sameFace_sA_right.2 ((sameFace_sA x).symm.trans (sameFace_sB x)))
    (fun e => hx ((hs.inside_sA x).1 e))
    (fun e => (hs.onI_or_onJ _ e).elim (hs.not_onJ_fB _ hJ).1 (hs.not_onJ_fB _ hJ).2)
    (fun e => hfar ((hs.inside_sA _).1 (M.sA_fA _ ▸ e)))
  -- the new face is a square
  have h1 : (poked h).sA (.inl x) = .inl (M.sA x) := SquareMap.push_sA_inl h (by
    rintro ⟨⟨i, _ | _, _ | _⟩, he⟩ <;> obtain rfl := Fin.fin_one_eq_zero i
    · refine hs.not_onJ _ ((hs.onI_sB x).2 hI) ?_
      rw [← M.sA_sA (M.sB x), show M.sA (M.sB x) = x from he]
      exact hJ
    · have := congrArg M.parity he
      simp [alphaEnd] at this
    · exact M.sB_ne_self x ((M.sA_sA _).symm.trans he)
    · have he : M.fA (M.sB x) = x := (congrArg M.fA (M.sA_sA _).symm).trans he
      refine hx ((hs.inside_sB x).1 ?_)
      rw [← M.fA_fA (M.sB x), he]
      exact hs.inside_fst)
  have h2 : (poked h).sB (.inl x) = .inl (M.sB x) := push_sB_inl h (by
    rintro ⟨⟨_ | _, _ | _⟩, he⟩
    · exact hs.not_onJ x hI (he ▸ (hs.onJ_sB _).2 hJ)
    · exact (hs.not_onJ_fB _ ((hs.onJ_sB _).2 hJ)).1 ((congrArg onI he).mpr hI)
    · exact M.sA_ne_self x he
    · exact (hs.not_onJ_fB _ hJ).1 ((congrArg onI he).mpr hI))
  have h3 : (poked h).sB (.inl (M.sA x)) = .inr (0, true, false, false) :=
    push_sB_betaEnd h true false
  have h4 : (poked h).sA (.inl (M.sB x)) = .inr (0, true, false, false) := by
    have := push_sA_alphaEnd h 0 true false
    rwa [show alphaEnd (fun _ : Fin 1 => M.sA (M.sB x)) (0, true, false) = M.sB x from
      M.sA_sA _] at this
  have := IsStrip.extend (M := poked h) (x := .inl x) hs'
    (fun e => h.not_marked ((M.marked_sA x).2 e)) (by rw [h1, h2, h3, h4])
  rwa [h2] at this

/-- If the first circle meets a marked face, then the two ends of the strip do not run into each
other. -/
theorem IsStrip.not_inside_fA_sB (hs : IsStrip M inside onI onJ (M.fA x) v) (hx : ¬ inside x)
    (hm : ¬ M.marked x) (hy : ∃ y ∈ M.side (M.fA x), M.marked y) :
    ¬ inside (M.fA (M.sB x)) := fun e => by
  have hI : onI (M.fA (M.sB x)) :=
    (hs.onI_fA _).2 ((hs.onI_sB x).2 ((hs.onI_fA x).1 hs.onI_fst))
  have hv : M.fA v = M.sB x := by
    rcases hs.beyond _ e with e' | e' | e' | e' | e'
    · rw [M.fA_fA, hs.inside_sB] at e'
      exact absurd e' hx
    · exact absurd (M.fA_injective e') (M.sB_ne_self x)
    · exact absurd (e' ▸ hs.onJ_fst) (hs.not_onJ _ hI)
    · rw [← e', M.fA_fA]
    · exact absurd (e' ▸ hs.onJ_snd) (hs.not_onJ _ hI)
  have key : ∀ y ∈ M.side (M.fA x), onI y ∧ (inside y ∨ y = x ∨ y = M.sB x) := by
    intro y hy
    induction hy with
    | refl => exact ⟨hs.onI_fst, .inl hs.inside_fst⟩
    | @tail y z _ s ih =>
      rcases s with rfl | rfl
      · refine ⟨(hs.onI_sB y).2 ih.1, ?_⟩
        rcases ih.2 with h | rfl | rfl
        exacts [.inl ((hs.inside_sB y).2 h), .inr (.inr rfl), .inr (.inl (M.sB_sB x))]
      · refine ⟨(hs.onI_fA y).2 ih.1, ?_⟩
        rcases ih.2 with h | rfl | rfl
        · rcases hs.beyond y h with h | rfl | rfl | rfl | rfl
          exacts [.inl h, .inr (.inl (M.fA_fA x)), absurd hs.onJ_fst (hs.not_onJ _ ih.1),
            .inr (.inr hv), absurd hs.onJ_snd (hs.not_onJ _ ih.1)]
        exacts [.inl hs.inside_fst, .inl e]
  obtain ⟨y, hy, hmy⟩ := hy
  rcases (key y hy).2 with h | rfl | rfl
  exacts [hs.not_marked y h hmy, hm hmy, hm ((M.marked_sB x).1 hmy)]

end Strip

variable {P : ∀ L : LineMap, (L.toMap.Dart → Prop) → (L.toMap.Dart → Prop) →
  (L.toMap.Dart → Prop) → Prop}

/-- An end of a strip is closed if a face of the strip or a marked face is beyond it. -/
def IsClosedEnd (M : SquareMap) (inside : M.Dart → Prop) (u : M.Dart) : Prop :=
  inside (M.fA u) ∨ M.marked (M.fA u)

/-- Strips whose first circle meets a marked face are lengthened until an end is closed.  If the
other end is closed, then it stays so. -/
theorem IsStripClass.exists_isClosedEnd (hP : IsStripClass P) {L : LineMap}
    {inside onI onJ : L.toMap.Dart → Prop} {u v : L.toMap.Dart} (hL : P L inside onI onJ)
    (hs : IsOpenStrip L.toMap inside onI onJ u v) (hm : ∃ y ∈ L.toMap.side u, L.toMap.marked y) :
    ∃ (L' : LineMap) (inside' onI' onJ' : L'.toMap.Dart → Prop) (u' v' : L'.toMap.Dart),
      P L' inside' onI' onJ' ∧ IsOpenStrip L'.toMap inside' onI' onJ' u' v' ∧
        (∃ y ∈ L'.toMap.side u', L'.toMap.marked y) ∧ IsClosedEnd L'.toMap inside' u' ∧
        (IsClosedEnd L.toMap inside v → IsClosedEnd L'.toMap inside' v') := by
  induction hn : {z | onI z ∧ ¬ inside z}.ncard using Nat.strong_induction_on
    generalizing L inside onI onJ u v with
  | _ n ih =>
  by_cases hu : IsClosedEnd L.toMap inside u
  · exact ⟨L, inside, onI, onJ, u, v, hL, hs, hm, hu, id⟩
  obtain ⟨x, rfl⟩ : ∃ x, u = L.toMap.fA x := ⟨_, (L.toMap.fA_fA u).symm⟩
  simp only [IsClosedEnd, SquareMap.fA_fA, not_or] at hu
  have hI : onI x := (hs.onI_fA x).1 hs.onI_fst
  have hJ : onJ (L.toMap.sA x) := (hs.onJ_fA _).1 (L.toMap.sA_fA x ▸ hs.onJ_fst)
  have h := canPush_beyond hu.2
  have hfar := hs.not_inside_fA_sB hu.1 hu.2 hm
  obtain ⟨y, hy, hmy⟩ := hm
  have hlt : {z | pokeSide h onI z ∧
      ¬ (pokeInside h inside z ∨ (poked h).SameFace (.inl x) z)}.ncard < n := by
    have hx : x ∈ {z | onI z ∧ ¬ inside z} := ⟨hI, hu.1⟩
    refine lt_of_le_of_lt ?_ (hn ▸ Set.ncard_sdiff_singleton_lt_of_mem hx (Set.toFinite _))
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
      (Set.ncard_image_le (f := (Sum.inl : L.toMap.Dart → (poked h).Dart)) (Set.toFinite _))
    rintro (z | ⟨i, e, f, _ | _⟩) ⟨hz, hz'⟩
    · refine ⟨z, ⟨⟨hz, fun e => hz' (.inl e)⟩, fun e => hz' (.inr ?_)⟩, rfl⟩
      obtain rfl : z = x := e
      exact .refl _
    · exact absurd hJ (hs.not_onJ _ hz)
    · exact absurd hz (hs.not_onJ_fB _ hJ).1
  obtain ⟨L', inside', onI', onJ', u', v', h₁, h₂, h₃, h₄, h₅⟩ :=
    ih _ hlt (hP.lengthen hL hs.toIsStrip h hs.inside_fst hu.1 hfar hI hJ)
      (hs.lengthen hu.1 hfar h) ⟨.inl y, inl_mem_side h ((fA_mem_side_sB x).trans hy), hmy⟩ rfl
  exact ⟨L', inside', onI', onJ', u', v', h₁, h₂, h₃, h₄, fun hv => h₅ (hv.imp .inl id)⟩

/-- **Strips lead to tracked faces.** -/
theorem IsStripClass.exists_tracking (hP : IsStripClass P) {L : LineMap}
    {inside onI onJ : L.toMap.Dart → Prop} {u v : L.toMap.Dart} (hL : P L inside onI onJ)
    (hs : IsOpenStrip L.toMap inside onI onJ u v) :
    ∃ (L' : LineMap) (T : Tracking L'.toMap), P L' T.inside T.onI T.onJ := by
  obtain ⟨L₁, _, _, _, u₁, v₁, hL₁, hs₁, hm₁⟩ := hP.exists_marked hL hs
  obtain ⟨L₂, _, _, _, u₂, v₂, hL₂, hs₂, hm₂, hu₂, -⟩ := hP.exists_isClosedEnd hL₁ hs₁ hm₁
  have hs₂' : IsOpenStrip L₂.toMap _ _ _ v₂ u₂ := ⟨hs₂.toIsStrip.symm, hs₂.exists_core⟩
  obtain ⟨L₃, inside', onI', onJ', v₃, u₃, hL₃, hs₃, -, hv₃, hu₃⟩ := hP.exists_isClosedEnd hL₂ hs₂'
    (let ⟨y, hy, hmy⟩ := hm₂; ⟨y, Relation.ReflTransGen.trans hs₂'.mem_side hy, hmy⟩)
  let T : TrackedFaces L₃.toMap :=
    { hs₃ with
      onI := onI'
      onJ := onJ'
      inside := inside'
      beyond := fun x hx => by
        rcases hs₃.beyond x hx with e | rfl | rfl | rfl | rfl
        · exact .inl e
        · exact hv₃
        · exact L₃.toMap.sA_fA v₃ ▸ hv₃.imp (hs₃.inside_sA _).2 (L₃.toMap.marked_sA _).2
        · exact hu₃ hu₂
        · exact L₃.toMap.sA_fA u₃ ▸ (hu₃ hu₂).imp (hs₃.inside_sA _).2 (L₃.toMap.marked_sA _).2 }
  -- the unmarked face behind the first circle is inside the tip of a finger
  obtain ⟨x, hx, hx', hI, hJ⟩ := hs₃.exists_core
  have h := canPush_of_sameFace (L₃.toMap.parity_sA x) (hs₃.not_marked x hx) (sameFace_sA x)
  exact ⟨L₃.poke h, ⟨T.poke h (sameFace_sA x), .inr (0, false, true, false),
    (L₃.toMap.sA_fA x ▸ (hs₃.inside_sA _).2 hx' : inside' (L₃.toMap.fA (L₃.toMap.sA x))), hx, hI,
    (hs₃.onJ_fA _).2 hJ, id⟩, hP.poke hL₃ hs₃.toIsStrip h (sameFace_sA x)
      (hP.free hL₃ x (.inl hI)) fun _ => hx⟩

end FurtherProofs.BorderedSlides
