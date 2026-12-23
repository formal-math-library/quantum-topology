import Canon.Lemmas.FurtherTheory.SphereLinkValue.Beads
import Canon.Lemmas.FurtherTheory.SphereLinkValue.WordMoves

/-!
# Words of slabs with all strands cut open between the slabs

A word of slabs is put on top of a tangle slab by slab, after all strands have been cut open. The
result has no closed component, and its value does not change when a part of the word is replaced
by another one with the same class.

## Main definitions and results

* `FurtherTheory.feed`: the tangle of a word on top of another one.
* `FurtherTheory.SameValue`: two tangles without upper ends have a common value.
* `FurtherTheory.sameValue_feed_window`: a part of a word is replaced.
* `FurtherTheory.eq_of_cutCups_comp_eq`: the value at a closed tangle does not depend on the places
  at which it is cut.
-/

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous.WordCat

namespace FurtherTheory

/-- A word of slabs on top of a tangle, with all strands cut open before each slab. -/
noncomputable def feed : ∀ (W : List (Slab RibbonCat.sig)) {v w : List Bool}, IsPath v W w →
    Opened v → Opened w
  | [], _, _, h, S => ⟨S.1, cast (congrArg _ h) S.2⟩
  | s :: W, _, _, h, S =>
    feed W h.2 (push (FramedHom.stacking.slabClass s) (beadAll ⟨S.1, cast (congrArg _ h.1) S.2⟩))

theorem feed_append : ∀ {W W' : List (Slab RibbonCat.sig)} {u v w : List Bool} (h : IsPath u W v)
    (h' : IsPath v W' w) (S : Opened u), feed (W ++ W') (h.append h') S = feed W' h' (feed W h S)
  | [], _, _, _, _, rfl, _, _ => rfl
  | _ :: _, _, _, _, _, ⟨rfl, h⟩, h', _ => feed_append h h' _

theorem Closes.feed : ∀ (W : List (Slab RibbonCat.sig)) {v w : List Bool} (h : IsPath v W w)
    {S T : Opened v}, Closes S T → Closes (feed W h S) (feed W h T)
  | [], _, _, rfl, _, _, h => h
  | _ :: W, _, _, ⟨rfl, h'⟩, _, _, h => Closes.feed W h' (h.beadAll.push _)

theorem push_push {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w) (S : Opened u) :
    push g (push f S) = push (FramedHom.stacking.comp f g) S :=
  congrArg (Sigma.mk S.1) (FramedHom.stacking.comp_assoc S.2 f g)

/-- When all strands are joined again the class of the word is on top of the tangle. -/
theorem closes_feed : ∀ (W : List (Slab RibbonCat.sig)) {v w : List Bool} (h : IsPath v W w)
    (S : Opened v), Closes (feed W h S) (push (FramedHom.stacking.wordClass W h) S)
  | [], v, _, rfl, S => by
    have e : push (FramedHom.strands v) S = S :=
      congrArg (Sigma.mk S.1) (FramedHom.stacking.comp_strands S.2)
    exact (congrArg (Closes S) e).mpr (.refl S)
  | s :: W, _, _, ⟨rfl, h⟩, S => by
    refine ((((closes_beadAll S).push _).feed W h).trans (closes_feed W h _)).trans ?_
    rw [push_push]
    exact .refl _

/-- When the strands above the first slab are joined again the class of the word is on top of the
tangle with its strands cut open. -/
theorem closes_feed_cons {s : Slab RibbonCat.sig} {W : List (Slab RibbonCat.sig)} {v w : List Bool}
    (h : IsPath v (s :: W) w) (S : Opened v) :
    Closes (feed (s :: W) h S) (push (FramedHom.stacking.wordClass (s :: W) h) (beadAll S)) := by
  obtain ⟨rfl, h'⟩ := h
  refine (closes_feed W h' _).trans ?_
  rw [push_push]
  exact .refl _

/-- **No closed component arises** when all strands are cut open before each slab. -/
theorem noCircles_feed : ∀ (W : List (Slab RibbonCat.sig)) {v w : List Bool} (h : IsPath v W w)
    {S : Opened v}, S.2.NoCircles → (feed W h S).2.NoCircles
  | [], _, _, rfl, _, hS => hS
  | s :: W, _, _, ⟨rfl, h⟩, S, hS => noCircles_feed W h
      ((isDet_beadAll S).noCircles_comp ((closes_beadAll S).noCircles hS) (noCircles_slabClass s))

/-! ### Tangles with a common value -/

section SameValue

variable {Z : Type*} (N : ∀ m : ℕ, FramedHom (cutWord m) [] → Z)

/-- Two tangles without upper ends have a common value. -/
def SameValue (S T : Opened []) : Prop := ∃ z, IsValue N S.2 z ∧ IsValue N T.2 z

variable {N}

theorem SameValue.symm {S T : Opened []} (h : SameValue N S T) : SameValue N T S :=
  let ⟨z, h, h'⟩ := h
  ⟨z, h', h⟩

theorem Closes.sameValue {S T : Opened []} (h : Closes S T) (hT : T.2.NoCircles) :
    SameValue N S T :=
  let ⟨z, hz⟩ := exists_isValue N hT
  ⟨z, h.isValue hz, hz⟩

variable (N) in
/-- The function takes the same value at two pairs of one component. -/
def IsExchangeable : Prop :=
  ∀ {m i j : ℕ} (T : FramedHom (cutWord (m + 1)) []), i ≤ m → j ≤ m →
    IsCut (FramedHom.stacking.comp (closeAt i m) T) →
    IsCut (FramedHom.stacking.comp (closeAt j m) T) →
    N m (FramedHom.stacking.comp (closeAt i m) T) = N m (FramedHom.stacking.comp (closeAt j m) T)

theorem SameValue.trans (hN : IsExchangeable N) {S T R : Opened []} (h : SameValue N S T)
    (h' : SameValue N T R) : SameValue N S R := by
  obtain ⟨z, h₁, h₂⟩ := h
  obtain ⟨z', h₃, h₄⟩ := h'
  obtain rfl := IsValue.unique hN h₂ h₃
  exact ⟨z, h₁, h₄⟩

/-- **A part of a word is replaced** by another one with the same class, which has no closed
component: the value remains. -/
theorem sameValue_feed_window (hN : IsExchangeable N) {a b : List Bool}
    {W W' Q : List (Slab RibbonCat.sig)} (h : IsPath a W b) (h' : IsPath a W' b)
    (hQ : IsPath b Q []) (e : FramedHom.stacking.wordClass W h = FramedHom.stacking.wordClass W' h')
    (hc : (FramedHom.stacking.wordClass W h).NoCircles) {S : Opened a} (hS : S.2.NoCircles) :
    SameValue N (feed Q hQ (feed W h S)) (feed Q hQ (feed W' h' S)) := by
  have key : ∀ {W : List (Slab RibbonCat.sig)} (h : IsPath a W b),
      (FramedHom.stacking.wordClass W h).NoCircles → SameValue N (feed Q hQ (feed W h S))
        (feed Q hQ (push (FramedHom.stacking.wordClass W h) (beadAll S))) := by
    intro W h hc
    rcases W with _ | ⟨s, W⟩
    · obtain rfl : a = b := h
      have e : push (FramedHom.strands a) (beadAll S) = beadAll S :=
        congrArg (Sigma.mk (beadAll S).1) (FramedHom.stacking.comp_strands (beadAll S).2)
      refine SameValue.symm ?_
      refine Closes.sameValue (Closes.feed Q hQ ?_) (noCircles_feed Q hQ hS)
      exact (congrArg (Closes · S) e).mpr (closes_beadAll S)
    · exact Closes.sameValue (Closes.feed Q hQ (closes_feed_cons h S)) (noCircles_feed Q hQ
        ((isDet_beadAll S).noCircles_comp ((closes_beadAll S).noCircles hS) hc))
  refine (key h hc).trans hN ?_
  rw [e]
  exact (key h' (e ▸ hc)).symm

open Relation in
/-- Words with the same class have a common value. -/
theorem sameValue_feed_of_eqvGen (hN : IsExchangeable N)
    {f g : Word (.mk [] : RibbonCat.Diag) (.mk [])} (h : EqvGen WordMove f g) {S : Opened []}
    (hS : S.2.NoCircles) :
    SameValue N (feed f.slabs f.isPath S) (feed g.slabs g.isPath S) := by
  induction h with
  | rel f g h =>
    obtain ⟨p, u, u', q, h, hc⟩ := h
    have e : ∀ {A B : RibbonCat.Diag} (p : Word (.mk [] : RibbonCat.Diag) A) (u : Word A B)
        (q : Word B (.mk [])), feed (p.comp (u.comp q)).slabs (p.comp (u.comp q)).isPath S =
          feed q.slabs q.isPath (feed u.slabs u.isPath (feed p.slabs p.isPath S)) := by
      intro A B p u q
      exact (feed_append p.isPath (u.comp q).isPath S).trans (feed_append u.isPath q.isPath _)
    exact (congrArg₂ (SameValue N) (e p u q) (e p u' q)).mpr
      (sameValue_feed_window hN u.isPath u'.isPath q.isPath h hc (noCircles_feed _ _ hS))
  | refl f =>
    obtain ⟨z, hz⟩ := exists_isValue N (noCircles_feed f.slabs f.isPath hS)
    exact ⟨z, hz, hz⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans hN ih'

end SameValue

/-- The little arcs under all pairs are the arc under the first pair and those under the others. -/
theorem comp_closeAt_of_eq_cutCups {m : ℕ} {D : FramedHom (cutWord 0) (cutWord m)}
    (hD : D = cutCups m) : FramedHom.stacking.comp D (closeAt 0 m) = cutCups (m + 1) := by
  have e : cutCups (m + 1) = FramedHom.stacking.tensor (FramedHom.cup false) (cutCups m) :=
    Category.id_comp _
  refine Eq.trans ?_ ((FramedHom.stacking.tensor_comp (FramedHom.strands []) (FramedHom.cup false)
    D (FramedHom.strands _)).symm.trans (Eq.trans ?_ (hD ▸ e.symm)))
  · rw [FramedHom.stacking.strands_nil_tensor]
    rfl
  · rw [FramedHom.stacking.strands_comp, FramedHom.stacking.comp_strands]
    rfl

/-- All pairs are closed. -/
theorem closes_comp_of_eq_cutCups {v : List Bool} : ∀ {m : ℕ}
    {C : FramedHom (cutWord 0) (cutWord m)}, C = cutCups m → ∀ S : FramedHom (cutWord m) v,
      Closes ⟨m, S⟩ ⟨0, FramedHom.stacking.comp C S⟩
  | 0, C, hC, S => by
    obtain rfl : C = FramedHom.strands (cutWord 0) := hC
    rw [FramedHom.stacking.strands_comp]
    exact .refl _
  | m + 1, C, hC, S => by
    obtain ⟨D, hD⟩ : ∃ D : FramedHom (cutWord 0) (cutWord m), D = cutCups m := ⟨_, rfl⟩
    obtain rfl : C = FramedHom.stacking.comp D (closeAt 0 m) := by
      rw [hC]
      exact (comp_closeAt_of_eq_cutCups hD).symm
    rw [FramedHom.stacking.comp_assoc]
    exact .step (Nat.zero_le m) (closes_comp_of_eq_cutCups hD _)

/-- **The value of a function at a closed tangle does not depend on the places at which it is cut**,
when the function takes the same value at two pairs of one component. -/
theorem eq_of_cutCups_comp_eq {Z : Type*} {N : ∀ m : ℕ, FramedHom (cutWord m) [] → Z}
    (hN : IsExchangeable N) {n : ℕ} {f f' : FramedHom (cutWord n) []} (hf : IsCut f)
    (hf' : IsCut f') (h : FramedHom.stacking.comp (v := cutWord n) (cutCups n) f =
      FramedHom.stacking.comp (v := cutWord n) (cutCups n) f') : N n f = N n f' := by
  obtain ⟨C, hC, eC⟩ := FramedHom.stacking.exists_wordClass_eq (w := cutWord n) (cutCups n)
  obtain ⟨W, hW, eW⟩ := FramedHom.stacking.exists_wordClass_eq f
  obtain ⟨W', hW', eW'⟩ := FramedHom.stacking.exists_wordClass_eq f'
  let S₀ : Opened [] := ⟨0, FramedHom.strands []⟩
  have hS₀ : S₀.2.NoCircles := noCircles_strands []
  have key : ∀ {W : List (Slab RibbonCat.sig)} {f : FramedHom (cutWord n) []}
      (hW : IsPath (cutWord n) W []), FramedHom.stacking.wordClass W hW = f → IsCut f →
      SameValue N (feed (C ++ W) (hC.append hW) S₀) ⟨n, f⟩ := by
    intro W f hW eW hf
    have h₁ : Closes (feed C hC S₀) ⟨0, cutCups n⟩ := by
      have e : push (FramedHom.stacking.wordClass C hC) S₀ = ⟨0, cutCups n⟩ := by
        rw [eC]
        exact congrArg (Sigma.mk 0) (FramedHom.stacking.strands_comp (v := cutWord n) (cutCups n))
      exact e ▸ closes_feed C hC S₀
    have h₂ : Closes ⟨n, FramedHom.strands (cutWord n)⟩ (⟨0, cutCups n⟩ : Opened (cutWord n)) := by
      obtain ⟨D, hD⟩ : ∃ D : FramedHom (cutWord 0) (cutWord n), D = cutCups n := ⟨_, rfl⟩
      have := closes_comp_of_eq_cutCups hD (FramedHom.strands (cutWord n))
      rw [FramedHom.stacking.comp_strands] at this
      exact hD ▸ this
    have h₃ : Closes (feed W hW ⟨n, FramedHom.strands (cutWord n)⟩) ⟨n, f⟩ := by
      have e : push (FramedHom.stacking.wordClass W hW) ⟨n, FramedHom.strands (cutWord n)⟩ =
          ⟨n, f⟩ := by
        rw [eW]
        exact congrArg (Sigma.mk n) (FramedHom.stacking.strands_comp f)
      exact e ▸ closes_feed W hW _
    have h₄ := noCircles_feed W hW (S := ⟨0, cutCups n⟩) (noCircles_cutCups n)
    rw [feed_append]
    exact ((h₁.feed W hW).sameValue h₄).trans hN
      (((h₂.feed W hW).sameValue h₄).symm.trans hN (h₃.sameValue hf.1))
  have main := sameValue_feed_of_eqvGen hN (eqvGen_wordMove_of_wordClass_eq (hC.append hW)
    (hC.append hW') (by
      refine (FramedHom.stacking.model.path_append hC hW).trans (Eq.trans ?_
        (FramedHom.stacking.model.path_append hC hW').symm)
      exact (congrArg₂ FramedHom.stacking.comp eC eW).trans (h.trans
        (congrArg₂ FramedHom.stacking.comp eC eW').symm))) hS₀
  obtain ⟨z, hz, hz'⟩ := ((key hW eW hf).symm.trans hN main).trans hN (key hW' eW' hf')
  exact (IsValue.unique hN (.cut hf) hz).trans (IsValue.unique hN hz' (.cut hf'))

end FurtherTheory
