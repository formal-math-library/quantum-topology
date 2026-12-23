/-
The word of a planar tangle of nested minima, and the undotted tangle that draws it.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.PassedRight
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Lemmas.Tangle.Parenthesized
import Canon.Lemmas.Tangle.WordExamples

/-!
# Nested minima

Let a planar tangle have all its ends on the top face, and let its arcs go down on the left of a
vertical line, up on its right, and have a minimum on it.  Then the arcs are nested, and the tangle
is drawn by nested minima.

## Main definitions

* `FurtherNotions.KirbyErase.IsNested`: such tangles.

## Main results

* `FurtherNotions.KirbyErase.IsNested.isMorseWord`: the word of such a tangle.
* `FurtherNotions.KirbyErase.IsNested.draws_minima`: the undotted tangle that draws it.
-/

open Set TangleB CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open TangleB.RibbonCat (ofList ofWord)

noncomputable section

namespace FurtherNotions.KirbyErase

variable {a : ℕ}

/-- The minimum inside `j` others, all passed from left to right. -/
def nestedSlab (j : ℕ) : Slab RibbonCat.sig :=
  ⟨.replicate j true, .cup true, .replicate j false⟩

/-- Nested minima, from the outermost one to the innermost one. -/
def nestedSlabs (n : ℕ) : List (Slab RibbonCat.sig) :=
  (List.range n).map nestedSlab

/-- The ends of nested minima. -/
def nestedEnds (n : ℕ) : List Bool :=
  .replicate n true ++ .replicate n false

/-- The word at the top of a slab with one new minimum has one more pair of ends. -/
theorem tgt_nestedSlab (j : ℕ) : (nestedSlab j).tgt = nestedEnds (j + 1) := by
  have e : (nestedSlab j).tgt = .replicate j true ++ ([true, false] ++ .replicate j false) := rfl
  rw [e, nestedEnds, List.replicate_succ', List.replicate_succ]
  simp

/-- A word of minima inside each other is determined by its first letters. -/
theorem eq_map_nestedSlab : ∀ (W : List (Slab RibbonCat.sig)) {k : ℕ} {w : List Bool},
    IsPath (nestedEnds k) W w →
    (∀ s ∈ W, ∃ l r, s = ⟨l, .cup true, r⟩ ∧ (∀ b ∈ l, b = true) ∧ ∀ b ∈ r, b = false) →
    W = (List.range' k W.length).map nestedSlab ∧ w = nestedEnds (k + W.length)
  | [], k, w, h, _ => ⟨rfl, (show nestedEnds k = w from h).symm⟩
  | s :: W, k, w, h, hW => by
    obtain ⟨l, r, rfl, hl, hr⟩ := hW s List.mem_cons_self
    obtain ⟨h, h'⟩ := h
    have e : nestedEnds k = l ++ r := h
    rw [List.eq_replicate_of_mem hl, List.eq_replicate_of_mem hr, nestedEnds] at e
    have e1 : l.length = k := by
      have := congrArg (List.count true) e
      simpa [List.count_replicate] using this.symm
    have e2 : r.length = k := by
      have := congrArg (List.count false) e
      simpa [List.count_replicate] using this.symm
    have es : (⟨l, .cup true, r⟩ : Slab RibbonCat.sig) = nestedSlab k := by
      rw [nestedSlab, ← e1]
      conv_lhs => rw [List.eq_replicate_of_mem hl, List.eq_replicate_of_mem hr, e2, ← e1]
    rw [es] at h' ⊢
    rw [tgt_nestedSlab] at h'
    obtain ⟨h1, h2⟩ := eq_map_nestedSlab W h' fun s hs => hW s (List.mem_cons_of_mem _ hs)
    refine ⟨?_, by rw [h2, List.length_cons]; congr 1; omega⟩
    rw [List.length_cons, List.range'_succ, List.map_cons, ← h1]

/-- A planar tangle whose arcs go down on the left of the line over `x₀`, up on its right, and
have a minimum on it. -/
structure IsNested (x₀ : ℝ) (T : TangleB a 0) : Prop where
  hasVerticalEnds : T.HasVerticalEnds
  planar : ∀ j ∈ T.jets, j.1.2.1 = 0
  left : ∀ j ∈ T.jets, j.1.1 < x₀ → j.2.2.2 < 0
  right : ∀ j ∈ T.jets, x₀ < j.1.1 → 0 < j.2.2.2
  middle : ∀ j ∈ T.jets, j.1.1 = x₀ → 0 < j.2.1 ∧ j.2.2.2 = 0
  minimum : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).1 = x₀ →
    0 < iteratedDeriv 2 (fun τ => (T.arc i τ).2.2) t
  bottom : ∀ p ∈ T.carrier, p.2.2 ≠ 0

variable {x₀ : ℝ} {T : TangleB a 0}

/-- The word at the bottom of a nested tangle is empty. -/
theorem IsNested.botWord_eq (h : IsNested x₀ T) : T.botWord = nestedEnds 0 := by
  have e : {p | p ∈ T.carrier ∧ p.2.2 = 0} = ∅ :=
    eq_empty_of_forall_notMem fun p hp => h.bottom p hp.1 hp.2
  exact List.eq_nil_of_length_eq_zero (by rw [← T.ncard_carrier_bot, e, ncard_empty])

/-- **The word of a tangle of nested minima.** -/
theorem IsNested.isMorseWord (h : IsNested x₀ T) : T.IsMorseWord (nestedSlabs a) := by
  have halone : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1 :=
    fun j hj j' hj' e => eq_of_proj_eq_of_depth_eq e ((h.planar j' hj').trans (h.planar j hj).symm)
  have hne : ∀ j ∈ T.jets, j.1.1 ≠ x₀ → j.2.2.2 ≠ 0 := fun j hj hx =>
    (lt_or_gt_of_ne hx).elim (fun hx => (h.left j hj hx).ne) fun hx => (h.right j hj hx).ne'
  have hends : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0 := by
    intro i
    obtain ⟨ε, hε, he⟩ := h.hasVerticalEnds i
    have h0 := he 0 (Or.inl ⟨le_rfl, hε.le⟩)
    have h1 := he 1 (Or.inr ⟨by linarith, le_rfl⟩)
    exact ⟨fun hz => T.arc_deriv_ne_zero i 0 (left_mem_Icc.2 zero_le_one)
        (Prod.ext h0.1 (Prod.ext h0.2 hz)),
      fun hz => T.arc_deriv_ne_zero i 1 (right_mem_Icc.2 zero_le_one)
        (Prod.ext h1.1 (Prod.ext h1.2 hz))⟩
  obtain ⟨l, hl⟩ := T.exists_isLevelWord_of_face hends (Or.inl rfl)
  obtain ⟨l', hl'⟩ := T.exists_isLevelWord_of_face hends (Or.inr rfl)
  have hjet : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t, deriv (T.arc i) t) ∈ T.jets :=
    fun i t ht => Or.inl ⟨i, t, ht, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, T.IsMorseWord W := exists_isWordIn T.height_pos.le le_rfl le_rfl hl hl'
      fun z _ => by
    refine T.exists_isLevelWord_or_isLayerAt (x := x₀) (T.finite_jets_height_eq_of_nondegenerate
      fun κ t ht hz h0 => ?_) (fun j hj _ hx => ⟨hne j hj hx, halone j hj⟩) ?_
    · obtain i | k := κ
      · refine (h.minimum i t ht ?_).ne'
        by_contra hx
        exact hne _ (hjet i t ht) hx h0
      · exact k.elim0
    · rintro j (⟨i, t, ht, rfl⟩ | ⟨k, -⟩) hq _
      · have hx : (T.arc i t).1 = x₀ := congrArg Prod.fst hq
        have hm := h.middle _ (hjet i t ht) hx
        refine ⟨.cup true, Sum.inl i, t, ht, hq, hm.2, ?_, hm.1.ne', ⟨fun _ => hm.1, fun _ => rfl⟩,
          fun j' hj' hq' => halone _ (hjet i t ht) j' hj' (hq'.trans hq.symm)⟩
        exact h.minimum i t ht hx
      · exact k.elim0
  have hmem : ∀ s ∈ W, ∃ l r, s = ⟨l, .cup true, r⟩ ∧ (∀ b ∈ l, b = true) ∧
      ∀ b ∈ r, b = false := by
    obtain ⟨zs, ws, -, -, hitem, hflat, -⟩ := id hW
    intro s hs
    obtain ⟨w, hw, hsw⟩ := List.mem_flatten.1 (hflat ▸ hs)
    obtain ⟨z, -, hi⟩ := exists_of_forall₂_of_mem hitem.flip hw
    obtain ⟨s', ⟨-, x, -, -, hnode, ⟨js, hjs, -, -, hL⟩, ⟨js', hjs', -, -, hR⟩⟩, rfl⟩ :=
      isItemAt_nil_iff.1 hi
    obtain rfl := List.mem_singleton.1 hsw
    obtain ⟨L, g, R⟩ := s
    have hturn : ∀ top r, T.IsTurn (x, z) top r → x = x₀ ∧ top = false ∧ r = true := by
      rintro top r ⟨i | k, t, ht, hq, h0, h2, -, hr, -⟩
      · have hx : (T.arc i t).1 = x₀ := by
          by_contra hx
          exact hne _ (hjet i t ht) hx h0
        refine ⟨(congrArg Prod.fst hq).symm.trans hx, ?_, hr.2 (h.middle _ (hjet i t ht) hx).1⟩
        cases top
        · rfl
        · exact absurd h2 (h.minimum i t ht hx).not_gt
      · exact k.elim0
    obtain ⟨hx, rfl⟩ : x = x₀ ∧ g = .cup true := by
      obtain g | r | r := g
      · obtain ⟨j, hj, j', hj', -, -, hd, -⟩ := hnode
        exact absurd ((h.planar j hj).trans (h.planar j' hj').symm) hd
      · obtain ⟨hx, -, rfl⟩ := hturn _ _ hnode
        exact ⟨hx, rfl⟩
      · exact absurd (hturn _ _ hnode).2.1 (by simp)
    refine ⟨L, R, rfl, fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ((show L = _ from hL) ▸ hb)
      obtain ⟨hj, -, -, hj'⟩ := (hjs j).1 hj
      exact decide_eq_true (h.left j hj (hx ▸ hj'))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ((show R = _ from hR) ▸ hb)
      obtain ⟨hj, -, hj', -⟩ := (hjs' j).1 hj
      exact decide_eq_false (h.right j hj (hx ▸ hj')).not_gt
  obtain ⟨h1, h2⟩ := eq_map_nestedSlab W (h.botWord_eq ▸ hW.isPath) hmem
  have h3 := T.length_topWord_add_length_botWord
  rw [h2, h.botWord_eq, nestedEnds] at h3
  have h4 : W.length = a := by
    simp [nestedEnds] at h3
    omega
  rw [h4] at h1
  rwa [nestedSlabs, List.range_eq_range', ← h1]

/-- Equal rows of ends may be exchanged above an undotted tangle. -/
theorem drawsClass_comp_eqToHom {A B B' : Undotted} {T : A ⟶ B} {v w : FT} {F : v ⟶ w}
    (e : B = B') : DrawsClass (T ≫ eqToHom e) F ↔ DrawsClass T F := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

/-- Nested minima are drawn by their word. -/
theorem drawsClass_minima : ∀ n : ℕ, ∃ hp : IsPath (nestedEnds 0) (nestedSlabs n) (nestedEnds n),
    DrawsClass (minima n) (FT.classFunctor.map (ofWord (nestedSlabs n) hp))
  | 0 => ⟨rfl, (FT.classFunctor.map_id (ofList [])).symm ▸ DrawsClass.id []⟩
  | n + 1 => by
    obtain ⟨hp, h⟩ := drawsClass_minima n
    have e : nestedSlabs n ++ [nestedSlab n] = nestedSlabs (n + 1) := by
      rw [nestedSlabs, nestedSlabs, List.range_succ, List.map_append]
      rfl
    have hs : IsPath (nestedEnds n) [nestedSlab n] (nestedEnds (n + 1)) :=
      ⟨rfl, tgt_nestedSlab n⟩
    have h' : DrawsClass ((bundle n ◁ cupOne) ▷ bundle n ≫
        eqToHom (congrArg PROB.Presented.mk (show n + 2 + n = n + 1 + (n + 1) by omega)))
        (FT.classFunctor.map (ofWord [nestedSlab n] hs)) := by
      have h := ((FT.classFunctor_map_cup true).symm ▸ DrawsClass.cup true :
        DrawsClass cupOne (FT.classFunctor.map
          (RibbonCat.proj.map (genHom (Gen.cup true))))).slab (.replicate n true)
            (.replicate n false) ⟨rfl, rfl⟩
      rw [List.length_replicate, List.length_replicate] at h
      rw [drawsClass_comp_eqToHom, whisker_assoc, PROB.Presented.associator_eq,
        PROB.Presented.associator_eq, eqToIso.hom, eqToIso.inv, drawsClass_eqToHom_comp,
        drawsClass_comp_eqToHom]
      exact h.ofWord_congr rfl rfl (tgt_nestedSlab n)
    refine ⟨e ▸ hp.append hs, ?_⟩
    exact DrawsClass.ofWord_congr ((congrArg (DrawsClass _) (FT.classFunctor.map_comp
      (ofWord (nestedSlabs n) hp) (ofWord [nestedSlab n] hs))).mpr (h.comp h')) e rfl rfl

/-- **Nested minima draw every planar tangle of nested minima.** -/
theorem IsNested.draws_minima {S : FramedTangleB a 0} (h : IsNested x₀ S.toTangleB)
    (hS : S.IsBlackboard) : Draws (minima a) S := by
  obtain ⟨hp, hd⟩ := drawsClass_minima a
  have hc := FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ S hS h.hasVerticalEnds
    h.isMorseWord hp h.botWord_eq
  rw [← FramedHom.stacking.real_ofWord] at hc
  exact ⟨_, _, _, hd, hc⟩

end FurtherNotions.KirbyErase

end
