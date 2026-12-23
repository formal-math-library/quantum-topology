/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.DrawnSlots
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfInputs

/-!
# Ribbon graphs drawn with closed braids

Coupons side by side on a page of the closure of a braid, joined by arcs along its strands, form an
upright ribbon graph in the 3-sphere.

## Main definitions

* `FurtherTheory.GraphHQFT.IsLaidOut`: coupons on the page and arcs between them.
* `FurtherTheory.GraphHQFT.IsLaidOut.drawn`: a drawn arc or coupon.
* `FurtherTheory.GraphHQFT.IsLaidOut.graph`: the ribbon graph in the 3-sphere.

## Main results

* `FurtherTheory.GraphHQFT.IsLaidOut.exists_drawn`: coupons and arcs fill the strands.
-/

open Set RibbonGraphB Braid ShortProofs.SurgeryHQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {α κ : Type} {n : ℕ}

/-- Coupons `c` lie side by side on the page of the closure of the braid word `w`, from the slots
`first c` on, and arcs `a` start from the slot `slot a` at the inputs of a coupon and arrive after
`turns a` turns at the outputs of a coupon for the first time. -/
structure IsLaidOut (w : List (Fin (n - 1) × Bool)) (legs : κ → Bool → List (α × Bool))
    (first : κ → ℕ) (slot : α → Fin n) (turns : α → ℕ) : Prop where
  exists_mem : ∀ a e, ∃ c, (a, e) ∈ legs c !e
  snd_eq : ∀ c top, ∀ a ∈ legs c top, a.2 = !top
  length_eq : ∀ c, (legs c true).length = (legs c false).length
  length_pos : ∀ c, 0 < (legs c false).length
  first_add_le : ∀ c, first c + (legs c false).length ≤ n
  apart : ∀ c c', c ≠ c' → first c + (legs c false).length ≤ first c' ∨
    first c' + (legs c' false).length ≤ first c
  slot_eq : ∀ c (i : Fin (legs c false).length), (slot ((legs c false).get i).1 : ℕ) = first c + i
  slot_end : ∀ c (i : Fin (legs c true).length), ((strandPerm w ^ turns ((legs c true).get i).1)
    (slot ((legs c true).get i).1) : ℕ) = first c + i
  turns_pos : ∀ a, 0 < turns a
  slot_ne : ∀ a i, 0 < i → i < turns a → ∀ a', (strandPerm w ^ i) (slot a) ≠ slot a'

namespace IsLaidOut

variable {w : List (Fin (n - 1) × Bool)} {legs : κ → Bool → List (α × Bool)} {first : κ → ℕ}
  {slot : α → Fin n} {turns : α → ℕ} (h : IsLaidOut w legs first slot turns)
include h

/-- Different arcs start from different slots. -/
theorem slot_injective : Function.Injective slot := fun a a' e => by
  obtain ⟨c, hc⟩ : ∃ c, (a, true) ∈ legs c false := h.exists_mem a true
  obtain ⟨c', hc'⟩ : ∃ c, (a', true) ∈ legs c false := h.exists_mem a' true
  obtain ⟨i, hi⟩ := List.get_of_mem hc
  obtain ⟨i', hi'⟩ := List.get_of_mem hc'
  have hs := h.slot_eq c i
  have hs' := h.slot_eq c' i'
  rw [hi] at hs
  rw [hi', ← e, hs] at hs'
  have := i.isLt
  have := i'.isLt
  obtain rfl : c = c' := by
    by_contra hcc
    rcases h.apart c c' hcc with h | h <;> omega
  obtain rfl : i = i' := Fin.ext (by omega)
  exact congrArg Prod.fst (hi.symm.trans hi')

/-- The box of an arc near its end on a coupon continues that of the coupon. -/
theorem arc_eq_coupon (c : κ) (top : Bool) (i : Fin (legs c top).length) (s z : ℝ) {t : ℝ}
    (ht : |t| < 1 / 12) :
    drawnArc w (slot ((legs c top).get i).1) (turns ((legs c top).get i).1)
        (s, level ((legs c top).get i).2 + t, z) =
      drawnCoupon n (first c) (legs c false).length
        (joint (legs c top).length i ((legs c top).get i).2 top s t z) := by
  rw [h.snd_eq c top _ (List.get_mem _ i), joint, if_neg (by cases top <;> simp)]
  cases top with
  | false => simpa [level] using drawnArc_start_eq (h.slot_eq c i) _ s z ht
  | true =>
    have hi := drawnArc_end_eq (i := i.cast (h.length_eq c)) (h.slot_end c i) s z ht
    simpa [level, h.length_eq c] using hi

/-- An arc meets a coupon only in an end. -/
theorem arc_coupon {a : α} {c : κ} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (e : drawnArc w (slot a) (turns a) p = drawnCoupon n (first c) (legs c false).length q) :
    ∃ e top, (a, e) ∈ legs c top ∧ p.2.1 = level e := by
  obtain ⟨s, t, z⟩ := p
  have key : ∀ b : Bool, t = level b → ∃ e top, (a, e) ∈ legs c top ∧ t = level e := by
    rintro b rfl
    obtain ⟨c', hc'⟩ := h.exists_mem a b
    obtain ⟨i, hi⟩ := List.get_of_mem hc'
    have hj := RibbonGraph.joint_mem i ((legs c' !b).get i).2 (!b) hp.1 hp.2.2
    have he := h.arc_eq_coupon c' (!b) i s z (t := 0) (by norm_num)
    rw [hi] at he hj
    rw [add_zero] at he
    obtain rfl : c' = c := by
      by_contra hc
      exact drawnCoupon_ne (h.length_pos c') (h.length_pos c) (h.first_add_le c')
        (h.first_add_le c) (h.apart c' c hc) hj hq (he.symm.trans e)
    exact ⟨b, !b, hc', rfl⟩
  rcases eq_or_lt_of_le hp.2.1.1 with h₀ | h₀
  · exact key false h₀.symm
  rcases eq_or_lt_of_le hp.2.1.2 with h₁ | h₁
  · exact key true h₁
  · refine absurd e (Exact.drawnArc_ne_drawnCoupon w (σ := slot) (r := turns) h.turns_pos h.slot_ne
      (h.length_pos c) (h.first_add_le c) (fun m hm hm' => ?_) a hp h₀ h₁ hq)
    exact ⟨_, Fin.ext ((h.slot_eq c ⟨m - first c, by omega⟩).trans (Nat.add_sub_cancel' hm))⟩

/-- The strand of an arc, from the coupon on which it starts, lies on this coupon and the arc. -/
theorem exists_drawn (a : α) {θ : ℝ} (h₀ : -(Real.pi / 4) ≤ θ)
    (h₁ : θ ≤ 2 * Real.pi * turns a - Real.pi / 4) :
    (∃ q ∈ ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)),
      drawnArc w (slot a) (turns a) q = spacePoint n (drawnPoint w (slot a) θ) θ) ∨
    ∃ c, (a, true) ∈ legs c false ∧ ∃ q ∈ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ × ℝ)),
      drawnCoupon n (first c) (legs c false).length q =
        spacePoint n (drawnPoint w (slot a) θ) θ := by
  have hpi := Real.pi_pos
  rcases le_or_gt θ (Real.pi / 4) with h' | h'
  · right
    obtain ⟨c, hc⟩ : ∃ c, (a, true) ∈ legs c false := h.exists_mem a true
    obtain ⟨i, hi⟩ := List.get_of_mem hc
    have hs := h.slot_eq c i
    rw [hi] at hs
    refine ⟨c, hc, (portPlace _ i (1 / 2), (1 - θ / (Real.pi / 4)) / 2, 0),
      ⟨RibbonGraph.portPlace_mem i (by norm_num), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · have : θ / (Real.pi / 4) ≤ 1 := (div_le_one (by positivity)).2 h'
      linarith
    · have : -1 ≤ θ / (Real.pi / 4) := (le_div_iff₀ (by positivity)).2 (by linarith)
      linarith
    · rw [drawnCoupon_middle, Exact.drawnPoint_of_abs_le w _ (abs_le.2 ⟨by linarith, by linarith⟩),
        hs]
      congr 1
      field_simp
      ring
  · left
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc (zero_le_one (α := ℝ))
      (Exact.contDiff_drawnAngle (turns a)).continuous.continuousOn (show θ ∈ _ by
        rw [(Exact.drawnAngle_near_ends (turns a)).1 0 (by norm_num),
          (Exact.drawnAngle_near_ends (turns a)).2 1 (by norm_num)]
        constructor <;> linarith)
    refine ⟨(1 / 2, 1 - u, 0), ⟨rfl, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩, ?_⟩
    rw [drawnArc_middle, sub_sub_cancel, e]

omit h in
/-- A drawn arc or coupon. -/
def drawn (_ : IsLaidOut w legs first slot turns) :
    α ⊕ κ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun a => drawnArc w (slot a) (turns a))
    fun c => drawnCoupon n (first c) (legs c false).length

/-- Drawn strata are not high. -/
theorem drawn_apply_two_lt (e : α ⊕ κ) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) : h.drawn e q 2 < 1 := by
  have hz := hq.2.2.2
  rcases e with a | c
  · have := (abs_le.1 (abs_im_drawnPoint_le w (slot a) (drawnAngle (turns a) (1 - q.2.1)))).1
    simp only [drawn, Sum.elim_inl, drawnArc, spacePoint_apply_two]
    simp
    linarith
  · simp only [drawn, Sum.elim_inr, drawnCoupon, spacePoint_apply_two]
    simp
    linarith

omit h in
/-- **The ribbon graph in the 3-sphere** of coupons and arcs that are laid out, with its strata
numbered. -/
def graph {k m : ℕ} (h : IsLaidOut w legs first slot turns) (f : α ≃ Fin m) (g : κ ≃ Fin k) :
    RibbonGraph sphereBare.toCobordism where
  arcs := m
  coupons := k
  legs c top := (legs (g.symm c) top).map (Prod.map f id)
  arc a q := spaceSphere (drawnArc w (slot (f.symm a)) (turns (f.symm a)) q)
  coupon c q := spaceSphere (drawnCoupon n (first (g.symm c)) (legs (g.symm c) false).length q)
  isThick_arc a := by
    have he : {e | ∀ c top, (a, e) ∉ (legs (g.symm c) top).map (Prod.map f id)} = ∅ :=
      eq_empty_of_forall_notMem fun e he => by
        obtain ⟨c, hc⟩ := h.exists_mem (f.symm a) e
        exact he (g c) _ (List.mem_map.2 ⟨_, by rwa [Equiv.symm_apply_apply], by simp⟩)
    exact he ▸ .of_isBoxEmbedding (isBoxEmbedding_drawnArc w _ (h.turns_pos _)
      fun i h₀ h₁ => h.slot_ne _ i h₀ h₁ _)
  isThick_coupon c := .of_isBoxEmbedding (isBoxEmbedding_drawnCoupon (h.length_pos _)
    (h.first_add_le _))
  arc_eq_coupon c top i := by
    refine ⟨1 / 12, by norm_num, fun s _ z _ t ht => ?_⟩
    have hi := congrArg spaceSphere (h.arc_eq_coupon (g.symm c) top (i.cast (by simp)) s z ht)
    simp only [List.get_eq_getElem, List.getElem_map, Prod.map_fst, Prod.map_snd, id_eq,
      Equiv.symm_apply_apply, List.length_map, Fin.val_cast] at hi ⊢
    exact hi
  coupon_disjoint c c' hc := disjoint_left.2 fun _ ⟨q, hq, e⟩ ⟨q', hq', e'⟩ =>
    drawnCoupon_ne (h.length_pos _) (h.length_pos _) (h.first_add_le _) (h.first_add_le _)
      (h.apart _ _ (g.symm.injective.ne hc)) hq hq' (spaceSphere_injective (e.trans e'.symm))
  arc_disjoint a a' ha := disjoint_left.2 fun _ ⟨q, hq, e⟩ ⟨q', hq', e'⟩ =>
    f.symm.injective.ne ha (Exact.drawnArc_eq_imp w h.slot_injective h.turns_pos h.slot_ne
      (Exact.box_subset_arcDomain hq) (Exact.box_subset_arcDomain hq')
      (spaceSphere_injective (e.trans e'.symm))).1
  arc_coupon a c p hp q hq e := by
    obtain ⟨e, top, hm, he⟩ := h.arc_coupon hp hq (spaceSphere_injective e)
    exact ⟨e, top, List.mem_map.2 ⟨_, hm, by simp⟩, he⟩
  end_notMem a e he := by
    obtain ⟨c, hc⟩ := h.exists_mem (f.symm a) e
    exact (he (g c) _ (List.mem_map.2 ⟨_, by rwa [Equiv.symm_apply_apply], by simp⟩)).elim

theorem thick_graph {k m : ℕ} (f : α ≃ Fin m) (g : κ ≃ Fin k) (e : α ⊕ κ) (q : ℝ × ℝ × ℝ) :
    (h.graph f g).thick (e.map f g) q = spaceSphere (h.drawn e q) := by
  rcases e with a | c
  · exact congrArg (fun a => spaceSphere (drawnArc w (slot a) (turns a) q)) (f.symm_apply_apply a)
  · exact congrArg (fun c => spaceSphere (drawnCoupon n (first c) (legs c false).length q))
      (g.symm_apply_apply c)

end IsLaidOut

end FurtherTheory.GraphHQFT

end
