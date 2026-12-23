/-
Planar input for the ladybug matching: merges and splits at any pair of opposite darts, the two
sides of a circle, and the independence of the right pair of the crossing it is located from.
-/
import Canon.Lemmas.CubeChains.LabelCoeff
import Canon.Lemmas.Khovanov.LadybugFace
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Diagram.DualState
import Canon.Lemmas.StateCircles.GenusZero
import Canon.Lemmas.StateCircles.Faces

/-!
# Ladybug configurations of a planar code

The facts about a planar code `D : Diagram.PD` that the ladybug matching of Lipshitz and Sarkar
needs.  They come from a checkerboard colouring `χ` of the darts, in two ways.

*Circles as cycles.*  The colouring is reversed by the arcs and by every smoothing, so the darts
of one colour are permuted by the map that follows an arc and then a smoothing arc, and the
circles of a state are the cycles of that permutation on the darts of one colour.  Changing the
smoothing at a crossing `c` multiplies the permutation by the transposition of the two darts of
that colour at `c`.  Statements on circles thus become statements on the cycles of a permutation
multiplied by transpositions.

*Sides.*  The faces of the code are the circles of two complementary states, those that join at
every crossing the two regions of one colour.  Hence these states have as many circles as the
dual state lemma allows, and the counting lemmas of `Canon.Lemmas.StateCircles.GenusZero` apply:
surgeries on one side of the circles that each split a circle split independently.

* `Equiv.Perm.sameCycle_swap_mul_of_interleaved`: two chords of a cycle that cross each other.
* `Diagram.PD.IsPlanar.mergeOrSplit_dart`: changing one smoothing merges two circles or splits
  one, marked at any two opposite darts of the crossing.
* `Diagram.PD.dartCircle_eq_iff_sameCycle`, `Diagram.PD.dartCircle_update_eq_iff_sameCycle`: the
  circles of a state, and of the state with one smoothing changed, as cycles.
* `Diagram.PD.numFaces_eq_of_checkerboard`, `Diagram.PD.IsPlanar.numCircles_checkerboard`: the
  faces as circles of two complementary states.
The lemmas on ladybug configurations do not use the definitions of `Canon.Khovanov.Ladybug`,
so that the tests of those definitions may rest on them.  As in
`Canon.Lemmas.Khovanov.LadybugFace`, a ladybug configuration of the crossings `a` and `b` in
the state `s` is given by its clauses: `a ≠ b`, both crossings carry the `0`-smoothing, all
their darts lie on one circle of `s`, and the darts `(b, 0)` and `(b, 2)` lie on different
circles once the smoothing at `a` is changed.  Two circles are matched from `a` when they
contain one dart `(a, i)` that the smoothing of `s` joins to `(a, i + 1)`.

* `KhovanovB.LadybugFace.checkerboard_ne`, `KhovanovB.LadybugFace.exists_sides`: the two surgery
  arcs of a ladybug configuration run on opposite sides of the circle.
* `KhovanovB.LadybugFace.dartCircle_under_iff`: the matching of circles given by the right pair
  is the same whether the pair is located from one crossing or from the other.
* `KhovanovB.LadybugFace.matched_symm`: the ladybug matching located from one crossing is the
  ladybug matching located from the other.
* `KhovanovB.ladybug_circleOf_iff`, `KhovanovB.circleOf_under_iff_of_ladybug`,
  `KhovanovB.exists_sides_of_ladybug`: the same facts for the ladybug faces of the cube of
  resolutions in the sense of `CubeChains.Ladybug`.
* `KhovanovB.isLadybugCube`: the cube of resolutions of a planar code, marked at the under darts,
  satisfies the hypotheses of the quiver of labellings of `Canon.Lemmas.CubeChains.LabelQuiver`.
-/

namespace Equiv.Perm

variable {α : Type*} [DecidableEq α]

/-- The cycles of `swap u w * f` are the cycles of `f⁻¹ * swap u w`, which is its inverse. -/
theorem sameCycle_swap_mul_iff (f : Perm α) (u w x y : α) :
    (swap u w * f).SameCycle x y ↔ (f⁻¹ * swap u w).SameCycle x y := by
  rw [← sameCycle_inv, mul_inv_rev, swap_inv]

variable [Finite α]

/-- Two chords `p₁ q₁` and `p₂ q₂` of one cycle of `f` that cross each other: then the chords
`p₁ p₂` and `q₁ q₂` do not cross, that is, cutting the cycle at `p₁`, `p₂` leaves `q₁` and `q₂`
on one cycle. -/
theorem sameCycle_mul_swap_of_crossing {f : Perm α} {p₁ q₁ p₂ q₂ : α}
    (hd : [p₁, q₁, p₂, q₂].Nodup) (h₁ : f.SameCycle p₁ q₁) (h₁₂ : f.SameCycle p₁ p₂)
    (h₂ : f.SameCycle p₂ q₂) (hx : ¬ (f * swap p₁ q₁).SameCycle p₂ q₂) :
    (f * swap p₁ p₂).SameCycle q₁ q₂ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hpq₁, hp₁p₂, hp₁q₂⟩, ⟨hq₁p₂, hq₁q₂⟩, hpq₂, -⟩ := hd
  have hf₃ : f * swap p₁ p₂ = f * swap p₁ q₁ * (swap p₁ q₁ * swap p₁ p₂) := by
    rw [mul_assoc, ← mul_assoc (swap p₁ q₁), swap_mul_self, one_mul]
  have hcut : ¬ (f * swap p₁ q₁).SameCycle p₁ q₁ :=
    not_sameCycle_mul_swap_self_of_sameCycle hpq₁ h₁
  have hiff := sameCycle_iff_mul_swap_of_sameCycle hpq₁ h₁
  have hp₂ : (f * swap p₁ q₁).SameCycle p₁ p₂ ∨ (f * swap p₁ q₁).SameCycle q₁ p₂ := by
    rcases (hiff p₁ p₂).1 h₁₂ with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hcut
  have hq₂ : (f * swap p₁ q₁).SameCycle p₁ q₂ ∨ (f * swap p₁ q₁).SameCycle q₁ q₂ := by
    rcases (hiff p₁ q₂).1 (h₁₂.trans h₂) with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hcut
  rcases hp₂ with hp | hp <;> rcases hq₂ with hq | hq
  · exact absurd (hp.symm.trans hq) hx
  · -- `p₂` stays with `p₁` and `q₂` with `q₁`: cut at `p₁`, `p₂`, then merge at `p₂`, `q₁`
    have e : swap p₁ q₁ * swap p₁ p₂ = swap p₁ p₂ * swap p₂ q₁ := by
      rw [mul_swap_eq_swap_mul (swap p₁ p₂) p₂ q₁, swap_apply_right,
        swap_apply_of_ne_of_ne (Ne.symm hpq₁) hq₁p₂]
    rw [hf₃, e, ← mul_assoc]
    have gof : ∀ {x y : α}, (f * swap p₁ q₁ * swap p₁ p₂).SameCycle x y →
        (f * swap p₁ q₁).SameCycle x y :=
      fun h => SameCycle.of_mul_swap_of_sameCycle hp₁p₂ hp h
    have k1 : (f * swap p₁ q₁ * swap p₁ p₂).SameCycle q₁ q₂ := by
      rcases (sameCycle_iff_mul_swap_of_sameCycle hp₁p₂ hp q₁ q₂).1 hq with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (gof h).symm hcut
      · exact absurd (hp.trans (gof h).symm) hcut
    have k2 : ¬ (f * swap p₁ q₁ * swap p₁ p₂).SameCycle p₂ q₁ :=
      fun h => hcut (hp.trans (gof h))
    exact SameCycle.mul_swap_of_not_sameCycle k2 k1
  · -- `p₂` lies with `q₁` and `q₂` with `p₁`: cut at `p₂`, `q₁`, then merge at `p₁`, `q₁`
    have e : swap p₁ q₁ * swap p₁ p₂ = swap p₂ q₁ * swap p₁ q₁ := by
      rw [mul_swap_eq_swap_mul (swap p₁ q₁) p₁ p₂, swap_apply_left,
        swap_apply_of_ne_of_ne (Ne.symm hp₁p₂) (Ne.symm hq₁p₂), swap_comm q₁ p₂]
    rw [hf₃, e, ← mul_assoc]
    have gof : ∀ {x y : α}, (f * swap p₁ q₁ * swap p₂ q₁).SameCycle x y →
        (f * swap p₁ q₁).SameCycle x y :=
      fun h => SameCycle.of_mul_swap_of_sameCycle (Ne.symm hq₁p₂) hp.symm h
    have k1 : (f * swap p₁ q₁ * swap p₂ q₁).SameCycle p₁ q₂ := by
      rcases (sameCycle_iff_mul_swap_of_sameCycle (Ne.symm hq₁p₂) hp.symm p₁ q₂).1 hq with
        h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd ((gof h).trans hp.symm) hcut
      · exact absurd (gof h) hcut
    have k2 : ¬ (f * swap p₁ q₁ * swap p₂ q₁).SameCycle p₁ q₁ := fun h => hcut (gof h)
    exact (sameCycle_mul_swap_self_of_not_sameCycle k2).symm.trans
      (SameCycle.mul_swap_of_not_sameCycle k2 k1)
  · exact absurd (hp.symm.trans hq) hx

/-- **Crossing chords, the matching.** Let `p₁ q₁` and `p₂ q₂` be two chords of one cycle of `f`
that cross each other.  Cutting at the first chord puts `p₂` on the new cycle of `q₁` exactly when
cutting at the second chord leaves `p₁` on the new cycle of `p₂`. -/
theorem sameCycle_mul_swap_of_interleaved {f : Perm α} {p₁ q₁ p₂ q₂ : α}
    (hd : [p₁, q₁, p₂, q₂].Nodup) (h₁ : f.SameCycle p₁ q₁) (h₁₂ : f.SameCycle p₁ p₂)
    (h₂ : f.SameCycle p₂ q₂) (hx : ¬ (f * swap p₁ q₁).SameCycle p₂ q₂) :
    (f * swap p₁ q₁).SameCycle q₁ p₂ ↔ (f * swap p₂ q₂).SameCycle p₁ p₂ := by
  have hq := sameCycle_mul_swap_of_crossing hd h₁ h₁₂ h₂ hx
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hpq₁, hp₁p₂, hp₁q₂⟩, ⟨hq₁p₂, hq₁q₂⟩, hpq₂, -⟩ := hd
  have hcut₃ : ¬ (f * swap p₁ p₂).SameCycle p₁ p₂ :=
    not_sameCycle_mul_swap_self_of_sameCycle hp₁p₂ h₁₂
  have hiff₃ := sameCycle_iff_mul_swap_of_sameCycle hp₁p₂ h₁₂
  have hL : (f * swap p₁ q₁).SameCycle q₁ p₂ ↔ (f * swap p₁ p₂).SameCycle p₁ q₁ := by
    have e : f * swap p₁ q₁ * swap q₁ p₂ = f * swap p₁ p₂ * swap p₁ q₁ := by
      rw [mul_assoc, mul_assoc]
      congr 1
      rw [mul_swap_eq_swap_mul (swap p₁ q₁) q₁ p₂, swap_apply_right,
        swap_apply_of_ne_of_ne (Ne.symm hp₁p₂) (Ne.symm hq₁p₂)]
    have e1 : (f * swap p₁ p₂ * swap p₁ q₁).SameCycle q₁ p₂ ↔
        ¬ (f * swap p₁ q₁).SameCycle q₁ p₂ := by
      rw [← e]
      exact sameCycle_mul_swap_self_iff hq₁p₂
    by_cases h : (f * swap p₁ p₂).SameCycle p₁ q₁
    · have k : ¬ (f * swap p₁ p₂ * swap p₁ q₁).SameCycle q₁ p₂ := fun h' =>
        hcut₃ (h.trans (SameCycle.of_mul_swap_of_sameCycle hpq₁ h h'))
      rw [e1, not_not] at k
      exact ⟨fun _ => h, fun _ => k⟩
    · have h' : (f * swap p₁ p₂).SameCycle p₂ q₁ := by
        rcases (hiff₃ p₁ q₁).1 h₁ with h'' | ⟨-, h''⟩ | ⟨h'', -⟩
        · exact absurd h'' h
        · exact h''
        · exact absurd h'' hcut₃
      have k := SameCycle.mul_swap_of_not_sameCycle h h'.symm
      rw [e1] at k
      exact ⟨fun hh => absurd hh k, fun hh => absurd hh h⟩
  have hR : (f * swap p₂ q₂).SameCycle p₁ p₂ ↔ (f * swap p₁ p₂).SameCycle p₁ q₂ := by
    have e : f * swap p₂ q₂ * swap p₁ p₂ = f * swap p₁ p₂ * swap p₁ q₂ := by
      rw [mul_assoc, mul_assoc]
      congr 1
      rw [mul_swap_eq_swap_mul (swap p₁ p₂) p₁ q₂, swap_apply_left,
        swap_apply_of_ne_of_ne (Ne.symm hp₁q₂) (Ne.symm hpq₂)]
    have e1 : (f * swap p₁ p₂ * swap p₁ q₂).SameCycle p₁ p₂ ↔
        ¬ (f * swap p₂ q₂).SameCycle p₁ p₂ := by
      rw [← e]
      exact sameCycle_mul_swap_self_iff hp₁p₂
    by_cases h : (f * swap p₁ p₂).SameCycle p₁ q₂
    · have k : ¬ (f * swap p₁ p₂ * swap p₁ q₂).SameCycle p₁ p₂ := fun h' =>
        hcut₃ (SameCycle.of_mul_swap_of_sameCycle hp₁q₂ h h')
      rw [e1, not_not] at k
      exact ⟨fun _ => h, fun _ => k⟩
    · have h' : (f * swap p₁ p₂).SameCycle p₂ q₂ := by
        rcases (hiff₃ p₁ q₂).1 (h₁₂.trans h₂) with h'' | ⟨-, h''⟩ | ⟨h'', -⟩
        · exact absurd h'' h
        · exact h''
        · exact absurd h'' hcut₃
      have k := (sameCycle_mul_swap_self_of_not_sameCycle h).trans
        (SameCycle.mul_swap_of_not_sameCycle h h').symm
      rw [e1] at k
      exact ⟨fun hh => absurd hh k, fun hh => absurd hh h⟩
  rw [hL, hR]
  exact ⟨fun h => h.trans hq, fun h => h.trans hq.symm⟩

/-- **Crossing chords, the matching, for cuts on the left.** Let `u₁ w₁` and `u₂ w₂` be two
chords of one cycle of `f` that cross each other.  Cutting at the first chord leaves `u₂` on the
new cycle of `u₁` exactly when cutting at the second chord leaves `u₁` on the new cycle of
`w₂`. -/
theorem sameCycle_swap_mul_of_interleaved {f : Perm α} {u₁ w₁ u₂ w₂ : α}
    (hd : [u₁, w₁, u₂, w₂].Nodup) (h₁ : f.SameCycle u₁ w₁) (h₁₂ : f.SameCycle u₁ u₂)
    (h₂ : f.SameCycle u₂ w₂) (hx : ¬ (swap u₁ w₁ * f).SameCycle u₂ w₂) :
    (swap u₁ w₁ * f).SameCycle u₁ u₂ ↔ (swap u₂ w₂ * f).SameCycle u₁ w₂ := by
  rw [sameCycle_swap_mul_iff] at hx ⊢
  rw [sameCycle_swap_mul_iff]
  have h₁' : f⁻¹.SameCycle u₁ w₁ := sameCycle_inv.2 h₁
  have h₁₂' : f⁻¹.SameCycle u₁ w₂ := sameCycle_inv.2 (h₁₂.trans h₂)
  have h₂' : f⁻¹.SameCycle w₂ u₂ := sameCycle_inv.2 h₂.symm
  have hd' : [u₁, w₁, w₂, u₂].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hd ⊢
    obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6, -⟩ := hd
    exact ⟨⟨a1, a3, a2⟩, ⟨a5, a4⟩, Ne.symm a6, not_false⟩
  have hx' : ¬ (f⁻¹ * swap u₁ w₁).SameCycle w₂ u₂ := fun h => hx h.symm
  have key := sameCycle_mul_swap_of_interleaved hd' h₁' h₁₂' h₂' hx'
  rw [swap_comm u₂ w₂, ← key]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  have hcut : ¬ (f⁻¹ * swap u₁ w₁).SameCycle u₁ w₁ :=
    not_sameCycle_mul_swap_self_of_sameCycle hd.1.1 h₁'
  have hiff := sameCycle_iff_mul_swap_of_sameCycle hd.1.1 h₁'
  have hu₂ : (f⁻¹ * swap u₁ w₁).SameCycle u₁ u₂ ∨ (f⁻¹ * swap u₁ w₁).SameCycle w₁ u₂ := by
    rcases (hiff u₁ u₂).1 (sameCycle_inv.2 h₁₂) with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hcut
  have hw₂ : (f⁻¹ * swap u₁ w₁).SameCycle u₁ w₂ ∨ (f⁻¹ * swap u₁ w₁).SameCycle w₁ w₂ := by
    rcases (hiff u₁ w₂).1 h₁₂' with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hcut
  constructor
  · intro h
    rcases hw₂ with h' | h'
    · exact absurd (h.symm.trans h') hx
    · exact h'
  · intro h
    rcases hu₂ with h' | h'
    · exact h'
    · exact absurd (h'.symm.trans h) hx

end Equiv.Perm

namespace KhovanovB

namespace CubeCommutes

variable {X A B : Type*}

/-- Cutting in two only depends on the two circles of the finer family through the marked
points: the marked points may be replaced by any two points on the same two circles. -/
theorem Refines.of_pair {f : X → A} {g : X → B} {p q p' q' : X} (h : Refines f g p q)
    (hf : (f p' = f p ∧ f q' = f q) ∨ (f p' = f q ∧ f q' = f p)) : Refines f g p' q' := by
  obtain ⟨hne, -, hiff⟩ := h
  rcases hf with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · refine ⟨by rw [e1, e2]; exact hne, ?_, fun u v => ?_⟩
    · rw [hiff, e1, e2]
      exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
    · rw [hiff, e1, e2]
  · refine ⟨by rw [e1, e2]; exact hne.symm, ?_, fun u v => ?_⟩
    · rw [hiff, e1, e2]
      exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
    · rw [hiff, e1, e2]
      tauto

/-- A merge or split at two marked points is also one at any two points that lie on the same
two circles in both families. -/
theorem MergeOrSplit.of_pair {f : X → A} {g : X → B} {p q p' q' : X} (h : MergeOrSplit f g p q)
    (hf : (f p' = f p ∧ f q' = f q) ∨ (f p' = f q ∧ f q' = f p))
    (hg : (g p' = g p ∧ g q' = g q) ∨ (g p' = g q ∧ g q' = g p)) : MergeOrSplit f g p' q' := by
  rcases h with h | h
  · exact Or.inl (h.of_pair hf)
  · exact Or.inr (h.of_pair hg)

end CubeCommutes

end KhovanovB

namespace Diagram

namespace PD

variable (D : PD)

/-- The two smoothing arcs of a state at a crossing: either the dart `i` is joined to `i + 1` and
`i + 2` to `i + 3`, or `i` is joined to `i + 3` and `i + 2` to `i + 1`. -/
theorem smooth_pair (t : D.State) (c : D.Crossing) (i : ZMod 4) :
    (D.smooth t (c, i) = (c, i + 1) ∧ D.smooth t (c, i + 2) = (c, i + 3)) ∨
      (D.smooth t (c, i) = (c, i + 3) ∧ D.smooth t (c, i + 2) = (c, i + 1)) := by
  have key : ∀ (b tc : Bool) (i : ZMod 4),
      ((if (decide (i = 1 ∨ i = 3) == b) = tc then i + 1 else i - 1) = i + 1 ∧
        (if (decide (i + 2 = 1 ∨ i + 2 = 3) == b) = tc then i + 2 + 1 else i + 2 - 1) = i + 3) ∨
      ((if (decide (i = 1 ∨ i = 3) == b) = tc then i + 1 else i - 1) = i + 3 ∧
        (if (decide (i + 2 = 1 ∨ i + 2 = 3) == b) = tc then i + 2 + 1 else i + 2 - 1) = i + 1) := by
    decide
  rw [D.smooth_apply, D.smooth_apply]
  rcases key (D.oddOver c) (t c) i with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨by rw [e1], by rw [e2]⟩
  · exact Or.inr ⟨by rw [e1], by rw [e2]⟩

/-- The circles of a state through the darts `i + 1` and `i + 3` of a crossing are the circles
through the darts `i` and `i + 2`, in this order or in the other. -/
theorem dartCircle_rot_pair (t : D.State) (c : D.Crossing) (i : ZMod 4) :
    (D.dartCircle t (c, i + 1) = D.dartCircle t (c, i) ∧
        D.dartCircle t (c, i + 3) = D.dartCircle t (c, i + 2)) ∨
      (D.dartCircle t (c, i + 1) = D.dartCircle t (c, i + 2) ∧
        D.dartCircle t (c, i + 3) = D.dartCircle t (c, i)) := by
  rcases D.smooth_pair t c i with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [← e1, D.dartCircle_smooth]
    · rw [← e2, D.dartCircle_smooth]
  · refine Or.inr ⟨?_, ?_⟩
    · rw [← e2, D.dartCircle_smooth]
    · rw [← e1, D.dartCircle_smooth]

/-- The circles of a state through two opposite darts `k`, `k + 2` of a crossing are the circles
through the darts `0` and `2`, in this order or in the other. -/
theorem dartCircle_pair_zero (t : D.State) (c : D.Crossing) (k : ZMod 4) :
    (D.dartCircle t (c, k) = D.dartCircle t (c, 0) ∧
        D.dartCircle t (c, k + 2) = D.dartCircle t (c, 2)) ∨
      (D.dartCircle t (c, k) = D.dartCircle t (c, 2) ∧
        D.dartCircle t (c, k + 2) = D.dartCircle t (c, 0)) := by
  have key := D.dartCircle_rot_pair t c 0
  fin_cases k
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e1, e2⟩
    · exact Or.inr ⟨e1, e2⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr ⟨e2, e1⟩
    · exact Or.inl ⟨e2, e1⟩

/-- Two opposite darts `k`, `k + 2` of a crossing lie on one circle of a state exactly when the
darts `0` and `2` do: both say that the two smoothing arcs at the crossing lie on one circle. -/
theorem dartCircle_opp_iff_zero (t : D.State) (c : D.Crossing) (k : ZMod 4) :
    D.dartCircle t (c, k) = D.dartCircle t (c, k + 2) ↔
      D.dartCircle t (c, 0) = D.dartCircle t (c, 2) := by
  rcases D.dartCircle_pair_zero t c k with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
  · rw [e1, e2]
    exact eq_comm

variable {D}

/-- **Merge or split at any pair of opposite darts.**  For a planar code and a state with the
`0`-smoothing at the crossing `c`, changing the smoothing at `c` merges two circles or splits
one, and the two circles involved are marked by the arcs ending at any two opposite darts
`(c, k)` and `(c, k + 2)` of the crossing. -/
theorem IsPlanar.mergeOrSplit_dart (h : D.IsPlanar) (s : D.State) (c : D.Crossing)
    (hs : s c = false) (k : ZMod 4) :
    KhovanovB.CubeCommutes.MergeOrSplit (D.circleOf s) (D.circleOf (Function.update s c true))
      (D.edgeOf (c, k)) (D.edgeOf (c, k + 2)) := by
  have h0 : KhovanovB.CubeCommutes.MergeOrSplit (D.circleOf s)
      (D.circleOf (Function.update s c true)) (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) := by
    rcases h.circleOf_merge_or_split s c hs with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · exact Or.inl ⟨k1, k2, k3⟩
    · exact Or.inr ⟨k2, k1, k3⟩
  exact h0.of_pair (D.dartCircle_pair_zero s c k) (D.dartCircle_pair_zero _ c k)

/-- The two smoothings of a crossing, read on the labels of its four darts: the `1`-smoothing is
the `0`-smoothing with two opposite darts `k`, `k + 2` exchanged and the other two exchanged. -/
theorem smooth_label_dart (b : Bool) (k i : ZMod 4) :
    (if (decide (i = 1 ∨ i = 3) == b) = true then i + 1 else i - 1) =
      Equiv.swap k (k + 2)
        (Equiv.swap (if (decide (k = 1 ∨ k = 3) == b) = false then k + 1 else k - 1)
          (if (decide (k + 2 = 1 ∨ k + 2 = 3) == b) = false then k + 2 + 1 else k + 2 - 1)
          (if (decide (i = 1 ∨ i = 3) == b) = false then i + 1 else i - 1)) := by
  revert b k i
  decide

/-- Changing the smoothing of a state at a crossing `c` from `0` to `1` pairs the four darts at
`c` the other way, starting from any two opposite darts `(c, k)` and `(c, k + 2)`, and leaves the
smoothing of the other crossings unchanged. -/
theorem smoothPerm_update_dart (s : D.State) (c : D.Crossing) (hs : s c = false) (k : ZMod 4) :
    D.smoothPerm (Function.update s c true) =
      InvolutionPair.repair (D.smoothPerm s) (c, k) (c, k + 2) := by
  ext1 d
  obtain ⟨c', i⟩ := d
  rw [InvolutionPair.repair, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, smoothPerm_apply,
    smoothPerm_apply, smoothPerm_apply, smoothPerm_apply]
  by_cases hc : c' = c
  · subst hc
    have key := smooth_label_dart (D.oddOver c') k i
    rw [D.smooth_apply, D.smooth_apply, D.smooth_apply, D.smooth_apply, Function.update_self, hs,
      key, (Prod.mk_right_injective c').map_swap, (Prod.mk_right_injective c').map_swap]
  · have e1 : D.smooth (Function.update s c true) (c', i) = D.smooth s (c', i) := by
      simp only [smooth, Function.update_of_ne hc]
    have hne : ∀ d : D.Dart, d.1 = c → D.smooth s (c', i) ≠ d := by
      intro d hd h
      have := D.smooth_fst s (c', i)
      rw [h, hd] at this
      exact hc this.symm
    rw [e1, Equiv.swap_apply_of_ne_of_ne (hne _ (D.smooth_fst s (c, k)))
      (hne _ (D.smooth_fst s (c, k + 2))), Equiv.swap_apply_of_ne_of_ne (hne _ rfl) (hne _ rfl)]

section Checkerboard

variable {χ : D.Dart → Bool}

/-- Two darts of one colour of a checkerboard colouring lie on one circle of a state exactly when
they lie on one cycle of the permutation that follows an arc and then a smoothing arc. -/
theorem dartCircle_eq_iff_sameCycle (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) {x y : D.Dart} (hxy : χ x = χ y) :
    D.dartCircle s x = D.dartCircle s y ↔ (D.smoothPerm s * D.edgePerm).SameCycle x y := by
  rw [D.dartCircle_eq_iff, InvolutionPair.circleRel_iff_sameCycle (e := D.edgePerm)
    (a := D.smoothPerm s) (χ := χ) D.edge_edge (D.smooth_involutive s) h2
    (D.checkerboard_smooth h1 h2 s) (χ x) x y, if_pos rfl, if_pos hxy.symm]

/-- Let `s` be a state with the `0`-smoothing at the crossing `c` and let `(c, k)` be a dart at
`c`.  Two darts of the colour of `(c, k)` lie on one circle of the state with the smoothing at
`c` changed exactly when they lie on one cycle of the permutation of `s` followed by the
transposition of the two opposite darts `(c, k)` and `(c, k + 2)`. -/
theorem dartCircle_update_eq_iff_sameCycle (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) (c : D.Crossing) (hs : s c = false)
    (k : ZMod 4) {x y : D.Dart} (hx : χ x = χ (c, k)) (hy : χ y = χ (c, k)) :
    D.dartCircle (Function.update s c true) x = D.dartCircle (Function.update s c true) y ↔
      (Equiv.swap ((c, k) : D.Dart) (c, k + 2) * (D.smoothPerm s * D.edgePerm)).SameCycle x y := by
  have hopp : χ (c, k) = χ (c, k + 2) := (D.checkerboard_opp h1 h2 (c, k)).symm
  rw [dartCircle_eq_iff_sameCycle h1 h2 _ (hx.trans hy.symm), D.smoothPerm_update_dart s c hs k]
  refine InvolutionPair.sameCycle_congr_of_agree (P := fun d => χ d = χ (c, k)) ?_ ?_ hx y
  · intro d hd
    rw [Equiv.Perm.mul_apply, InvolutionPair.colour_repair (D.checkerboard_smooth h1 h2 s) hopp]
    change (!χ (D.edge d)) = χ (c, k)
    rw [h2, Bool.not_not, hd]
  · intro d hd
    exact InvolutionPair.repair_mul_apply (e := D.edgePerm) (a := D.smoothPerm s) h2
      (D.checkerboard_smooth h1 h2 s) hopp hd

end Checkerboard

/-- Four darts at two different crossings, two opposite ones at each, are pairwise different. -/
theorem nodup_opposite_darts {a b : D.Crossing} (hab : a ≠ b) (i j : ZMod 4) :
    [((a, i) : D.Dart), (a, i + 2), (b, j), (b, j + 2)].Nodup := by
  have h : ∀ k : ZMod 4, k ≠ k + 2 := by decide
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, Prod.mk.injEq, not_and]
  exact ⟨⟨fun _ => h i, fun e => absurd e hab, fun e => absurd e hab⟩,
    ⟨fun e => absurd e hab, fun e => absurd e hab⟩, fun _ => h j, not_false⟩

variable (D)

/-- Two darts lie on one closed curve of the smoothing of a state, in the sense of
`StateCircles.circleSetoid`, exactly when they lie on one circle of the state. -/
theorem circleSetoid_iff_dartCircle (s : D.State) (x y : D.Dart) :
    StateCircles.circleSetoid D.edge (D.smooth s) x y ↔ D.dartCircle s x = D.dartCircle s y := by
  rw [D.dartCircle_eq_iff]
  exact (InvolutionPair.circleRel_iff_eqvGen (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
    (D.smooth_involutive s) x y).symm

/-- The crossings with the `1`-smoothing after the smoothing at `c` is changed to `1`. -/
theorem filter_update_true (s : D.State) (c : D.Crossing) :
    (Finset.univ.filter fun x => Function.update s c true x = true) =
      insert c (Finset.univ.filter fun x => s x = true) := by
  ext x
  by_cases hx : x = c
  · subst hx
    simp
  · simp [hx]

variable {D}

/-- A checkerboard colouring and the over and under labels both alternate around a crossing, so
they agree at all four darts of the crossing or differ at all four. -/
theorem isOver_eq_xor_checkerboard {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (d : D.Dart) :
    D.isOver d = ((D.isOver (d.1, 0) != χ (d.1, 0)) != χ d) := by
  obtain ⟨c, i⟩ := d
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) →
      ∀ j, f j = (decide (j = 1 ∨ j = 3) == f 1) := by decide
  have hχ : ∀ j : ZMod 4, χ (c, j) = (decide (j = 1 ∨ j = 3) == χ (c, 1)) :=
    key (fun j => χ (c, j)) (fun j => D.checkerboard_rot h1 h2 (c, j))
  have bool : ∀ (b1 b2 : Bool) (j : ZMod 4), (decide (j = 1 ∨ j = 3) == b1) =
      (((decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b1) !=
        (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == b2)) !=
          (decide (j = 1 ∨ j = 3) == b2)) := by decide
  change D.isOver (c, i) = ((D.isOver (c, 0) != χ (c, 0)) != χ (c, i))
  rw [D.isOver_eq c i, D.isOver_eq c 0, hχ i, hχ 0]
  exact bool _ _ i

/-- **Faces as state circles.**  Let `χ` be a checkerboard colouring of a code and `t` the state
that gives the `1`-smoothing exactly to the crossings where the over darts carry the colour
`false`.  Then every face of the code is a circle of `t` or of the complementary state, and the
number of faces is the sum of the numbers of circles of the two states. -/
theorem numFaces_eq_of_checkerboard {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) :
    D.numFaces =
      StateCircles.numCircles D.edge (D.smooth fun c => D.isOver (c, 0) != χ (c, 0)) +
        StateCircles.numCircles D.edge (D.smooth fun c => !(D.isOver (c, 0) != χ (c, 0))) := by
  unfold numFaces
  rw [numCycles_eq_natCard]
  refine StateCircles.card_sameCycle_eq_numCircles_add (ov := χ) D.edge_edge
    (D.smooth_involutive _) (D.smooth_involutive _) h2 (D.checkerboard_smooth h1 h2 _)
    (D.checkerboard_smooth h1 h2 _) (fun d => ?_)
  have e : (D.rotPerm * D.edgePerm) d = ((D.edge d).1, (D.edge d).2 + 1) := rfl
  have hov := isOver_eq_xor_checkerboard h1 h2 (D.edge d)
  have hχ := h2 d
  rw [e]
  cases hd : χ d
  · rw [hd] at hχ
    rw [hχ] at hov
    simp only [Bool.false_eq_true, if_false]
    unfold smooth
    rw [if_pos]
    rw [hov]
    beta_reduce
    cases (D.isOver ((D.edge d).1, 0) != χ ((D.edge d).1, 0)) <;> rfl
  · rw [hd] at hχ
    rw [hχ] at hov
    simp only [if_true]
    unfold smooth
    rw [if_pos]
    rw [hov]
    beta_reduce
    cases (D.isOver ((D.edge d).1, 0) != χ ((D.edge d).1, 0)) <;> rfl

open StateCircles in
/-- **A state of genus zero.**  For a planar code with a checkerboard colouring `χ`, the state
that gives the `1`-smoothing exactly to the crossings where the over darts carry the colour
`false`, and the complementary state, have together as many circles through crossings as the
dual state lemma allows: their circles are the faces. -/
theorem IsPlanar.numCircles_checkerboard (h : D.IsPlanar) {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) :
    StateCircles.numCircles D.edge (statePairing (D.smooth fun _ => true)
          (D.smooth fun _ => false) (Prod.fst : D.Dart → D.Crossing)
          (Finset.univ.filter fun c => (D.isOver (c, 0) != χ (c, 0)) = true)) +
        StateCircles.numCircles D.edge (statePairing (D.smooth fun _ => false)
          (D.smooth fun _ => true) (Prod.fst : D.Dart → D.Crossing)
          (Finset.univ.filter fun c => (D.isOver (c, 0) != χ (c, 0)) = true)) =
      Fintype.card D.Crossing + 2 * Nat.card (Quotient (connSetoid D.edge
        (D.smooth fun _ => true) (D.smooth fun _ => false))) := by
  have e0 : (Finset.univ.filter fun c : D.Crossing => (D.isOver (c, 0) != χ (c, 0)) = true) =
      (Finset.univ.filter fun c => (D.isOver (c, 0) != χ (c, 0)) = false)ᶜ := by
    ext c
    simp
  have e1 : D.smooth (fun c => D.isOver (c, 0) != χ (c, 0)) =
      statePairing (D.smooth fun _ => true) (D.smooth fun _ => false)
        (Prod.fst : D.Dart → D.Crossing)
        (Finset.univ.filter fun c => (D.isOver (c, 0) != χ (c, 0)) = true) := by
    rw [e0, statePairing_compl]
    exact D.smooth_eq_statePairing fun c => D.isOver (c, 0) != χ (c, 0)
  have e2 := D.smooth_eq_statePairing fun c => !(D.isOver (c, 0) != χ (c, 0))
  have e3 : (Finset.univ.filter fun c : D.Crossing => (!(D.isOver (c, 0) != χ (c, 0))) = false) =
      Finset.univ.filter fun c => (D.isOver (c, 0) != χ (c, 0)) = true := by
    refine Finset.filter_congr fun c _ => ?_
    cases (D.isOver (c, 0) != χ (c, 0)) <;> simp
  rw [e3] at e2
  rw [← e1, ← e2, ← numFaces_eq_of_checkerboard h1 h2, connSetoid_comm, D.card_connSetoid,
    Fintype.card_fin]
  exact h

/-- If the two smoothing arcs of a state at a crossing lie on one circle, all four darts of the
crossing lie on it. -/
theorem dartCircle_eq_of_opp (D : PD) {t : D.State} {c : D.Crossing} {k : ZMod 4}
    (h : D.dartCircle t (c, k) = D.dartCircle t (c, k + 2)) (i j : ZMod 4) :
    D.dartCircle t (c, i) = D.dartCircle t (c, j) := by
  have h0 := (D.dartCircle_opp_iff_zero t c k).1 h
  have key : ∀ i : ZMod 4, D.dartCircle t (c, i) = D.dartCircle t (c, 0) := by
    intro i
    rcases D.dartCircle_pair_zero t c i with ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact e.trans h0.symm
  rw [key i, key j]

/-- The dart `1` of a crossing lies on the undercrossing strand when the dart `0` lies on the
overcrossing strand, and the dart `0` does otherwise. -/
theorem isOver_under (D : PD) (c : D.Crossing) :
    D.isOver (c, if D.isOver (c, 0) then (1 : ZMod 4) else 0) = false := by
  cases h0 : D.isOver (c, 0)
  · simpa using h0
  · have h := D.isOver_rot c 0
    rw [h0] at h
    simpa using h

end PD

end Diagram

namespace KhovanovB

open Diagram StateCircles CubeCommutes

variable {D : PD}

/-- **The two surgery arcs of a ladybug configuration lie on opposite sides.**  Let `χ` be a
checkerboard colouring of a planar code.  At a crossing the colouring and the over and under
labels agree at all four darts or differ at all four; this records the colour of the region in
which the surgery arc of the `0`-smoothing runs.  For a ladybug configuration the two crossings
are of different kinds: two surgery arcs whose ends alternate along a circle cannot run on the
same side of it. -/
theorem LadybugFace.checkerboard_ne (h : D.IsPlanar) {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d) {s : D.State}
    {a b : D.Crossing} (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false)
    (hall : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j))
    (hne : D.dartCircle (Function.update s a true) (b, 0) ≠
      D.dartCircle (Function.update s a true) (b, 2)) :
    (D.isOver (a, 0) != χ (a, 0)) ≠ (D.isOver (b, 0) != χ (b, 0)) := by
  intro heq
  have hSP := D.isSmoothingPair.symm
  have hU := h.numCircles_checkerboard h1 h2
  have hT : ∀ t : D.State, statePairing (D.smooth fun _ => true) (D.smooth fun _ => false)
      (Prod.fst : D.Dart → D.Crossing) (Finset.univ.filter fun c => t c = true) = D.smooth t := by
    intro t
    have e : (Finset.univ.filter fun c => t c = true) =
        (Finset.univ.filter fun c => t c = false)ᶜ := by
      ext c
      simp
    rw [e, statePairing_compl]
    exact (D.smooth_eq_statePairing t).symm
  have haT : a ∉ Finset.univ.filter fun c => s c = true := by simp [hsa]
  have hbT : b ∉ Finset.univ.filter fun c => s c = true := by simp [hsb]
  -- each of the two crossings alone splits the circle
  have hsplit : ∀ y : D.Crossing, y ∉ (Finset.univ.filter fun c => s c = true) →
      (∀ i j : ZMod 4, D.dartCircle s (y, i) = D.dartCircle s (y, j)) →
      numCircles D.edge (statePairing (D.smooth fun _ => true) (D.smooth fun _ => false)
          (Prod.fst : D.Dart → D.Crossing) (insert y (Finset.univ.filter fun c => s c = true))) =
        numCircles D.edge (statePairing (D.smooth fun _ => true) (D.smooth fun _ => false)
          (Prod.fst : D.Dart → D.Crossing) (Finset.univ.filter fun c => s c = true)) + 1 := by
    intro y hyT hy
    have hloop : circleSetoid D.edge (statePairing (D.smooth fun _ => true)
        (D.smooth fun _ => false) (Prod.fst : D.Dart → D.Crossing)
        (Finset.univ.filter fun c => s c = true)) (y, 0) (D.smooth (fun _ => true) (y, 0)) := by
      rw [hT, D.circleSetoid_iff_dartCircle, D.smooth_apply]
      exact hy _ _
    have hle := Setoid.card_quotient_le_of_le
      (hSP.circleSetoid_insert_le (y := y) (d := (y, 0)) rfl hyT hloop)
    have hne' := hSP.numCircles_insert_ne _ hU (Finset.univ.filter fun c => s c = true) hyT
    have hup := hSP.numCircles_insert_le (Finset.univ.filter fun c => s c = true) y
    unfold numCircles at hne' hup ⊢
    omega
  have ha := hsplit a haT fun i j => (hall i 0).trans (hall j 0).symm
  have hb := hsplit b hbT fun i j => (hall 0 i).symm.trans (hall 0 j)
  -- on one side both would split, one after the other
  have hpure : (∀ y ∈ ({a, b} : Finset D.Crossing),
        y ∈ Finset.univ.filter fun c => (D.isOver (c, 0) != χ (c, 0)) = true) ∨
      ∀ y ∈ ({a, b} : Finset D.Crossing),
        y ∉ Finset.univ.filter fun c => (D.isOver (c, 0) != χ (c, 0)) = true := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, forall_eq_or_imp, forall_eq]
    rw [heq]
    cases (D.isOver (b, 0) != χ (b, 0)) <;> simp
  have key := hSP.numCircles_union_of_pure _ hU (Finset.univ.filter fun c => s c = true) {a, b}
    (by
      rw [Finset.disjoint_left]
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact haT
      · exact hbT)
    hpure (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ha
      · exact hb)
  rw [Finset.card_pair hab] at key
  -- but after the first, the second merges the two circles again
  have hbT' : b ∉ insert a (Finset.univ.filter fun c => s c = true) := by
    simp [hsb, hab.symm]
  have hsw := (hSP.switch hbT' (d := (b, 0)) rfl).2.2 (by
    rw [← D.filter_update_true, hT, D.circleSetoid_iff_dartCircle]
    intro hc
    apply hne
    rw [hc, ← D.dartCircle_smooth (Function.update s a true) (D.smooth (fun _ => true) (b, 0))]
    have e : D.smooth (Function.update s a true) (D.smooth (fun _ => true) (b, 0)) =
        D.smooth (fun _ => false) (D.smooth (fun _ => true) (b, 0)) := by
      rw [D.smooth_apply (fun _ => true), D.smooth_apply, D.smooth_apply (fun _ => false),
        Function.update_of_ne hab.symm, hsb]
    rw [e, D.smooth_false_smooth_true]
    rfl)
  have e : (Finset.univ.filter fun c => s c = true) ∪ {a, b} =
      insert b (insert a (Finset.univ.filter fun c => s c = true)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [e] at key
  omega

/-- **The side of the surgery arcs.**  A planar code has a two-colouring of its crossings that
takes different values at the two crossings of every ladybug configuration. -/
theorem LadybugFace.exists_sides (h : D.IsPlanar) :
    ∃ W : D.Crossing → Bool, ∀ (s : D.State) (a b : D.Crossing), a ≠ b → s a = false →
      s b = false → (∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j)) →
      D.dartCircle (Function.update s a true) (b, 0) ≠
        D.dartCircle (Function.update s a true) (b, 2) → W a ≠ W b := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  exact ⟨fun c => D.isOver (c, 0) != χ (c, 0), fun _ _ _ hab hsa hsb hall hne =>
    LadybugFace.checkerboard_ne h h1 h2 hab hsa hsb hall hne⟩

/-- **The right pair does not depend on the crossing from which it is located.**  Let the
crossings `a` and `b` of a planar code form a ladybug configuration in the state `s`, and let
`(a, i)` and `(b, j)` be darts of the undercrossing strands; these are the darts through which
the arcs of the right pair leave the two crossings.  Then the circles through `(a, i)` and
`(b, j)` agree after the surgery at `a` exactly when they agree after the surgery at `b`: the
matching of the circles located from `a` is the matching located from `b`. -/
theorem LadybugFace.dartCircle_under_iff (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false)
    (hall : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j))
    (hne : D.dartCircle (Function.update s a true) (b, 0) ≠
      D.dartCircle (Function.update s a true) (b, 2)) {i j : ZMod 4}
    (hi : D.isOver (a, i) = false) (hj : D.isOver (b, j) = false) :
    D.dartCircle (Function.update s a true) (a, i) =
        D.dartCircle (Function.update s a true) (b, j) ↔
      D.dartCircle (Function.update s b true) (a, i) =
        D.dartCircle (Function.update s b true) (b, j) := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  have hW := LadybugFace.checkerboard_ne h h1 h2 hab hsa hsb hall hne
  -- the under darts at the two crossings have different colours
  have ca := D.isOver_eq_xor_checkerboard h1 h2 (a, i)
  have cb := D.isOver_eq_xor_checkerboard h1 h2 (b, j)
  rw [hi] at ca
  rw [hj] at cb
  have hχ1 : χ (b, j + 1) = χ (a, i) := by
    have hr : χ (b, j + 1) = !χ (b, j) := D.checkerboard_rot h1 h2 (b, j)
    rw [hr]
    revert hW ca cb
    generalize (D.isOver (a, 0) != χ (a, 0)) = ta
    generalize (D.isOver (b, 0) != χ (b, 0)) = tb
    change ta ≠ tb → false = (ta != χ (a, i)) → false = (tb != χ (b, j)) → _
    cases ta <;> cases tb <;> cases χ (a, i) <;> cases χ (b, j) <;> simp
  have hχ3 : χ (b, j + 1 + 2) = χ (a, i) := (D.checkerboard_opp h1 h2 (b, j + 1)).trans hχ1
  have hχa2 : χ (a, i + 2) = χ (a, i) := D.checkerboard_opp h1 h2 (a, i)
  -- the smoothing arc through the under dart at `b`, before and after the surgery at `b`
  have e1 : D.smooth (Function.update s a true) (b, j) = (b, j + 1) := by
    unfold PD.smooth
    rw [if_pos]
    rw [hj, Function.update_of_ne hab.symm, hsb]
  have e2 : D.smooth (Function.update s b true) (b, j) = (b, j + 1 + 2) := by
    have hz : ∀ k : ZMod 4, k - 1 = k + 1 + 2 := by decide
    unfold PD.smooth
    rw [if_neg, hz]
    rw [hj, Function.update_self]
    exact Bool.false_ne_true
  rw [← D.dartCircle_smooth (Function.update s a true) (b, j), e1,
    ← D.dartCircle_smooth (Function.update s b true) (b, j), e2,
    D.dartCircle_update_eq_iff_sameCycle h1 h2 s a hsa i rfl hχ1,
    D.dartCircle_update_eq_iff_sameCycle h1 h2 s b hsb (j + 1) hχ1.symm (hχ3.trans hχ1.symm)]
  refine Equiv.Perm.sameCycle_swap_mul_of_interleaved (PD.nodup_opposite_darts hab i (j + 1)) ?_ ?_
    ?_ ?_
  · exact (D.dartCircle_eq_iff_sameCycle h1 h2 s hχa2.symm).1
      ((hall i 0).trans (hall (i + 2) 0).symm)
  · exact (D.dartCircle_eq_iff_sameCycle h1 h2 s hχ1.symm).1 (hall i (j + 1))
  · exact (D.dartCircle_eq_iff_sameCycle h1 h2 s (hχ1.trans hχ3.symm)).1
      ((hall 0 (j + 1)).symm.trans (hall 0 (j + 1 + 2)))
  · rw [← D.dartCircle_update_eq_iff_sameCycle h1 h2 s a hsa i hχ1 hχ3,
      D.dartCircle_opp_iff_zero]
    exact hne

/-- One half of `KhovanovB.LadybugFace.matched_symm`: circles that contain one and the same arc
of the right pair located from `a` contain one and the same arc of the right pair located from
`b`. -/
theorem LadybugFace.matched_swap (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false)
    (hall : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j))
    (hne : D.dartCircle (Function.update s a true) (b, 0) ≠
      D.dartCircle (Function.update s a true) (b, 2))
    {Z₁ : D.Circle (Function.update s a true)} {Z₂ : D.Circle (Function.update s b true)}
    (hm : ∃ i : ZMod 4, D.smooth s (a, i) = (a, i + 1) ∧
      Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
      Z₂ = D.dartCircle (Function.update s b true) (a, i)) :
    ∃ i : ZMod 4, D.smooth s (b, i) = (b, i + 1) ∧
      Z₂ = D.dartCircle (Function.update s b true) (b, i) ∧
      Z₁ = D.dartCircle (Function.update s a true) (b, i) := by
  obtain ⟨i, hi, rfl, rfl⟩ := hm
  have hi' : D.isOver (a, i) = false := ((LadybugFace.smooth_eq_succ_iff s a i).1 hi).trans hsa
  have hj0 : D.isOver (b, if D.isOver (b, 0) then (1 : ZMod 4) else 0) = false := D.isOver_under b
  generalize (if D.isOver (b, 0) then (1 : ZMod 4) else 0) = j at hj0
  have hj2 : D.isOver (b, j + 2) = false := (LadybugFace.isOver_add_two D b j).trans hj0
  -- the surgery at `a` cuts the circle into the circles through the two under darts at `b`
  have R : Refines (D.circleOf (Function.update s a true)) (D.circleOf s)
      (D.edgeOf (a, i)) (D.edgeOf (a, i + 2)) :=
    (h.mergeOrSplit_dart s a hsa i).resolve_left fun R =>
      R.1 ((hall i 0).trans (hall (i + 2) 0).symm)
  have hb : D.dartCircle (Function.update s a true) (b, j) ≠
      D.dartCircle (Function.update s a true) (b, j + 2) :=
    fun e => hne ((D.dartCircle_opp_iff_zero _ b j).1 e)
  have c1 := (R.coarse_eq_iff (D.edgeOf (b, j))).1 (hall i j).symm
  have c2 := (R.coarse_eq_iff (D.edgeOf (b, j + 2))).1 (hall i (j + 2)).symm
  have key : ∃ r : ZMod 4, D.isOver (b, r) = false ∧
      D.dartCircle (Function.update s a true) (a, i) =
        D.dartCircle (Function.update s a true) (b, r) := by
    rcases c1 with c1 | c1
    · exact ⟨j, hj0, c1.symm⟩
    · rcases c2 with c2 | c2
      · exact ⟨j + 2, hj2, c2.symm⟩
      · exact absurd (c1.trans c2.symm) hb
  obtain ⟨r, hr, e⟩ := key
  refine ⟨r, (LadybugFace.smooth_eq_succ_iff s b r).2 (hr.trans hsb.symm), ?_, e⟩
  exact (LadybugFace.dartCircle_under_iff h hab hsa hsb hall hne hi' hr).1 e

/-- **The ladybug matching does not depend on the crossing from which the right pair is
located.**  For a ladybug configuration of the crossings `a` and `b` of a planar code, two
circles are matched by the right pair located from `a` exactly when they are matched by the
right pair located from `b`. -/
theorem LadybugFace.matched_symm (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false)
    (hall : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j))
    (hne : D.dartCircle (Function.update s a true) (b, 0) ≠
      D.dartCircle (Function.update s a true) (b, 2))
    (Z₁ : D.Circle (Function.update s a true)) (Z₂ : D.Circle (Function.update s b true)) :
    (∃ i : ZMod 4, D.smooth s (a, i) = (a, i + 1) ∧
        Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
        Z₂ = D.dartCircle (Function.update s b true) (a, i)) ↔
      ∃ i : ZMod 4, D.smooth s (b, i) = (b, i + 1) ∧
        Z₂ = D.dartCircle (Function.update s b true) (b, i) ∧
        Z₁ = D.dartCircle (Function.update s a true) (b, i) :=
  ⟨LadybugFace.matched_swap h hab hsa hsb hall hne,
    LadybugFace.matched_swap h hab.symm hsb hsa (fun i j => (hall j i).symm)
      (LadybugFace.ne_swap h hab hsa hsb hall hne)⟩

/-- **Ladybug faces of the cube of a planar code.**  Let `a` and `b` be two crossings with the
`0`-smoothing in the state `s` of a planar code, and mark the two strands at `a` by the arcs
ending at two opposite darts.  The surgery at `a` cuts a circle of `s` and joins two circles of
the state with the smoothing at `b` changed exactly when `b` and `a` form a ladybug
configuration in `s`. -/
theorem ladybug_circleOf_iff (h : D.IsPlanar) {s : D.State} {a b : D.Crossing} (hab : a ≠ b)
    (hsa : s a = false) (hsb : s b = false) (k : ZMod 4) :
    CubeChains.Ladybug (D.circleOf s) (D.circleOf (Function.update s b true))
        (D.edgeOf (a, k)) (D.edgeOf (a, k + 2)) ↔
      b ≠ a ∧ s b = false ∧ s a = false ∧
        (∀ i j : ZMod 4, D.dartCircle s (b, i) = D.dartCircle s (a, j)) ∧
        D.dartCircle (Function.update s b true) (a, 0) ≠
          D.dartCircle (Function.update s b true) (a, 2) := by
  constructor
  · rintro ⟨e1, e2⟩
    have e1' : D.dartCircle s (a, k) = D.dartCircle s (a, k + 2) := e1
    have R : Refines (D.circleOf (Function.update s b true)) (D.circleOf s)
        (D.edgeOf (b, 0)) (D.edgeOf (b, 0 + 2)) :=
      (h.mergeOrSplit_dart s b hsb 0).resolve_left fun R => e2 (R.of_fine_eq e1)
    have hb : D.dartCircle s (b, 0) = D.dartCircle s (b, 0 + 2) := R.2.1
    have hak : D.dartCircle s (a, k) = D.dartCircle s (b, 0) := by
      rcases (R.2.2 (D.edgeOf (a, k)) (D.edgeOf (a, k + 2))).1 e1 with e | ⟨e, -⟩
      · exact absurd e e2
      · exact (R.coarse_eq_iff _).2 e
    refine ⟨hab.symm, hsb, hsa, fun i j => ?_, ?_⟩
    · rw [D.dartCircle_eq_of_opp hb i 0, D.dartCircle_eq_of_opp e1' j k, hak]
    · intro e
      exact e2 ((D.dartCircle_opp_iff_zero _ a k).2 e)
  · rintro ⟨-, -, -, hall, hne⟩
    refine ⟨(hall 0 k).symm.trans (hall 0 (k + 2)), fun e => hne ?_⟩
    exact (D.dartCircle_opp_iff_zero _ a k).1 e

/-- **The right pair, on the faces of the cube.**  On a ladybug face of the cube of a planar
code, spanned by the crossings `a` and `b`, the arcs at under darts of `a` and of `b` lie on one
circle after the surgery at `a` exactly when they do after the surgery at `b`. -/
theorem circleOf_under_iff_of_ladybug (h : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false) {i j : ZMod 4}
    (hi : D.isOver (a, i) = false) (hj : D.isOver (b, j) = false)
    (hl : CubeChains.Ladybug (D.circleOf s) (D.circleOf (Function.update s b true))
      (D.edgeOf (a, i)) (D.edgeOf (a, i + 2))) :
    D.circleOf (Function.update s a true) (D.edgeOf (a, i)) =
        D.circleOf (Function.update s a true) (D.edgeOf (b, j)) ↔
      D.circleOf (Function.update s b true) (D.edgeOf (a, i)) =
        D.circleOf (Function.update s b true) (D.edgeOf (b, j)) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := (ladybug_circleOf_iff h hab hsa hsb i).1 hl
  have key := LadybugFace.dartCircle_under_iff h k1 k2 k3 k4 k5 hj hi
  exact ⟨fun e => (key.2 e.symm).symm, fun e => (key.1 e.symm).symm⟩

/-- **The sides, on the faces of the cube.**  A planar code has a two-colouring of its crossings
that takes different values at the two crossings of every ladybug face of its cube. -/
theorem exists_sides_of_ladybug (h : D.IsPlanar) :
    ∃ W : D.Crossing → Bool, ∀ (s : D.State) (a b : D.Crossing) (k : ZMod 4), a ≠ b →
      s a = false → s b = false →
      CubeChains.Ladybug (D.circleOf s) (D.circleOf (Function.update s b true))
        (D.edgeOf (a, k)) (D.edgeOf (a, k + 2)) → W a ≠ W b := by
  obtain ⟨W, hW⟩ := LadybugFace.exists_sides h
  refine ⟨W, fun s a b k hab hsa hsb hl => ?_⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := (ladybug_circleOf_iff h hab hsa hsb k).1 hl
  exact (hW s b a k1 k2 k3 k4 k5).symm

/-- **The cube of resolutions of a planar code is a ladybug cube.**  Mark the two strands at
every crossing by the arcs ending at its two under darts.  Then the cube of resolutions of a
planar code satisfies the hypotheses `CubeChains.IsLadybugCube` of the quiver of labellings:
every circle contains an arc, every edge merges two circles or cuts one in two, the matching of
paths is defined around every face, and a colouring of the crossings tells apart the two
crossings of every ladybug face. -/
theorem isLadybugCube (h : D.IsPlanar) :
    CubeChains.IsLadybugCube D.circleOf
      (fun c => D.edgeOf (c, if D.isOver (c, 0) then (1 : ZMod 4) else 0))
      (fun c => D.edgeOf (c, (if D.isOver (c, 0) then (1 : ZMod 4) else 0) + 2)) := by
  refine CubeChains.isLadybugCube_of D.circleOf_surjective
    (fun s c hc => h.mergeOrSplit_dart s c hc _)
    (fun s a b hab hsa hsb hl =>
      circleOf_under_iff_of_ladybug h hab hsa hsb (D.isOver_under a) (D.isOver_under b) hl) ?_
  obtain ⟨W, hW⟩ := exists_sides_of_ladybug h
  exact ⟨W, fun s a b hab hsa hsb hl => hW s a b _ hab hsa hsb hl⟩

end KhovanovB
