/-
The mirror image and the reverse of a Gauss diagram.
-/
import Canon.Lemmas.GaussDiagram.Crossings

/-!
# The mirror image and the reverse of a Gauss diagram  It defines two operations on Gauss diagrams and shows what they do to
recorded crossing data, in the sense of the header of `Canon.Lemmas.GaussDiagram.Crossings`.

* `GaussDiagramB.mirror`: every arrow is reversed and every sign is changed.  If `G` records
  crossing data, then `G.mirror` records the data in which the upper and the lower branch of every
  crossing are exchanged and every sign is changed (`GaussDiagramB.exists_mirror_of_crossings`).
* `GaussDiagramB.reverse`: every circle is run through in the opposite direction.  If `G` records
  crossing data of period `2π`, then `G.reverse` records the data read at the opposite parameters
  (`GaussDiagramB.exists_reverse_of_crossings`).

For the Gauss diagram of a knot diagram these are the effects of taking the mirror image of the
knot and of reversing it.
-/

open Set

namespace GaussDiagramB

variable {n : ℕ}

/-- The other end of the same arrow: the head for the tail and the tail for the head. -/
def otherEnd {m : ℕ} (e : Fin m × Bool) : Fin m × Bool := (e.1, !e.2)

/-- Taking the other end twice gives back the end. -/
theorem otherEnd_otherEnd {m : ℕ} (e : Fin m × Bool) : otherEnd (otherEnd e) = e := by
  simp [otherEnd]

/-- Distinct ends have distinct other ends. -/
theorem otherEnd_injective {m : ℕ} : Function.Injective (otherEnd (m := m)) :=
  Function.LeftInverse.injective otherEnd_otherEnd

/-- Every cyclic word is the cyclic word of a list. -/
theorem exists_list_eq_cycle {α : Type*} (c : Cycle α) : ∃ l : List α, c = (l : Cycle α) :=
  Quotient.inductionOn' c fun l => ⟨l, rfl⟩

/-- An end lies on a cyclic word of other ends exactly when its other end lies on the word. -/
theorem mem_map_otherEnd {m : ℕ} (c : Cycle (Fin m × Bool)) (e : Fin m × Bool) :
    e ∈ c.map otherEnd ↔ otherEnd e ∈ c := by
  obtain ⟨l, rfl⟩ := exists_list_eq_cycle c
  rw [Cycle.map_coe, Cycle.mem_coe_iff, Cycle.mem_coe_iff, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [otherEnd_otherEnd]
  · intro h
    exact ⟨otherEnd e, h, otherEnd_otherEnd e⟩

/-- The mirror image of a Gauss diagram: every arrow is reversed, its tail and its head change
places, and every sign is changed. -/
def mirror (G : GaussDiagramB n) : GaussDiagramB n where
  arrows := G.arrows
  circle i := (G.circle i).map otherEnd
  nodup i := by
    have h := G.nodup i
    obtain ⟨l, hl⟩ := exists_list_eq_cycle (G.circle i)
    rw [hl] at h ⊢
    rw [Cycle.map_coe, Cycle.nodup_coe_iff]
    exact (Cycle.nodup_coe_iff.mp h).map otherEnd_injective
  mem_iff e := by
    obtain ⟨i, hi⟩ := G.mem_iff (otherEnd e)
    exact ⟨i, fun j => by rw [mem_map_otherEnd, hi j]⟩
  sign a := -G.sign a

/-- The reverse of a Gauss diagram: every circle is run through in the opposite direction, the
arrows and their signs are kept. -/
def reverse (G : GaussDiagramB n) : GaussDiagramB n where
  arrows := G.arrows
  circle i := (G.circle i).reverse
  nodup i := Cycle.nodup_reverse_iff.mpr (G.nodup i)
  mem_iff e := by
    obtain ⟨i, hi⟩ := G.mem_iff e
    exact ⟨i, fun j => by rw [Cycle.mem_reverse_iff, hi j]⟩
  sign := G.sign

/-- The mirror image of the mirror image of a Gauss diagram is the diagram. -/
theorem mirror_mirror (G : GaussDiagramB n) : G.mirror.mirror = G := by
  cases G with
  | mk arrows circle nodup mem_iff sign =>
    simp only [mirror, neg_neg]
    congr
    funext i
    obtain ⟨l, hl⟩ := exists_list_eq_cycle (circle i)
    rw [hl, Cycle.map_coe, Cycle.map_coe, List.map_map]
    have : (otherEnd ∘ otherEnd : Fin arrows × Bool → Fin arrows × Bool) = id :=
      funext otherEnd_otherEnd
    rw [this, List.map_id]

/-- The reverse of the reverse of a Gauss diagram is the diagram. -/
theorem reverse_reverse (G : GaussDiagramB n) : G.reverse.reverse = G := by
  cases G with
  | mk arrows circle nodup mem_iff sign =>
    simp only [reverse, Cycle.reverse_reverse]

/-- The mirror image of a Gauss diagram has the opposite writhe. -/
theorem writhe_mirror (G : GaussDiagramB n) : G.mirror.writhe = -G.writhe := by
  show ∑ a : Fin G.arrows, ((-G.sign a : ℤˣ) : ℤ) = -∑ a : Fin G.arrows, (G.sign a : ℤ)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => Units.val_neg _

/-- The reverse of a Gauss diagram has the same writhe. -/
theorem writhe_reverse (G : GaussDiagramB n) : G.reverse.writhe = G.writhe := rfl

/-- Exchanging the two branches of every crossing mirrors the Gauss diagram.  Let the Gauss
diagram `G` record the crossing data `cross`, `pos`, and let `cross'`, `pos'` be the data with the
upper and the lower branch of every crossing exchanged and every sign changed: `cross' i s j t`
holds exactly when `cross j t i s` does, and then `pos' i s j t` holds exactly when `pos j t i s`
fails.  Then the mirror image of `G` records `cross'`, `pos'`. -/
theorem exists_mirror_of_crossings {cross pos cross' pos' : Fin n → ℝ → Fin n → ℝ → Prop}
    (hc : ∀ i s j t, cross' i s j t ↔ cross j t i s)
    (hp : ∀ i s j t, cross j t i s → (pos' i s j t ↔ ¬ pos j t i s))
    (G : GaussDiagramB n)
    (hG : ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross i (θ (a, false)) j (θ (a, true)) ∧
            (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) :
    ∃ (ends : Fin n → List (Fin G.mirror.arrows × Bool)) (θ : Fin G.mirror.arrows × Bool → ℝ),
      (∀ i, G.mirror.circle i = (ends i : Cycle (Fin G.mirror.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross' i (θ (a, false)) j (θ (a, true)) ∧
            (G.mirror.sign a = 1 ↔ pos' i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross' i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  obtain ⟨ends, θ, h1, h2, h3, h4, h5⟩ := hG
  have hmem : ∀ (e : Fin G.arrows × Bool) (i : Fin n),
      e ∈ (ends i).map otherEnd ↔ otherEnd e ∈ ends i := by
    intro e i
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [otherEnd_otherEnd]
    · intro h
      exact ⟨otherEnd e, h, otherEnd_otherEnd e⟩
  refine ⟨fun i => (ends i).map otherEnd, fun e => θ (otherEnd e), fun i => ?_, fun i => ?_,
    fun e => h3 _, fun a i j hi hj => ?_, fun i s j t hs hs' ht ht' hcr => ?_⟩
  · show (G.circle i).map otherEnd = ((ends i).map otherEnd : Cycle (Fin G.arrows × Bool))
    rw [h1 i, Cycle.map_coe]
  · show List.Pairwise (fun e e' => θ (otherEnd e) < θ (otherEnd e')) ((ends i).map otherEnd)
    rw [List.pairwise_map]
    refine (h2 i).imp ?_
    intro e e' h
    rwa [otherEnd_otherEnd, otherEnd_otherEnd]
  · have hi' : (a, true) ∈ ends i := (hmem _ i).mp hi
    have hj' : (a, false) ∈ ends j := (hmem _ j).mp hj
    obtain ⟨hcr, hsg⟩ := h4 a j i hj' hi'
    refine ⟨(hc _ _ _ _).mpr hcr, ?_⟩
    show -G.sign a = 1 ↔ pos' i (θ (a, true)) j (θ (a, false))
    rw [hp _ _ _ _ hcr, ← hsg]
    rcases Int.units_eq_one_or (G.sign a) with h | h <;> rw [h] <;> decide
  · obtain ⟨a, ha, ha', hθ, hθ'⟩ := h5 j t i s ht ht' hs hs' ((hc _ _ _ _).mp hcr)
    exact ⟨a, (hmem _ i).mpr ha', (hmem _ j).mpr ha, hθ', hθ⟩

/-- Reversal of a list of points of a circle.  Let the parameters `θ e`, in `[0, 2π)`, increase
strictly along the list `l`.  The opposite point of the circle has the parameter `0` if `θ e = 0`
and `2π - θ e` otherwise.  Then some list `l'` has the same entries as `l`, its cyclic word is the
reverse of the cyclic word of `l`, and the parameters of the opposite points increase strictly
along `l'`. -/
theorem exists_reverse_list {α : Type*} (θ : α → ℝ) (l : List α)
    (hl : l.Pairwise fun e e' => θ e < θ e') (hθ : ∀ e ∈ l, 0 ≤ θ e ∧ θ e < 2 * Real.pi) :
    ∃ l' : List α, (l' : Cycle α) = (l : Cycle α).reverse ∧ (∀ e, e ∈ l' ↔ e ∈ l) ∧
      l'.Pairwise fun e e' => (if θ e = 0 then 0 else 2 * Real.pi - θ e) <
        (if θ e' = 0 then 0 else 2 * Real.pi - θ e') := by
  -- the key inequality
  have key : ∀ a b : α, θ a ≠ 0 → 0 ≤ θ a → θ a < θ b →
      (if θ b = 0 then 0 else 2 * Real.pi - θ b) < (if θ a = 0 then 0 else 2 * Real.pi - θ a) := by
    intro a b ha ha0 hab
    have hb : θ b ≠ 0 := by
      intro h
      rw [h] at hab
      exact absurd hab (not_lt.mpr ha0)
    rw [if_neg ha, if_neg hb]
    linarith
  cases l with
  | nil => exact ⟨[], rfl, fun e => Iff.rfl, List.Pairwise.nil⟩
  | cons x xs =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
    have hx0 : 0 ≤ θ x := (hθ x List.mem_cons_self).1
    have hpos : ∀ y ∈ xs, 0 < θ y := fun y hy => lt_of_le_of_lt hx0 (hx y hy)
    have hrev : xs.reverse.Pairwise fun e e' => (if θ e = 0 then 0 else 2 * Real.pi - θ e) <
        (if θ e' = 0 then 0 else 2 * Real.pi - θ e') := by
      rw [List.pairwise_reverse]
      exact hxs.imp_of_mem fun {a b} ha _ hab => key a b (ne_of_gt (hpos a ha)) (hpos a ha).le hab
    by_cases h0 : θ x = 0
    · refine ⟨x :: xs.reverse, ?_, fun e => by simp, List.pairwise_cons.mpr ⟨?_, hrev⟩⟩
      · rw [Cycle.reverse_coe, Cycle.coe_eq_coe, List.reverse_cons]
        exact List.isRotated_append (l := [x]) (l' := xs.reverse)
      · intro y hy
        have hy' : y ∈ xs := List.mem_reverse.mp hy
        rw [if_pos h0, if_neg (ne_of_gt (hpos y hy'))]
        linarith [(hθ y (List.mem_cons_of_mem x hy')).2]
    · refine ⟨(x :: xs).reverse, by rw [Cycle.reverse_coe], fun e => List.mem_reverse, ?_⟩
      rw [List.pairwise_reverse]
      refine List.pairwise_cons.mpr ⟨fun y hy => key x y h0 hx0 (hx y hy), ?_⟩
      exact hxs.imp_of_mem fun {a b} ha _ hab => key a b (ne_of_gt (hpos a ha)) (hpos a ha).le hab

/-- Running through every circle in the opposite direction reverses the Gauss diagram.  Let the
Gauss diagram `G` record the crossing data `cross`, `pos`, which have period `2π` in both
parameters, and let `cross'`, `pos'` be the same data read at the opposite parameters:
`cross' i s j t` holds exactly when `cross i (-s) j (-t)` does, and then `pos' i s j t` holds
exactly when `pos i (-s) j (-t)` does.  Then the reverse of `G` records `cross'`, `pos'`. -/
theorem exists_reverse_of_crossings {cross pos cross' pos' : Fin n → ℝ → Fin n → ℝ → Prop}
    (hc : ∀ i s j t, cross' i s j t ↔ cross i (-s) j (-t))
    (hp : ∀ i s j t, cross i (-s) j (-t) → (pos' i s j t ↔ pos i (-s) j (-t)))
    (hper : ∀ i s j t, (cross i (s + 2 * Real.pi) j t ↔ cross i s j t) ∧
      (cross i s j (t + 2 * Real.pi) ↔ cross i s j t))
    (hpper : ∀ i s j t, (pos i (s + 2 * Real.pi) j t ↔ pos i s j t) ∧
      (pos i s j (t + 2 * Real.pi) ↔ pos i s j t))
    (G : GaussDiagramB n)
    (hG : ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross i (θ (a, false)) j (θ (a, true)) ∧
            (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) :
    ∃ (ends : Fin n → List (Fin G.reverse.arrows × Bool))
      (θ : Fin G.reverse.arrows × Bool → ℝ),
      (∀ i, G.reverse.circle i = (ends i : Cycle (Fin G.reverse.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross' i (θ (a, false)) j (θ (a, true)) ∧
            (G.reverse.sign a = 1 ↔ pos' i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross' i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  obtain ⟨ends, θ, h1, h2, h3, h4, h5⟩ := hG
  have hpi := Real.pi_pos
  -- the parameter of the opposite point
  set ν : ℝ → ℝ := fun x => if x = 0 then 0 else 2 * Real.pi - x with hν
  have hν1 : ∀ x, 0 ≤ x → x < 2 * Real.pi → 0 ≤ ν x ∧ ν x < 2 * Real.pi := by
    intro x hx hx'
    by_cases h0 : x = 0
    · simp only [hν, if_pos h0]
      exact ⟨le_refl _, by linarith⟩
    · simp only [hν, if_neg h0]
      have : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
      exact ⟨by linarith, by linarith⟩
  have hν2 : ∀ x, 0 ≤ x → x < 2 * Real.pi → ν (ν x) = x := by
    intro x hx hx'
    by_cases h0 : x = 0
    · simp [hν, h0]
    · have h1 : 2 * Real.pi - x ≠ 0 := by
        intro h
        linarith
      simp [hν, h0, h1]
  have hν3 : ∀ x, -ν x = x ∨ -ν x + 2 * Real.pi = x := by
    intro x
    by_cases h0 : x = 0
    · left
      simp [hν, h0]
    · right
      simp only [hν, if_neg h0]
      ring
  -- crossings and signs at opposite parameters
  have hcross : ∀ i s j t, cross i (-ν s) j (-ν t) ↔ cross i s j t := by
    intro i s j t
    rcases hν3 s with hs | hs <;> rcases hν3 t with ht | ht
    · rw [hs, ht]
    · rw [hs, ← (hper i s j (-ν t)).2, ht]
    · rw [← (hper i (-ν s) j (-ν t)).1, hs, ht]
    · rw [← (hper i (-ν s) j (-ν t)).1, hs, ← (hper i s j (-ν t)).2, ht]
  have hposs : ∀ i s j t, pos i (-ν s) j (-ν t) ↔ pos i s j t := by
    intro i s j t
    rcases hν3 s with hs | hs <;> rcases hν3 t with ht | ht
    · rw [hs, ht]
    · rw [hs, ← (hpper i s j (-ν t)).2, ht]
    · rw [← (hpper i (-ν s) j (-ν t)).1, hs, ht]
    · rw [← (hpper i (-ν s) j (-ν t)).1, hs, ← (hpper i s j (-ν t)).2, ht]
  choose ends' he1 he2 he3 using fun i =>
    exists_reverse_list θ (ends i) (h2 i) (fun e _ => h3 e)
  refine ⟨ends', fun e => ν (θ e), fun i => ?_, fun i => he3 i,
    fun e => hν1 _ (h3 e).1 (h3 e).2, fun a i j hi hj => ?_, fun i s j t hs hs' ht ht' hcr => ?_⟩
  · show (G.circle i).reverse = (ends' i : Cycle (Fin G.arrows × Bool))
    rw [h1 i, he1 i]
  · obtain ⟨hcr, hsg⟩ := h4 a i j ((he2 i _).mp hi) ((he2 j _).mp hj)
    have hcr' := (hcross i _ j _).mpr hcr
    refine ⟨(hc _ _ _ _).mpr hcr', ?_⟩
    show G.sign a = 1 ↔ pos' i (ν (θ (a, false))) j (ν (θ (a, true)))
    rw [hp _ _ _ _ hcr', hposs]
    exact hsg
  · have hcr' : cross i (-ν (ν s)) j (-ν (ν t)) := by
      rw [hν2 s hs hs', hν2 t ht ht']
      exact (hc _ _ _ _).mp hcr
    obtain ⟨a, ha, ha', hθ, hθ'⟩ := h5 i (ν s) j (ν t) (hν1 s hs hs').1 (hν1 s hs hs').2
      (hν1 t ht ht').1 (hν1 t ht ht').2 ((hcross i _ j _).mp hcr')
    refine ⟨a, (he2 i _).mpr ha, (he2 j _).mpr ha', ?_, ?_⟩
    · show ν (θ (a, false)) = s
      rw [hθ, hν2 s hs hs']
    · show ν (θ (a, true)) = t
      rw [hθ', hν2 t ht ht']

end GaussDiagramB
