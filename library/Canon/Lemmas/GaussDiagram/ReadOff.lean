/-
The Gauss data of a link are the data of any Gauss diagram of its projection.
-/
import Canon.GaussDiagram.Reidemeister
import Canon.Virtual.GaussDiagramOf
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Lemmas.Reidemeister.ReadOffPresents

/-!
# From a Gauss diagram of a plane diagram to Gauss data of the link

Let `G` be a Gauss diagram of the plane diagram `D` (`Diagram.PlaneDiagram.HasGaussDiagram`), and
let `D` be the vertical projection of the link `L`.  Then the arrows of `G` are crossings of
signed Gauss data read off `L` in the sense of `Reidemeister.GaussReadOff`: the over passage of an
arrow is its tail, the under passage its head, the sign is the sign of the arrow, and the passage
after a passage is the one whose end follows the end of the first on its circle.

This puts Gauss diagrams and the oriented codes of `Diagram.PD` on the same footing, since the
Gauss data of a code that presents `D` are read off `L` as well
(`Reidemeister.gaussReadOff_of_isMarking`), and data read off one link are unique up to
relabelling.

* `GaussDiagramB.next_eq_list_next`: the step along the circles of a Gauss diagram is the cyclic
  successor in any list that represents the circle.
* `GaussDiagramB.exists_next_window`: in a strictly increasing list of parameters in one period,
  the cyclic successor is the next parameter met around the circle.
* `GaussDiagramB.exists_gaussReadOff`: the Gauss data of a Gauss diagram are read off the link.
-/

open scoped Manifold

namespace GaussDiagramB

open Diagram Reidemeister

variable {n : ℕ}

/-- In a list of parameters that increases strictly and stays in one period `[0, T)`, the cyclic
successor of an entry `x` is the next parameter met around the circle of length `T`: a translate
of it by a multiple of `T` lies after `x`, at most one full turn later, and no translate of an
entry lies strictly in between. -/
theorem exists_next_window {α : Type*} [DecidableEq α] {θ : α → ℝ} {T : ℝ} {l : List α}
    (hl : l.Pairwise fun e e' => θ e < θ e') (hθ : ∀ e ∈ l, 0 ≤ θ e ∧ θ e < T) {x : α}
    (hx : x ∈ l) :
    ∃ k : ℤ, θ x < θ (l.next x hx) + k * T ∧ θ (l.next x hx) + k * T ≤ θ x + T ∧
      ∀ c ∈ l, ∀ m : ℤ, ¬ (θ x < θ c + m * T ∧ θ c + m * T < θ (l.next x hx) + k * T) := by
  have hnd : l.Nodup := hl.imp fun h => fun h' => by rw [h'] at h; exact lt_irrefl _ h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hmono : ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a < b → θ l[a] < θ l[b] :=
    fun a b ha hb hab => List.pairwise_iff_getElem.1 hl a b ha hb hab
  have hmono' : ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
      θ l[a] < θ l[b] → a < b := by
    intro a b ha hb hab
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with h | h
    · subst h; exact lt_irrefl _ hab
    · exact lt_asymm hab (hmono b a hb ha h)
  have hT : 0 < T := lt_of_le_of_lt (hθ _ (List.getElem_mem hj)).1 (hθ _ (List.getElem_mem hj)).2
  rw [List.next_getElem l hnd j hj]
  have hbd : ∀ (a : ℕ) (ha : a < l.length), 0 ≤ θ l[a] ∧ θ l[a] < T :=
    fun a ha => hθ _ (List.getElem_mem ha)
  by_cases hlast : j + 1 < l.length
  · have hmod : (j + 1) % l.length = j + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using hmono j (j + 1) hj hlast (Nat.lt_succ_self j)
    · have := hbd (j + 1) hlast
      have := hbd j hj
      simp only [Int.cast_zero, zero_mul, add_zero]
      linarith
    · intro c hc m
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      simp only [Int.cast_zero, zero_mul, add_zero]
      rintro ⟨h1, h2⟩
      have hb1 := hbd i hi
      have hb2 := hbd j hj
      have hb3 := hbd (j + 1) hlast
      rcases lt_trichotomy m 0 with hm | hm | hm
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
        nlinarith
      · subst hm
        simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
        have := hmono' j i hj hi h1
        have := hmono' i (j + 1) hi hlast h2
        omega
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
  · have hjl : j + 1 = l.length := by omega
    have hmod : (j + 1) % l.length = 0 := by rw [hjl]; exact Nat.mod_self _
    have h0 : 0 < l.length := by omega
    simp only [hmod]
    have hb2 := hbd j hj
    have hb0 := hbd 0 h0
    have hle : θ l[0] ≤ θ l[j] := by
      rcases Nat.eq_zero_or_pos j with h | h
      · subst h; exact le_rfl
      · exact (hmono 0 j h0 hj h).le
    refine ⟨1, ?_, ?_, ?_⟩
    · simp only [Int.cast_one, one_mul]
      linarith
    · simp only [Int.cast_one, one_mul]
      linarith
    · intro c hc m
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      simp only [Int.cast_one, one_mul]
      rintro ⟨h1, h2⟩
      have hb1 := hbd i hi
      have hm : m ≤ -1 ∨ m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
      rcases hm with hm | hm | hm | hm
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm
        nlinarith
      · subst hm
        simp only [Int.cast_zero, zero_mul, add_zero] at h1 h2
        have := hmono' j i hj hi h1
        omega
      · subst hm
        simp only [Int.cast_one, one_mul] at h1 h2
        have h3 : θ l[i] < θ l[0] := by linarith
        have := hmono' i 0 hi h0 h3
        omega
      · have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith

/-- A product of permutations that all fix `x` fixes `x`. -/
theorem prod_perm_apply_of_forall_fix {α : Type*} (l : List (Equiv.Perm α)) (x : α)
    (h : ∀ p ∈ l, p x = x) : l.prod x = x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.prod_cons, Equiv.Perm.mul_apply, ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    exact h p List.mem_cons_self

/-- A product of permutations of which only the `i`-th one moves `x`, while the others fix `x`
and its image, acts on `x` as the `i`-th one. -/
theorem prod_map_perm_apply {ι α : Type*} (f : ι → Equiv.Perm α) (l : List ι) (hl : l.Nodup)
    (i : ι) (hi : i ∈ l) (x : α) (h : ∀ j, j ≠ i → f j x = x ∧ f j (f i x) = f i x) :
    (l.map f).prod x = f i x := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [List.nodup_cons] at hl
    by_cases hji : j = i
    · subst hji
      rw [prod_perm_apply_of_forall_fix]
      intro p hp
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
      exact (h k fun hkj => hl.1 (hkj ▸ hk)).1
    · have hi' : i ∈ l := by
        rcases List.mem_cons.1 hi with rfl | h'
        · exact absurd rfl hji
        · exact h'
      rw [ih hl.2 hi']
      exact (h j hji).2

/-- The successor in a cyclic word given by a list is the cyclic successor in the list. -/
theorem cycle_next_eq_list_next {α : Type*} [DecidableEq α] (s : Cycle α) (l : List α)
    (hs : s = (l : Cycle α)) (hn : s.Nodup) (x : α) (hx : x ∈ s) (hx' : x ∈ l) :
    s.next hn x hx = l.next x hx' := by
  subst hs
  rfl

/-- The step along the circles of a Gauss diagram is, on the ends of a circle, the cyclic
successor in any list that represents the cyclic word of that circle. -/
theorem next_eq_list_next (G : GaussDiagramB n) {ends : Fin n → List (Fin G.arrows × Bool)}
    (hc : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) {i : Fin n}
    {x : Fin G.arrows × Bool} (hx : x ∈ ends i) : G.next x = (ends i).next x hx := by
  have hxc : x ∈ G.circle i := by rw [hc i]; exact hx
  have huniq : ∀ (y : Fin G.arrows × Bool) (j : Fin n), y ∈ G.circle i → y ∈ G.circle j →
      j = i := by
    intro y j hi hj
    obtain ⟨i₀, h₀⟩ := G.mem_iff y
    rw [(h₀ j).1 hj, (h₀ i).1 hi]
  rw [← cycle_next_eq_list_next (G.circle i) (ends i) (hc i) (G.nodup i) x hxc hx,
    ← Cycle.formPerm_apply_mem_eq_next]
  unfold next
  rw [List.ofFn_eq_map]
  refine prod_map_perm_apply (fun j => (G.circle j).formPerm (G.nodup j)) _
    (List.nodup_finRange n) i (List.mem_finRange i) x ?_
  intro j hj
  constructor
  · exact Cycle.formPerm_eq_self_of_notMem _ _ _ fun hxj => hj (huniq x j hxc hxj)
  · refine Cycle.formPerm_eq_self_of_notMem _ _ _ fun hxj => hj (huniq _ j ?_ hxj)
    rw [Cycle.formPerm_apply_mem_eq_next _ _ _ hxc]
    exact Cycle.next_mem _ _ _ _

/-- **The Gauss data of a Gauss diagram are read off the link.**  Let `G` be a Gauss diagram of
the plane diagram `D`, and `D` the vertical projection of the link `L`.  Then there are parameter
points for the arrow ends of `G` such that the following data are read off `L`: the crossings are
the arrows of `G`, the over passage of an arrow is its tail and the under passage its head, a
crossing is positive when the sign of its arrow is `1`, the passage after the passage at an end
`e` is the passage at the end that follows `e` on its circle, and the curves without passages are
the circles of `G` without arrow ends. -/
theorem exists_gaussReadOff {D : PlaneDiagram n} {G : GaussDiagramB n} (hG : D.HasGaussDiagram G)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) :
    ∃ pt : Fin G.arrows → Bool → Fin n × ℝ,
      GaussReadOff (fun _ : Fin n => 2 * Real.pi) (fun i => L i) pt
        (fun a => decide (G.sign a = 1)) (fun q => otherEnd (G.next (otherEnd q)))
        (Finset.univ.filter fun i => (G.circle i).length = 0).card := by
  classical
  obtain ⟨ends, θ, hc, hsort, hθ, harrow, hall⟩ := hG
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem : ∀ e i, e ∈ G.circle i ↔ e ∈ ends i := fun e i => by rw [hc i, Cycle.mem_coe_iff]
  choose comp hcomp using G.mem_iff
  have hcomp' : ∀ e, e ∈ ends (comp e) := fun e => (hmem e _).1 ((hcomp e _).2 rfl)
  have hcomp_eq : ∀ e i, e ∈ ends i → i = comp e := fun e i h => (hcomp e i).1 ((hmem e i).2 h)
  have hA : ∀ a, (D (comp (a, false)) (θ (a, false)) = D (comp (a, true)) (θ (a, true)) ∧
      D.IsOver (comp (a, false)) (θ (a, false)) ∧ ¬ D.IsOver (comp (a, true)) (θ (a, true))) ∧
      (G.sign a = 1 ↔ D.localWrithe (D (comp (a, false)) (θ (a, false))) = 1) :=
    fun a => harrow a _ _ (hcomp' _) (hcomp' _)
  have hne : ∀ a, ¬ SameParam (comp (a, false)) (comp (a, true)) (θ (a, false)) (θ (a, true)) :=
    fun a => D.not_sameParam_of_over (hA a).1.2.1 (hA a).1.2.2
  have hshadow_of : ∀ {i j : Fin n} {s t : ℝ}, D i s = D j t →
      SameShadowAt (fun i => L i) (i, s) (j, t) := by
    intro i j s t hst
    rw [hD.1, hD.1] at hst
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hst
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hst
    simp only [PlaneDiagram.vertProj_apply_zero, PlaneDiagram.vertProj_apply_one] at h0 h1
    exact ⟨h0, h1⟩
  have hD_of_shadow : ∀ {i j : Fin n} {s t : ℝ}, SameShadowAt (fun i => L i) (i, s) (j, t) →
      D i s = D j t := by
    intro i j s t hxy
    rw [hD.1, hD.1]
    ext a
    fin_cases a
    · simpa [vertProj] using hxy.1
    · simpa [vertProj] using hxy.2
  have hturn : ∀ (i j : Fin n) (s t : ℝ), turn (fun i => L i) (i, s) (j, t) =
      planeDet (deriv (D i) s) (deriv (D j) t) := by
    intro i j s t
    unfold turn planeDet
    simp only
    rw [(hD.deriv_apply i s).1, (hD.deriv_apply i s).2, (hD.deriv_apply j t).1,
      (hD.deriv_apply j t).2]
  refine ⟨fun a b => (comp (a, !b), θ (a, !b)), ?_⟩
  constructor
  · -- the two ends of an arrow lie above each other
    intro c
    exact hshadow_of (hA c).1.1
  · -- the tail is the higher one
    intro c
    exact (hD.2 _ _ _ _ (hA c).1.1 (hne c)).1 (hA c).1.2.1
  · -- different ends are different points
    intro c b c' b' hs
    obtain ⟨h1, k, hk⟩ := hs
    simp only at h1 hk
    have hb := hθ (c, !b)
    have hb' := hθ (c', !b')
    have hk0 : k = 0 := by
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    have hm : (c', !b') ∈ ends (comp (c, !b)) := h1 ▸ hcomp' (c', !b')
    have := eq_of_pairwise_lt_of_eq (hsort _) (hcomp' (c, !b)) hm hk.symm
    have h2 : (!b) = !b' := congrArg Prod.snd this
    exact ⟨congrArg Prod.fst this, Bool.not_inj h2⟩
  · -- every double point is the crossing of an arrow
    rintro ⟨i, s⟩ ⟨j, t⟩ hsh hnp
    have hst : D i s = D j t := hD_of_shadow hsh
    have hnp' : ¬ SameParam i j s t := fun h => hnp (samePoint_iff_sameParam.2 h)
    obtain ⟨s₀, hs₀, hss⟩ := PlaneDiagram.exists_sameParam_mem_Ico i s
    obtain ⟨t₀, ht₀, htt⟩ := PlaneDiagram.exists_sameParam_mem_Ico j t
    have e1 : D i s₀ = D i s := (D.apply_eq_of_sameParam hss).symm
    have e2 : D j t₀ = D j t := (D.apply_eq_of_sameParam htt).symm
    have hxor := D.isOver_xor hst hnp'
    by_cases ho : D.IsOver i s
    · obtain ⟨a, ha, ha', hθa, hθa'⟩ := hall i s₀ j t₀ hs₀.1 hs₀.2 ht₀.1 ht₀.2
        ⟨by rw [e1, e2, hst], (D.over_iff_of_sameParam hss).1 ho,
          fun h => hxor.1 ho ((D.over_iff_of_sameParam htt).2 h)⟩
      refine ⟨a, true, ?_, ?_⟩
      · show SamePoint _ (comp (a, !true), θ (a, !true)) (i, s)
        rw [Bool.not_true, ← hcomp_eq _ _ ha, hθa]
        exact samePoint_iff_sameParam.2 hss.symm
      · show SamePoint _ (comp (a, !!true), θ (a, !!true)) (j, t)
        rw [Bool.not_true, Bool.not_false, ← hcomp_eq _ _ ha', hθa']
        exact samePoint_iff_sameParam.2 htt.symm
    · have hu : D.IsOver j t := not_not.1 fun h => ho (hxor.2 h)
      obtain ⟨a, ha, ha', hθa, hθa'⟩ := hall j t₀ i s₀ ht₀.1 ht₀.2 hs₀.1 hs₀.2
        ⟨by rw [e1, e2, hst], (D.over_iff_of_sameParam htt).1 hu,
          fun h => ho ((D.over_iff_of_sameParam hss).2 h)⟩
      refine ⟨a, false, ?_, ?_⟩
      · show SamePoint _ (comp (a, !false), θ (a, !false)) (i, s)
        rw [Bool.not_false, ← hcomp_eq _ _ ha', hθa']
        exact samePoint_iff_sameParam.2 hss.symm
      · show SamePoint _ (comp (a, !!false), θ (a, !!false)) (j, t)
        rw [Bool.not_false, Bool.not_true, ← hcomp_eq _ _ ha, hθa]
        exact samePoint_iff_sameParam.2 htt.symm
  · -- transversality
    intro c
    rw [hturn]
    exact D.planeDet_deriv_ne_zero (hA c).1.1 (hne c)
  · -- signs
    intro c
    rw [hturn]
    have hw := D.localWrithe_of_over (hA c).1.1 (hne c) (hA c).1.2.1
    simp only [Bool.not_true, Bool.not_false, decide_eq_true_eq]
    rw [(hA c).2, hw]
    constructor
    · intro h
      by_contra hcon
      rw [if_neg hcon] at h
      exact absurd h (by decide)
    · intro h
      rw [if_pos h]
  · -- the next end along the circle
    intro q
    obtain ⟨k, h1, h2, h3⟩ := exists_next_window (hsort (comp (otherEnd q)))
      (fun e _ => hθ e) (hcomp' (otherEnd q))
    have hnext := G.next_eq_list_next hc (hcomp' (otherEnd q))
    have hnm : G.next (otherEnd q) ∈ ends (comp (otherEnd q)) := by
      rw [hnext]
      exact List.next_mem _ _ _
    have hoo : ∀ e : Fin G.arrows × Bool, ((otherEnd e).1, !(otherEnd e).2) = e := by
      rintro ⟨a, b⟩
      simp [otherEnd]
    have hq : (q.1, !q.2) = otherEnd q := rfl
    refine ⟨?_, k, ?_, ?_, ?_⟩
    · show comp ((otherEnd (G.next (otherEnd q))).1, !(otherEnd (G.next (otherEnd q))).2) =
        comp (q.1, !q.2)
      rw [hoo, hq]
      exact (hcomp_eq _ _ hnm).symm
    · show θ (q.1, !q.2) < θ ((otherEnd (G.next (otherEnd q))).1,
        !(otherEnd (G.next (otherEnd q))).2) + k * (2 * Real.pi)
      rw [hoo, hq, hnext]
      exact h1
    · show θ ((otherEnd (G.next (otherEnd q))).1, !(otherEnd (G.next (otherEnd q))).2) +
        k * (2 * Real.pi) ≤ θ (q.1, !q.2) + 2 * Real.pi
      rw [hoo, hq, hnext]
      exact h2
    · intro c l hcl
      have hcl' : comp (c.1, !c.2) = comp (otherEnd q) := hcl
      have hcm : (c.1, !c.2) ∈ ends (comp (otherEnd q)) := hcl' ▸ hcomp' (c.1, !c.2)
      have := h3 _ hcm l
      show ¬ (θ (q.1, !q.2) < θ (c.1, !c.2) + l * (2 * Real.pi) ∧
        θ (c.1, !c.2) + l * (2 * Real.pi) <
          θ ((otherEnd (G.next (otherEnd q))).1, !(otherEnd (G.next (otherEnd q))).2) +
            k * (2 * Real.pi))
      rw [hoo, hq, hnext]
      exact this
  · -- the circles without ends
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlen : (G.circle i).length = (ends i).length := by rw [hc i]; rfl
    rw [hlen, List.length_eq_zero_iff]
    constructor
    · intro h c b hcb
      have hcm : (c, !b) ∈ ends i := by
        have h' : i = comp (c, !b) := hcb.symm
        rw [h']
        exact hcomp' _
      rw [h] at hcm
      exact absurd hcm List.not_mem_nil
    · intro h
      rcases hl : ends i with _ | ⟨e, l⟩
      · rfl
      · exfalso
        have he : e ∈ ends i := by rw [hl]; exact List.mem_cons_self
        have := hcomp_eq e i he
        exact h e.1 (!e.2) (by simp [this])

end GaussDiagramB
