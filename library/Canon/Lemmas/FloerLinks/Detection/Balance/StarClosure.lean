/-
Lemmas only: a function that is a coboundary on each star is one on the edges closed up from stars.
-/
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closing up stars

In a finite graph with numbered nodes and edges let a function on the edges be, on the edges of
each star, the change of a potential.  Grow a set of good edges from a node: an edge to a new node
is good, so is one whose ends are already joined by good edges inside one of its stars, and now
and then a node becomes a new root.  On the good edges the function is the change of one
potential (`FloerLinks.Detection.exists_potential_of_starClosure`).  The sets are bit fields,
so for an explicit graph the kernel computes quickly that all edges are good.
-/

namespace FloerLinks.Detection

/-- A bit field with one more bit. -/
def addBit (n i : ℕ) : ℕ := n ||| (1 <<< i)

/-- The nodes joined to those of `L` by good edges of a star, one pass over the star. -/
def spreadStar (good : ℕ) (st : List (ℕ × ℕ × ℕ)) (L : ℕ) : ℕ :=
  st.foldl (fun L t => if good.testBit t.1 then
    if L.testBit t.2.1 then addBit L t.2.2 else if L.testBit t.2.2 then addBit L t.2.1 else L
    else L) L

/-- One step of the growth of the seen nodes and good edges, at an edge with its stars. -/
def growStep (p : ℕ × ℕ) (e : (ℕ × ℕ × ℕ) × List (List (ℕ × ℕ × ℕ))) : ℕ × ℕ :=
  if p.2.testBit e.1.1 then p else
  if p.1.testBit e.1.2.1 then
    if p.1.testBit e.1.2.2 then
      if e.2.any fun st => ((spreadStar p.2 st)^[4] (addBit 0 e.1.2.1)).testBit e.1.2.2 then
        (p.1, addBit p.2 e.1.1) else p
    else (addBit p.1 e.1.2.2, addBit p.2 e.1.1)
  else if p.1.testBit e.1.2.2 then (addBit p.1 e.1.2.1, addBit p.2 e.1.1) else p

/-- An edge with no seen end gets one of them seen. -/
def addRoot (edges : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) : ℕ × ℕ :=
  match edges.find? fun t => !p.1.testBit t.2.1 && !p.1.testBit t.2.2 with
  | some t => (addBit p.1 t.2.1, p.2)
  | none => p

/-- Each edge with the stars through it. -/
def edgeStars (edges : List (ℕ × ℕ × ℕ)) (stars : List (List (ℕ × ℕ × ℕ))) :
    List ((ℕ × ℕ × ℕ) × List (List (ℕ × ℕ × ℕ))) :=
  let masks := stars.map fun st => (st.foldl (fun m t => addBit m t.1) 0, st)
  edges.map fun t => (t, (masks.filter fun q => q.1.testBit t.1).map Prod.snd)

/-- The seen nodes and good edges after three rounds of `n` sweeps over the edges, from the node
`0` and then from new roots. -/
def starClosure (edges : List (ℕ × ℕ × ℕ)) (stars : List (List (ℕ × ℕ × ℕ))) (n : ℕ) : ℕ × ℕ :=
  let T := edgeStars edges stars
  let sweep : ℕ × ℕ → ℕ × ℕ := fun p => (fun q => T.foldl growStep q)^[n] p
  sweep (addRoot edges (sweep (addRoot edges (sweep (addBit 0 0, 0)))))

/-- The bits of a field with one more bit. -/
theorem testBit_addBit {n i j : ℕ} : (addBit n i).testBit j ↔ n.testBit j ∨ j = i := by
  simp only [addBit, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq]
  exact or_congr Iff.rfl eq_comm

variable {ends : ℕ → ℕ × ℕ} {w : ℕ → ℚ} {φ : ℕ → ℚ}

/-- Along good edges of a star two potentials keep their offset. -/
theorem eq_of_testBit_spreadStar {u : ℕ → ℚ} {good : ℕ} {st : List (ℕ × ℕ × ℕ)}
    (hends : ∀ t ∈ st, t.2 = ends t.1) (hu : ∀ t ∈ st, w t.1 = u t.2.1 - u t.2.2)
    (hφ : ∀ i, good.testBit i → w i = φ (ends i).1 - φ (ends i).2) {x : ℕ} :
    ∀ (k L : ℕ), (∀ z, L.testBit z → u z - φ z = u x - φ x) →
      ∀ z, ((spreadStar good st)^[k] L).testBit z → u z - φ z = u x - φ x := by
  intro k
  induction k with
  | zero => exact fun _ h => h
  | succ k ih =>
    intro L hL
    rw [Function.iterate_succ_apply]
    refine ih _ ?_
    refine List.foldlRecOn (motive := fun L : ℕ => ∀ z, L.testBit z → u z - φ z = u x - φ x) st _
      hL fun L hL t ht => ?_
    split_ifs with hg ha hb
    · intro z hz
      rcases testBit_addBit.1 hz with h | rfl
      · exact hL z h
      · have h₁ := hu t ht
        have h₂ := hφ _ hg
        rw [← hends t ht] at h₂
        have := hL _ ha
        linarith
    · intro z hz
      rcases testBit_addBit.1 hz with h | rfl
      · exact hL z h
      · have h₁ := hu t ht
        have h₂ := hφ _ hg
        rw [← hends t ht] at h₂
        have := hL _ hb
        linarith
    · exact hL
    · exact hL

/-- The invariant of the growth: a potential gives the good edges, whose ends are seen. -/
def IsGrown (ends : ℕ → ℕ × ℕ) (w : ℕ → ℚ) (p : ℕ × ℕ) : Prop :=
  p.1.testBit 0 ∧ ∃ φ : ℕ → ℚ, φ 0 = 0 ∧ ∀ i, p.2.testBit i →
    p.1.testBit (ends i).1 ∧ p.1.testBit (ends i).2 ∧ w i = φ (ends i).1 - φ (ends i).2

/-- A step keeps the invariant. -/
theorem IsGrown.growStep {p : ℕ × ℕ} (h : IsGrown ends w p)
    {e : (ℕ × ℕ × ℕ) × List (List (ℕ × ℕ × ℕ))} (hends : e.1.2 = ends e.1.1)
    (hstars : ∀ st ∈ e.2, (∀ t ∈ st, t.2 = ends t.1) ∧
      ∃ u : ℕ → ℚ, (∀ t ∈ st, w t.1 = u t.2.1 - u t.2.2) ∧
        w e.1.1 = u e.1.2.1 - u e.1.2.2) :
    IsGrown ends w (growStep p e) := by
  obtain ⟨hbase, φ, hφ0, hφ⟩ := h
  have h' : IsGrown ends w p := ⟨hbase, φ, hφ0, hφ⟩
  have hkeep : ∀ {n i j : ℕ}, n.testBit j → (addBit n i).testBit j := fun h =>
    testBit_addBit.2 (.inl h)
  unfold Detection.growStep
  split_ifs with hg h₁ h₂ hany h₂
  · exact h'
  · simp only [List.any_eq_true] at hany
    obtain ⟨st, hst, hr⟩ := hany
    obtain ⟨hst', u, hu, hue⟩ := hstars st hst
    have := eq_of_testBit_spreadStar (φ := φ) hst' hu (fun i hi => (hφ i hi).2.2)
      (x := e.1.2.1) 4 _ (fun z hz => by
        rcases testBit_addBit.1 hz with h | rfl
        · simp at h
        · rfl) _ hr
    refine ⟨hbase, φ, hφ0, fun i hi => ?_⟩
    rcases testBit_addBit.1 hi with hi | rfl
    · exact hφ i hi
    · rw [← hends]
      exact ⟨h₁, h₂, by linarith⟩
  · exact h'
  · -- a new end on the right
    have hne : ∀ {j}, p.1.testBit j → j ≠ e.1.2.2 := fun hj e' => h₂ (e' ▸ hj)
    refine ⟨hkeep hbase, Function.update φ e.1.2.2 (φ e.1.2.1 - w e.1.1),
      by rw [Function.update_of_ne (hne hbase), hφ0], fun i hi => ?_⟩
    rcases testBit_addBit.1 hi with hi | rfl
    · obtain ⟨ha, hb, hw⟩ := hφ i hi
      exact ⟨hkeep ha, hkeep hb, by
        rw [Function.update_of_ne (hne ha), Function.update_of_ne (hne hb), hw]⟩
    · rw [← hends]
      refine ⟨hkeep h₁, testBit_addBit.2 (.inr rfl), ?_⟩
      rw [Function.update_self, Function.update_of_ne (hne h₁)]
      ring
  · -- a new end on the left
    have hne : ∀ {j}, p.1.testBit j → j ≠ e.1.2.1 := fun hj e' => h₁ (e' ▸ hj)
    refine ⟨hkeep hbase, Function.update φ e.1.2.1 (φ e.1.2.2 + w e.1.1),
      by rw [Function.update_of_ne (hne hbase), hφ0], fun i hi => ?_⟩
    rcases testBit_addBit.1 hi with hi | rfl
    · obtain ⟨ha, hb, hw⟩ := hφ i hi
      exact ⟨hkeep ha, hkeep hb, by
        rw [Function.update_of_ne (hne ha), Function.update_of_ne (hne hb), hw]⟩
    · rw [← hends]
      refine ⟨testBit_addBit.2 (.inr rfl), hkeep h₂, ?_⟩
      rw [Function.update_self, Function.update_of_ne (hne h₂)]
      ring
  · exact h'

/-- A new root keeps the invariant. -/
theorem IsGrown.addRoot {edges : List (ℕ × ℕ × ℕ)} {p : ℕ × ℕ} (h : IsGrown ends w p) :
    IsGrown ends w (addRoot edges p) := by
  obtain ⟨hbase, φ, hφ0, hφ⟩ := h
  unfold Detection.addRoot
  split
  · exact ⟨testBit_addBit.2 (.inl hbase), φ, hφ0, fun i hi =>
      ⟨testBit_addBit.2 (.inl (hφ i hi).1), testBit_addBit.2 (.inl (hφ i hi).2.1), (hφ i hi).2.2⟩⟩
  · exact ⟨hbase, φ, hφ0, hφ⟩

/-- A bit of the field of a list's numbers is the number of a member. -/
theorem exists_of_testBit_foldl {γ : Type*} (code : γ → ℕ) {i : ℕ} :
    ∀ (L : List γ) (m : ℕ), (L.foldl (fun m t => addBit m (code t)) m).testBit i →
      m.testBit i ∨ ∃ t ∈ L, code t = i := by
  intro L
  induction L with
  | nil => exact fun m h => .inl h
  | cons t L ih =>
    intro m h
    rcases ih _ h with h | ⟨t', ht', e⟩
    · rcases testBit_addBit.1 h with h | rfl
      exacts [.inl h, .inr ⟨t, List.mem_cons_self, rfl⟩]
    · exact .inr ⟨t', List.mem_cons_of_mem _ ht', e⟩

/-- The number of a member is a bit of the field of the list's numbers. -/
theorem testBit_foldl_of_mem {γ : Type*} (code : γ → ℕ) {x : γ} {L : List γ} (hx : x ∈ L)
    (m : ℕ) : (L.foldl (fun m t => addBit m (code t)) m).testBit (code x) = true := by
  have keep : ∀ (L : List γ) (m : ℕ), m.testBit (code x) = true →
      (L.foldl (fun m t => addBit m (code t)) m).testBit (code x) = true := fun L => by
    induction L with
    | nil => exact fun _ h => h
    | cons t L ih => exact fun m h => ih _ (testBit_addBit.2 (.inl h))
  induction L generalizing m with
  | nil => simp at hx
  | cons t L ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact keep L _ (testBit_addBit.2 (.inr rfl))
    · exact ih hx _

/-- **Stars close up to a potential on the good edges.** -/
theorem exists_potential_of_starClosure {edges : List (ℕ × ℕ × ℕ)}
    {stars : List (List (ℕ × ℕ × ℕ))} {n : ℕ} (hedges : ∀ t ∈ edges, t.2 = ends t.1)
    (hlocal : ∀ st ∈ stars, (∀ t ∈ st, t.2 = ends t.1) ∧
      ∃ u : ℕ → ℚ, ∀ t ∈ st, w t.1 = u t.2.1 - u t.2.2) :
    ∃ φ : ℕ → ℚ, φ 0 = 0 ∧ ∀ i, (starClosure edges stars n).2.testBit i →
      w i = φ (ends i).1 - φ (ends i).2 := by
  suffices IsGrown ends w (starClosure edges stars n) by
    obtain ⟨-, φ, h₀, h⟩ := this
    exact ⟨φ, h₀, fun i hi => (h i hi).2.2⟩
  have hstep : ∀ (p : ℕ × ℕ), IsGrown ends w p → ∀ e ∈ edgeStars edges stars,
      IsGrown ends w (growStep p e) := by
    intro p hp e he
    simp only [edgeStars, List.mem_map] at he
    obtain ⟨t, ht, rfl⟩ := he
    refine hp.growStep (hedges t ht) fun st hst => ?_
    simp only [List.mem_map, List.mem_filter] at hst
    obtain ⟨q, ⟨⟨st', hst', rfl⟩, hbit⟩, rfl⟩ := hst
    obtain ⟨h₁, u, hu⟩ := hlocal st' hst'
    refine ⟨h₁, u, hu, ?_⟩
    obtain ⟨t', ht', e⟩ :=
      (exists_of_testBit_foldl Prod.fst st' 0 hbit).resolve_left (by simp)
    have e₂ : t' = t := Prod.ext e (by rw [h₁ t' ht', hedges t ht, e])
    exact e₂ ▸ hu t' ht'
  have hsweep : ∀ (k : ℕ) (p : ℕ × ℕ), IsGrown ends w p →
      IsGrown ends w ((fun q => (edgeStars edges stars).foldl Detection.growStep q)^[k] p) := by
    intro k p hp
    induction k with
    | zero => exact hp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact List.foldlRecOn _ Detection.growStep ih fun q hq e he => hstep q hq e he
  exact hsweep n _ (IsGrown.addRoot (hsweep n _ (IsGrown.addRoot (hsweep n _
    ⟨testBit_addBit.2 (.inr rfl), fun _ => 0, rfl, fun i hi => by simp at hi⟩))))

end FloerLinks.Detection
