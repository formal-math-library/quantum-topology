/-
A cycle in colour coordinates on permutation cycles bounds the greatest grading of Lee homology.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Monomial
import Canon.Lemmas.Lee.ColourCoordinates

/-!
# From colour cycles to Lee homology

Half of the darts of a diagram, one end of every arc and every other dart at every crossing, are
points through which all circles pass; an arc followed by a smoothing permutes them, and the
cycles of this permutation are the circles of the state.

* `KhovanovB.ColourCycle.sameCycle_iff`: the cycles of the permutation are the circles.
* `KhovanovB.ColourCycle.le_sMax`: values at the colourings of the points that satisfy the local
  equations, have high degree and do not vanish at an alternating colouring bound `s_max` from
  below.
-/

namespace KhovanovB

namespace ColourCycle

open Equiv Diagram LeeCube Finset

/-- Every other dart of every arc and of every crossing, numbered by `α`, with the permutation
that follows an arc and a smoothing. -/
structure Points (D : PD) (α : Type*) where
  /-- The dart of a point. -/
  ι : α → D.Dart
  /-- Different points are different darts. -/
  ι_injective : Function.Injective ι
  /-- An arc has exactly one end among the points. -/
  mem_iff_edge : ∀ d, d ∈ Set.range ι ↔ D.edge d ∉ Set.range ι
  /-- Neighbouring darts of a crossing are not both points and one of them is. -/
  mem_iff_rot : ∀ (c : D.Crossing) (i : ZMod 4), (c, i + 1) ∈ Set.range ι ↔ (c, i) ∉ Set.range ι
  /-- One of the points at a crossing. -/
  a : D.Crossing → α
  /-- The other point at a crossing. -/
  b : D.Crossing → α
  /-- The first point lies at its crossing. -/
  a_fst : ∀ c, (ι (a c)).1 = c
  /-- The second point lies at its crossing. -/
  b_fst : ∀ c, (ι (b c)).1 = c
  /-- The two points at a crossing differ. -/
  a_ne_b : ∀ c, a c ≠ b c
  /-- The permutation of a state. -/
  perm : D.State → Perm α
  /-- The permutation follows a smoothing and an arc. -/
  ι_perm : ∀ s x, ι (perm s x) = D.edge (D.smooth s (ι x))

variable {D : PD} {α : Type*} [Fintype α] (Q : Points D α)

omit [Fintype α] in
/-- Of a dart and the dart that a smoothing joins to it exactly one is a point. -/
theorem mem_iff_smooth (s : D.State) (d : D.Dart) :
    d ∈ Set.range Q.ι ↔ D.smooth s d ∉ Set.range Q.ι := by
  obtain ⟨c, i⟩ := d
  by_cases h : D.isOver (c, i) = s c
  · rw [show D.smooth s (c, i) = (c, i + 1) from if_pos h, Q.mem_iff_rot, not_not]
  · rw [show D.smooth s (c, i) = (c, i - 1) from if_neg h]
    have := Q.mem_iff_rot c (i - 1)
    rwa [sub_add_cancel] at this

omit [Fintype α] in
/-- Every dart is a point or the other end of the arc at a point. -/
theorem exists_point (d : D.Dart) : ∃ x, Q.ι x = d ∨ Q.ι x = D.edge d := by
  by_cases h : d ∈ Set.range Q.ι
  · obtain ⟨x, hx⟩ := h
    exact ⟨x, Or.inl hx⟩
  · have h' : D.edge d ∈ Set.range Q.ι := by
      by_contra hne
      exact h ((Q.mem_iff_edge d).2 hne)
    obtain ⟨x, hx⟩ := h'
    exact ⟨x, Or.inr hx⟩

omit [Fintype α] in
/-- The circle through a point. -/
def circle (s : D.State) (x : α) : D.Circle s := D.dartCircle s (Q.ι x)

omit [Fintype α] in
/-- Every circle passes through a point. -/
theorem circle_surjective (hl : D.loops = 0) (s : D.State) :
    Function.Surjective (circle Q s) := by
  intro C
  obtain ⟨d, rfl⟩ := PD.dartCircle_surjective hl s C
  obtain ⟨x, hx | hx⟩ := exists_point Q d
  · exact ⟨x, congrArg (D.dartCircle s) hx⟩
  · exact ⟨x, (congrArg (D.dartCircle s) hx).trans (D.dartCircle_edge s d)⟩

/-- **The cycles of the permutation are the circles.** -/
theorem sameCycle_iff (s : D.State) (x y : α) :
    circle Q s x = circle Q s y ↔ (Q.perm s).SameCycle x y := by
  constructor
  · intro h
    set R : D.Dart → α → Prop := fun d x => Q.ι x = d ∨ Q.ι x = D.edge d with hR
    have huniq : ∀ d x y, R d x → R d y → x = y := by
      rintro d x y (h1 | h1) (h2 | h2)
      · exact Q.ι_injective (h1.trans h2.symm)
      · exact absurd ⟨y, h2⟩ ((Q.mem_iff_edge d).1 ⟨x, h1⟩)
      · exact absurd ⟨x, h1⟩ ((Q.mem_iff_edge d).1 ⟨y, h2⟩)
      · exact Q.ι_injective (h1.trans h2.symm)
    have key : ∀ d d', StateCircles.circleSetoid D.edge (D.smooth s) d d' →
        ∀ x y, R d x → R d' y → (Q.perm s).SameCycle x y := by
      intro d d' hdd
      induction hdd with
      | rel d d' hr =>
        intro x y hx hy
        rcases hr with rfl | rfl
        · have hy' : R d y := by
            rcases hy with h1 | h1
            · exact Or.inr h1
            · exact Or.inl (h1.trans (D.edge_edge d))
          rw [huniq d x y hx hy']
        · rcases hx with hx | hx
          · have h1 : R (D.smooth s d) (Q.perm s x) := Or.inr (by rw [Q.ι_perm, hx])
            rw [huniq _ _ _ hy h1]
            exact ⟨1, by simp⟩
          · have hd : d ∉ Set.range Q.ι := fun hm => (Q.mem_iff_edge d).1 hm ⟨x, hx⟩
            have hsm : D.smooth s d ∈ Set.range Q.ι := by
              by_contra hne
              exact hd ((mem_iff_smooth Q s d).2 hne)
            obtain ⟨z, hz⟩ := hsm
            rw [huniq _ _ _ hy (Or.inl hz)]
            have hzx : Q.perm s z = x := by
              apply Q.ι_injective
              rw [Q.ι_perm, hz, D.smooth_involutive s d, hx]
            rw [← hzx]
            exact ⟨-1, by simp⟩
      | refl d =>
        intro x y hx hy
        rw [huniq d x y hx hy]
      | symm d d' _ ih => exact fun x y hx hy => (ih y x hy hx).symm
      | trans d d' d'' _ _ ih ih' =>
        intro x y hx hy
        obtain ⟨z, hz⟩ := exists_point Q d'
        exact (ih x z hx hz).trans (ih' z y hz hy)
    exact key _ _ ((D.dartCircle_eq_iff_circleSetoid s _ _).1 h) x y (Or.inl rfl) (Or.inl rfl)
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      refine (ih ⟨n, by rw [zpow_natCast]⟩).trans ?_
      unfold circle
      rw [Q.ι_perm, D.dartCircle_edge, D.dartCircle_smooth]

omit [Fintype α] in
/-- The two points at a crossing lie on the two strands of every smoothing there. -/
theorem colour_crossing (s : D.State) (κ : D.Circle s → Bool) (c : D.Crossing) :
    (κ (D.dartCircle s (c, 0)) = κ (D.dartCircle s (c, 2)) ↔
      κ (circle Q s (Q.a c)) = κ (circle Q s (Q.b c))) ∧
    (κ (D.dartCircle s (c, 0)) = κ (D.dartCircle s (c, 2)) →
      κ (D.dartCircle s (c, 0)) = κ (circle Q s (Q.a c))) := by
  set f : ZMod 4 → Bool := fun i => κ (D.dartCircle s (c, i)) with hf
  obtain ⟨i, hi⟩ : ∃ i, Q.ι (Q.a c) = (c, i) := ⟨_, Prod.ext (Q.a_fst c) rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, Q.ι (Q.b c) = (c, j) := ⟨_, Prod.ext (Q.b_fst c) rfl⟩
  have hij : j = i + 2 := by
    have h4 : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ i = j + 1 := by decide
    rcases h4 i j with rfl | rfl | h | rfl
    · exact absurd (Q.ι_injective (hi.trans hj.symm)) (Q.a_ne_b c)
    · exact absurd ⟨_, hi⟩ ((Q.mem_iff_rot c i).1 ⟨_, hj⟩)
    · exact h
    · exact absurd ⟨_, hj⟩ ((Q.mem_iff_rot c j).1 ⟨_, hi⟩)
  have hpair : (f 0 = f 1 ∧ f 2 = f 3) ∨ (f 0 = f 3 ∧ f 2 = f 1) := by
    have hs : ∀ k, f k = κ (D.dartCircle s (D.smooth s (c, k))) := fun k => by
      rw [D.dartCircle_smooth]
    by_cases hb : D.isOver (c, 0) = s c
    · refine Or.inl ⟨?_, ?_⟩
      · rw [hs 0, show D.smooth s (c, 0) = (c, 0 + 1) from if_pos hb]
        rfl
      · have hb2 : D.isOver (c, 2) = s c := by
          rw [D.isOver_eq c 2, ← hb, D.isOver_eq c 0]
          rfl
        rw [hs 2, show D.smooth s (c, 2) = (c, 2 + 1) from if_pos hb2]
        rfl
    · refine Or.inr ⟨?_, ?_⟩
      · rw [hs 0, show D.smooth s (c, 0) = (c, 0 - 1) from if_neg hb]
        rfl
      · have hb2 : ¬ D.isOver (c, 2) = s c := by
          rw [D.isOver_eq c 2]
          rw [D.isOver_eq c 0] at hb
          exact hb
        rw [hs 2, show D.smooth s (c, 2) = (c, 2 - 1) from if_neg hb2]
        rfl
  unfold circle
  rw [hi, hj, hij]
  have key : ∀ (g : ZMod 4 → Bool) (k : ZMod 4), ((g 0 = g 1 ∧ g 2 = g 3) ∨
      (g 0 = g 3 ∧ g 2 = g 1)) →
      ((g 0 = g 2 ↔ g k = g (k + 2)) ∧ (g 0 = g 2 → g 0 = g k)) := by
    decide
  exact key f i hpair

variable [DecidableEq α]

/-- **The bound.**  Values `u` at the colourings of the points that satisfy the local equations,
have degree at least `N` after the shifts and do not vanish at an alternating colouring show
`N ≤ s_max`. -/
theorem le_sMax (o : D.Orientation) (h : D.IsPlanar) (hl : D.loops = 0)
    (u : D.State → (α → Bool) → ℂ)
    (heq : ∀ s κ, Invariant (Q.perm s) κ → ∑ c : D.Crossing,
      (if s c = true then (KhovanovB.edgeSign (Function.update s c false) c : ℂ) *
        flip (Q.a c) (Q.b c) κ * u (Function.update s c false) κ else 0) = 0)
    {N : ℤ}
    (hdeg : ∀ s, u s ∈ Fil (Q.perm s) (N - ((univ.filter fun c => s c = true).card : ℤ) -
      ((univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ)))
    (hne : ∃ s κ, Invariant (Q.perm s) κ ∧ (∀ c, κ (Q.a c) ≠ κ (Q.b c)) ∧ u s κ ≠ 0) :
    N ≤ sMax D o := by
  obtain ⟨s₀, κ₀, hinv, halt, hu⟩ := hne
  let x : EnhancedState D :=
    ⟨s₀, fun C => κ₀ (Function.surjInv (circle_surjective Q hl s₀) C)⟩
  have hx : ∀ p, x.label (circle Q s₀ p) = κ₀ p := fun p =>
    hinv.eq_of_sameCycle ((sameCycle_iff Q s₀ _ _).1 (Function.surjInv_eq _ _))
  have hcross := fun c => colour_crossing Q s₀ x.label c
  refine le_sMax_of_weightedColourCycle (r := root) root_mul_root root_ne_zero o h hl
    (fun s col => u s fun p => col (Q.ι p)) (fun y => ?_) (fun s ε hlt => ?_) (x := x) ?_ ?_
  · obtain ⟨s, κ⟩ := y
    have hκ : Invariant (Q.perm s) fun p => κ (circle Q s p) := fun p =>
      congrArg κ ((sameCycle_iff Q s _ _).2 ⟨-1, by simp⟩)
    refine (sum_congr rfl fun c _ => ?_).trans (heq s _ hκ)
    have hc := colour_crossing Q s κ c
    show (if s c = true ∧ κ (D.dartCircle s (c, 0)) = κ (D.dartCircle s (c, 2)) then
        (CubeCommutes.edgeSign (Function.update s c false) c : ℂ) *
          root (κ (D.dartCircle s (c, 0))) *
            u (Function.update s c false) (fun p => κ (circle Q s p)) else 0) = _
    by_cases hs : s c = true
    · rw [if_pos hs]
      by_cases hk : κ (D.dartCircle s (c, 0)) = κ (D.dartCircle s (c, 2))
      · rw [if_pos ⟨hs, hk⟩, flip, if_pos (hc.1.1 hk), hc.2 hk]
        rfl
      · rw [if_neg fun e => hk e.2, flip, if_neg (mt hc.1.2 hk)]
        simp
    · rw [if_neg hs, if_neg fun e => hs e.1]
  · refine sum_chi_mul_eq_zero_of_mem_fil (circle_surjective Q hl s) (sameCycle_iff Q s) (hdeg s) ?_
    have hq := qDegree_eq_cube (D := D) ⟨s, ε⟩
    unfold EnhancedState.qDegree EnhancedState.height at hq
    unfold crossingShift at hlt
    change CubeDegree.qDegree (⟨s, ε⟩ : Σ s, D.Circle s → Bool) + _ < N at hlt
    simp only [EnhancedState.equivSigma] at hq
    change _ = CubeDegree.qDegree (⟨s, ε⟩ : Σ s, D.Circle s → Bool) at hq
    linarith
  · intro c e
    apply halt c
    rw [← hx, ← hx]
    exact (hcross c).1.1 e
  · show u s₀ (fun p => x.label (circle Q s₀ p)) ≠ 0
    rw [funext hx]
    exact hu

end ColourCycle

end KhovanovB
