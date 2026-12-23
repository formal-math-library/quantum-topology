/-
Stackings of link diagrams: existence, the diagram with crossings erased, and the components
across a triangle flip.
-/
import Canon.Lemmas.LinkPoly.KauffmanDescent
import Canon.Lemmas.LinkPoly.MarkingErase
import Canon.Lemmas.LinkPoly.MarkingExists
import Canon.Lemmas.LinkPoly.MarkingFlip
import Canon.Lemmas.LinkPoly.SmoothingComponents
import Canon.Lemmas.LinkPoly.TriangleComponents

/-!
# Existence of stackings, and stackings of a diagram with crossings erased

The construction of Kauffman's invariant of regular isotopy in
`Canon.Lemmas.LinkPoly.KauffmanDescent` computes a diagram towards the target of a stacking, a
height function on its passages with one local minimum on every component and with the components
in disjoint layers.  This file shows that every diagram has a stacking: direct the components in
any way, take a marking of the directed diagram, that is, times that increase along every
component from a first passage to a last one, and give every passage the time at which the strand
arrives there.

It also shows that a stacking restricts to the diagram with some crossings erased (the strands
being pulled straight through them, as when a curl or a two-sided face is removed).  The next
passage of the smaller diagram is the first later passage of the larger diagram at a crossing
that is kept; if the heights fell from a passage to the next one in the larger diagram and did
not fall in the smaller diagram although the component has a lower passage that is kept, the
heights along the component would have two local minima.

Finally, moving a strand across a triangle exchanges passages along the strands, so that the
components, and with them the sum of the signs of the crossings of a component with itself, are
kept.

## Main statements

* `LinkPoly.KauffmanDescent.exists_isStacking`: every diagram has a stacking.
* `LinkPoly.KauffmanDescent.componentOf_relabelDart_eq_iff`: the components of the diagram with
  crossings erased are those of the larger diagram that keep a crossing.
* `LinkPoly.KauffmanDescent.IsStacking.of_erasesVia`: a stacking restricts to the diagram with
  crossings erased.
* `LinkPoly.KauffmanDescent.mem_badSet_of_erasesVia`: the crossings that differ from the target
  of the stacking are the same in both diagrams.
* `LinkPoly.KauffmanDescent.componentOf_flipTriangle_eq_iff`,
  `LinkPoly.KauffmanDescent.selfWrithe_flipTriangle`: the components and the signs of the
  self-crossings across a triangle flip.
-/

namespace LinkPoly

namespace KauffmanDescent

open Diagram PD Descent Goeritz

/-- The dart at which the strand through the dart `d` arrives at the crossing of `d`. -/
def arrival {D : PD} (o : D.Orientation) (d : D.Dart) : D.Dart :=
  if o.out d = true then D.opp d else d

/-- The strand arrives at the arrival dart. -/
theorem out_arrival {D : PD} (o : D.Orientation) (d : D.Dart) : o.out (arrival o d) = false := by
  unfold arrival
  split_ifs with h
  · rw [o.out_opp, h]; rfl
  · simpa using h

/-- The arrival dart of a dart is the dart itself or the opposite one. -/
theorem arrival_eq_or {D : PD} (o : D.Orientation) (d : D.Dart) :
    arrival o d = d ∨ arrival o d = D.opp d := by
  unfold arrival
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The two darts of a passage have the same arrival dart. -/
theorem arrival_opp {D : PD} (o : D.Orientation) (d : D.Dart) :
    arrival o (D.opp d) = arrival o d := by
  unfold arrival
  rw [o.out_opp]
  cases h : o.out d
  · simp [D.opp_opp]
  · simp

/-- A dart at which a strand arrives is its own arrival dart. -/
theorem arrival_of_out_eq_false {D : PD} (o : D.Orientation) {d : D.Dart}
    (h : o.out d = false) : arrival o d = d := by
  unfold arrival
  rw [if_neg (by simp [h])]

/-- The passage after the passage through the far end of the arc at `d` is the passage through
`d`, when the strand arrives at `d`. -/
theorem nextPass_arrival_edge {D : PD} (o : D.Orientation) {d : D.Dart} (h : o.out d = false) :
    nextPass D (arrival o (D.edge d)) = d := by
  have h' : o.out (D.edge d) = true := by rw [o.out_edge, h]; rfl
  unfold arrival
  rw [if_pos h', nextPass_apply, D.opp_opp, D.edge_edge]

/-- Passing along an arc moves the arrival dart within its cycle of passages. -/
theorem sameCycle_arrival_edge {D : PD} (o : D.Orientation) (d : D.Dart) :
    (nextPass D).SameCycle (arrival o d) (arrival o (D.edge d)) := by
  cases h : o.out d
  · have e := nextPass_arrival_edge o h
    rw [arrival_of_out_eq_false o h]
    exact (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one]; exact e⟩)
  · have h' : o.out (D.edge d) = false := by rw [o.out_edge, h]; rfl
    have e : arrival o d = D.opp d := by unfold arrival; rw [if_pos h]
    rw [arrival_of_out_eq_false o h', e]
    refine ⟨1, ?_⟩
    rw [zpow_one, nextPass_apply, D.opp_opp]

/-- Following a strand through its passages stays on one component. -/
theorem componentOf_zpow_nextPass (D : PD) (k : ℤ) (i : D.Dart) :
    D.componentOf ((nextPass D ^ k) i) = D.componentOf i := by
  induction k using Int.induction_on generalizing i with
  | zero => rw [zpow_zero, Equiv.Perm.one_apply]
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, nextPass_apply, D.componentOf_edge,
      D.componentOf_opp]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have e := congrArg D.componentOf ((nextPass D).apply_symm_apply i)
    rw [nextPass_apply, D.componentOf_edge, D.componentOf_opp] at e
    exact e

/-- Two darts lie on one component exactly when their arrival darts lie on one cycle of
passages. -/
theorem componentOf_eq_iff_sameCycle_arrival {D : PD} (o : D.Orientation) (d d' : D.Dart) :
    D.componentOf d = D.componentOf d' ↔
      (nextPass D).SameCycle (arrival o d) (arrival o d') := by
  constructor
  · intro h
    have key := D.eq_of_componentOf_eq
      (fun x => (Quotient.mk (Equiv.Perm.SameCycle.setoid (nextPass D)) (arrival o x)))
      (fun x => Quotient.sound (Equiv.Perm.SameCycle.symm (sameCycle_arrival_edge o x)))
      (fun x => by rw [arrival_opp]) h
    exact Quotient.exact key
  · rintro ⟨k, hk⟩
    have h1 : ∀ x, D.componentOf (arrival o x) = D.componentOf x := fun x => by
      rcases arrival_eq_or o x with e | e
      · rw [e]
      · rw [e, D.componentOf_opp]
    rw [← h1 d, ← h1 d', ← hk, componentOf_zpow_nextPass]

/-- The times at which the strands arrive are a stacking, for a marking of the directed
diagram. -/
theorem isStacking_of_isMarking {D : PD} (o : D.Orientation) {t : D.Dart → ℕ}
    (ht : IsMarking ⟨D, o⟩ t) : IsStacking D fun d => t (arrival o d) := by
  have hinj : ∀ d d', t (arrival o d) = t (arrival o d') → arrival o d = arrival o d' :=
    fun d d' h => ht.injective _ _ (out_arrival o d) (out_arrival o d') h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    rw [arrival_opp]
  · intro d d' h
    have e := hinj d d' h
    rcases arrival_eq_or o d with e1 | e1 <;> rcases arrival_eq_or o d' with e2 | e2
    · left; rw [← e2, ← e, e1]
    · right
      have : D.opp d' = d := by rw [← e2, ← e, e1]
      rw [← this, D.opp_opp]
    · right; rw [← e2, ← e, e1]
    · left
      have : D.opp d' = D.opp d := by rw [← e2, ← e, e1]
      have h3 := congrArg D.opp this
      rwa [D.opp_opp, D.opp_opp] at h3
  · intro d
    have hi := out_arrival o d
    have hj := out_arrival o (D.edge (arrival o d))
    have hnext := nextPass_arrival_edge o hi
    rcases ht.step _ hj with hstep | hstep
    · rw [hnext] at hstep
      rcases arrival_eq_or o d with e | e
      · left
        rw [e] at hstep
        rw [e]
        exact hstep
      · right; left
        rw [e] at hstep ⊢
        exact hstep
    · right; right
      intro d' hd'
      have hc : (nextPass D).SameCycle (arrival o d) (arrival o d') :=
        (componentOf_eq_iff_sameCycle_arrival o d d').1 hd'.symm
      have hc' : (nextPass D).SameCycle (arrival o (D.edge (arrival o d))) (arrival o d') := by
        have h0 : (nextPass D).SameCycle (arrival o (D.edge (arrival o d))) (arrival o d) :=
          ⟨1, by rw [zpow_one]; exact hnext⟩
        exact h0.trans hc
      have := (hstep _ hc').1
      rwa [hnext] at this
  · intro d₁ d₂ d' h2 h' hlt
    refine ht.separated (arrival o d₁) (arrival o d') (out_arrival o d₁) (out_arrival o d')
      (fun hc => h' ((componentOf_eq_iff_sameCycle_arrival o d₁ d').2 hc).symm) hlt _ _
      ((componentOf_eq_iff_sameCycle_arrival o d₁ d₂).1 h2.symm) (Equiv.Perm.SameCycle.refl _ _)

/-- **Every diagram has a stacking.**  Direct the components of the diagram and take times that
increase along every component from a first passage to a last one, the components occupying
disjoint intervals; the time at which the strand arrives at a passage is a stacking. -/
theorem exists_isStacking (D : PD) : ∃ h, IsStacking D h := by
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨t, ht⟩ := exists_isMarking ⟨D, o⟩
  exact ⟨_, isStacking_of_isMarking o ht⟩

/-- The passage after a passage that is read from its other side lies at the far end of the arc
at the dart. -/
theorem nextPass_opp (D : PD) (u : D.Dart) : nextPass D (D.opp u) = D.edge u := by
  rw [nextPass_apply, D.opp_opp]

/-- Following a strand through a number of passages stays on one component. -/
theorem componentOf_pow_nextPass (D : PD) (k : ℕ) (i : D.Dart) :
    D.componentOf ((nextPass D ^ k) i) = D.componentOf i := by
  have := componentOf_zpow_nextPass D (k : ℤ) i
  rwa [zpow_natCast] at this

/-- A strand does not come back to a passage from the other side. -/
theorem pow_nextPass_ne_opp (D : PD) (j : ℕ) (u : D.Dart) : (nextPass D ^ j) u ≠ D.opp u := by
  obtain ⟨o⟩ := D.nonempty_orientation
  intro h
  have h1 := out_zpow_nextPass o (j : ℤ) u
  rw [zpow_natCast, h, o.out_opp] at h1
  cases hb : o.out u <;> simp [hb] at h1

/-- **The components of a diagram with crossings erased.**  Two darts of the smaller diagram lie
on one component exactly when the corresponding darts of the larger diagram do. -/
theorem componentOf_relabelDart_eq_iff {Y X : PD} {cs : List Y.Crossing}
    {f : X.Crossing → Y.Crossing} {r : X.Crossing → ZMod 4} (hcs : cs.Nodup)
    (he : Y.ErasesVia cs X f r) (d d' : X.Dart) :
    Y.componentOf (relabelDart f r d) = Y.componentOf (relabelDart f r d') ↔
      X.componentOf d = X.componentOf d' := by
  obtain ⟨oX⟩ := X.nonempty_orientation
  obtain ⟨oY⟩ := Y.nonempty_orientation
  have hS : ∀ {a b : X.Dart}, (nextPass X).SameCycle a b →
      (nextPass Y).SameCycle (relabelDart f r a) (relabelDart f r b) := fun hc =>
    sameCycle_relabelDart (X := ⟨X, oX⟩) (Y := ⟨Y, oY⟩) hcs he hc
  have hS' : ∀ {a b : X.Dart}, (nextPass Y).SameCycle (relabelDart f r a) (relabelDart f r b) →
      (nextPass X).SameCycle a b := fun hc =>
    sameCycle_of_relabelDart (X := ⟨X, oX⟩) (Y := ⟨Y, oY⟩) hcs he hc
  rw [componentOf_eq_iff_sameCycle_nextPass, componentOf_eq_iff_sameCycle_nextPass,
    opp_relabelDart]
  constructor
  · rintro (h | h)
    · exact Or.inl (hS' h)
    · exact Or.inr (hS' h)
  · rintro (h | h)
    · exact Or.inl (hS h)
    · exact Or.inr (hS h)

/-- A sequence of numbers that takes, at a place strictly between `p` and `q`, a value that is at
most its values at `p` and at `q`, has a place strictly between `p` and `q` whose value is at most
the values at the two neighbouring places. -/
theorem exists_interior_min (c : ℕ → ℕ) {p q i₀ : ℕ} (hp : p < i₀) (hq : i₀ < q)
    (h1 : c i₀ ≤ c p) (h2 : c i₀ ≤ c q) :
    ∃ i, p < i ∧ i < q ∧ c i ≤ c (i - 1) ∧ c i ≤ c (i + 1) := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Ioo p q) c
    ⟨i₀, Finset.mem_Ioo.2 ⟨hp, hq⟩⟩
  rw [Finset.mem_Ioo] at hi
  have hle : c i ≤ c i₀ := hmin i₀ (Finset.mem_Ioo.2 ⟨hp, hq⟩)
  refine ⟨i, hi.1, hi.2, ?_, ?_⟩
  · by_cases hpi : p < i - 1
    · exact hmin (i - 1) (Finset.mem_Ioo.2 ⟨hpi, by omega⟩)
    · have e : i - 1 = p := by omega
      rw [e]
      exact hle.trans h1
  · by_cases hqi : i + 1 < q
    · exact hmin (i + 1) (Finset.mem_Ioo.2 ⟨by omega, hqi⟩)
    · have e : i + 1 = q := by omega
      rw [e]
      exact hle.trans h2

/-- In a stacking, a passage that is not higher than its two neighbouring passages is the lowest
of its component. -/
theorem IsStacking.le_of_local_min {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h) {v : D.Dart}
    (h1 : h v ≤ h (D.edge v)) (h2 : h v ≤ h (D.edge (D.opp v))) {d' : D.Dart}
    (hd' : D.componentOf d' = D.componentOf v) : h v ≤ h d' := by
  rcases hh.unimodal v with h3 | h3 | h3
  · exact absurd h1 (not_le.2 h3)
  · exact absurd h2 (not_le.2 h3)
  · exact h3 d' hd'

/-- In a stacking, a passage on the walk from `u` that is not higher than the passages before and
after it on the walk is the lowest of the component of `u`. -/
theorem IsStacking.pow_nextPass_le {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h) (u : D.Dart)
    {i : ℕ} (hi : 0 < i) (h1 : h ((nextPass D ^ i) u) ≤ h ((nextPass D ^ (i - 1)) u))
    (h2 : h ((nextPass D ^ i) u) ≤ h ((nextPass D ^ (i + 1)) u)) {d' : D.Dart}
    (hd' : D.componentOf d' = D.componentOf u) : h ((nextPass D ^ i) u) ≤ h d' := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1
  have e1 : (nextPass D ^ (i + 1)) u = D.edge (D.opp ((nextPass D ^ i) u)) := by
    rw [pow_succ', Equiv.Perm.mul_apply, nextPass_apply]
  have e2 : (nextPass D ^ (i + 1 + 1)) u = D.edge (D.opp ((nextPass D ^ (i + 1)) u)) := by
    rw [pow_succ', Equiv.Perm.mul_apply, nextPass_apply]
  have e3 : D.edge ((nextPass D ^ (i + 1)) u) = D.opp ((nextPass D ^ i) u) := by
    rw [e1, D.edge_edge]
  refine hh.le_of_local_min ?_ ?_ (hd'.trans (componentOf_pow_nextPass D (i + 1) u).symm)
  · rw [e3, hh.opp]
    exact h1
  · rw [← e2]
    exact h2

/-- **The first return is lower.**  In a stacking, let `u` be a passage whose next passage is
lower, and mark some of the passages.  If some marked passage on the walk from `u` is lower than
`u`, then the first marked passage on the walk is lower than `u`: otherwise the heights along
the component would have two local minima. -/
theorem IsStacking.first_return_lt {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h)
    (K : D.Dart → Prop) (u : D.Dart) (hu : h (nextPass D u) < h u) {k : ℕ} (hk : 0 < k)
    (hKk : K ((nextPass D ^ k) u)) (hmin : ∀ j, 0 < j → j < k → ¬ K ((nextPass D ^ j) u))
    {n : ℕ} (hKn : K ((nextPass D ^ n) u)) (hn : h ((nextPass D ^ n) u) < h u) :
    h ((nextPass D ^ k) u) < h u := by
  classical
  by_contra hcon
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ j, c j = h ((nextPass D ^ j) u) := ⟨_, fun _ => rfl⟩
  have hc0 : c 0 = h u := by rw [hc, pow_zero, Equiv.Perm.one_apply]
  have hc1 : c 1 = h (nextPass D u) := by rw [hc, pow_one]
  have h10 : c 1 < c 0 := by rw [hc0, hc1]; exact hu
  have hck : c 0 ≤ c k := by rw [hc0, hc]; exact not_lt.mp hcon
  have hex : ∃ m, 0 < m ∧ K ((nextPass D ^ m) u) ∧ c m < c 0 := by
    refine ⟨n, ?_, hKn, ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | h0
      · rw [pow_zero, Equiv.Perm.one_apply] at hn
        exact absurd hn (lt_irrefl _)
      · exact h0
    · rw [hc0, hc]
      exact hn
  obtain ⟨N, ⟨hN0, hKN, hcN⟩, hNmin'⟩ : ∃ N, (0 < N ∧ K ((nextPass D ^ N) u) ∧ c N < c 0) ∧
      ∀ m, m < N → ¬ (0 < m ∧ K ((nextPass D ^ m) u) ∧ c m < c 0) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hNmin : ∀ m, 0 < m → m < N → K ((nextPass D ^ m) u) → c 0 ≤ c m := fun m hm hmN hKm =>
    not_lt.mp fun hlt => hNmin' m hmN ⟨hm, hKm, hlt⟩
  have hkN : k < N := by
    rcases lt_trichotomy k N with h1 | h1 | h1
    · exact h1
    · rw [← h1] at hcN
      omega
    · exact absurd hKN (hmin N hN0 h1)
  -- the walk does not come back to `u` before the passage `N`
  have hper : ∀ j, 0 < j → j ≤ N → (nextPass D ^ j) u ≠ u := by
    intro j hj hjN e
    rcases Nat.lt_or_ge j N with h1 | h1
    · have e2 : (nextPass D ^ N) u = (nextPass D ^ (N - j)) u := by
        have e3 : N = (N - j) + j := by omega
        conv_lhs => rw [e3, pow_add, Equiv.Perm.mul_apply, e]
      have h3 := hNmin (N - j) (by omega) (by omega) (by rw [← e2]; exact hKN)
      have h4 : c (N - j) = c N := by rw [hc, hc, e2]
      omega
    · obtain rfl : j = N := by omega
      have h4 : c j = c 0 := by rw [hc, e, hc0]
      omega
  -- the first time after the passage `N` at which the walk is back at `u`
  have hexq : ∃ q, N < q ∧ (nextPass D ^ q) u = u := by
    refine ⟨orderOf (nextPass D) * (N + 1), ?_, ?_⟩
    · have := orderOf_pos (nextPass D)
      nlinarith
    · rw [pow_mul, pow_orderOf_eq_one, one_pow, Equiv.Perm.one_apply]
  obtain ⟨q, ⟨hNq, hq⟩, hqmin'⟩ : ∃ q, (N < q ∧ (nextPass D ^ q) u = u) ∧
      ∀ m, m < q → ¬ (N < m ∧ (nextPass D ^ m) u = u) :=
    ⟨Nat.find hexq, Nat.find_spec hexq, fun m hm => Nat.find_min hexq hm⟩
  have hcq : c q = c 0 := by rw [hc, hq, hc0]
  have hk1 : 1 < k := by
    by_contra h1
    obtain rfl : k = 1 := by omega
    omega
  -- two places at which the height is not above the neighbouring heights
  obtain ⟨i, hi0, hik, hi1, hi2⟩ := exists_interior_min c (p := 0) (q := k) (i₀ := 1)
    Nat.one_pos hk1 h10.le (by omega)
  obtain ⟨i', hi'k, hi'q, hi'1, hi'2⟩ := exists_interior_min c (p := k) (q := q) (i₀ := N)
    hkN hNq (by omega) (by omega)
  have hcomp : ∀ j, D.componentOf ((nextPass D ^ j) u) = D.componentOf u := fun j =>
    componentOf_pow_nextPass D j u
  have hle1 : c i ≤ c i' := by
    have := hh.pow_nextPass_le u hi0 (by rw [← hc, ← hc]; exact hi1)
      (by rw [← hc, ← hc]; exact hi2) (hcomp i')
    rwa [← hc, ← hc] at this
  have hle2 : c i' ≤ c i := by
    have := hh.pow_nextPass_le u (i := i') (by omega) (by rw [← hc, ← hc]; exact hi'1)
      (by rw [← hc, ← hc]; exact hi'2) (hcomp i)
    rwa [← hc, ← hc] at this
  have heq : h ((nextPass D ^ i) u) = h ((nextPass D ^ i') u) := by
    rw [← hc, ← hc]
    exact le_antisymm hle1 hle2
  rcases hh.injective _ _ heq with e | e
  · have hP : (nextPass D ^ (i' - i)) u = u := by
      have e3 : (nextPass D ^ i) ((nextPass D ^ (i' - i)) u) = (nextPass D ^ i) u := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (i' - i) = i' by omega]
        exact e
      exact (nextPass D ^ i).injective e3
    rcases Nat.lt_or_ge N (i' - i) with h1 | h1
    · exact hqmin' _ (by omega) ⟨h1, hP⟩
    · exact hper _ (by omega) h1 hP
  · have e3 : (nextPass D ^ (i' - i)) ((nextPass D ^ i) u) = D.opp ((nextPass D ^ i) u) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show (i' - i) + i = i' by omega]
      exact e
    exact pow_nextPass_ne_opp D _ _ e3

/-- The next passage of the diagram with crossings erased is lower than a passage, when the next
passage of the larger diagram is lower and some passage of the component in the smaller diagram
is lower. -/
theorem IsStacking.relabelDart_nextPass_lt {Y X : PD} {cs : List Y.Crossing}
    {f : X.Crossing → Y.Crossing} {r : X.Crossing → ZMod 4} (hcs : cs.Nodup)
    (he : Y.ErasesVia cs X f r) {h : Y.Dart → ℕ} (hh : IsStacking Y h) {d d' : X.Dart}
    (hc : (nextPass X).SameCycle d d') (hlt : h (relabelDart f r d') < h (relabelDart f r d))
    (hY : h (nextPass Y (relabelDart f r d)) < h (relabelDart f r d)) :
    h (relabelDart f r (nextPass X d)) < h (relabelDart f r d) := by
  obtain ⟨oX⟩ := X.nonempty_orientation
  obtain ⟨oY⟩ := Y.nonempty_orientation
  obtain ⟨k, hk, hkd, hkm⟩ :=
    exists_relabelDart_nextPass (X := ⟨X, oX⟩) (Y := ⟨Y, oY⟩) hcs he d
  have hnot : ∀ x : X.Dart, (relabelDart f r x).1 ∉ cs := fun x =>
    relabelDart_fst_not_mem (X := ⟨X, oX⟩) (Y := ⟨Y, oY⟩) he x
  obtain ⟨n, -, hn⟩ :=
    (sameCycle_relabelDart (X := ⟨X, oX⟩) (Y := ⟨Y, oY⟩) hcs he hc).exists_pow_eq'
  have hkd' : relabelDart f r (nextPass X d) = (nextPass Y ^ k) (relabelDart f r d) := hkd
  rw [hkd']
  refine hh.first_return_lt (fun v => v.1 ∉ cs) (relabelDart f r d) hY hk ?_
    (fun j hj hjk => not_not.2 (hkm j hj hjk)) (n := n) ?_ ?_
  · rw [← hkd']
    exact hnot _
  · have hn' : (nextPass Y ^ n) (relabelDart f r d) = relabelDart f r d' := hn
    rw [hn']
    exact hnot _
  · have hn' : (nextPass Y ^ n) (relabelDart f r d) = relabelDart f r d' := hn
    rw [hn']
    exact hlt

/-- **A stacking restricts to the diagram with crossings erased.**  If `X` is the diagram `Y`
with the crossings of a list erased, then a stacking of `Y`, read at the darts of `X`, is a
stacking of `X`. -/
theorem IsStacking.of_erasesVia {Y X : PD} {cs : List Y.Crossing} {f : X.Crossing → Y.Crossing}
    {r : X.Crossing → ZMod 4} (hcs : cs.Nodup) (he : Y.ErasesVia cs X f r) {h : Y.Dart → ℕ}
    (hh : IsStacking Y h) : IsStacking X (h ∘ relabelDart f r) := by
  have hopp : ∀ d : X.Dart, h (relabelDart f r (X.opp d)) = h (relabelDart f r d) := fun d => by
    rw [← opp_relabelDart, hh.opp]
  refine ⟨hopp, fun d d' hd => ?_, fun d => ?_, fun d₁ d₂ d' h2 h' hlt => ?_⟩
  · rcases hh.injective _ _ hd with e | e
    · exact Or.inl (relabelDart_injective he.2.1 r e)
    · rw [opp_relabelDart] at e
      exact Or.inr (relabelDart_injective he.2.1 r e)
  · by_cases hlow : ∀ d', X.componentOf d' = X.componentOf d →
        (h ∘ relabelDart f r) d ≤ (h ∘ relabelDart f r) d'
    · exact Or.inr (Or.inr hlow)
    · -- a lower passage on the walk from `d`
      obtain ⟨d', hc, hlt⟩ : ∃ d', (nextPass X).SameCycle d d' ∧
          h (relabelDart f r d') < h (relabelDart f r d) := by
        by_contra hcon
        refine hlow fun d' hd' => not_lt.mp fun hlt => ?_
        rcases (componentOf_eq_iff_sameCycle_nextPass X d d').1 hd'.symm with hc | hc
        · exact hcon ⟨d', hc, hlt⟩
        · exact hcon ⟨X.opp d', hc, by rw [hopp]; exact hlt⟩
      rcases hh.unimodal (relabelDart f r d) with h1 | h1 | h1
      · left
        have h2 := hh.relabelDart_nextPass_lt hcs he (d := X.opp d) (d' := X.opp d')
          (sameCycle_opp hc) (by rw [hopp, hopp]; exact hlt)
          (by rw [← opp_relabelDart, nextPass_opp, hh.opp]; exact h1)
        rw [nextPass_opp, hopp] at h2
        exact h2
      · right; left
        have h2 := hh.relabelDart_nextPass_lt hcs he hc hlt (by rw [nextPass_apply]; exact h1)
        rw [nextPass_apply] at h2
        exact h2
      · exfalso
        have hcomp : X.componentOf d' = X.componentOf d :=
          ((componentOf_eq_iff_sameCycle_nextPass X d d').2 (Or.inl hc)).symm
        have := h1 _ ((componentOf_relabelDart_eq_iff hcs he d' d).2 hcomp)
        omega
  · exact hh.separated _ _ _ ((componentOf_relabelDart_eq_iff hcs he d₂ d₁).2 h2)
      (fun e => h' ((componentOf_relabelDart_eq_iff hcs he d' d₁).1 e)) hlt

/-- **The crossings to change in the diagram with crossings erased.**  If `X` is the diagram `Y`
with the crossings of a list erased, then a crossing of `X` differs from the target of a stacking
of `Y` read at the darts of `X` exactly if the corresponding crossing of `Y` differs from the
target of the stacking. -/
theorem mem_badSet_of_erasesVia {Y X : PD} {cs : List Y.Crossing} {f : X.Crossing → Y.Crossing}
    {r : X.Crossing → ZMod 4} (he : Y.ErasesVia cs X f r) {h : Y.Dart → ℕ}
    (hh : IsStacking Y h) (x : X.Crossing) :
    x ∈ badSet X (target X (h ∘ relabelDart f r)) ↔ f x ∈ badSet Y (target Y h) := by
  have hov : X.isOver (x, 1) = Y.isOver (f x, 1 + r x) := (he.2.2.2.2 x 1).symm
  have hne : h (f x, 0) ≠ h (f x, 1) := fun e => by
    rcases hh.injective _ _ e with e' | e'
    · have e2 : (1 : ZMod 4) = 0 := congrArg Prod.snd e'
      exact absurd e2 (by decide)
    · have e2 : (1 : ZMod 4) = 0 + 2 := congrArg Prod.snd e'
      exact absurd e2 (by decide)
  have H2 : h (f x, 2) = h (f x, 0) := hh.opp (f x, 0)
  have H3 : h (f x, 3) = h (f x, 1) := hh.opp (f x, 1)
  have A1 : Y.isOver (f x, 1) = !Y.isOver (f x, 0) := Y.isOver_rot (f x) 0
  have A2 : Y.isOver (f x, 2) = !Y.isOver (f x, 1) := Y.isOver_rot (f x) 1
  have A3 : Y.isOver (f x, 3) = !Y.isOver (f x, 2) := Y.isOver_rot (f x) 2
  have A0 : Y.isOver (f x, 0) = !Y.isOver (f x, 1) := by rw [A1, Bool.not_not]
  have flip : ∀ (A : Bool) (p q : ℕ), p ≠ q → ((!A) ≠ decide (p < q) ↔ A ≠ decide (q < p)) := by
    intro A p q hpq
    rcases lt_or_gt_of_ne hpq with hl | hl
    · have hl' : ¬ q < p := not_lt.2 hl.le
      cases A <;> simp [hl, hl']
    · have hl' : ¬ p < q := not_lt.2 hl.le
      cases A <;> simp [hl, hl']
  rw [mem_badSet, mem_badSet]
  show X.isOver (x, 1) ≠ decide (h (f x, 1 + r x) < h (f x, 0 + r x)) ↔
    Y.isOver (f x, 1) ≠ decide (h (f x, 1) < h (f x, 0))
  rw [hov]
  have hs : ∀ s : ZMod 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  rcases hs (r x) with e | e | e | e <;> rw [e]
  · exact Iff.rfl
  · show Y.isOver (f x, 2) ≠ decide (h (f x, 2) < h (f x, 1)) ↔ _
    rw [A2, H2]
    exact flip _ _ _ hne
  · show Y.isOver (f x, 3) ≠ decide (h (f x, 3) < h (f x, 2)) ↔ _
    rw [A3, A2, H3, H2, Bool.not_not]
  · show Y.isOver (f x, 0) ≠ decide (h (f x, 0) < h (f x, 3)) ↔ _
    rw [A0, H3]
    exact flip _ _ _ hne

section Flip

variable {D : PD} {a b c : D.Dart}

/-- The dart across the crossing in the diagram with a triangle flipped. -/
theorem opp_flipTriangle (D : PD) (a b c : D.Dart) (d : D.Dart) :
    (D.flipTriangle a b c).opp d = D.opp d := by
  change ((d.1, d.2 + 2) : D.Dart) = (d.1, d.2 + 2)
  rfl

/-- Two darts lie on one component of the diagram with a triangle flipped exactly when the
exchanged darts lie on one component of the given diagram. -/
theorem componentOf_flipTriangle_eq_iff (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (d d' : D.Dart) :
    (D.flipTriangle a b c).componentOf d = (D.flipTriangle a b c).componentOf d' ↔
      D.componentOf (D.trianglePerm a b c d) = D.componentOf (D.trianglePerm a b c d') := by
  rw [componentOf_eq_iff_sameCycle_nextPass, componentOf_eq_iff_sameCycle_nextPass,
    sameCycle_nextPass_flipTriangle hab hbc hac h₁ h₂ h₃,
    sameCycle_nextPass_flipTriangle hab hbc hac h₁ h₂ h₃]
  rw [opp_flipTriangle, trianglePerm_opp_apply hab hbc hac]

/-- **The flip of a triangle keeps the signs of the self-crossings.**  Moving a strand across a
triangle does not change the sum of the signs of the crossings at which a component meets
itself: the crossings keep their strands, and the strands keep their directions. -/
theorem selfWrithe_flipTriangle (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a) :
    selfWrithe (D.flipTriangle a b c) = selfWrithe D := by
  obtain ⟨o⟩ := D.nonempty_orientation
  rw [selfWrithe_eq (D.flipTriangle a b c) (flipped ⟨D, o⟩ h₁ h₂ h₃).2, selfWrithe_eq D o]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : (D.flipTriangle a b c).componentOf (x, 0) =
      (D.flipTriangle a b c).componentOf (x, 1) ↔
        D.componentOf (x, 0) = D.componentOf (x, 1) := by
    rw [componentOf_flipTriangle_eq_iff hab hbc hac h₁ h₂ h₃,
      componentOf_trianglePerm hab hbc hac h₁ h₂ h₃, componentOf_trianglePerm hab hbc hac h₁ h₂ h₃]
  have hsign : (D.flipTriangle a b c).sign (flipped ⟨D, o⟩ h₁ h₂ h₃).2 x = D.sign o x := by
    unfold PD.sign PD.oddOver
    rfl
  rw [if_congr hiff rfl rfl, hsign]

end Flip

end KauffmanDescent

end LinkPoly
