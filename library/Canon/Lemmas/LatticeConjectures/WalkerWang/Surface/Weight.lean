import Canon.LatticeConjectures.PlaquetteCurves
import Canon.Lemmas.CombinatorialMap.PlaquetteSystem
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Iterate
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Abel

/-!
# Weights of the points of a family of closed curves

A family of closed curves on a finite set of points is given by two involutions without fixed
points, `α` along the chords and `β` across the sides, and a starting point of each curve, such
that every point is on exactly one curve. A curve enters a hexagon at the iterates of its start
under `β ∘ α` and leaves at their partners along `α`. An assignment `σ` of group elements to the
curves becomes a weight on the points: `σ p` where the curve `p` enters and `-σ p` where it
leaves. These are exactly the weights that change sign along both involutions.

## Main definitions

* `LatticeConjectures.IsCurveFamily`: the conditions on the involutions and the starts.
* `LatticeConjectures.curveWeight`: the weight of an assignment to the curves.
* `LatticeConjectures.PlaquetteCurves.isCurveFamily`: plaquette curves are such a family.
-/

namespace LatticeConjectures

open Function

variable {X P : Type*} (α β : X → X) (start : P → X)

/-- Two involutions without fixed points and a start for each curve, every point being on exactly
one curve, as an entry point or as the partner of one. -/
structure IsCurveFamily : Prop where
  /-- Chords go both ways. -/
  involutive_chord : Involutive α
  /-- No chord joins a point to itself. -/
  chord_ne : ∀ x, α x ≠ x
  /-- Sides are crossed both ways. -/
  involutive_join : Involutive β
  /-- No point is its own other side. -/
  join_ne : ∀ x, β x ≠ x
  /-- Every point is on exactly one curve. -/
  cover : ∀ x, ∃! p, ∃ n, (β ∘ α)^[n] (start p) = x ∨ (β ∘ α)^[n] (start p) = α x

/-- The curve `p` enters at the point `x`. -/
def EntersAt (p : P) (x : X) : Prop :=
  ∃ n, (β ∘ α)^[n] (start p) = x

variable {G : Type*} [AddCommGroup G] [Fintype P]

open Classical in
/-- The weight of an assignment `σ` at a point: `σ p` where the curve `p` enters and `-σ p`
where it leaves. -/
noncomputable def curveWeight : (P → G) →+ (X → G) where
  toFun σ x := ∑ p, ((if EntersAt α β start p x then σ p else 0) -
    if EntersAt α β start p (α x) then σ p else 0)
  map_zero' := funext fun x => by simp
  map_add' σ τ := funext fun x => by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> abel

variable (X G) in
/-- The weights that change sign along both involutions. -/
def signedWeights : AddSubgroup (X → G) where
  carrier := {s | (∀ x, s (α x) = -s x) ∧ ∀ x, s (β x) = -s x}
  zero_mem' := ⟨fun _ => neg_zero.symm, fun _ => neg_zero.symm⟩
  add_mem' := fun hs ht =>
    ⟨fun x => by simp only [Pi.add_apply, hs.1 x, ht.1 x, neg_add],
      fun x => by simp only [Pi.add_apply, hs.2 x, ht.2 x, neg_add]⟩
  neg_mem' := fun hs =>
    ⟨fun x => by simp only [Pi.neg_apply, hs.1 x], fun x => by simp only [Pi.neg_apply, hs.2 x]⟩

variable {α β start}

namespace IsCurveFamily

variable (h : IsCurveFamily α β start)
include h

omit [Fintype P] in
/-- Going on along a curve is injective. -/
theorem next_injective : Injective (β ∘ α) :=
  h.involutive_join.injective.comp h.involutive_chord.injective

omit [Fintype P] in
/-- No iterate takes a point to the other end of its chord. -/
theorem iterate_ne_chord : ∀ (k : ℕ) (x : X), (β ∘ α)^[k] x ≠ α x
  | 0, x => (h.chord_ne x).symm
  | 1, x => h.join_ne (α x)
  | k + 2, x => fun hk => by
    refine iterate_ne_chord k ((β ∘ α) x) ?_
    rw [iterate_succ_apply', iterate_succ_apply, comp_apply] at hk
    have h1 := congrArg (α ∘ β) hk
    simp only [comp_apply, h.involutive_join (α _), h.involutive_chord ((β ∘ α)^[k] _)] at h1
    exact h1

variable [Finite X]

omit [Fintype P] in
/-- A curve enters at the next point exactly when it enters at the point. -/
theorem entersAt_next_iff (p : P) (x : X) :
    EntersAt α β start p (β (α x)) ↔ EntersAt α β start p x := by
  constructor
  · rintro ⟨n, hn⟩
    have hper := minimalPeriod_pos_of_mem_periodicPts (h.next_injective.mem_periodicPts (start p))
    refine ⟨minimalPeriod (β ∘ α) (start p) - 1 + n, h.next_injective ?_⟩
    have he : (minimalPeriod (β ∘ α) (start p) - 1 + n).succ =
        n + minimalPeriod (β ∘ α) (start p) := by omega
    rw [← iterate_succ_apply' (β ∘ α), he, iterate_add_apply, iterate_minimalPeriod, hn, comp_apply]
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rw [iterate_succ_apply', hn, comp_apply]⟩

omit [Fintype P] in
/-- A curve enters across a side exactly where it leaves. -/
theorem entersAt_join_iff (p : P) (x : X) :
    EntersAt α β start p (β x) ↔ EntersAt α β start p (α x) := by
  rw [← h.entersAt_next_iff p (α x), h.involutive_chord x]

omit [Fintype P] [Finite X] in
/-- A curve that enters at a point has only one entry there, and no curve leaves there. -/
theorem eq_of_entersAt {p q : P} {x : X} (hp : EntersAt α β start p x)
    (hq : EntersAt α β start q x ∨ EntersAt α β start q (α x)) : q = p := by
  refine (h.cover x).unique ?_ ?_
  · rcases hq with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, Or.inl hn⟩
    · exact ⟨n, Or.inr hn⟩
  · obtain ⟨n, hn⟩ := hp
    exact ⟨n, Or.inl hn⟩

omit [Fintype P] in
/-- No curve leaves where a curve enters. -/
theorem not_entersAt_chord {p q : P} {x : X} (hp : EntersAt α β start p x) :
    ¬EntersAt α β start q (α x) := fun hq => by
  obtain rfl := h.eq_of_entersAt hp (Or.inr hq)
  obtain ⟨m, hm⟩ := hp
  obtain ⟨n, hn⟩ := hq
  have hper := minimalPeriod_pos_of_mem_periodicPts (h.next_injective.mem_periodicPts (start q))
  obtain ⟨k, hk⟩ : ∃ k, minimalPeriod (β ∘ α) (start q) * m + n = k + m :=
    ⟨_, (Nat.sub_add_cancel (le_add_right (Nat.le_mul_of_pos_left m hper))).symm⟩
  refine h.iterate_ne_chord k x ?_
  rw [← hm, ← iterate_add_apply, ← hk, add_comm, iterate_add_apply,
    iterate_mul, iterate_fixed iterate_minimalPeriod, hn, hm]

omit [Fintype P] [Finite X] h in
/-- A curve starts where it enters. -/
theorem entersAt_start (p : P) : EntersAt α β start p (start p) :=
  ⟨0, rfl⟩

omit [Fintype P] [Finite X] in
/-- At every point a curve enters or leaves. -/
theorem exists_entersAt (x : X) :
    ∃ p, EntersAt α β start p x ∨ EntersAt α β start p (α x) := by
  obtain ⟨p, ⟨n, hn | hn⟩, -⟩ := h.cover x
  · exact ⟨p, Or.inl ⟨n, hn⟩⟩
  · exact ⟨p, Or.inr ⟨n, hn⟩⟩

/-- The weight where a curve enters is the value at the curve. -/
theorem curveWeight_of_entersAt (σ : P → G) {p : P} {x : X} (hp : EntersAt α β start p x) :
    curveWeight α β start σ x = σ p := by
  classical
  change ∑ q, _ = _
  rw [Finset.sum_eq_single p]
  · rw [if_pos hp, if_neg (h.not_entersAt_chord hp), sub_zero]
  · intro q _ hq
    rw [if_neg fun hx => hq (h.eq_of_entersAt hp (Or.inl hx)),
      if_neg (h.not_entersAt_chord hp), sub_zero]
  · exact fun hx => absurd (Finset.mem_univ p) hx

omit [Finite X] in
/-- The weight changes sign along a chord. -/
theorem curveWeight_chord (σ : P → G) (x : X) :
    curveWeight α β start σ (α x) = -curveWeight α β start σ x := by
  classical
  change ∑ q, _ = -∑ q, _
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [h.involutive_chord x, neg_sub]

/-- The weight changes sign across a side. -/
theorem curveWeight_join (σ : P → G) (x : X) :
    curveWeight α β start σ (β x) = -curveWeight α β start σ x := by
  classical
  change ∑ q, _ = -∑ q, _
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : EntersAt α β start q (α (β x)) ↔ EntersAt α β start q x := by
    rw [← h.entersAt_next_iff q (α (β x)), h.involutive_chord (β x), h.involutive_join x]
  simp only [h.entersAt_join_iff q x, h1, neg_sub]

/-- The weight where a curve leaves is the opposite of the value at the curve. -/
theorem curveWeight_of_leavesAt (σ : P → G) {p : P} {x : X}
    (hp : EntersAt α β start p (α x)) : curveWeight α β start σ x = -σ p := by
  rw [← h.curveWeight_of_entersAt σ hp, h.curveWeight_chord, neg_neg]

/-- The weight at the start of a curve is the value at the curve. -/
theorem curveWeight_start (σ : P → G) (p : P) : curveWeight α β start σ (start p) = σ p :=
  h.curveWeight_of_entersAt σ (entersAt_start p)

/-- Different assignments have different weights. -/
theorem curveWeight_injective : Injective (curveWeight α β start : (P → G) →+ X → G) :=
  fun σ τ hστ => funext fun p => by
    rw [← h.curveWeight_start σ p, hστ, h.curveWeight_start]

omit [Fintype P] [Finite X] h in
/-- A weight that changes sign along both involutions is constant where a curve enters. -/
theorem apply_of_entersAt {s : X → G} (hs : s ∈ signedWeights X α β G) {p : P} {x : X}
    (hp : EntersAt α β start p x) : s x = s (start p) := by
  obtain ⟨n, rfl⟩ := hp
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', comp_apply, hs.2, hs.1, neg_neg, ih]

/-- Every weight that changes sign along both involutions comes from its values at the starts. -/
theorem curveWeight_comp_start {s : X → G} (hs : s ∈ signedWeights X α β G) :
    curveWeight α β start (s ∘ start) = s := by
  funext x
  obtain ⟨p, hp | hp⟩ := h.exists_entersAt x
  · rw [h.curveWeight_of_entersAt _ hp, apply_of_entersAt hs hp, comp_apply]
  · rw [h.curveWeight_of_leavesAt _ hp, ← neg_neg (s x), ← hs.1 x, apply_of_entersAt hs hp,
      comp_apply]

end IsCurveFamily

section SidePoints

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}
  {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- No point is its own other side. -/
theorem joinPoint_ne : ∀ x : Γ.SidePoint mid corner, joinPoint x ≠ x
  | ⟨_, true, top, _⟩, hx => Bool.not_ne_self top
      (congrArg (fun z : Γ.SidePoint mid corner => z.2.2.1) hx)
  | ⟨d, false, _, _⟩, hx =>
      Γ.flip_ne d (congrArg (fun z : Γ.SidePoint mid corner => z.1) hx)

/-- The other side of a point of a middle is on the other dart, in the same sheet. -/
theorem joinPoint_mid : ∀ {x : Γ.SidePoint mid corner}, x.2.1 = false →
    (joinPoint x).1 = Γ.flip x.1 ∧ (joinPoint x).2.1 = false ∧ (joinPoint x).2.2.1 = x.2.2.1
  | ⟨_, false, _, _⟩, _ => ⟨rfl, rfl, rfl⟩

/-- The other side of a point of a corner is on the same corner, in the other sheet. -/
theorem joinPoint_corner : ∀ {x : Γ.SidePoint mid corner}, x.2.1 = true →
    (joinPoint x).1 = x.1 ∧ (joinPoint x).2.1 = true ∧ (joinPoint x).2.2.1 = !x.2.2.1
  | ⟨_, true, _, _⟩, _ => ⟨rfl, rfl, rfl⟩

end SidePoints

namespace PlaquetteCurves

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Finite D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The curves of the plaquettes are a family of closed curves on the points of the hexagons. -/
theorem isCurveFamily : IsCurveFamily L.chord joinPoint L.start where
  involutive_chord := L.chord_chord
  chord_ne := L.chord_ne
  involutive_join := joinPoint_joinPoint
  join_ne := joinPoint_ne
  cover := L.cover

/-- The points at which a curve enters are the points of its loop. -/
theorem entersAt_iff_mem_loop {p : P} {x : Γ.SidePoint L.mid L.corner} :
    EntersAt L.chord joinPoint L.start p x ↔ x ∈ L.loop p := by
  simp only [loop, List.mem_iterate]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨_, Nat.mod_lt n (minimalPeriod_pos_of_mem_periodicPts
      (L.isCurveFamily.next_injective.mem_periodicPts (L.start p))),
      iterate_mod_minimalPeriod_eq.symm⟩
  · rintro ⟨n, -, rfl⟩
    exact ⟨n, rfl⟩

/-- The points of a loop are distinct. -/
theorem nodup_loop (p : P) : (L.loop p).Nodup := by
  rw [loop, List.nodup_iff_injective_getElem]
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  simp only [List.getElem_iterate] at h
  rw [List.length_iterate] at ha hb
  exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).1 h)

open Classical in
/-- A sum over the entries of a curve is the sum along its loop. -/
theorem sum_filter_entersAt [Fintype D] {H : Type*} [AddCommMonoid H] (p : P)
    (f : Γ.SidePoint L.mid L.corner → H) :
    ∑ x with EntersAt L.chord joinPoint L.start p x, f x = ((L.loop p).map f).sum := by
  rw [← List.sum_toFinset f (L.nodup_loop p)]
  exact Finset.sum_congr (Finset.ext fun x => by simp [L.entersAt_iff_mem_loop]) fun _ _ => rfl

end PlaquetteCurves

end LatticeConjectures
