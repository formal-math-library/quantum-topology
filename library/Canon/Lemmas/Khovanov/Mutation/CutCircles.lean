/-
The circles of a smoothing cut by a circle with four points.
-/
import Canon.Lemmas.Khovanov.Mutation.DiscMutation
import Canon.Lemmas.Khovanov.Odd.RegionPotential
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Circles cut by the circle of a mutation

When the arcs through the circle are cut, the circles of a smoothing inside the disc become
closed circles and two strands, each joining two neighbours among the four points; likewise
outside.  Neighbours are told from opposite points by a checkerboard colouring, so no count of
faces is needed.

* `Function.Involutive.exists_fixed_partner`: the ends of a strand.
* `Diagram.PD.DiscMutation.cutSetoid`: the classes of the cut circles.
* `Diagram.PD.DiscMutation.exists_innerMatch`, `exists_outerMatch`: the two matchings.
-/

/-- In the orbit of a point fixed by the involution `a`, under `a` and an involution `b` without
fixed points, exactly one other point is fixed by `a`.  A two-colouring that both involutions
change, off the fixed points, gives the two fixed points different colours. -/
theorem Function.Involutive.exists_fixed_partner {α : Type*} [Finite α] {a b : α → α}
    (ha : Function.Involutive a) (hb : Function.Involutive b) (hb' : ∀ x, b x ≠ x)
    {χ : α → Bool} (hbχ : ∀ x, χ (b x) = !χ x) (haχ : ∀ x, a x ≠ x → χ (a x) = !χ x)
    {x : α} (hx : a x = x) :
    ∃ y, a y = y ∧ χ y = (!χ x) ∧ StateCircles.circleSetoid a b x y ∧
      ∀ z, a z = z → StateCircles.circleSetoid a b x z → z = x ∨ z = y := by
  set σ : α → α := a ∘ b with hσ
  have hσi : Function.Injective σ := ha.injective.comp hb.injective
  set P := Function.minimalPeriod σ x with hP
  have hPpos : 0 < P :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hσi.mem_periodicPts x)
  have hPx : σ^[P] x = x := Function.iterate_minimalPeriod
  have hsucc : ∀ n, σ^[n + 1] x = a (b (σ^[n] x)) := fun n => by
    rw [Function.iterate_succ_apply']
    rfl
  have hrev : ∀ n, n ≤ P → a (σ^[n] x) = σ^[P - n] x := by
    intro n
    induction n with
    | zero => exact fun _ => by rw [Nat.sub_zero, hPx]; exact hx
    | succ n ih =>
      intro hn
      have e := ih (by omega)
      rw [hsucc, ha]
      rw [show σ^[n] x = a (σ^[P - n] x) by rw [← e, ha], show P - n = P - (n + 1) + 1 by omega,
        hsucc, ha, hb]
  have hb_eq : ∀ n, n < P → b (σ^[n] x) = σ^[P - (n + 1)] x := fun n hn => by
    rw [← hrev (n + 1) hn, hsucc, ha]
  have hinj : ∀ n < P, ∀ m < P, σ^[n] x = σ^[m] x → n = m := fun n hn m hm h =>
    (Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := x)) hn hm h
  have heven : 2 ∣ P := by
    by_contra h
    obtain ⟨m, hm⟩ : ∃ m, P = 2 * m + 1 := ⟨P / 2, by omega⟩
    exact hb' _ ((hb_eq m (by omega)).trans (by rw [show P - (m + 1) = m by omega]))
  obtain ⟨m, hm⟩ := heven
  have hfix : ∀ n < P, a (σ^[n] x) = σ^[n] x → n = 0 ∨ n = m := by
    intro n hn h
    rw [hrev n hn.le] at h
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by have := hinj _ (by omega) _ hn h; omega)
  have hrel : ∀ n, StateCircles.circleSetoid a b x (σ^[n] x) := by
    intro n
    induction n with
    | zero => exact Setoid.refl' _ _
    | succ n ih =>
      rw [hsucc]
      exact Setoid.trans' _ ih (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
        (Relation.EqvGen.rel _ _ (Or.inl rfl)))
  refine ⟨σ^[m] x, ?_, ?_, hrel m, ?_⟩
  · rw [hrev m (by omega), show P - m = m by omega]
  · have hcol : ∀ n, n < m → χ (σ^[n] x) = χ x := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        have hne : a (b (σ^[n] x)) ≠ b (σ^[n] x) := by
          rw [hb_eq n (by omega)]
          intro h
          have := hfix _ (by omega) h
          omega
        rw [hsucc, haχ _ hne, hbχ, Bool.not_not, ih (by omega)]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have e : σ^[n + 1] x = b (σ^[n] x) := by
      rw [hb_eq n (by omega)]
      congr 1
      omega
    rw [e, hbχ, hcol n (by omega)]
  · intro z hz hxz
    obtain ⟨n, hn, rfl⟩ : ∃ n, n < P ∧ σ^[n] x = z := by
      have key : ∀ u v, StateCircles.circleSetoid a b u v →
          ((∃ n, n < P ∧ σ^[n] x = u) ↔ ∃ n, n < P ∧ σ^[n] x = v) := by
        intro u v huv
        induction huv with
        | rel u v huv =>
          have step : ∀ f : α → α, (f = a ∨ f = b) → ∀ w, (∃ n, n < P ∧ σ^[n] x = w) →
              ∃ n, n < P ∧ σ^[n] x = f w := by
            rintro f (rfl | rfl) w ⟨n, hn, rfl⟩
            · refine ⟨(P - n) % P, Nat.mod_lt _ hPpos, ?_⟩
              rw [hP, Function.iterate_mod_minimalPeriod_eq, ← hP, hrev n hn.le]
            · exact ⟨P - (n + 1), by omega, (hb_eq n hn).symm⟩
          rcases huv with rfl | rfl
          · exact ⟨step a (Or.inl rfl) u, fun h => ha u ▸ step a (Or.inl rfl) _ h⟩
          · exact ⟨step b (Or.inr rfl) u, fun h => hb u ▸ step b (Or.inr rfl) _ h⟩
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact (key x z hxz).1 ⟨0, hPpos, rfl⟩
    exact (hfix n hn hz).imp (fun h => by rw [h]; rfl) (fun h => by rw [h])

namespace Diagram

namespace PD

variable {D D' : PD}

/-- A checkerboard colouring changes from a dart to the next one at its crossing. -/
theorem colour_rot {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (d : D.Dart) : χ (D.rot d) = !χ d := by
  rw [← h2 d, ← h1 (D.edge d), D.edge_edge]

/-- A checkerboard colouring changes along a smoothing. -/
theorem colour_smooth {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (s : D.State) (d : D.Dart) :
    χ (D.smooth s d) = !χ d := by
  unfold PD.smooth
  split_ifs
  · exact colour_rot h1 h2 d
  · have e := colour_rot h1 h2 ((d.1, d.2 - 1) : D.Dart)
    rw [show D.rot (d.1, d.2 - 1) = d from Prod.ext rfl (sub_add_cancel _ _)] at e
    rw [e, Bool.not_not]

namespace DiscMutation

variable (M : DiscMutation D D')

/-- The outer ends are different darts. -/
theorem outerEnd_injective : Function.Injective M.outerEnd := fun j k h =>
  M.innerEnd_injective (by rw [← D.edge_edge (M.innerEnd j), M.edge_innerEnd, h,
    ← M.edge_innerEnd, D.edge_edge])

/-- The other end of an outer end is the inner end. -/
theorem edge_outerEnd (k : ZMod 4) : D.edge (M.outerEnd k) = M.innerEnd k := by
  rw [← M.edge_innerEnd, D.edge_edge]

/-- Cutting twice. -/
theorem cutEdge_involutive : Function.Involutive M.cutEdge := by
  intro d
  by_cases h : M.inside (D.edge d).1 = M.inside d.1
  · rw [cutEdge, cutEdge, if_pos h, if_pos (by rw [D.edge_edge]; exact h.symm), D.edge_edge]
  · rw [cutEdge, cutEdge, if_neg h, if_neg h]

/-- An inner end is cut. -/
theorem cutEdge_innerEnd (k : ZMod 4) : M.cutEdge (M.innerEnd k) = M.innerEnd k :=
  if_neg (by rw [M.edge_innerEnd, M.inside_outerEnd, M.inside_innerEnd]; decide)

/-- An outer end is cut. -/
theorem cutEdge_outerEnd (k : ZMod 4) : M.cutEdge (M.outerEnd k) = M.outerEnd k :=
  if_neg (by rw [M.edge_outerEnd, M.inside_outerEnd, M.inside_innerEnd]; decide)

/-- Only the eight ends are cut. -/
theorem exists_of_cutEdge_eq {d : D.Dart} (h : M.cutEdge d = d) :
    ∃ k, d = M.innerEnd k ∨ d = M.outerEnd k := by
  refine M.edge_crossing d fun hin => D.edge_ne d ?_
  rwa [cutEdge, if_pos hin] at h

/-- The classes of darts on the cut circles of a state. -/
def cutSetoid (s : D.State) : Setoid D.Dart :=
  StateCircles.circleSetoid M.cutEdge (D.smooth s)

/-- A cut circle stays on one side of the circle. -/
theorem inside_eq_of_cutSetoid {s : D.State} {x y : D.Dart} (h : M.cutSetoid s x y) :
    M.inside x.1 = M.inside y.1 := by
  have hle : M.cutSetoid s ≤ Setoid.ker fun d => M.inside d.1 := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · show M.inside x.1 = M.inside (M.cutEdge x).1
      rw [cutEdge]
      split_ifs with hh
      · exact hh.symm
      · rfl
    · show M.inside x.1 = M.inside (D.smooth s x).1
      rw [D.smooth_fst]
  exact hle h

/-- A cut circle lies on a circle. -/
theorem dartCircle_of_cutSetoid {s : D.State} {x y : D.Dart} (h : M.cutSetoid s x y) :
    D.dartCircle s x = D.dartCircle s y := by
  have hle : M.cutSetoid s ≤ Setoid.ker (D.dartCircle s) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · show D.dartCircle s x = D.dartCircle s (M.cutEdge x)
      rw [cutEdge]
      split_ifs
      · exact (D.dartCircle_edge s x).symm
      · rfl
    · exact (D.dartCircle_smooth s x).symm
  exact hle h

/-- Four ends on one side, neighbours of different colours, are paired by the cut circles in
neighbouring pairs. -/
theorem exists_match (s : D.State) {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (e : ZMod 4 → D.Dart) (he : Function.Injective e)
    (hfix : ∀ k, M.cutEdge (e k) = e k) (hcol : ∀ k, χ (e (k + 1)) = !χ (e k))
    (hall : ∀ k y, M.cutEdge y = y → M.cutSetoid s (e k) y → ∃ j, y = e j) :
    ∃ m : ZMod 4 → ZMod 4, (m = (fun k => 1 - k) ∨ m = fun k => 3 - k) ∧
      ∀ k j, M.cutSetoid s (e k) (e j) ↔ j = k ∨ j = m k := by
  have part : ∀ k, ∃ j, (j = k + 1 ∨ j = k - 1) ∧ M.cutSetoid s (e k) (e j) ∧
      ∀ i, M.cutSetoid s (e k) (e i) → i = k ∨ i = j := by
    intro k
    obtain ⟨y, hy, hyc, hky, huniq⟩ := (M.cutEdge_involutive).exists_fixed_partner
      (D.smooth_involutive s) (fun d => D.smooth_ne s d) (colour_smooth h1 h2 s)
      (fun d hd => by
        rw [cutEdge] at hd ⊢
        split_ifs at hd ⊢ with hh
        · exact h2 d
        · exact absurd rfl hd)
      (hfix k)
    obtain ⟨j, rfl⟩ := hall k y hy hky
    refine ⟨j, ?_, hky, fun i hi => (huniq _ (hfix i) hi).imp (fun h => he h) fun h => he h⟩
    have four : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
    obtain ⟨u, rfl⟩ : ∃ u, j = k + u := ⟨j - k, by ring⟩
    rcases four u with rfl | rfl | rfl | rfl
    · exact absurd hyc (by simp)
    · exact Or.inl rfl
    · exfalso
      rw [show k + 2 = k + 1 + 1 by ring, hcol, hcol, Bool.not_not] at hyc
      exact absurd hyc (by simp)
    · exact Or.inr (by rw [sub_eq_add_neg]; congr 1)
  choose j hj hrel huniq using part
  have hinv : ∀ k, j (j k) = k := fun k => by
    rcases huniq (j k) k (Setoid.symm' _ (hrel k)) with h | h
    · have ne : ∀ u k : ZMod 4, (u = k + 1 ∨ u = k - 1) → k ≠ u := by decide
      exact absurd h (ne _ _ (hj k))
    · exact h.symm
  have key : ∀ f : ZMod 4 → ZMod 4, (∀ k, f (f k) = k) → (∀ k, f k = k + 1 ∨ f k = k - 1) →
      f = (fun k => 1 - k) ∨ f = fun k => 3 - k := by
    intro f hf hn
    have four : ∀ u : ZMod 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by decide
    rcases hn 0 with h0 | h0
    · have h0' : f 0 = 1 := h0.trans (zero_add 1)
      have h1 : f 1 = 0 := h0' ▸ hf 0
      have h2 : f 2 = 3 := (hn 2).resolve_right fun h => by
        have e : f 1 = 2 := (show f 2 = 1 from h.trans (by decide)) ▸ hf 2
        rw [h1] at e
        exact absurd e (by decide)
      have h3 : f 3 = 2 := h2 ▸ hf 2
      refine Or.inl (funext fun k => ?_)
      rcases four k with rfl | rfl | rfl | rfl <;> simp only [h0', h1, h2, h3] <;> decide
    · have h0' : f 0 = 3 := h0.trans (by decide)
      have h3 : f 3 = 0 := h0' ▸ hf 0
      have h1 : f 1 = 2 := (hn 1).resolve_right fun h => by
        have e : f 0 = 1 := (show f 1 = 0 from h.trans (by decide)) ▸ hf 1
        rw [h0'] at e
        exact absurd e (by decide)
      have h2 : f 2 = 1 := h1 ▸ hf 1
      refine Or.inr (funext fun k => ?_)
      rcases four k with rfl | rfl | rfl | rfl <;> simp only [h0', h1, h2, h3] <;> decide
  exact ⟨j, key j hinv hj, fun k i => ⟨huniq k i, fun h => h.elim (fun h => h ▸ Setoid.refl' _ _)
    fun h => h ▸ hrel k⟩⟩

section Colouring

variable {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
  (h2 : ∀ d, χ (D.edge d) = !χ d) (h3 : ∀ k, χ (M.outerEnd k) = χ (M.innerEnd (k + 1)))

include h2 h3 in
/-- Neighbouring inner ends have different colours. -/
theorem colour_innerEnd (k : ZMod 4) : χ (M.innerEnd (k + 1)) = !χ (M.innerEnd k) := by
  rw [← h3, ← M.edge_innerEnd, h2]

include h2 h3 in
/-- Neighbouring outer ends have different colours. -/
theorem colour_outerEnd (k : ZMod 4) : χ (M.outerEnd (k + 1)) = !χ (M.outerEnd k) := by
  rw [h3 k, ← M.edge_innerEnd, h2]

include h1 h2 h3 in
/-- The matching inside the disc. -/
theorem exists_innerMatch (s : D.State) :
    ∃ m : ZMod 4 → ZMod 4, (m = (fun k => 1 - k) ∨ m = fun k => 3 - k) ∧
      ∀ k j, M.cutSetoid s (M.innerEnd k) (M.innerEnd j) ↔ j = k ∨ j = m k :=
  M.exists_match s h1 h2 M.innerEnd M.innerEnd_injective M.cutEdge_innerEnd
    (M.colour_innerEnd h2 h3) fun k y hy hky => by
      obtain ⟨j, rfl | rfl⟩ := M.exists_of_cutEdge_eq hy
      · exact ⟨j, rfl⟩
      · have h := M.inside_eq_of_cutSetoid hky
        rw [M.inside_innerEnd, M.inside_outerEnd] at h
        exact absurd h (by decide)

include h1 h2 h3 in
/-- The matching outside the disc. -/
theorem exists_outerMatch (s : D.State) :
    ∃ m : ZMod 4 → ZMod 4, (m = (fun k => 1 - k) ∨ m = fun k => 3 - k) ∧
      ∀ k j, M.cutSetoid s (M.outerEnd k) (M.outerEnd j) ↔ j = k ∨ j = m k :=
  M.exists_match s h1 h2 M.outerEnd M.outerEnd_injective M.cutEdge_outerEnd
    (M.colour_outerEnd h2 h3) fun k y hy hky => by
      obtain ⟨j, rfl | rfl⟩ := M.exists_of_cutEdge_eq hy
      · have h := M.inside_eq_of_cutSetoid hky
        rw [M.inside_innerEnd, M.inside_outerEnd] at h
        exact absurd h (by decide)
      · exact ⟨j, rfl⟩

end Colouring

end DiscMutation

end PD

end Diagram
