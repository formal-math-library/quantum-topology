/-
Gauss diagrams that record given crossing data: existence, and uniqueness up to renumbering of the
arrows.
-/
import Canon.GaussDiagram.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.List.Sort

/-!
# Gauss diagrams of crossing data  Crossing data on `n` circles `ℝ / 2πℤ` are a relation
`cross i s j t` (the point `s` of the `i`-th circle and the point `t` of the `j`-th circle lie over
one crossing, the first on the upper branch) and a relation `pos i s j t` (that crossing is
positive).  A Gauss diagram `G` records the data when there are lists `ends i` of arrow ends and
parameters `θ e` in `[0, 2π)` with

1. `G.circle i` is the cyclic word of `ends i`;
2. the parameters increase strictly along each `ends i`;
3. every arrow joins the two points of a crossing, from the upper to the lower point, and has sign
   `1` exactly when the crossing is positive;
4. every crossing with parameters in `[0, 2π)` is the crossing of an arrow.

The lemmas are stated for these clauses written out, so that they apply to any definition that
unfolds to them.

* `GaussDiagramB.exists_equiv_of_crossings`: two Gauss diagrams that record the same data differ by
  a renumbering of the arrows.
* `GaussDiagramB.exists_of_crossings`: finitely many crossings, no parameter point on two of them,
  are recorded by some Gauss diagram.
* `GaussDiagramB.exists_cast_of_crossings`: a Gauss diagram that records crossing data records any
  equivalent crossing data, also when the number of circles is given by another expression.
-/

open Set

namespace GaussDiagramB

variable {n : ℕ}

/-- In a list along which `θ` increases strictly, an entry is determined by its value of `θ`. -/
theorem eq_of_pairwise_lt_of_eq {α : Type*} {θ : α → ℝ} {l : List α}
    (hl : l.Pairwise fun e e' => θ e < θ e') {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : θ x = θ y) : x = y := by
  by_contra hne
  have h1 : l.Pairwise (fun e e' => θ e ≠ θ e') := hl.imp fun h => ne_of_lt h
  have : Std.Symm (fun e e' : α => θ e ≠ θ e') := ⟨fun _ _ h => h.symm⟩
  exact h1.forall hx hy hne hxy

/-- If the lists `ends i` represent the circles of a Gauss diagram, every arrow end lies in exactly
one of them. -/
theorem exists_unique_list_of_circle_eq (G : GaussDiagramB n)
    {ends : Fin n → List (Fin G.arrows × Bool)}
    (hc : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) (e : Fin G.arrows × Bool) :
    ∃ i, e ∈ ends i ∧ ∀ j, e ∈ ends j → j = i := by
  obtain ⟨i, hi⟩ := G.mem_iff e
  have hiff : ∀ j, e ∈ ends j ↔ j = i := fun j => by
    rw [← hi j, hc j, Cycle.mem_coe_iff]
  exact ⟨i, (hiff i).mpr rfl, fun j hj => (hiff j).mp hj⟩

/-- One half of the comparison of two Gauss diagrams that record the same crossing data: a map of
arrows which carries every arrow end to an end on the same circle with the same parameter, and
which keeps the signs. -/
theorem exists_arrow_map_of_crossings {cross pos : Fin n → ℝ → Fin n → ℝ → Prop}
    {G G' : GaussDiagramB n}
    {ends : Fin n → List (Fin G.arrows × Bool)} {θ : Fin G.arrows × Bool → ℝ}
    {ends' : Fin n → List (Fin G'.arrows × Bool)} {θ' : Fin G'.arrows × Bool → ℝ}
    (hc : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool)))
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi)
    (harr : ∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
      cross i (θ (a, false)) j (θ (a, true)) ∧
        (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true))))
    (harr' : ∀ a i j, (a, false) ∈ ends' i → (a, true) ∈ ends' j →
      cross i (θ' (a, false)) j (θ' (a, true)) ∧
        (G'.sign a = 1 ↔ pos i (θ' (a, false)) j (θ' (a, true))))
    (hsurj' : ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
      ∃ a, (a, false) ∈ ends' i ∧ (a, true) ∈ ends' j ∧ θ' (a, false) = s ∧ θ' (a, true) = t) :
    ∃ f : Fin G.arrows → Fin G'.arrows,
      (∀ a b i, (a, b) ∈ ends i → (f a, b) ∈ ends' i ∧ θ' (f a, b) = θ (a, b)) ∧
        ∀ a, G.sign a = G'.sign (f a) := by
  have hmem : ∀ e : Fin G.arrows × Bool, ∃ i, ∀ j, e ∈ ends j ↔ j = i := by
    intro e
    obtain ⟨i, hi⟩ := G.mem_iff e
    refine ⟨i, fun j => ?_⟩
    rw [← hi j, hc j, Cycle.mem_coe_iff]
  choose c hcirc using hmem
  have key : ∀ a : Fin G.arrows, ∃ a' : Fin G'.arrows,
      (a', false) ∈ ends' (c (a, false)) ∧ (a', true) ∈ ends' (c (a, true)) ∧
        θ' (a', false) = θ (a, false) ∧ θ' (a', true) = θ (a, true) := by
    intro a
    have h1 := harr a (c (a, false)) (c (a, true)) ((hcirc _ _).mpr rfl) ((hcirc _ _).mpr rfl)
    exact hsurj' _ _ _ _ (hθ _).1 (hθ _).2 (hθ _).1 (hθ _).2 h1.1
  choose f hf using key
  refine ⟨f, ?_, ?_⟩
  · intro a b i hi
    have hi' : i = c (a, b) := (hcirc _ _).mp hi
    subst hi'
    cases b
    · exact ⟨(hf a).1, (hf a).2.2.1⟩
    · exact ⟨(hf a).2.1, (hf a).2.2.2⟩
  · intro a
    have h1 := harr a (c (a, false)) (c (a, true)) ((hcirc _ _).mpr rfl) ((hcirc _ _).mpr rfl)
    have h2 := harr' (f a) (c (a, false)) (c (a, true)) (hf a).1 (hf a).2.1
    rw [(hf a).2.2.1, (hf a).2.2.2] at h2
    have h3 : G.sign a = 1 ↔ G'.sign (f a) = 1 := h1.2.trans h2.2.symm
    rcases Int.units_eq_one_or (G.sign a) with h4 | h4 <;>
      rcases Int.units_eq_one_or (G'.sign (f a)) with h5 | h5
    · rw [h4, h5]
    · rw [h5] at h3
      exact absurd (h3.mp h4) (by decide)
    · rw [h4] at h3
      exact absurd (h3.mpr h5) (by decide)
    · rw [h4, h5]

/-- Two Gauss diagrams `G`, `G'` that record the same crossing data `cross`, `pos` (clauses 1 to 4
of the header of this file, for each of them) differ by a renumbering of the arrows: there is a
bijection `σ` between their arrows which carries the cyclic word of each circle of `G` to that of
the same circle of `G'` and keeps the signs.  Nothing is assumed of the crossing data. -/
theorem exists_equiv_of_crossings {cross pos : Fin n → ℝ → Fin n → ℝ → Prop}
    {G G' : GaussDiagramB n}
    (h : ∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross i (θ (a, false)) j (θ (a, true)) ∧
            (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t)
    (h' : ∃ (ends : Fin n → List (Fin G'.arrows × Bool)) (θ : Fin G'.arrows × Bool → ℝ),
      (∀ i, G'.circle i = (ends i : Cycle (Fin G'.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross i (θ (a, false)) j (θ (a, true)) ∧
            (G'.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) :
    ∃ σ : Fin G.arrows ≃ Fin G'.arrows,
      (∀ i, (G.circle i).map (Prod.map σ id) = G'.circle i) ∧ ∀ a, G.sign a = G'.sign (σ a) := by
  obtain ⟨ends, θ, hc, hs, hθ, harr, hsurj⟩ := h
  obtain ⟨ends', θ', hc', hs', hθ', harr', hsurj'⟩ := h'
  obtain ⟨f, hf, hfs⟩ := exists_arrow_map_of_crossings hc hθ harr harr' hsurj'
  obtain ⟨g, hg, -⟩ := exists_arrow_map_of_crossings hc' hθ' harr' harr hsurj
  have hmem : ∀ e : Fin G.arrows × Bool, ∃ i, e ∈ ends i := by
    intro e
    obtain ⟨i, hi⟩ := G.mem_iff e
    exact ⟨i, by rw [← Cycle.mem_coe_iff, ← hc i]; exact (hi i).mpr rfl⟩
  have hmem' : ∀ e : Fin G'.arrows × Bool, ∃ i, e ∈ ends' i := by
    intro e
    obtain ⟨i, hi⟩ := G'.mem_iff e
    exact ⟨i, by rw [← Cycle.mem_coe_iff, ← hc' i]; exact (hi i).mpr rfl⟩
  have hgf : ∀ a, g (f a) = a := by
    intro a
    obtain ⟨i, hi⟩ := hmem (a, false)
    have h1 := hf a false i hi
    have h2 := hg (f a) false i h1.1
    have h3 : (g (f a), false) = (a, false) :=
      eq_of_pairwise_lt_of_eq (hs i) h2.1 hi (h2.2.trans h1.2)
    exact congrArg Prod.fst h3
  have hfg : ∀ a, f (g a) = a := by
    intro a
    obtain ⟨i, hi⟩ := hmem' (a, false)
    have h1 := hg a false i hi
    have h2 := hf (g a) false i h1.1
    have h3 : (f (g a), false) = (a, false) :=
      eq_of_pairwise_lt_of_eq (hs' i) h2.1 hi (h2.2.trans h1.2)
    exact congrArg Prod.fst h3
  let σ : Fin G.arrows ≃ Fin G'.arrows := ⟨f, g, hgf, hfg⟩
  refine ⟨σ, fun i => ?_, hfs⟩
  have hlist : (ends i).map (Prod.map σ id) = ends' i := by
    have hp1 : ((ends i).map (Prod.map σ id)).Pairwise (fun e e' => θ' e < θ' e') := by
      rw [List.pairwise_map]
      refine (hs i).imp_of_mem ?_
      rintro ⟨a, b⟩ ⟨a', b'⟩ h1 h2 h3
      have e1 := (hf a b i h1).2
      have e2 := (hf a' b' i h2).2
      show θ' (f a, b) < θ' (f a', b')
      rw [e1, e2]
      exact h3
    have hmemiff : ∀ x, x ∈ (ends i).map (Prod.map σ id) ↔ x ∈ ends' i := by
      rintro ⟨a', b⟩
      constructor
      · intro hx
        obtain ⟨⟨a, b₀⟩, h1, h2⟩ := List.mem_map.mp hx
        have h3 : f a = a' := congrArg Prod.fst h2
        have h4 : b₀ = b := congrArg Prod.snd h2
        subst h3 h4
        exact (hf a b₀ i h1).1
      · intro hx
        refine List.mem_map.mpr ⟨(g a', b), (hg a' b i hx).1, ?_⟩
        show (f (g a'), b) = (a', b)
        rw [hfg]
    refine List.Perm.eq_of_pairwise ?_ hp1 (hs' i) ?_
    · intro a b _ _ h1 h2
      exact absurd h1 (not_lt_of_gt h2)
    · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr hmemiff
      · exact hp1.imp fun h => fun heq => (lt_irrefl _ (heq ▸ h))
      · exact (hs' i).imp fun h => fun heq => (lt_irrefl _ (heq ▸ h))
  rw [hc i, hc' i, Cycle.map_coe, hlist]

/-- Crossing data with finitely many crossings in `[0, 2π)`, none of whose parameter points lies on
two crossings, are recorded by a Gauss diagram.  The hypotheses say: the crossings, as pairs of an
upper and a lower parameter point with parameters in `[0, 2π)`, form a finite set; an upper point
has only one lower point under it; a lower point has only one upper point over it; and no upper
point of a crossing is the lower point of a crossing.  The conclusion gives a Gauss diagram `G`
with lists `ends i` and parameters `θ e` satisfying clauses 1 to 4 of the header of this file. -/
theorem exists_of_crossings (cross pos : Fin n → ℝ → Fin n → ℝ → Prop)
    (hfin : {c : (Fin n × ℝ) × (Fin n × ℝ) | c.1.2 ∈ Ico 0 (2 * Real.pi) ∧
      c.2.2 ∈ Ico 0 (2 * Real.pi) ∧ cross c.1.1 c.1.2 c.2.1 c.2.2}.Finite)
    (hU : ∀ i s j t j' t', s ∈ Ico 0 (2 * Real.pi) → t ∈ Ico 0 (2 * Real.pi) →
      t' ∈ Ico 0 (2 * Real.pi) → cross i s j t → cross i s j' t' → j = j' ∧ t = t')
    (hL : ∀ i s i' s' j t, s ∈ Ico 0 (2 * Real.pi) → s' ∈ Ico 0 (2 * Real.pi) →
      t ∈ Ico 0 (2 * Real.pi) → cross i s j t → cross i' s' j t → i = i' ∧ s = s')
    (hUL : ∀ i s j t k u, s ∈ Ico 0 (2 * Real.pi) → t ∈ Ico 0 (2 * Real.pi) →
      u ∈ Ico 0 (2 * Real.pi) → cross i s j t → ¬ cross k u i s) :
    ∃ (G : GaussDiagramB n) (ends : Fin n → List (Fin G.arrows × Bool))
      (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross i (θ (a, false)) j (θ (a, true)) ∧
            (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  classical
  set C : Finset ((Fin n × ℝ) × (Fin n × ℝ)) := hfin.toFinset with hC
  have hCmem : ∀ c, c ∈ C ↔ c.1.2 ∈ Ico 0 (2 * Real.pi) ∧
      c.2.2 ∈ Ico 0 (2 * Real.pi) ∧ cross c.1.1 c.1.2 c.2.1 c.2.2 := fun c => by
    rw [hC, Set.Finite.mem_toFinset]; rfl
  set m := C.card with hm
  let e : Fin m ≃ {c // c ∈ C} := C.equivFin.symm
  -- the parameter point at an arrow end: the upper point for a tail, the lower point for a head
  let pt : Fin m × Bool → Fin n × ℝ := fun x => if x.2 then (e x.1).1.2 else (e x.1).1.1
  have hpt : Function.Injective pt := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have ha := (hCmem _).mp (e a).2
    have ha' := (hCmem _).mp (e a').2
    cases b <;> cases b'
    · have h1 : (e a).1.1 = (e a').1.1 := h
      have h2 := hU (e a).1.1.1 (e a).1.1.2 (e a).1.2.1 (e a).1.2.2 (e a').1.2.1 (e a').1.2.2
        ha.1 ha.2.1 ha'.2.1 ha.2.2 (by rw [h1]; exact ha'.2.2)
      have h3 : (e a).1 = (e a').1 := Prod.ext h1 (Prod.ext h2.1 h2.2)
      have h4 : a = a' := e.injective (Subtype.ext h3)
      rw [h4]
    · exfalso
      have h1 : (e a).1.1 = (e a').1.2 := h
      refine hUL (e a).1.1.1 (e a).1.1.2 (e a).1.2.1 (e a).1.2.2 (e a').1.1.1 (e a').1.1.2
        ha.1 ha.2.1 ha'.1 ha.2.2 ?_
      rw [h1]; exact ha'.2.2
    · exfalso
      have h1 : (e a).1.2 = (e a').1.1 := h
      refine hUL (e a').1.1.1 (e a').1.1.2 (e a').1.2.1 (e a').1.2.2 (e a).1.1.1 (e a).1.1.2
        ha'.1 ha'.2.1 ha.1 ha'.2.2 ?_
      rw [← h1]; exact ha.2.2
    · have h1 : (e a).1.2 = (e a').1.2 := h
      have h2 := hL (e a).1.1.1 (e a).1.1.2 (e a').1.1.1 (e a').1.1.2 (e a).1.2.1 (e a).1.2.2
        ha.1 ha'.1 ha.2.1 ha.2.2 (by rw [h1]; exact ha'.2.2)
      have h3 : (e a).1 = (e a').1 := Prod.ext (Prod.ext h2.1 h2.2) h1
      have h4 : a = a' := e.injective (Subtype.ext h3)
      rw [h4]
  let θ : Fin m × Bool → ℝ := fun x => (pt x).2
  let r : Fin m × Bool → Fin m × Bool → Prop := fun x y => θ x ≤ θ y
  have : Std.Total r := ⟨fun x y => le_total (θ x) (θ y)⟩
  have : IsTrans (Fin m × Bool) r := ⟨fun x y z hxy hyz => le_trans hxy hyz⟩
  let ends : Fin n → List (Fin m × Bool) := fun i =>
    ((Finset.univ.filter fun x => (pt x).1 = i).toList).insertionSort r
  have hends : ∀ i x, x ∈ ends i ↔ (pt x).1 = i := fun i x => by
    simp only [ends, List.mem_insertionSort, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hnodup : ∀ i, (ends i).Nodup := fun i =>
    (List.perm_insertionSort r _).nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted : ∀ i, (ends i).Pairwise (fun x y => θ x < θ y) := by
    intro i
    have h1 : (ends i).Pairwise r := List.pairwise_insertionSort r _
    have h2 : (ends i).Pairwise (fun x y => r x y ∧ x ≠ y) := h1.and (hnodup i)
    refine h2.imp_of_mem ?_
    rintro x y hx hy ⟨hxy, hne⟩
    refine lt_of_le_of_ne hxy fun heq => hne (hpt ?_)
    exact Prod.ext (((hends i x).mp hx).trans ((hends i y).mp hy).symm) heq
  refine ⟨{ arrows := m
            circle := fun i => (ends i : Cycle (Fin m × Bool))
            sign := fun a => if pos (e a).1.1.1 (e a).1.1.2 (e a).1.2.1 (e a).1.2.2 then 1 else -1
            nodup := fun i => Cycle.nodup_coe_iff.mpr (hnodup i)
            mem_iff := fun x => ⟨(pt x).1, fun j => by
              rw [Cycle.mem_coe_iff, hends]; exact eq_comm⟩ }, ends, θ, fun i => rfl, hsorted,
          ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    have ha := (hCmem _).mp (e a).2
    cases b
    · exact ha.1
    · exact ha.2.1
  · intro a i j hi hj
    have ha := (hCmem _).mp (e a).2
    have h1 : (e a).1.1.1 = i := (hends i _).mp hi
    have h2 : (e a).1.2.1 = j := (hends j _).mp hj
    subst h1 h2
    refine ⟨ha.2.2, ?_⟩
    have hθf : θ (a, false) = (e a).1.1.2 := rfl
    have hθt : θ (a, true) = (e a).1.2.2 := rfl
    rw [hθf, hθt]
    show (if pos (e a).1.1.1 (e a).1.1.2 (e a).1.2.1 (e a).1.2.2 then (1 : ℤˣ) else -1) = 1 ↔ _
    by_cases hp : pos (e a).1.1.1 (e a).1.1.2 (e a).1.2.1 (e a).1.2.2
    · rw [if_pos hp]
      exact ⟨fun _ => hp, fun _ => rfl⟩
    · rw [if_neg hp]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hp⟩
  · intro i s j t hs0 hs1 ht0 ht1 hc
    have hmemC : ((i, s), (j, t)) ∈ C := (hCmem _).mpr ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩, hc⟩
    refine ⟨e.symm ⟨_, hmemC⟩, (hends i _).mpr ?_, (hends j _).mpr ?_, ?_, ?_⟩ <;>
      simp [pt, θ]

/-- A Gauss diagram that records the crossing data `cross`, `pos` on `n` circles also records
crossing data `cross'`, `pos'` on `n'` circles that are equivalent to them, where `n = n'`: the
relation `cross'` agrees with `cross`, and on crossings `pos'` agrees with `pos`.  When `n` and
`n'` are the same expression this is the statement that only the crossings and their signs
matter; in general the diagram is transported along the equality `h : n = n'`. -/
theorem exists_cast_of_crossings {n n' : ℕ} (h : n = n')
    {cross pos : Fin n → ℝ → Fin n → ℝ → Prop} {cross' pos' : Fin n' → ℝ → Fin n' → ℝ → Prop}
    (hc : ∀ i s j t, cross' (Fin.cast h i) s (Fin.cast h j) t ↔ cross i s j t)
    (hp : ∀ i s j t, cross i s j t → (pos' (Fin.cast h i) s (Fin.cast h j) t ↔ pos i s j t))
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
    ∃ (ends : Fin n' → List (Fin (h ▸ G).arrows × Bool)) (θ : Fin (h ▸ G).arrows × Bool → ℝ),
      (∀ i, (h ▸ G).circle i = (ends i : Cycle (Fin (h ▸ G).arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross' i (θ (a, false)) j (θ (a, true)) ∧
            ((h ▸ G).sign a = 1 ↔ pos' i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross' i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  subst h
  obtain ⟨ends, θ, h1, h2, h3, h4, h5⟩ := hG
  refine ⟨ends, θ, h1, h2, h3, fun a i j hi hj => ?_, fun i s j t hs hs' ht ht' hcr => ?_⟩
  · obtain ⟨hcr, hsg⟩ := h4 a i j hi hj
    exact ⟨(hc i _ j _).mpr hcr, hsg.trans (hp i _ j _ hcr).symm⟩
  · exact h5 i s j t hs hs' ht ht' ((hc i s j t).mp hcr)

/-- A Gauss diagram records crossing data exactly when, transported along an equality `h : n = n'`
between two expressions for the number of circles, it records equivalent crossing data: the two
directions of `GaussDiagramB.exists_cast_of_crossings`. -/
theorem exists_cast_of_crossings_iff {n n' : ℕ} (h : n = n')
    {cross pos : Fin n → ℝ → Fin n → ℝ → Prop} {cross' pos' : Fin n' → ℝ → Fin n' → ℝ → Prop}
    (hc : ∀ i s j t, cross' (Fin.cast h i) s (Fin.cast h j) t ↔ cross i s j t)
    (hp : ∀ i s j t, cross i s j t → (pos' (Fin.cast h i) s (Fin.cast h j) t ↔ pos i s j t))
    (G : GaussDiagramB n) :
    (∃ (ends : Fin n → List (Fin G.arrows × Bool)) (θ : Fin G.arrows × Bool → ℝ),
      (∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross i (θ (a, false)) j (θ (a, true)) ∧
            (G.sign a = 1 ↔ pos i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t) ↔
    ∃ (ends : Fin n' → List (Fin (h ▸ G).arrows × Bool)) (θ : Fin (h ▸ G).arrows × Bool → ℝ),
      (∀ i, (h ▸ G).circle i = (ends i : Cycle (Fin (h ▸ G).arrows × Bool))) ∧
        (∀ i, (ends i).Pairwise fun e e' => θ e < θ e') ∧
        (∀ e, 0 ≤ θ e ∧ θ e < 2 * Real.pi) ∧
        (∀ a i j, (a, false) ∈ ends i → (a, true) ∈ ends j →
          cross' i (θ (a, false)) j (θ (a, true)) ∧
            ((h ▸ G).sign a = 1 ↔ pos' i (θ (a, false)) j (θ (a, true)))) ∧
        ∀ i s j t, 0 ≤ s → s < 2 * Real.pi → 0 ≤ t → t < 2 * Real.pi → cross' i s j t →
          ∃ a, (a, false) ∈ ends i ∧ (a, true) ∈ ends j ∧ θ (a, false) = s ∧ θ (a, true) = t := by
  refine ⟨exists_cast_of_crossings h hc hp G, ?_⟩
  subst h
  exact exists_cast_of_crossings rfl (cross := cross') (pos := pos') (cross' := cross)
    (pos' := pos) (fun i s j t => (hc i s j t).symm)
    (fun i s j t hcr => (hp i s j t ((hc i s j t).mp hcr)).symm) G

/-- Transporting a Gauss diagram along an equality between two expressions for the number of its
circles changes neither the number of its arrows nor its writhe. -/
theorem arrows_cast_and_writhe_cast {n n' : ℕ} (h : n = n') (G : GaussDiagramB n) :
    (h ▸ G).arrows = G.arrows ∧ (h ▸ G).writhe = G.writhe := by
  subst h
  exact ⟨rfl, rfl⟩

end GaussDiagramB
