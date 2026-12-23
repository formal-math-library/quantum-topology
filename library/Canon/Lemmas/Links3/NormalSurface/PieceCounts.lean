/-
Arcs, points and the Euler characteristic of piece coordinates.
-/
import Canon.Lemmas.Links3.NormalSurface.EulerCharacteristic
import Canon.Lemmas.NormalSurface.Gluing.CellCounts

/-!
# Arcs, points and the Euler characteristic of piece coordinates

The sums `TetrahedralGluing.arcSum` and `TetrahedralGluing.coordinateWeight` count the arcs of given
piece coordinates and the points on the edges, where the weight goes through the oriented edges.  In
`Published3.NormalSurface.eulerCharacteristic` the points on an edge are divided by its valency.
For solutions of the matching equations, in a gluing in which no edge is glued to itself with its
ends exchanged, the Euler characteristics agree.

## Main results

* `Published3.Links.PieceCounts.arcCount_eq_arcSum`: the arcs.
* `Published3.Links.PieceCounts.hasEulerCharacteristic_iff`: the Euler characteristic.
-/

open Finset TetrahedralGluing TuraevViro
open NormalSurface (arcNumber thirdCorner)

namespace Published3.Links.PieceCounts

open Published3.NormalSurface

/-! ### Arcs -/

/-- The arcs that cut off a corner of a face. -/
theorem arcCount_eq_arcSum {τ : Type} (x : τ × Fin 10 → ℕ) (t : τ) {a b : Fin 4} (h : b ≠ a) :
    arcCount x t a b = arcSum x (t, a) b := by
  have key : ∀ (a b : Fin 4) (k : Fin 10), b ≠ a →
      arcNumber k a b = if k ∈ arcTypes a b then 1 else 0 := by
    decide +kernel
  simp only [arcSum, key _ _ _ h, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  rfl

/-! ### Edges without their orientation -/

section Edges

variable {τ : Type} {g : TetrahedralGluing τ}

/-- The edge of the triangulation that an oriented edge of a tetrahedron runs along. -/
def toEdge (o : OrientedEdge τ) : g.Edge :=
  Quot.mk _ (o.1.1, ⟨s(o.1.2.1, o.1.2.2), by simpa using o.2⟩)

/-- The edge of the triangulation at a pair of corners, if they are different. -/
def endPairEdge : g.EndPair → Option g.Edge :=
  Quot.lift (fun x => if h : x.2.1 ≠ x.2.2 then some (toEdge ⟨x, h⟩) else none)
    fun x y ⟨a, hi, hj, h⟩ => by
      subst h
      by_cases he : x.2.1 = x.2.2
      · simp [he]
      · have he' := (g.vertexMap (x.1, a)).injective.ne he
        simp only [ne_eq, he, he', not_false_eq_true, dite_true, Option.some.injEq]
        exact Quot.sound ⟨a, by simp [hi, hj], rfl, by simp⟩

/-- The orientations of an edge of the triangulation. -/
def orientations : g.Edge → Set g.EdgeClass :=
  Quot.lift (fun y => {C | ∃ (i j : Fin 4) (h : i ≠ j), y.2.1 = s(i, j) ∧
      C = g.edgeClass ⟨(y.1, i, j), h⟩})
    fun x y ⟨a, ha, ht, hy⟩ => by
      have glued : ∀ i j (h : i ≠ j), x.2.1 = s(i, j) → g.edgeClass ⟨(x.1, i, j), h⟩ =
          g.edgeClass ⟨(y.1, _, _), (g.vertexMap (x.1, a)).injective.ne h⟩ := fun i j h hx => by
        rw [hx, Sym2.mem_iff, not_or] at ha
        exact Subtype.ext (Quot.sound ⟨a, ha.1, ha.2, Prod.ext ht rfl⟩)
      ext C
      constructor
      · rintro ⟨i, j, h, hx, rfl⟩
        exact ⟨_, _, _, by rw [hy, hx, Sym2.map_mk], glued i j h hx⟩
      · rintro ⟨i', j', h, hx, rfl⟩
        obtain ⟨i, rfl⟩ := (g.vertexMap (x.1, a)).surjective i'
        obtain ⟨j, rfl⟩ := (g.vertexMap (x.1, a)).surjective j'
        have hx' : x.2.1 = s(i, j) :=
          Sym2.map.injective (g.vertexMap (x.1, a)).injective (hy.symm.trans hx)
        exact ⟨i, j, fun e => h (e ▸ rfl), hx', (glued i j _ hx').symm⟩

/-- Oriented edges of tetrahedra run along the same edge of the triangulation when their classes are
equal or opposite. -/
theorem toEdge_eq_iff {o o' : OrientedEdge τ} : (toEdge o : g.Edge) = toEdge o' ↔
    g.edgeClass o = g.edgeClass o' ∨ g.edgeClass o = g.reverseClass (g.edgeClass o') := by
  have key : ∀ {o o' : OrientedEdge τ}, g.edgeClass o = g.edgeClass o' →
      (toEdge o : g.Edge) = toEdge o' := fun {o o'} h => by
    have := congrArg (fun C => endPairEdge C.1) h
    exact Option.some_injective _ ((dif_pos o.2).symm.trans (this.trans (dif_pos o'.2)))
  constructor
  · intro he
    have hmem : g.edgeClass o ∈ orientations (toEdge o) := ⟨_, _, o.2, rfl, rfl⟩
    rw [he] at hmem
    obtain ⟨k, l, hkl, hs, hC⟩ := hmem
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl hC
    · exact .inr hC
  · rintro (he | he)
    · exact key he
    · exact (key (o' := o'.reverse) he).trans
        (congrArg (Quot.mk g.EdgeGlued) (Prod.ext rfl (Subtype.ext Sym2.eq_swap)))

end Edges

/-! ### Points on the edges and the Euler characteristic -/

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}

/-- The points on an edge of a tetrahedron. -/
theorem sum_edgePoints (x : τ × Fin 10 → ℕ) (t : τ) {i j : Fin 4} (h : i ≠ j) :
    ∑ k, edgePoints k ⟨s(i, j), by simpa using h⟩ * x (t, k) = edgeCount x ⟨(t, i, j), h⟩ := by
  have key : ∀ (i j : Fin 4) (h : i ≠ j) (k : Fin 10), edgePoints k ⟨s(i, j), by simpa using h⟩ =
      arcNumber k (thirdCorner i j) i + arcNumber k (thirdCorner i j) j := by
    decide +kernel
  simp only [key i j h, edgeCount, arcSum, add_mul, sum_add_distrib]

variable [Fintype τ]

/-- The weight is the number of points on the edges, each divided by its valency. -/
theorem coordinateWeight_eq (hrev : g.HasNoReversedEdge)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    (g.coordinateWeight x : ℚ) = ∑ e : τ × TetrahedronEdge,
      (∑ k, edgePoints k e.2 * x (e.1, k) : ℕ) / (valency g e : ℚ) := by
  classical
  let := Fintype.ofFinite g.EdgeClass
  have hfin : Finite g.Edge := Finite.of_surjective (Quot.mk g.EdgeGlued) Quot.exists_rep
  let := Fintype.ofFinite g.Edge
  let w : g.Edge → ℕ := Quot.lift (fun e => ∑ k, edgePoints k e.2 * x (e.1, k)) <| by
    rintro ⟨t, ⟨e, he⟩⟩ ⟨t', ⟨e', he'⟩⟩ ⟨a, ha, ht, hy⟩
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := by simpa using he
      obtain rfl : e' = s(g.vertexMap (t, a) i, g.vertexMap (t, a) j) := hy
      obtain rfl : (g.partner (t, a)).1 = t' := ht
      rw [Sym2.mem_iff, not_or] at ha
      exact (sum_edgePoints x t hij).trans ((g.edgeCount_eq_of_pairGlued hx
        (o' := ⟨(_, _, _), (g.vertexMap (t, a)).injective.ne hij⟩) ⟨a, ha.1, ha.2, rfl⟩).trans
          (sum_edgePoints x _ _).symm)
  let ψ : g.EdgeClass → g.Edge := fun C => toEdge (g.exists_edgeClass C).choose
  have hψ : ∀ C C', ψ C = ψ C' ↔ C = C' ∨ C = g.reverseClass C' := fun C C' => by
    rw [toEdge_eq_iff, (g.exists_edgeClass C).choose_spec, (g.exists_edgeClass C').choose_spec]
  have hm : ∀ C : g.EdgeClass, edgeCount x (g.exists_edgeClass C).choose = w (ψ C) := fun C =>
    (sum_edgePoints x _ (g.exists_edgeClass C).choose.2).symm
  have hfib : ∀ E, #{C | ψ C = E} = 2 := fun E => by
    obtain ⟨C₀, rfl⟩ : ∃ C₀, ψ C₀ = E := by
      obtain ⟨⟨t, ⟨e, he⟩⟩, rfl⟩ := Quot.exists_rep E
      induction e using Sym2.ind with
      | _ i j => exact ⟨g.edgeClass ⟨(t, i, j), by simpa using he⟩,
          toEdge_eq_iff.2 (.inl (g.exists_edgeClass _).choose_spec)⟩
    have hne : C₀ ≠ g.reverseClass C₀ := by
      obtain ⟨⟨⟨t, i, j⟩, hij⟩, rfl⟩ := g.exists_edgeClass C₀
      exact fun h => hrev t i j hij (Subtype.ext_iff.1 h)
    rw [← card_pair hne]
    congr 1
    ext C
    simp only [hψ, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  have h2 : 2 * g.coordinateWeight x = 2 * ∑ E, w E := by
    rw [coordinateWeight, Nat.mul_div_cancel' (g.two_dvd_sum_edgeCount hrev hx)]
    simp only [hm]
    rw [← sum_fiberwise univ ψ, mul_sum]
    refine sum_congr rfl fun E _ => ?_
    rw [sum_congr rfl fun C hC => by rw [(mem_filter.1 hC).2], sum_const, hfib, smul_eq_mul]
  rw [Nat.eq_of_mul_eq_mul_left two_pos h2, Nat.cast_sum,
    ← sum_div_card (β := g.Edge) (Quot.mk g.EdgeGlued) Quot.exists_rep]
  refine sum_congr rfl fun e _ => ?_
  rw [valency, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- **Twice the Euler characteristic**, counted with the weight, is twice the official Euler
characteristic, for solutions of the matching equations. -/
theorem eulerTwice_coordinateWeight (hrev : g.HasNoReversedEdge)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) :
    (eulerTwice x (g.coordinateWeight x) : ℚ) = 2 * eulerCharacteristic g x := by
  have harc : ∑ t, ∑ a, ∑ b, arcSum x (t, a) b = ∑ t, ∑ a, ∑ b with b ≠ a, arcCount x t a b := by
    refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => ?_
    rw [← sum_filter_add_sum_filter_not univ (· ≠ a), sum_eq_zero (s := {b | ¬b ≠ a}), add_zero]
    · exact sum_congr rfl fun b hb => (arcCount_eq_arcSum x t (mem_filter.1 hb).2).symm
    · intro b hb
      rw [not_not.1 (mem_filter.1 hb).2, arcSum_self]
  rw [eulerCharacteristic, ← coordinateWeight_eq hrev hx, ← harc, eulerTwice]
  push_cast
  ring

/-- **The Euler characteristic of piece coordinates is the official one**, for solutions of the
matching equations in a gluing in which no edge is glued to itself reversed. -/
theorem hasEulerCharacteristic_iff (hrev : g.HasNoReversedEdge)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) {χ : ℤ} :
    g.HasEulerCharacteristic x χ ↔ eulerCharacteristic g x = χ := by
  have h := eulerTwice_coordinateWeight hrev hx
  rw [HasEulerCharacteristic, ← Int.cast_inj (α := ℚ), h]
  push_cast
  exact mul_right_inj' two_ne_zero

end Published3.Links.PieceCounts
