/-
There are finitely many numbered graphs of the fixed maps to a toric threefold.
-/
import Canon.Lemmas.Combinatorics.GraphSum.Connected
import Canon.Lemmas.GromovWitten.ToricMaps.NumberedGraph
import Canon.Lemmas.TopologicalVertex.Gluing.Triangles

/-!
# There are finitely many numbered graphs

A height function on the triangulation of a toric threefold gives a degree that is positive on its
invariant curves.  It bounds the degrees of the edges of the graphs with a given class, and so their
number.

## Main results

* `GromovWitten.ToricMaps.NumberedGraph.finite`: there are finitely many numbered graphs of a given
  genus and class.
-/

open Finset

namespace GromovWitten.ToricMaps.NumberedGraph

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

theorem sum_degree_le {h : ℤ × ℤ → ℤ} (hh : ∀ s : X.InteriorSide,
    0 < Finsupp.linearCombination ℤ h (ToricTriangulation.curveClass s))
    (Γ : NumberedGraph X g n β) :
    ((∑ k, Γ.graph.degree k : ℕ) : ℤ) ≤ Finsupp.linearCombination ℤ h β := by
  have hc := congrArg (Finsupp.linearCombination ℤ h) Γ.curveClass_eq
  rw [ToricTriangulation.MapGraph.curveClass, map_sum] at hc
  rw [← hc, Nat.cast_sum]
  refine sum_le_sum fun k _ => ?_
  rw [map_nsmul, nsmul_eq_mul]
  exact le_mul_of_one_le_right (Int.natCast_nonneg _) (hh _)

theorem e_le_sum_degree (Γ : NumberedGraph X g n β) : Γ.e ≤ ∑ k, Γ.graph.degree k := by
  simpa using card_nsmul_le_sum univ Γ.graph.degree 1 fun k _ => Γ.graph.degree_pos k

theorem a_le (Γ : NumberedGraph X g n β) : Γ.a ≤ Γ.e + 1 := by
  rcases Nat.eq_zero_or_pos Γ.e with he | he
  · have : IsEmpty (Fin Γ.e) := he ▸ inferInstance
    simpa [he] using Fintype.card_le_one_iff.2 Γ.isConnected.eq_of_isEmpty
  · simpa using ((GraphSum.isConnectedFrom_iff _ ⟨0, he⟩).2 ⟨Γ.isConnected, fun v =>
      (Γ.isConnected.exists_ends_eq ⟨0, he⟩ v).elim fun s hs => ⟨s.1, s.2, hs⟩⟩).card_le_succ

/-- **There are finitely many numbered graphs** of a given genus and class. -/
instance finite : Finite (NumberedGraph X g n β) := by
  obtain ⟨h, hh⟩ := X.exists_degree_pos
  generalize hB : (Finsupp.linearCombination ℤ h β).toNat = B
  have hb (Γ : NumberedGraph X g n β) : Γ.e < B + 1 ∧ Γ.a < B + 2 ∧
      (∀ k, Γ.graph.degree k < B + 1) ∧ ∀ v, Γ.graph.genus v < g + B + 2 := by
    have h1 := Γ.sum_degree_le hh
    have h2 := Γ.e_le_sum_degree
    have h3 := Γ.a_le
    have h4 := Γ.genus_eq
    refine ⟨by omega, by omega, fun k => ?_, fun v => ?_⟩
    · have := single_le_sum (fun k _ => Nat.zero_le (Γ.graph.degree k)) (mem_univ k)
      omega
    · have := single_le_sum (fun v _ => Nat.zero_le (Γ.graph.genus v)) (mem_univ v)
      omega
  refine Finite.of_injective (β := Σ e : Fin (B + 1), Σ a : Fin (B + 2),
    (Fin a → Fin X.numTriangles × Fin (g + B + 2)) × (Fin n → Fin a) ×
      (Fin e → (Bool → Fin a × Fin 3) × Fin (B + 1))) (fun Γ => ⟨⟨_, (hb Γ).1⟩, ⟨_, (hb Γ).2.1⟩,
        fun v => (Γ.graph.place v, ⟨_, (hb Γ).2.2.2 v⟩), Γ.graph.mark,
        fun k => (fun s => (Γ.graph.ends k s, Γ.graph.axis k s), ⟨_, (hb Γ).2.2.1 k⟩)⟩) ?_
  rintro ⟨⟨⟨ge, ev, ma, o, _, _⟩, pl, ea, de, _, _⟩, ho, _, _, _, _, _⟩
    ⟨⟨⟨ge', ev', ma', o', _, _⟩, pl', ea', de', _, _⟩, ho', _, _, _, _, _⟩ he
  change o = _ at ho
  change o' = _ at ho'
  subst ho ho'
  simp only [Sigma.mk.inj_iff, Fin.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  rw [heq_eq_eq, Sigma.mk.inj_iff, Fin.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq, funext_iff, Fin.mk.injEq] at he
  obtain ⟨a, b, c⟩ := he
  obtain rfl : pl = pl' := funext fun v => (a v).1
  obtain rfl : ge = ge' := funext fun v => (a v).2
  obtain rfl : ma = ma' := funext b
  obtain rfl : ev = ev' := funext fun k => funext fun s => ((c k).1 s).1
  obtain rfl : ea = ea' := funext fun k => funext fun s => ((c k).1 s).2
  obtain rfl : de = de' := funext fun k => (c k).2
  rfl

/-- The graph of a constant map has no edges. -/
theorem e_eq_zero (Γ : NumberedGraph X g n 0) : Γ.e = 0 := by
  obtain ⟨h, hh⟩ := X.exists_degree_pos
  have h1 := Γ.sum_degree_le hh
  have h2 := Γ.e_le_sum_degree
  rw [map_zero] at h1
  omega

/-- A graph whose class is not zero has an edge. -/
theorem e_pos (hβ : β ≠ 0) (Γ : NumberedGraph X g n β) : 0 < Γ.e := by
  obtain ⟨G, -, -, -, -, rfl, -⟩ := Γ
  refine Nat.pos_of_ne_zero fun he => hβ ?_
  subst he
  exact sum_eq_zero fun k _ => k.elim0

end GromovWitten.ToricMaps.NumberedGraph
