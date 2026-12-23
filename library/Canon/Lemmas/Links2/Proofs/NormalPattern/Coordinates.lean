import Canon.Lemmas.Links2.Proofs.NormalPattern.Complex
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Good
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.OfVector
import Canon.Published2.NormalSurface.Coordinates

/-!
# Normal coordinates on complexes of tetrahedra

The proofs on normal patterns count the discs of a normal surface in each tetrahedron by the part
of the vertices that they cut off. These are the official normal coordinates, and the points on the
edges, the arcs at the corners and the conditions on the vectors are the official ones.

## Main results

* `Published2.Links.NormalPattern.discParts_eq`, `Published2.Links.NormalPattern.crossing_eq`,
  `Published2.Links.NormalPattern.arcCount_eq`, `Published2.Links.NormalPattern.arcTotal_eq`.
* `Published2.Links.NormalPattern.isAdmissible_iff`, `Published2.Links.NormalPattern.edgeWeight_eq`.
-/

open Finset Canon.TetraComplex

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V]

/-- **Disc types agree.** The parts that discs cut off from a tetrahedron are its normal disc
types. -/
theorem discParts_eq (s : Finset V) : discParts s = NormalSurface.discTypes s :=
  rfl

/-- **Points on edges agree**, for every set of vertices in the place of the edge. -/
theorem crossing_eq (v : Finset V → Finset V → ℕ) (s e : Finset V) :
    crossing v s e = NormalSurface.edgePoints (v s) s e :=
  rfl

/-- For a corner `a` of a face `F`, a disc type leaves the other corners on its side exactly when
`a` is alone on the other side. -/
theorem inter_eq_erase_iff {U F : Finset V} {a : V} (ha : a ∈ F) :
    U ∩ F = F.erase a ↔ F \ U = {a} := by
  simp only [Finset.ext_iff, mem_inter, mem_erase, mem_sdiff, mem_singleton]
  refine forall_congr' fun x => ?_
  by_cases hx : x = a
  · subst hx
    simp [ha]
  · simp only [hx, ne_eq, not_false_eq_true, true_and, iff_false]
    tauto

/-- **Arcs at corners agree** for signed coordinates. -/
theorem arcTotal_eq (x : Finset V → Finset V → ℤ) (s : Finset V) {F : Finset V} {a : V}
    (ha : a ∈ F) : arcTotal x s F a = NormalSurface.cornerArcs (x s) s F a :=
  sum_congr (filter_congr fun _ _ => or_congr_right (inter_eq_erase_iff ha)) fun _ _ => rfl

/-- **Arcs at corners agree** for numbers of discs. -/
theorem arcCount_eq (v : Finset V → Finset V → ℕ) (s : Finset V) {F : Finset V} {a : V}
    (ha : a ∈ F) : arcCount v s F a = NormalSurface.cornerArcs (v s) s F a :=
  sum_congr (filter_congr fun _ _ => or_congr_right (inter_eq_erase_iff ha)) fun _ _ => rfl

/-- **The conditions on vectors agree.** Numbers of discs in the tetrahedra satisfy the matching
equations and the quadrilateral condition of the proofs exactly when they satisfy the official three
conditions. -/
theorem isAdmissible_iff (K : Canon.TetraComplex V) (v : Finset V → Finset V → ℕ) :
    K.IsAdmissible v ↔ NormalSurface.SatisfiesConditions (toComplex K) fun s U => (v s U : ℤ) := by
  have harc : ∀ (s F : Finset V) (a : V), a ∈ F →
      NormalSurface.cornerArcs (fun U => (v s U : ℤ)) s F a = (arcCount v s F a : ℤ) :=
    fun s F a ha => by
      rw [arcCount_eq v s ha, NormalSurface.cornerArcs, NormalSurface.cornerArcs, Nat.cast_sum]
  constructor
  · intro h
    refine ⟨fun _ _ _ _ _ => Nat.cast_nonneg _, fun s hs hs4 t ht ht4 F hF hFs hFt a ha => ?_,
      fun s hs hs4 U hU W hW hU2 hW2 hsU hsW => ?_⟩
    · rw [harc s F a ha, harc t F a ha, h.matching s (mem_tets_iff.2 ⟨hs, hs4⟩) t
        (mem_tets_iff.2 ⟨ht, ht4⟩) F hF hFs hFt a ha]
    · exact h.quad s (mem_tets_iff.2 ⟨hs, hs4⟩) U hU W hW hU2 hW2 (Nat.cast_ne_zero.1 hsU)
        (Nat.cast_ne_zero.1 hsW)
  · intro h
    refine ⟨fun s hs U hU W hW hU2 hW2 hsU hsW => ?_, fun s hs t ht F hF hFs hFt a ha => ?_⟩
    · obtain ⟨hs, hs4⟩ := mem_tets_iff.1 hs
      exact h.quadrilateral s hs hs4 U hU W hW hU2 hW2 (Nat.cast_ne_zero.2 hsU)
        (Nat.cast_ne_zero.2 hsW)
    · obtain ⟨hs, hs4⟩ := mem_tets_iff.1 hs
      obtain ⟨ht, ht4⟩ := mem_tets_iff.1 ht
      have := h.matching s hs hs4 t ht ht4 F hF hFs hFt a ha
      rw [harc s F a ha, harc t F a ha] at this
      exact_mod_cast this

/-- **Edge weights agree.** The number of points that the proofs put on an edge is the official
number in each tetrahedron at the edge. -/
theorem edgeWeight_eq {K : Canon.TetraComplex V} {v : Finset V → Finset V → ℕ}
    (hK : K.IsPseudoManifold) (hv : K.IsAdmissible v) {s e : Finset V} (hs : s ∈ toComplex K)
    (hs4 : s.card = 4) (hes : e ⊆ s) (he : e.card = 2) :
    (K.edgeWeight v e : ℤ) = NormalSurface.edgePoints (fun U => (v s U : ℤ)) s e := by
  rw [hv.edgeWeight_eq hK (mem_tets_iff.2 ⟨hs, hs4⟩) hes he]
  exact Nat.cast_sum _ _

end Published2.Links.NormalPattern
