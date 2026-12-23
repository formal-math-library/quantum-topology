/-
Points of intersection of a bicollared surface with a set.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration

/-!
# Points where a transverse surface meets a set

For a surface `S` transverse to a set `K` in the finite set `F` of points, the set `F` is the
intersection of `S` with `K`.  So a surface transverse to the empty set meets it in no point, and
a set that a transverse surface meets in a point is not empty.

## Main results

* `InstantonFloer.IsTransverseSurface.mem_iff`: a point of the surface lies in `F` exactly when it
  lies in `K`.
* `InstantonFloer.IsTransverseSurface.eq_empty`: for `K = ∅` the set `F` is empty.
* `InstantonFloer.IsTransverseSurface.nonempty`: if `F` has a point, `K` has one.
* `InstantonFloer.nonempty_of_isTransverseSurface_odd`: if a surface meets `K` in an odd number of
  points, or misses `K` and meets `C` in an odd number of points, and `K` is empty, then `C` is
  not.
-/

namespace InstantonFloer

variable {Y : Type} [TopologicalSpace Y] {K S : Set Y} {F : Finset S}

/-- The points in which a transverse surface meets a set are the points of the surface that lie
in the set. -/
theorem IsTransverseSurface.mem_iff (h : IsTransverseSurface K S F) (x : S) :
    x ∈ F ↔ (x : Y) ∈ K := by
  obtain ⟨-, -, -, c, -, hc, hK⟩ := h
  have h1 : (x, (0 : ℝ)) ∈ c ⁻¹' K ↔ (x, (0 : ℝ)) ∈ (F : Set S) ×ˢ (Set.univ : Set ℝ) := by
    rw [hK]
  simpa [hc] using h1.symm

/-- A surface transverse to the empty set meets it in no point. -/
theorem IsTransverseSurface.eq_empty (h : IsTransverseSurface (∅ : Set Y) S F) : F = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx => Set.notMem_empty _ ((h.mem_iff x).1 hx)

/-- A set that a transverse surface meets in a point is not empty. -/
theorem IsTransverseSurface.nonempty (h : IsTransverseSurface K S F) (hF : F.Nonempty) :
    K.Nonempty := by
  obtain ⟨x, hx⟩ := hF
  exact ⟨x, (h.mem_iff x).1 hx⟩

/-- If a surface meets `K` transversely in an odd number of points, or misses `K` and meets `C`
transversely in an odd number of points, then `K` and `C` are not both empty: when `K` is empty,
`C` has a point. -/
theorem nonempty_of_isTransverseSurface_odd {C : Set Y}
    (h : ∃ (S : Set Y) (F : Finset S), IsTransverseSurface K S F ∧
      (Odd F.card ∨ F = ∅ ∧ ∃ G : Finset S, IsTransverseSurface C S G ∧ Odd G.card))
    (hK : K = ∅) : C.Nonempty := by
  obtain ⟨S, F, hF, hodd | ⟨-, G, hG, hodd⟩⟩ := h
  · rw [hK] at hF
    rw [hF.eq_empty] at hodd
    exact absurd hodd (by simp)
  · exact hG.nonempty (Finset.card_pos.1 hodd.pos)

end InstantonFloer
