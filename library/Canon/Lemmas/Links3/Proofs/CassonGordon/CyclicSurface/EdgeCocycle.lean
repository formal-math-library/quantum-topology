/-
The numbers on the edges of the triangulated Fermat surface as simplicial cocycles.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Classes
import Canon.Lemmas.FurtherNotions.SimplicialCocycle

/-!
# Simplicial cocycles of the Fermat surface

The triangles of the Fermat surface form a simplicial complex.  Numbers on the three kinds of
edges give a number to every directed edge of this complex.

## Main results

* `Published3.Links.CyclicSurface.isEdgeCocycle_iff`: numbers on the edges add up on the triangles
  (`Knot.CassonGordon.CyclicSurface.IsEdgeCocycle`) exactly when they are a simplicial cocycle with
  values in the additive group of the rationals (`Published2.SimplicialCocycle`).
-/

open Knot.CassonGordon Knot.CassonGordon.CyclicSurface Published2

namespace Published3.Links.CyclicSurface

variable {N : ℕ}

/-- The vertices of a triangle, each with its colour and its number. -/
def vertexFinset (t : Triangle N) : Finset (Fin 3 × ZMod N) :=
  Finset.univ.map ⟨fun k => (k, t.vertex k), fun _ _ h => congrArg Prod.fst h⟩

/-- A vertex of a triangle is the one of its colour. -/
theorem mem_vertexFinset {t : Triangle N} {v : Fin 3 × ZMod N} :
    v ∈ vertexFinset t ↔ t.vertex v.1 = v.2 := by
  simp only [vertexFinset, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk⟩ => hk ▸ rfl, fun h => ⟨v.1, Prod.ext rfl h⟩⟩

/-- **The simplicial complex of the Fermat surface**: the nonempty sets of vertices of its
triangles. -/
def surfaceComplex (N : ℕ) : AbstractSimplicialComplex (Fin 3 × ZMod N) where
  faces := {s | s.Nonempty ∧ ∃ t : Triangle N, s ⊆ vertexFinset t}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht⟩ => ⟨hs, fun _ h hn => ⟨hn, t, h.trans ht⟩⟩
  singleton_mem v := by
    obtain ⟨k, hk | hk⟩ := (show ∀ i : Fin 3, ∃ k, fstColour k = i ∨ sndColour k = i by decide) v.1
    · obtain ⟨t, ht, -⟩ := exists_vertex_eq k (v.2, 0)
      exact ⟨Finset.singleton_nonempty v, t,
        Finset.singleton_subset_iff.2 (mem_vertexFinset.2 (hk ▸ ht))⟩
    · obtain ⟨t, -, ht⟩ := exists_vertex_eq k (0, v.2)
      exact ⟨Finset.singleton_nonempty v, t,
        Finset.singleton_subset_iff.2 (mem_vertexFinset.2 (hk ▸ ht))⟩

/-- The number of a directed edge: that of the edge when its colours increase, and its opposite
when they decrease. -/
def edgeValue (e : EdgeData N) (v w : Fin 3 × ZMod N) : ℚ :=
  ![![0, e 0 v.2 w.2, e 2 v.2 w.2],
    ![-e 0 w.2 v.2, 0, e 1 v.2 w.2],
    ![-e 2 w.2 v.2, -e 1 w.2 v.2, 0]] v.1 w.1

/-- **Numbers on the edges add up on the triangles exactly when they are a simplicial cocycle** of
the complex of the surface, with values in the additive group of the rationals. -/
theorem isEdgeCocycle_iff (e : EdgeData N) :
    IsEdgeCocycle e ↔ ∃! c : SimplicialCocycle (surfaceComplex N) (Multiplicative ℚ),
      ∀ v w, {v, w} ∈ surfaceComplex N → c v w = Multiplicative.ofAdd (edgeValue e v w) := by
  rw [SimplicialCocycle.existsUnique_iff]
  constructor
  · rintro h s ⟨-, t, ht⟩ ⟨i, x⟩ ha ⟨j, y⟩ hb ⟨k, z⟩ hc
    obtain rfl : t.vertex i = x := mem_vertexFinset.1 (ht ha)
    obtain rfl : t.vertex j = y := mem_vertexFinset.1 (ht hb)
    obtain rfl : t.vertex k = z := mem_vertexFinset.1 (ht hc)
    refine congrArg Multiplicative.ofAdd (?_ : edgeValue e _ _ + edgeValue e _ _ = edgeValue e _ _)
    have := h t
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [edgeValue] <;> linarith
  · intro h t
    have hm : ∀ k, (k, t.vertex k) ∈ vertexFinset t := fun k => mem_vertexFinset.2 rfl
    exact congrArg Multiplicative.toAdd
      (h (vertexFinset t) ⟨⟨_, hm 0⟩, t, subset_rfl⟩ _ (hm 0) _ (hm 1) _ (hm 2))

end Published3.Links.CyclicSurface
