import Canon.Bridge.Proofs.GilmerMasbaum.TreeColourings
import Canon.DAHA.GenusTwo.Macdonald

/-!
# Admissible colours at a vertex

The proofs ask of the colours of the edges at a vertex of a banded graph that each is at most the
sum of the others and that their sum is even (`WRT.IsVertexColour`).  At a vertex with three
half-edges this says that the three colours form an official admissible triple
(`GenusTwoDAHA.IsAdmissible`).

## Main result

* `Published2.Links.WRT.isVertexColour_iff`
-/

namespace Published2.Links.WRT

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}
  {G : Skein.StripGraph F nV nE} {colour : Fin nE → ℕ} {v : Fin nV}

/-- At a vertex with three half-edges `h 0`, `h 1`, `h 2` the condition of the proofs on the colours
is that the three colours form an official admissible triple. -/
theorem isVertexColour_iff {h : Fin 3 → Fin nE × Bool} (hinj : Function.Injective h)
    (hv : G.halfEdges v = Finset.univ.image h) :
    _root_.WRT.IsVertexColour G colour v ↔
      GenusTwoDAHA.IsAdmissible fun k => (colour (h k).1 : ℤ) := by
  have hsum : ∑ k ∈ G.halfEdges v, colour k.1 =
      colour (h 0).1 + colour (h 1).1 + colour (h 2).1 := by
    rw [hv, Finset.sum_image hinj.injOn, Fin.sum_univ_three]
  rw [_root_.WRT.IsVertexColour, hsum, hv, GenusTwoDAHA.IsAdmissible, Finset.forall_mem_image]
  refine ⟨fun ⟨h1, h2⟩ => ⟨fun _ => Int.natCast_nonneg _, fun k => ?_, by exact_mod_cast h2⟩,
    fun ⟨_, h1, h2⟩ => ⟨fun k _ => ?_, by exact_mod_cast h2⟩⟩
  · have := h1 (Finset.mem_univ k)
    fin_cases k <;> simp at this ⊢ <;> omega
  · have := h1 k
    fin_cases k <;> simp at this ⊢ <;> omega

end Published2.Links.WRT
