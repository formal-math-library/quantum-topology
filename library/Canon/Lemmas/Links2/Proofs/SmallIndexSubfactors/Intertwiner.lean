import Canon.Lemmas.Links2.Paragroup.EssentialPath
import Canon.Lemmas.SmallIndexSubfactors.GHJ.Objects
import Canon.PrincipalGraph.Dynkin
import Canon.Published2.Paragroup.GHJ

/-!
# The intertwiner of `A₁₁` and `E₆`

The connection of Goodman, de la Harpe and Jones from `A₁₁` to `E₆` has sixteen vertical edges. The
number of edges between two vertices is the dimension of the official space of essential paths of
`E₆` from the end of a long arm.

## Main results

* `Published2.Links.SmallIndexSubfactors.finrank_essentialPaths_treeSix`
-/

open SmallIndexSubfactors.GHJ

namespace Published2.Links.SmallIndexSubfactors

/-- The Dynkin diagram `E₆` with its two classes of vertices. -/
def treeSix : BipartiteMultigraph (Fin 6) where
  adj := (PointedGraph.dynkinTypeE 6).adj
  adj_comm := (PointedGraph.dynkinTypeE 6).adj_comm
  side := targetStart
  side_ne := by decide +kernel

/-- The intertwiner satisfies the recursion of the Chebyshev polynomials. -/
theorem intertwiner_add_two : ∀ (k : Fin 9) (b : Fin 6),
    intertwiner ⟨k + 2, by omega⟩ b + intertwiner ⟨k, by omega⟩ b =
      ∑ c : Fin 6, intertwiner ⟨k + 1, by omega⟩ c * treeSix.adj c b := by
  decide +kernel

/-- **The intertwiner counts the essential paths.** The sixteen vertical edges of the connection
from `A₁₁` to `E₆` join the vertex `k` of the path with the vertex `b` of `E₆` as often as there are
linearly independent essential paths of length `k` in `E₆` from the end of a long arm to `b`. -/
theorem finrank_essentialPaths_treeSix {μ : Fin 6 → ℝ} (hμ : Paragroup.IsDynkinWeight treeSix 11 μ)
    (k : Fin 11) (b : Fin 6) : Module.finrank ℂ
      (Paragroup.essentialPaths treeSix μ k (PointedGraph.dynkinTypeE 6).base b) =
        intertwiner k b := by
  have h := Paragroup.EssentialPath.finrank_eq (a := 0) (k := k) (m := 10) hμ.2.1 hμ.2.2.1
    (fun _ hj => (Paragroup.EssentialPath.eval_two_mul_cos_pos hj).ne')
    (t := fun k b => if h : k < 11 then intertwiner ⟨k, h⟩ b else 0) (by norm_num)
    (by decide +kernel) (by decide +kernel) (fun k hk b => ?_) (by omega) b
  · exact h.trans (dif_pos k.isLt)
  · simp only [show k + 2 < 11 by omega, show k + 1 < 11 by omega, show k < 11 by omega, dite_true]
    exact intertwiner_add_two ⟨k, by omega⟩ b

end Published2.Links.SmallIndexSubfactors
