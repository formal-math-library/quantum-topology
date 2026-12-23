import Canon.Lemmas.Links.Associator.GrothendieckTeichmullerLie
import Canon.Lemmas.Links.Proofs.Associator.GrothendieckTeichmuller

/-!
# Infinitesimal symmetries as tangential derivations

Over a field of characteristic zero, a homogeneous noncommutative polynomial `p` of degree `n ≥ 2`
is an infinitesimal symmetry `Associator.IsInfinitesimalSymmetry n p` of the associator relations
exactly when the tangential derivation `(0, p)` is in the Grothendieck–Teichmüller Lie algebra
`Published.Associator.grt`.

## Main statements

* `Published.Links.GrothendieckTeichmuller.isInfinitesimalSymmetry_iff_mem_grt`.
-/

open KV Published.Associator

namespace Published.Links.GrothendieckTeichmuller

/-- The infinitesimal symmetries of degree `n` are the homogeneous polynomials `p` of degree `n ≥ 2`
for which the derivation `(0, p)` is in the Grothendieck–Teichmüller Lie algebra. -/
theorem isInfinitesimalSymmetry_iff_mem_grt {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {p : FreeAlgebra K (Fin 2)} : Associator.IsInfinitesimalSymmetry n p ↔
      2 ≤ n ∧ p ∈ FreeAlgebra.gradedPart K (Fin 2) n ∧
        ![0, FreeAlgebra.lift K Ass.gen p] ∈ grt K := by
  refine ⟨fun h => ⟨h.two_le, h.mem, (pair_mem_grt_iff h.mem).2 ?_⟩, fun ⟨hn, hp, h⟩ => ?_⟩
  · exact (isInfinitesimalSymmetry_iff_mem_grtPart.1 h).2
  · exact isInfinitesimalSymmetry_iff_mem_grtPart.2 ⟨hn, (pair_mem_grt_iff hp).1 h⟩

end Published.Links.GrothendieckTeichmuller
