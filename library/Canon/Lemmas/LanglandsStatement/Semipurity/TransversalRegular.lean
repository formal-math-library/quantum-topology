import Canon.Lemmas.LanglandsStatement.Semipurity.WeylTorsion
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularKoszul

/-!
# The transversal de Rham complex of a module supported on a coordinate subspace

For commuting Weyl pairs `x_i`, `∂_i` with locally nilpotent `x_i` the derivatives form a regular
family whose quotient is the space of vectors killed by all `x_i`. So their Koszul complex, the
transversal de Rham complex, is concentrated in top degree with that space as cohomology.

## Main results

* `WeylTorsion.exists_isRegularFamily`: the derivatives are regular, with that quotient.
-/

namespace WeylTorsion

variable {k : Type*} [Field k] [CharZero k] {N : Type*} [AddCommGroup N] [Module k N] {c : ℕ}
  {x d : Fin c → Module.End k N} (h : ∀ i, d i * x i - x i * d i = 1)
  (hxd : Pairwise fun i j => Commute (x i) (d j)) (hxx : ∀ i j, Commute (x i) (x j))
  (hdd : ∀ i j, Commute (d i) (d j)) (hx : ∀ i n, ∃ a, (x i ^ a) n = 0)

include h hxd hxx hdd hx in
/-- The transversal derivatives form a regular family whose quotient is the space of vectors killed
by all the coordinates, by a map that is the identity on that space. -/
theorem exists_isRegularFamily :
    ∃ a : N →ₗ[k] ↥(⨅ i, LinearMap.ker (x i)), (∀ n : ↥(⨅ i, LinearMap.ker (x i)), a n = n) ∧
      CochainComplex.IsRegularFamily d a := by
  have hc : IsCompl (⨅ i, LinearMap.ker (x i)) (⨆ i, LinearMap.range (d i)) := by
    simpa using isCompl_iInf_ker_iSup_range h hxd hxx hdd hx Finset.univ
  refine ⟨Submodule.projectionOnto _ _ hc, Submodule.projectionOnto_apply_left hc,
    LinearMap.range_eq_top.1 (Submodule.range_projectionOnto hc),
    Submodule.ker_projectionOnto hc, fun j m hm => ?_⟩
  have hset : (⨆ i : {i // i < j}, LinearMap.range (d i.1)) =
      ⨆ i ∈ Finset.Iio j, LinearMap.range (d i) := by simp [iSup_subtype]
  rw [hset] at hm ⊢
  exact mem_iSup_range_of_apply_mem h hxd hxx hdd hx (by simp) hm

end WeylTorsion
