import Canon.Lemmas.Links.Associator.GrothendieckTeichmuller
import Canon.Lemmas.Links.Associator.InfinitesimalSymmetry

/-!
# Infinitesimal symmetries and the Grothendieck–Teichmüller Lie algebra

`Associator.IsInfinitesimalSymmetry n p` is a condition on a noncommutative polynomial `p` in two
variables: it is primitive and homogeneous of degree `n ≥ 2`, satisfies the two-cycle and hexagon
relations, the relation `⁅p(A, B), A⁆ = ⁅p(B, C), C⁆` for `C = -A - B`, and the pentagon relation in
the algebra of horizontal chord diagrams on four strands. The elements of
`Published.Associator.grtSolutions` are series of Lie polynomials of all degrees that satisfy the
two-cycle and hexagon relations, and the pentagon relation in the Drinfeld–Kohno Lie algebra.

Over a commutative `ℚ`-algebra the infinitesimal symmetries of degree `n` are the polynomials of the
series with one term, of degree `n`, and there are no terms of degree less than two. Over the field
with three elements the two notions differ.

## Main statements

* `Published.Links.GrothendieckTeichmuller.isInfinitesimalSymmetry_iff`: the link.
* `Published.Links.GrothendieckTeichmuller.exists_mem_grtPart_not_isInfinitesimalSymmetry`: an
  example of the difference over the field with three elements.
-/

open Published.Associator ChordDiagram.DrinfeldKohnoLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published.Links.GrothendieckTeichmuller

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {p : FreeAlgebra R (Fin 2)}

/-- Over a commutative `ℚ`-algebra the infinitesimal symmetries of degree `n` of the associator
relations are the polynomials of the Lie polynomials of degree `n ≥ 2` that satisfy the two-cycle,
hexagon and pentagon relations. -/
theorem isInfinitesimalSymmetry_iff_mem_grtPart :
    Associator.IsInfinitesimalSymmetry n p ↔
      2 ≤ n ∧ ∃ ψ ∈ grtPart R n, FreeLieAlgebra.toFreeAlgebra R (Fin 2) ψ = p := by
  constructor
  · intro h
    obtain ⟨ψ, -, rfl⟩ := exists_toFreeAlgebra_eq (by have := h.two_le; omega) h.mem h.primitive
    obtain ⟨hn, hψ⟩ := isInfinitesimalSymmetry_toFreeAlgebra_iff.1 h
    exact ⟨hn, ψ, hψ, rfl⟩
  · rintro ⟨hn, ψ, hψ, rfl⟩
    exact isInfinitesimalSymmetry_toFreeAlgebra_iff.2 ⟨hn, hψ⟩

/-- **The link.** Over a commutative `ℚ`-algebra the infinitesimal symmetries of degree `n` of the
associator relations are the polynomials of the solutions with one term, of degree `n ≥ 2`. -/
theorem isInfinitesimalSymmetry_iff :
    Associator.IsInfinitesimalSymmetry n p ↔ 2 ≤ n ∧ ∃ ψ, Pi.single n ψ ∈ grtSolutions R ∧
      FreeLieAlgebra.toFreeAlgebra R (Fin 2) ψ = p := by
  simp only [isInfinitesimalSymmetry_iff_mem_grtPart, single_mem_grtSolutions_iff]

/-- The two notions differ over the field with three elements, which is no `ℚ`-algebra: the bracket
`⁅x, y⁆` is an element of degree two of the Grothendieck–Teichmüller Lie algebra, and its polynomial
does not satisfy the relation with brackets. -/
theorem exists_mem_grtPart_not_isInfinitesimalSymmetry :
    ∃ ψ ∈ grtPart (ZMod 3) 2,
      ¬ Associator.IsInfinitesimalSymmetry 2 (FreeLieAlgebra.toFreeAlgebra (ZMod 3) (Fin 2) ψ) := by
  refine ⟨⁅FreeLieAlgebra.of (ZMod 3) (0 : Fin 2), FreeLieAlgebra.of (ZMod 3) 1⁆, ?_,
    fun h => ?_⟩
  · simp only [grtPart, Submodule.mem_inf, LinearMap.mem_eqLocus, LinearMap.mem_ker,
      LinearMap.add_apply, LinearMap.neg_apply, lieValue, LieHom.coe_toLinearMap, LieHom.map_lie,
      FreeLieAlgebra.lift_of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨⟨FreeLieAlgebra.lie_mem_gradedPart (p := 1) (q := 1)
      (FreeLieAlgebra.of_mem_gradedPart_one 0) (FreeLieAlgebra.of_mem_gradedPart_one 1),
      (lie_skew _ _).symm⟩, ?_⟩, ?_⟩
    · have h3 : (3 : ZMod 3) • ⁅FreeLieAlgebra.of (ZMod 3) (0 : Fin 2),
          FreeLieAlgebra.of (ZMod 3) (1 : Fin 2)⁆ = 0 := zero_smul _ _
      rw [← h3]
      simp only [lie_sub, lie_neg, sub_lie, neg_lie, lie_self,
        ← lie_skew (FreeLieAlgebra.of (ZMod 3) (1 : Fin 2)) (FreeLieAlgebra.of (ZMod 3) 0)]
      module
    · simp only [← genFamily_of_ne, lie_add, add_lie]
      rw [lie_genFamily_of_disjoint _ 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), lie_genFamily_of_disjoint _ 0 2 1 3 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]
      abel
  · have h0 := congrArg (FreeAlgebra.lift (ZMod 3)
      ![(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 3)), !![0, 0; 1, 0]]) h.bracket
    simp only [LieHom.map_lie, FreeLieAlgebra.toFreeAlgebra, FreeLieAlgebra.lift_of_apply,
      LieRing.of_associative_ring_bracket, map_sub, map_mul, map_neg, FreeAlgebra.lift_ι_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    revert h0
    decide

end Published.Links.GrothendieckTeichmuller
