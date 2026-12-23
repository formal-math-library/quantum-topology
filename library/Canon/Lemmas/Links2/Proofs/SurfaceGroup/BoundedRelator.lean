/-
The relator of a compact surface with boundary.
-/
import Canon.Lemmas.Surface.StandardGenerators.FreeWord
import Canon.Published2.PuncturedSurfaceGroup

/-!
# The relator of a surface with boundary

The proofs write the relator `[a₀, b₀] ⋯ [a_{g-1}, b_{g-1}] c₀ ⋯ c_{n-1}` of the surface of genus
`g` with `n` boundary circles in the free group on a sum of finite types. It is the official relator
of the surface with `n` punctures.

## Main results

* `Published2.Links.SurfaceGroup.freeGroupCongr_boundedRelator`: the words agree after the
  generators are renamed.
-/

namespace Published2.Links.SurfaceGroup

open PuncturedSurfaceGroup (Generator relator)
open scoped commutatorElement

/-- The generators in the proofs and the official ones: the loops `aᵢ` and `bᵢ` of the handles and
the loops round the boundary circles, which are the punctures. -/
def generatorEquiv (g n : ℕ) : (Fin g ⊕ Fin g) ⊕ Fin n ≃ Generator g n where
  toFun := Sum.elim (Sum.elim .a .b) .p
  invFun
    | .a i => .inl (.inl i)
    | .b i => .inl (.inr i)
    | .p j => .inr j
  left_inv := by rintro ((_ | _) | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

/-- **The relators agree**: renaming the generators takes the relator of the surface of genus `g`
with `n` boundary circles to the official relator with `n` punctures. -/
theorem freeGroupCongr_boundedRelator (g n : ℕ) :
    FreeGroup.freeGroupCongr (generatorEquiv g n) (Surface.boundedRelator g n) =
      relator FreeGroup.of := by
  rw [Surface.boundedRelator, Surface.surfaceRelator, relator, map_mul]
  simp only [map_list_prod, List.map_ofFn, Function.comp_def]
  rfl

end Published2.Links.SurfaceGroup
