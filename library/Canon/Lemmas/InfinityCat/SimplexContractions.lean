import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Contractions of a simplex

## Main definitions

* `InfinityCat.toLastVertex`: the contraction of a simplex onto its last vertex.
* `InfinityCat.fromFirstVertex`: the collapse of the prism onto the simplex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

/-- The contraction of a simplex onto its last vertex. -/
def toLastVertex (n : ℕ) : Δ[n] ⊗ Δ[1] ⟶ (Δ[n] : SSet.{u}) where
  app d := ↾fun q => stdSimplex.objMk
    ⟨fun l => if stdSimplex.asOrderHom q.2 l = 0 then stdSimplex.asOrderHom q.1 l
      else Fin.last n, fun i j hij => by
        have h₁ := (stdSimplex.asOrderHom q.1).monotone hij
        have h₂ := (stdSimplex.asOrderHom q.2).monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact h₁
        · exact Fin.le_last _
        · rw [hj] at h₂
          exact absurd (le_antisymm h₂ (Fin.zero_le _)) hi
        · exact le_rfl⟩
  naturality _ _ _ := rfl

/-- The collapse of the first end of the prism onto the first vertex of the simplex. -/
def fromFirstVertex (n : ℕ) : Δ[1] ⊗ Δ[n] ⟶ (Δ[n] : SSet.{u}) where
  app d := ↾fun q => stdSimplex.objMk
    ⟨fun l => if stdSimplex.asOrderHom q.1 l = 0 then 0 else stdSimplex.asOrderHom q.2 l,
      fun i j hij => by
        have h₁ := (stdSimplex.asOrderHom q.1).monotone hij
        have h₂ := (stdSimplex.asOrderHom q.2).monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · rw [hj] at h₁
          exact absurd (le_antisymm h₁ (Fin.zero_le _)) hi
        · exact h₂⟩
  naturality _ _ _ := rfl

end InfinityCat
