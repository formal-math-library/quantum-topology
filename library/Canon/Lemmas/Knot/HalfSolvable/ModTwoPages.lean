/-
The levels of the zero surgery along a capped Seifert surface are a level system modulo two.
-/
import Canon.Lemmas.Duality.ModTwo.LevelDual
import Canon.Lemmas.Knot.HalfSolvable.Pages

/-!
# The pages of the zero surgery modulo two

A Seifert surface of a knot of `ℝ³` gives the zero surgery a map to the circle with cycles on its
levels which are a level system modulo two, with the transpose of a Seifert matrix of the knot.

## Main results

* `Knot.HalfSolvable.exists_isLevelSystem`.
-/

open AlgebraicTopology
open scoped Manifold Matrix

noncomputable section

namespace Knot.HalfSolvable

/-- **The pages modulo two.**  An oriented Seifert surface with a Seifert matrix gives the zero
surgery a map to the circle and cycles of its levels which are a level system modulo two, with the
transpose of a Seifert matrix. -/
theorem exists_isLevelSystem {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsSeifertMatrix.IsOrientedSurface k F ν) {g : ℕ}
    {S₀ : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (hS₀ : IsSeifertMatrix.OnSurface F ν S₀) :
    ∃ (T : Tube k.toSphere) (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
      (p : C(T.ZeroSurgerySpace, Circle))
      (γ : ℝ → Fin (2 * g) → singularChain T.ZeroSurgerySpace 1),
      IsSphereSeifertMatrix k.toSphere S ∧ T.IsZeroFramed ∧
      PathConnectedSpace T.ZeroSurgerySpace ∧
      ModTwo.IsLevelSystem p γ (Sᵀ.map (Int.castRingHom (ZMod 2))) := by
  obtain ⟨T, S, O, p, γ, c, hS, hT, hO, hconn, hc, hγ, hcyl, hspan, hu⟩ := exists_pages hF hS₀
  exact ⟨T, S, p, γ, hS, hT, hconn,
    ModTwo.isLevelSystem_of_isLevelDual hO hc hγ hcyl (hspan (ZMod 2)) hu.1⟩

end Knot.HalfSolvable
