import Canon.Lemmas.Homology.PiecesNat
import Canon.Lemmas.Khovanov.ScaledCubeHomology

/-!
# Complexes carried by a rescaled Khovanov cube

A complex of vector spaces whose terms are the chains of a diagram, height by height in a fixed
degree, and whose differential is the signed Khovanov one with scalars attached to the edges that
agree around every square, has the Khovanov homology of the bracket. The complex of values of a
line-supported convolution of resolutions has this shape.
-/

open CategoryTheory

namespace KhovanovB

open Diagram Function

universe u

variable {K : Type u} [Field K] {D : PD}

/-- A complex identified with the chains of a fixed degree and a differential that is the
standard one up to commuting scalars has the Khovanov homology of the bracket. -/
theorem nonempty_homology_linearEquiv_bracketHomology_of_scaled (j : ℤ)
    (l : D.State → D.Crossing → Kˣ)
    (hsq : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      l s c * l (update s c true) c' = l s c' * l (update s c' true) c)
    (C : CochainComplex (ModuleCat.{u} K) ℕ) (e : ∀ a : ℕ, C.X a ≃ₗ[K] bracketPiece K D a j)
    (he : ∀ (a : ℕ) (x : C.X a), (e (a + 1) ((C.d a (a + 1)).hom x) : EnhancedState D → K) =
      scaledDifferential (fun s c => (edgeSign s c : K) * l s c) (e a x : EnhancedState D → K))
    (a : ℕ) : Nonempty (C.homology a ≃ₗ[K] bracketHomology K D a j) := by
  have hP : bracketPiece K D (-1) j = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    funext x
    by_contra hx
    have := (hf x hx).1
    simp [EnhancedState.height] at this
  obtain ⟨θ⟩ := ModuleComplex.nonempty_homology_linearEquiv_subquotient C
    (scaledDifferential fun s c => (edgeSign s c : K) * l s c) (fun i => bracketPiece K D i j) hP e he a
  obtain ⟨ψ⟩ := nonempty_scaled_homology_linearEquiv_of_commute l hsq (a : ℤ) j
  exact ⟨θ.trans ψ⟩

end KhovanovB
