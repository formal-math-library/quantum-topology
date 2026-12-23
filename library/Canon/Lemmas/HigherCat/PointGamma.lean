/-
The constant functor at the point from Segal's category is symmetric monoidal.
-/
import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.PointCompletion

/-!
# The constant `Γ`-object at the point

The constant functor from Segal's category `Γ` at the constant n-uple simplicial space on
the point is a symmetric monoidal n-fold Segal space: its Segal maps go from the point to
powers of the point.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

/-- The constant functor from Segal's category at the constant n-uple simplicial space on the
point is a symmetric monoidal n-fold Segal space. -/
theorem isSymmetricMonoidal_const_stdSimplex (n : ℕ) :
    IsSymmetricMonoidal
      ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}))) := by
  refine ⟨fun _ => (isCompleteNFoldSegal_const_point n).1, fun m k => ?_⟩
  have hT : IsTerminal (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀
  have : IsIso (Pi.lift fun β : Fin m =>
      (((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}))).map
        (SegalGamma.segalMorphism m β)).app k) :=
    ⟨hT.from _, hT.hom_ext _ _, Limits.Pi.hom_ext _ _ fun β => hT.hom_ext _ _⟩
  exact isWeakEquivalence_of_isIso _

end HigherCat
