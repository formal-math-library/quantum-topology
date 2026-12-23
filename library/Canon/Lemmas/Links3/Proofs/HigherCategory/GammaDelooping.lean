import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.Lemmas.HigherCat.GammaSmashSegal

/-!
# The delooping of a diagram over finite pointed sets

The proofs deloop a diagram on `Γ × (Δ^op)^n` to an `(n + 1)`-uple simplicial space, by restriction
along the functor from the opposite simplex category to `Γ`. This is the underlying space of the
official delooping, which is a functor out of `Γ` again.
-/

universe u

open CategoryTheory HigherCat HigherCat.Bridge

namespace Published3.Links

variable {n : ℕ}

/-- The delooping of a diagram is the bar construction of the functor from `Γ` that it induces. -/
theorem deloop_eq_deloopingSpace (A : Canon.GammaSpace.{u} n) :
    A.deloop = deloopingSpace (ofGammaSpace A) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun v w g => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change A.map _ = A.map _ ≫ A.map _
    refine Eq.trans ?_ (A.map_comp _ _)
    refine congrArg A.map (CategoryTheory.Prod.hom_ext ?_ ?_)
    · exact ((Category.comp_id _).trans (toCanonGamma_map_ofSimplex _)).symm
    · exact (Category.id_comp _).symm

/-- **The delooping.** The delooping of a diagram on `Γ × (Δ^op)^n` is the value at `⟨1⟩`, that is,
the underlying `(n + 1)`-uple simplicial space, of the official delooping of the functor from `Γ`
that the diagram induces. -/
theorem deloop_eq_delooping_obj_one (A : Canon.GammaSpace.{u} n) :
    A.deloop = (delooping (ofGammaSpace A)).obj (1 : ℕ) := by
  rw [deloop_eq_deloopingSpace]
  change _ = (deloopingSpaceFunctor n).obj (SegalGamma.smashRight.obj (1 : ℕ) ⋙ ofGammaSpace A)
  rw [SegalGamma.smashRight_obj_one]
  rfl

end Published3.Links
