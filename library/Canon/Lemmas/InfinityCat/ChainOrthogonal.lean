import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Coconnective objects of chains

Two edges of a chain `Δ[n]` with the same ends are equal, so all objects of a chain are right
orthogonal to every class of objects.  A functor out of a chain or into it is thus left t-exact.

## Main results

* `InfinityCat.edge_stdSimplex_ext`: edges of a chain are determined by their ends.
* `InfinityCat.mem_rightOrthogonal_stdSimplex`: all objects of a chain are right orthogonal.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {n : ℕ}

/-- Edges of a chain are determined by their ends. -/
theorem edge_stdSimplex_ext {a b : (Δ[n] : SSet.{u}) _⦋0⦌} (e e' : Edge a b) : e = e' := by
  refine Edge.ext (stdSimplex.objEquiv.injective ?_)
  ext i
  fin_cases i
  · exact congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ => ((stdSimplex.objEquiv s).toOrderHom 0 : ℕ))
      (e.src_eq.trans e'.src_eq.symm)
  · exact congrArg (fun s : (Δ[n] : SSet.{u}) _⦋0⦌ => ((stdSimplex.objEquiv s).toOrderHom 0 : ℕ))
      (e.tgt_eq.trans e'.tgt_eq.symm)

/-- All objects of a chain are right orthogonal to every class of objects. -/
theorem mem_rightOrthogonal_stdSimplex (P : Set ((Δ[n] : SSet.{u}) _⦋0⦌))
    (y : (Δ[n] : SSet.{u}) _⦋0⦌) : y ∈ rightOrthogonal (Δ[n] : SSet.{u}) P := fun x _ y' _ =>
  ⟨fun f g => by
    have := ChainColimit.quasicategory_stdSimplex.{u} n
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    rw [edge_stdSimplex_ext e e']⟩

end InfinityCat
