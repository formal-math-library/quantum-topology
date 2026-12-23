/-
Equivalences of symmetric monoidal n-fold Segal spaces are detected at `⟨1⟩`.
-/
import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.PiWeakEquivalence

/-!
# Equivalences of symmetric monoidal n-fold Segal spaces

The value at `⟨m⟩` of a symmetric monoidal n-fold Segal space is the `m`-fold product of its value
at `⟨1⟩`. So a symmetric monoidal functor is an equivalence at every `⟨m⟩` as soon as the functor
underlying it is one.

## Main statements

* `HigherCat.isWeakEquivalence_app_of_one`: a map of functors from `Γ` whose Segal maps are
  levelwise weak equivalences is a levelwise weak equivalence at every `⟨m⟩` when it is one at
  `⟨1⟩`.
-/

universe u

open CategoryTheory Limits

namespace HigherCat

variable {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A map of functors from `Γ` to n-uple simplicial spaces whose Segal maps are levelwise weak
equivalences is a weak homotopy equivalence in every level at every `⟨m⟩` when it is one in every
level at `⟨1⟩`, the levels there being Kan complexes. -/
theorem isWeakEquivalence_app_of_one (f : A ⟶ B)
    (kA : ∀ k, SSet.KanComplex ((A.obj (1 : ℕ)).obj k))
    (kB : ∀ k, SSet.KanComplex ((B.obj (1 : ℕ)).obj k))
    (hA : ∀ (m : ℕ) k, IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦ (A.map (SegalGamma.segalMorphism m β)).app k))
    (hB : ∀ (m : ℕ) k, IsWeakEquivalence
      (Pi.lift fun β : Fin m ↦ (B.map (SegalGamma.segalMorphism m β)).app k))
    (h : ∀ k, IsWeakEquivalence ((f.app (1 : ℕ)).app k)) (m : SegalGamma)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((f.app m).app k) := by
  obtain ⟨m, rfl⟩ : ∃ l : ℕ, (show SegalGamma from l) = m := ⟨m, rfl⟩
  have hp := isWeakEquivalence_pi_map (f := fun _ : Fin m ↦ (f.app (1 : ℕ)).app k) fun _ ↦ h k
  refine IsWeakEquivalence.of_comp_right (hB m k) ?_
  have e : (f.app (m : ℕ)).app k ≫
      (Pi.lift fun β : Fin m ↦ (B.map (SegalGamma.segalMorphism m β)).app k) =
      (Pi.lift fun β : Fin m ↦ (A.map (SegalGamma.segalMorphism m β)).app k) ≫
        Limits.Pi.map fun _ : Fin m ↦ (f.app (1 : ℕ)).app k := by
    ext β : 1
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, limit.lift_π, ← Category.assoc,
      limit.lift_π]
    exact congrArg (fun t ↦ t.app k) (f.naturality (SegalGamma.segalMorphism m β)).symm
  rw [e]
  exact (hA m k).comp hp

end HigherCat
