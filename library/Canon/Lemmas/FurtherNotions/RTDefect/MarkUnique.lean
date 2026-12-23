/-
The lines and walls at the punctures of decorated spheres.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.PunctureUnique

/-!
# The tangent vectors decide the lines and walls at the punctures

A decorated sphere with punctures and their tangent vectors leaves no choice for the lines and walls
at the punctures and for the signs of the walls.

## Main results

* `FurtherNotions.RTDefect.strand_eq_of_isPuncture`: the strand at a puncture.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe v

namespace FurtherNotions.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- A puncture remains one if every point of the walls is chosen. -/
theorem isPuncture_univ {R : Finset ι} {S : StratifiedComplex (HigherLabel P E) 1}
    {τ : Set (ℕ × ℤˣ)} {p v : ℕ} {X : StrandLabel P E R} {ε : ℤˣ} {ends : List ℕ}
    (h : IsPuncture S τ p X v ε ends) : IsPuncture S Set.univ p X v ε ends where
  label_point := match X, h.label_point with
    | .inl _, h => h
    | .inr _, h => ⟨h.1, trivial⟩
  exists_region := h.exists_region
  isAround := h.isAround
  label_ends := h.label_ends

/-- The sphere, a puncture on it and its tangent vector determine the strand and the order of the
walls. -/
theorem strand_eq_of_isPuncture (d : SphereDrawing P E) (b : Bool) (i : Fin (d.marks b).length)
    {τ : Set (ℕ × ℤˣ)} {X : StrandLabel P E d.regions} {ends : List ℕ}
    (h : IsPuncture d.sphere τ (d.marks b)[i] X (d.tangent b i) (if b then 1 else -1) ends) :
    d.strand b i = X ∧ d.around b i = ends := by
  obtain ⟨T, hT, hT'⟩ := d.mem_defectSpheres
  exact eq_of_isPuncture (isModelledAt_of_isDefectSphere hT hT')
    (isPuncture_univ (d.isPuncture b i)) (isPuncture_univ h)

end FurtherNotions.RTDefect

end
