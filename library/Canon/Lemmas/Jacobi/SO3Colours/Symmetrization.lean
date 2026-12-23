/-
The weight of a symmetrised open diagram in the coordinates of its colours.
-/
import Canon.Lemmas.Jacobi.SO3Colours.Basic
import Canon.Lemmas.Jacobi.SO3Gaussian
import Canon.Lemmas.Jacobi.TensorColours.Symmetrization

/-!
# The weight system with a representation at every strand on symmetrised open diagrams

The weight of a symmetrised open diagram is a linear functional of the polynomial of the open
diagram: the functional carries a monomial to the product over the colours of the averaged traces
of the products of the matrices of its coordinates.  This is the case of the alternating tensor of
the statement for a structure tensor.

## Main results

* `Jacobi.colouredWeight_symmetrization`, `Jacobi.colouredWeight_symmetrizationEquiv`
-/

noncomputable section

namespace Jacobi

open Finset MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {m : ℕ} {d : Colour m → ℕ}
  {X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K} (hX : IsSpinFamily X)

/-- The weight of an open diagram symmetrised along all its colours is the value at its
polynomial of the linear functional that carries a monomial to the product over the colours of
the averaged traces of the products of the matrices of its coordinates. -/
theorem colouredWeight_symmetrization (Φ : MvPolynomial (Colour m × Fin 3) K →ₗ[K] K)
    (hΦ : ∀ c : Colour m → List (Fin 3), Φ (∏ s, coordinateProd K m s (c s)) =
      ∏ s, (((c s).length.factorial : K)⁻¹ * ((c s).permutations.map (traceFactor X s)).sum))
    (z : TangleSpace K (colourKinds m)) :
    colouredWeight hX (fun _ => SiteKind.interval) (fun _ => Or.inl rfl)
        (symmetrization K (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
          (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht) z) =
      Φ (so3Polynomial K m z) :=
  tensorWeight_symmetrization (J := fun s => Fin (d s)) (isStructureTensor_epsilon K) hX Φ hΦ z

/-- The same value through the symmetrisation seen as a linear isomorphism. -/
theorem colouredWeight_symmetrizationEquiv (Φ : MvPolynomial (Colour m × Fin 3) K →ₗ[K] K)
    (hΦ : ∀ c : Colour m → List (Fin 3), Φ (∏ s, coordinateProd K m s (c s)) =
      ∏ s, (((c s).length.factorial : K)⁻¹ * ((c s).permutations.map (traceFactor X s)).sum))
    (z : TangleSpace K (colourKinds m)) :
    colouredWeight hX (fun _ => SiteKind.interval) (fun _ => Or.inl rfl)
        (symmetrizationEquiv K (List.finRange m) (colourKinds m) (fun _ => SiteKind.interval)
          (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht) (fun _ h => nomatch h) z) =
      Φ (so3Polynomial K m z) :=
  colouredWeight_symmetrization hX Φ hΦ z

end Jacobi

end
