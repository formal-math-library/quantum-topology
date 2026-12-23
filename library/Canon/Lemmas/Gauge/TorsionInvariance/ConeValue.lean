/-
The torsion of two local systems that a map of complexes compares.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.Value
import Canon.Lemmas.Torsion.Milnor.Dual

/-!
# The torsion of a local system and the torsion of a comparison

Let a map of complexes compare the cochains of two finite simplicial complexes with coefficients in
local systems and carry the classes of the harmonic cocycles `Z` to those of `Z'`.  The torsions
`Gauge.IsReidemeisterTorsion.value` of the two differ by the torsion of the cone of the comparison.
-/

open Matrix

open SpineCalculus.Torsion (matTorsion coneMat)

namespace Gauge.IsReidemeisterTorsion

/-- **Two local systems that a map of complexes compares.**  Let the matrices `f` commute with the
coboundaries and carry the harmonic cocycles `Z` to cocycles in the classes of `Z'`.  The torsions
differ by the absolute value of the torsion of the cone of the transposed map. -/
theorem value_eq_abs_matTorsion_mul {N N' r r' : ℕ} {k : ℕ → ℕ} {F : Finset (Finset (Fin N))}
    {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
    {Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ} {F' : Finset (Finset (Fin N'))}
    {g' : Finset (Fin N') → Finset (Fin N') → Matrix (Fin r') (Fin r') ℝ}
    {Z' : ∀ q, Matrix (Face F' q × Fin r') (Fin (k q)) ℝ}
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)
    (hZ : ∀ q p, coboundary F g p q * Z q = 0 ∧ (coboundary F g q p)ᵀ * Z q = 0)
    (hdet : ∀ q, (laplacian F g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0)
    (hd' : ∀ q, coboundary F' g' (q + 2) (q + 1) * coboundary F' g' (q + 1) q = 0)
    (hZ' : ∀ q p, coboundary F' g' p q * Z' q = 0 ∧ (coboundary F' g' q p)ᵀ * Z' q = 0)
    (hdet' : ∀ q, (laplacian F' g' q + Z' q * (Z' q)ᵀ).det ≠ 0 ∧ ((Z' q)ᵀ * Z' q).det ≠ 0)
    {f : ∀ q, Matrix (Face F' q × Fin r') (Face F q × Fin r) ℝ}
    (hf : ∀ q, f (q + 1) * coboundary F g (q + 1) q = coboundary F' g' (q + 1) q * f q)
    (hfZ : ∀ q, ∃ u : Matrix (Face F' (q - 1) × Fin r') (Fin (k q)) ℝ,
      f q * Z q = Z' q + coboundary F' g' q (q - 1) * u) :
    value F' g' Z' = |matTorsion (coneMat (fun q => (coboundary F g (q + 1) q)ᵀ)
      (fun q => (coboundary F' g' (q + 1) q)ᵀ) fun q => (f q)ᵀ)| * value F g Z :=
  Torsion.prod_raySingerFactor_eq_mul coboundary_zero_zero (coboundary_mul_coboundary_pred hd)
    (fun q => (hZ q _).1) (fun q => (hZ q _).2) (fun q => (hdet q).1) (fun q => (hdet q).2)
    coboundary_zero_zero (coboundary_mul_coboundary_pred hd') (fun q => (hZ' q _).1)
    (fun q => (hZ' q _).2) (fun q => (hdet' q).1) (fun q => (hdet' q).2) hf hfZ
    (fun _ hi => have := isEmpty_face_of_le F hi; inferInstance)
    fun _ hi => have := isEmpty_face_of_le F' hi; inferInstance

end Gauge.IsReidemeisterTorsion
