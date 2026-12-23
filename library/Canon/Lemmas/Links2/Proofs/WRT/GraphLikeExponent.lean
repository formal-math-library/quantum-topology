/-
The exponent of a coloured comb and the official graph-like elements.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.TreeColourings

/-!
# The exponent of a graph-like element

The proofs rescale the vector of a coloured comb of lollipops by a power of `h = 1 - A²`, whose
exponent `Canon.BHMVPlanar.LollipopPath.exponent` is read off the colours of the loops and of their
sticks.  It is the power of `h` in the official graph-like elements `WRT.IsGraphLikeElement`.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Lollipop

open WRT
open Canon.BHMVPlanar (LollipopPath)

/-- Scalars leave a product of a list. -/
private theorem prod_map_smul {ι R M : Type*} [CommSemiring R] [Semiring M] [Algebra R M]
    (c : ι → R) (u : ι → M) : ∀ l : List ι,
      (l.map fun i => c i • u i).prod = (l.map c).prod • (l.map u).prod
  | [] => by simp
  | i :: l => by simp [prod_map_smul c u l, smul_smul, mul_comm]

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g k m : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- **The exponent is that of the official graph-like element.**  Let `σ` be a colouring of the
lollipop tree `G`, and `x` a coloured comb of the proofs with the same loops and sticks, in any
order.  With `h = 1 - A²`, `z i` the loop `i` coloured `1`, `b i` the colour of the loop `i` less
half that of its stick and `w` the graph with the colour of each loop made half that of its stick,
the graph-like elements of `σ` are the skeins `h ^ (-e) (z₁ + 2) ^ b₁ ⋯ (z_g + 2) ^ b_g w`, where
`e` is the exponent of `x`. -/
theorem isGraphLikeElement_iff_exponent (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ)
    (σ : Fin nE → ℕ) (x : LollipopPath k m g) (π : Fin g ≃ Fin g)
    (ha : ∀ t, (x.1.1 t : ℕ) = σ (loop (π t)))
    (hs : ∀ t, (x.1.2.1 t : ℕ) = stickColour G loop σ (π t))
    (y : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A) :
    IsGraphLikeElement G loop o A σ y ↔ IsLollipopTree G loop ∧
      ∃ (z : Fin g → Skein.SkeinAlgebra o ℂ A) (w : Skein.SkeinAlgebra o ℂ A),
        (∀ i, G.IsColouredSkein o A (Pi.single (loop i) 1) (z i)) ∧
        G.IsColouredSkein o A (halfStickColouring G loop σ) w ∧
        y = ((1 - (A : ℂ) ^ 2) ^ x.exponent)⁻¹ •
          ((List.ofFn fun i => (z i + 2) ^ loopExponent G loop σ i).prod * w) := by
  have he := x.exponent_eq_of_order σ π ha fun t => by
    rw [LollipopPath.sticks, dif_pos t.isLt]
    exact hs t
  refine and_congr_right fun _ => exists₂_congr fun z w => and_congr_right fun _ =>
    and_congr_right fun _ => Eq.congr_right ?_
  simp only [loopExponent, smul_pow, List.ofFn_eq_map, prod_map_smul, smul_mul_assoc, smul_smul]
  rw [lollipopFactor, he, ← Fin.prod_univ_def, Finset.prod_pow_eq_pow_sum, ← pow_add, inv_pow,
    add_comm]

end Published2.Links.Lollipop
