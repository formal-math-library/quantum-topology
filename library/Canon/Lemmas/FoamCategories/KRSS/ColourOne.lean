import Canon.Lemmas.FoamCategories.KRSS.BlockOne
import Canon.Lemmas.FoamCategories.KRSS.ColouredFinite
import Canon.Lemmas.Soergel.Yified.Lefschetz.Symmetry
import Canon.Lemmas.Soergel.Yified.TautologicalInvariance

/-!
# The colour one is a knot invariant

In the colour one the Poincaré polynomial of a knot is that of its reduced homology in the degrees
`(-a, -q, q - t)`. That homology depends only on the knot, so all Poincaré polynomials of one knot
agree in the colour one.

## Main results

* `FoamCat.finsum_colouredMonomial_one`: the sum of a word in the colour one.
* `FoamCat.superpolynomial_one_unique`: the value in the colour one is unique.
-/

noncomputable section

namespace FoamCat

open Soergel KnotsQuivers
open scoped Manifold

/-- In the colour one the graded dimension of a word closing to a knot is that of its reduced
homology, in the degrees `(-a, -q, q - t)`. -/
theorem finsum_colouredMonomial_one {S : (l : ℕ) → BimoduleComplex ℚ l}
    (hS : IsSymmetrizerFamily S) {n : ℕ} (hn : 0 < n) (w : List (Fin (n - 1) × Bool)) {e : ℤ}
    (he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e) :
    (∑ᶠ x : ℤ × ℤ × ℤ,
        Module.finrank ℚ (ReducedBlockHomology (colouredComplex S 1 w) 1 x.1 x.2.1 x.2.2) •
          colouredMonomial n e 1 x.1 x.2.1 x.2.2) =
      ∑ᶠ d : ℤ × ℤ × ℤ, Module.finrank ℚ ↥(reducedPiece ℚ n w ⟨0, hn⟩ d.1 d.2.1 d.2.2) •
        (AQTField.a ^ (-d.1) * AQTField.q ^ (-d.2.1) * AQTField.t ^ (d.2.1 - d.2.2)) := by
  let φ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun x =>
    (2 * x.2.1 - n + e + 1, x.1 + 2 * x.2.1 + n - 1, x.2.1 - x.2.2 + e)
  have hφ : Function.Injective φ := fun x y h => by
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  let g : ℤ × ℤ × ℤ → AQTField := fun d =>
    Module.finrank ℚ ↥(reducedPiece ℚ n w ⟨0, hn⟩ d.1 d.2.1 d.2.2) •
      (AQTField.a ^ (-d.1) * AQTField.q ^ (-d.2.1) * AQTField.t ^ (d.2.1 - d.2.2))
  have hpoint : ∀ x : ℤ × ℤ × ℤ,
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex S 1 w) 1 x.1 x.2.1 x.2.2) •
        colouredMonomial n e 1 x.1 x.2.1 x.2.2 = g (φ x) := fun x => by
    obtain ⟨E⟩ := nonempty_colouredOne_equiv_reducedPiece hS hn w he (a := (φ x).1)
      (q := (φ x).2.1) (t := (φ x).2.2) (a' := x.1) (j := x.2.1) (b := x.2.2) rfl rfl rfl
    have e1 : ((1 : ℕ) : ℤ) * (n - 1) - (1 : ℕ) * e - 2 * x.2.1 = -(φ x).1 := by
      simp only [φ]; push_cast; ring
    have e2 : -(x.1 + 2 * x.2.1 + (1 : ℕ) * (n - 1) + (1 : ℕ) * (((1 : ℕ) : ℤ) - 1) * (e + 1)) =
        -(φ x).2.1 := by
      simp only [φ]; push_cast; ring
    have e3 : x.1 + x.2.1 + x.2.2 + (1 : ℕ) * ((n : ℤ) - 1 - e) = (φ x).2.1 - (φ x).2.2 := by
      simp only [φ]; push_cast; ring
    simp only [g, colouredMonomial]
    rw [E.finrank_eq, e1, e2, e3]
  have hsupp : Function.support g ⊆ Set.range φ := fun d hd => by
    by_contra hnot
    refine hd ?_
    have hb : reducedPiece ℚ n w ⟨0, hn⟩ d.1 d.2.1 d.2.2 = ⊥ :=
      reducedPiece_eq_bot_of_parity ⟨0, hn⟩ he fun j hj => hnot ⟨(d.2.1 - 2 * j - n + 1, j,
        j + e - d.2.2), by simp only [φ]; exact Prod.ext hj (Prod.ext (by simp; ring)
          (by simp; ring))⟩
    simp only [g]
    rw [hb, finrank_bot, zero_smul]
  calc _ = ∑ᶠ x, g (φ x) := finsum_congr hpoint
    _ = ∑ᶠ d ∈ Set.range φ, g d := (finsum_mem_range hφ).symm
    _ = ∑ᶠ d, g d := by
      conv_rhs => rw [← finsum_mem_univ]
      exact finsum_mem_inter_support_eq' g _ _ fun d hd => iff_of_true (hsupp hd) (Set.mem_univ d)

/-- All Poincaré polynomials of a knot agree in the colour one. -/
theorem superpolynomial_one_unique {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {P P' : ℕ → AQTField} (h : IsReducedSymmetricSuperpolynomial L P)
    (h' : IsReducedSymmetricSuperpolynomial L P') : P 1 = P' 1 := by
  obtain ⟨⟨S, hS⟩, n, w, hL, hw⟩ := h.2
  obtain ⟨-, n', w', hL', hw'⟩ := h'.2
  obtain ⟨-, -, e⟩ := hw 1 le_rfl S hS
  obtain ⟨-, -, e'⟩ := hw' 1 le_rfl S hS
  have hpos : ∀ {m : ℕ} {β : Braid.BraidGroup m}, Braid.IsClosure β L → 0 < m := fun hc => by
    obtain ⟨-, -, -, ⟨f, -⟩, -⟩ := hc
    exact (f 0).pos
  obtain ⟨E, -, hE⟩ := exists_reducedPieceEquiv_of_tautologicalRel ℚ _ _
    (tautologicalRel_of_isClosure ℚ hL hL') ⟨0, hpos hL⟩
    (fun i => Braid.strandPerm_eq_toPerm_inv w ▸ hL.sameCycle_strandPerm _ i) ⟨0, hpos hL'⟩
    (fun i => Braid.strandPerm_eq_toPerm_inv w' ▸ hL'.sameCycle_strandPerm _ i)
  rw [e, e', finsum_colouredMonomial_one hS (hpos hL) w rfl,
    finsum_colouredMonomial_one hS (hpos hL') w' rfl]
  refine finsum_congr fun d => ?_
  rw [← hE d.1 d.2.1 d.2.2, (E.submoduleMap _).finrank_eq]

end FoamCat
