import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Final.Comparison
import Canon.Soergel.Singular.Hochschild.EulerSeries

/-!
# The Euler characteristic of the closure of a coloured braid

Webster and Williamson define the Euler characteristic of a coloured link from the second page of
the chromatographic spectral sequence of the sheaf of a diagram.  For the closure of a coloured braid
this is the Euler characteristic of the coloured triply graded homology of the braid.

## Main results

* `Soergel.Singular.isColouredEulerSeries_iff_isEulerSeries`
-/

open WebsterWilliamson

namespace Soergel.Singular

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {r : SquareRoot E k} {χ : LaurentSeries (LaurentPolynomial ℤ)}

/-- **The Euler characteristic of a coloured closure** in the sense of Webster and Williamson, from
the second page of the chromatographic spectral sequence of the sheaf of the diagram, is that of the
coloured homology of the braid. -/
theorem isColouredEulerSeries_iff_isEulerSeries (h : endColours w μ = μ)
    {W : Adic.PureFiltration (Adic.diagramSheaf F (colouredClosure w h) r)} (hW : W.IsPerverse) :
    IsColouredEulerSeries (AlgebraicClosure ℚ_[ℓ]) μ w h χ ↔ W.IsEulerSeries χ := by
  have he (j a l : ℤ) := ((FurtherNotions.WebsterWilliamson.exists_isPerverse_page_colouredClosure
    w h r).2 W hW j a l).some
  let e : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.prodComm ℤ ℤ).trans ((Equiv.neg ℤ).prodCongr (.refl ℤ))
  symm
  refine and_congr ⟨fun hf i j l ↦ ?_, fun hf j a l ↦ ?_⟩ (and_left_comm.trans (and_congr ?_
    (and_congr ?_ (forall_congr' fun j ↦ Eq.congr_right ?_))))
  · have he := he (j - l) (-l) (-i)
    rw [neg_neg, neg_neg, sub_neg_eq_add, sub_add_cancel] at he
    exact .equiv he
  · have := hf (-l) (j - a) (-a)
    exact .equiv (he j a l).symm
  · refine exists_congr fun j₀ ↦ forall₂_congr fun j _ ↦ ⟨fun hs i a ↦ ?_, fun hs a l ↦
      (he j a l).toEquiv.subsingleton_congr.2 (hs _ _)⟩
    simpa using (he j a (-i)).toEquiv.subsingleton_congr.1 (hs _ _)
  · exact forall_congr' fun j ↦ (e.subtypeEquiv fun p ↦
      (he j p.1 p.2).toEquiv.nontrivial_congr).set_finite_iff
  · refine (finsum_congr fun p ↦ ?_).trans (finsum_comp_equiv e)
    rw [(he j p.1 p.2).finrank_eq, ← Int.negOnePow_neg]
    rfl

end Soergel.Singular
