import Canon.Lemmas.FusionMat.BraidedRealization
import Canon.Lemmas.Links3.Proofs.Category.StandardBases
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Braiding
import Canon.Published3.FusionCategory.BraidedCategory

/-!
# The braided category of 6j-symbols

Scalars that solve the hexagon equations for a system of 6j-symbols give a braiding of its category.
Officially they are R-symbols of the system of F-symbols with the same numbers, and give a braiding
of the official category. The two braided categories are equivalent.

## Main results

* `Published3.Links.SixjBraiding.exists_braiding`: the scalars are official R-symbols.
* `Published3.Links.SixjBraiding.exists_braided_equivalence`: the braided categories.
-/

universe v u

open CategoryTheory MonoidalCategory Limits Canon.FusionSymbols

namespace Published3.Links.SixjBraiding

open FusionSymbolSystem FusionMatrices

variable {k : Type v} [Field k] {L : Type u} [Fintype L] [DecidableEq L]
  {S : Canon.FusionSymbols k L} (hc : ∀ x y, S.fusion x y = S.fusion y x) {R : L → L → L → kˣ}
  (hR : S.Hexagon R) (hR' : S.Hexagon fun x y z => (R y x z)⁻¹)

omit [Fintype L] in
/-- The exchange multiplies the inclusion of a summand by the given scalar. -/
theorem standardIncl_braidIso (x y z : L) :
    Canon.FusionBases.standardIncl S x y z ≫ (braidIso hc R (.single x) (.single y)).hom =
      (R x y z : k) • Canon.FusionBases.standardIncl S y x z := by
  classical
  ext s b
  rw [matrix_comp_braid, Canon.GradedVect.matrix_smul, Matrix.smul_apply]
  simp only [Canon.FusionBases.standardIncl, Canon.GradedVect.matrix_homMk]
  by_cases h : b.2.1 = z
  · subst h
    simp [swapIndex]
  · simp [swapIndex, h]

/-- The R-symbols of the standard bases are the given scalars. -/
theorem rSymbol_bases (x y z : L) :
    letI := braidedCategory hc R hR hR'
    (bases S).toRealization.rSymbol x y z = if z ∈ S.fusion x y then (R x y z : k) else 0 := by
  let _ := braidedCategory hc R hR hR'
  have h : (bases S).v x y z ≫ (β_ ((bases S).X x) ((bases S).X y)).hom =
      (R x y z : k) • (bases S).v y x z := standardIncl_braidIso hc x y z
  rw [FSymbol.Realization.rSymbol, ← Category.assoc, h, Linear.smul_comp,
    FSymbol.Realization.coeff_smul]
  split_ifs with hz
  · rw [(bases S).v_w y x z (hc x y ▸ hz), FSymbol.Realization.coeff_id, mul_one]
  · rw [(bases S).v_eq_zero y x z (hc x y ▸ hz), zero_comp, FSymbol.Realization.coeff_zero,
      mul_zero]

include hc hR hR' in
/-- **R-symbols.**  Scalars that solve both hexagon equations are the R-symbols of a braiding of the
official system of F-symbols. -/
theorem exists_braiding (hS : HasAntiparticles S) : ∃ β : (toSystem S hS).Braiding,
    ∀ x y z, z ∈ S.fusion x y → β.R x y z = R x y z := by
  let _ := braidedCategory hc R hR hR'
  let B := (bases S).toRealization
  have hF : B.fSymbol = (toSystem S hS).F := fSymbol_bases S
  refine ⟨⟨B.rSymbol, B.rSymbolInv, fun a b c (h : c ∈ S.fusion a b) => ?_, fun a b c h => ?_,
    fun a b c h => ?_, fun a b c h => B.rSymbol_mul_rSymbolInv h, ?_, ?_⟩, fun x y z hz =>
      (rSymbol_bases hc hR hR' x y z).trans (if_pos hz)⟩
  · rw [hc] at h
    exact h
  · by_contra h'
    exact h (B.rSymbol_eq_zero h')
  · by_contra h'
    exact h (B.rSymbolInv_eq_zero h')
  · rw [← hF]
    exact B.rSymbol_hexagon
  · rw [← hF]
    exact B.rSymbolInv_hexagon

/-- **The braided categories.**  The braided category of 6j-symbols with given scalars is
equivalent, as a linear braided monoidal category, to the official one of the system of F-symbols
with the same numbers and R-symbols. -/
theorem exists_braided_equivalence (hS : HasAntiparticles S) (β : (toSystem S hS).Braiding)
    (hβ : ∀ x y z, z ∈ S.fusion x y → β.R x y z = R x y z) :
    letI := braidedCategory hc R hR hR'
    letI := β.braidedCategory
    ∃ (Φ : S.Cat ⥤ (toSystem S hS).MatrixCat) (_ : Φ.Braided) (_ : Φ.Additive),
      Φ.Linear k ∧ Φ.IsEquivalence ∧ ∀ x, Nonempty (Φ.obj ((Canon.FusionBases.standard S).obj x) ≅
        (toSystem S hS).standardBases.X x) := by
  let _ := braidedCategory hc R hR hR'
  let _ := β.braidedCategory
  have : HasFiniteBiproducts S.Cat := Abelian.hasFiniteBiproducts
  have hB : (bases S).toRealization.rSymbol =
      (toSystem S hS).standardBases.toRealization.rSymbol := by
    funext x y z
    rw [rSymbol_bases hc hR hR']
    refine Eq.trans ?_ (FusionMat.realization_rSymbol (toSystem S hS).coherent _ _ _ _ x y z).symm
    by_cases hz : z ∈ S.fusion x y
    · exact (if_pos hz).trans ((hβ x y z hz).symm.trans (if_pos hz).symm)
    · exact (if_neg hz).trans (if_neg hz).symm
  exact FSymbol.exists_braided_equivalence (bases S).toRealization
    (toSystem S hS).standardBases.toRealization
    ((fSymbol_bases S).trans (FusionMat.realization_fSymbol (toSystem S hS).coherent).symm) hB
    (bases S).isUnital (toSystem S hS).standardBases.isUnital (generates_bases S)
    (FusionMat.realization_generates _)

end Published3.Links.SixjBraiding
