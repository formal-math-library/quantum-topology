/-
The eigenvalues of the transfer matrices of the prefundamental modules of category O.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterTop
import Canon.Lemmas.GarsideBaxter.Transfer.Commute
import Canon.Lemmas.GarsideBaxter.Transfer.FactorMonomial
import Canon.Lemmas.GarsideBaxter.Transfer.PrefundamentalPolynomial
import Canon.Lemmas.GarsideBaxter.Transfer.SeriesDescent
import Canon.Lemmas.QuantumAffine.Borel.QuasiRMatrix

/-!
# The positive prefundamental modules of category `O`

The eigenvalues of the transfer matrices of the prefundamental modules `L^+_{i,a}` of category `O`
on a tensor product of simple modules are one series times polynomials.

## Main statements

* `FurtherNotions.exists_polynomial_categoryO`.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace FurtherNotions

-- the instances on `ℂ` that the statements about transfer matrices use
attribute [local instance 2000] NormedCommRing.toNormedRing NormedField.toNormedCommRing

/-- **The transfer matrices of the modules `L^+_{i,a}` of category `O`**: their coefficients
commute, the one of `L^+_{i,a}` is the one of `L^+_{i,1}` at `za`, and the eigenvalues are one
series times polynomials. -/
theorem exists_polynomial_categoryO {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {h : ℂ}
    (hh : Complex.exp h = q) (i : I) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) :
    ∃ f : PowerSeries ℂ, PowerSeries.constantCoeff f = 1 ∧
    ∀ (L : ℂˣ → ModuleCat.{0} (borel C q))
      (_ : ∀ a, QuantumAffine.Borel.IsCategoryO C q (L a) ∧
        QuantumAffine.Borel.IsSimpleOfLWeight C q (L a)
          (QuantumAffine.Borel.prefundamentalLWeight i a 1))
      (hV : ∀ a ω, QuantumAffine.Borel.weightSpace C q (L a) ω ≠ ⊥ → ∃ n : I →₀ ℕ,
        ω = QuantumAffine.Borel.weightCharacter C q fun j =>
          ((-1 : ℤˣ) : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
      (D : ℕ) (b : Module.Basis (Fin D) ℂ W),
      (∀ a m m', Commute (transferSeriesMatrix C q hh (-1) (L a) (hV a) W b m)
        (transferSeriesMatrix C q hh (-1) (L a) (hV a) W b m')) ∧
      (∀ (a : ℂˣ) m, transferSeriesMatrix C q hh (-1) (L a) (hV a) W b m =
        (MvPowerSeries.C ((a : ℂ) ^ m) : MvPowerSeries I ℂ) •
          transferSeriesMatrix C q hh (-1) (L 1) (hV 1) W b m) ∧
      ∀ (a : ℂˣ) (w : Fin D → AlgebraicClosure (FractionRing (MvPowerSeries I ℂ)))
        (μ : ℕ → AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))), w ≠ 0 →
        (∀ m, ((transferSeriesMatrix C q hh (-1) (L a) (hV a) W b m).map
          (algebraMap (MvPowerSeries I ℂ)
            (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))))).mulVec w = μ m • w) →
        ∃ Q : Polynomial (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))),
          PowerSeries.mk μ =
            PowerSeries.rescale
              (algebraMap ℂ (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))) a)
              (f.map (algebraMap ℂ (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ)))) *
                (Q : PowerSeries (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))))) := by
  obtain ⟨e₀, f₀, hΘ⟩ := exists_isRaisingIntertwiner_quasiRMatrix
    (existsUnique_quasiRMatrix hfin hsimple hq).exists
  obtain ⟨top, hm, -⟩ :=
    GarsideBaxter.Transfer.existsUnique_isHighestMonomial hfin hsimple hq hW
  refine ⟨baxterSeries C q top.2 i, GarsideBaxter.Transfer.constantCoeff_baxterSeries C q top.2 i,
    fun L hL hV D b => ?_⟩
  have hser : ∀ a hV' m, transferSeriesMatrix C q hh (-1) (L a) hV' W b m =
      loweringSeries C b (twistedTrace C q (quasiRMatrix C q) h (L a) W m) := fun a _ m => by
    simp [transferSeriesMatrix, transferCoefficient]
  simp only [hser]
  have hscale : ∀ (a : ℂˣ) m, loweringSeries C b (twistedTrace C q (quasiRMatrix C q) h (L a) W m) =
      (MvPowerSeries.C ((a : ℂ) ^ m) : MvPowerSeries I ℂ) •
        loweringSeries C b (twistedTrace C q (quasiRMatrix C q) h (L 1) W m) := fun a m =>
    GarsideBaxter.Transfer.transferSeriesMatrix_of_isGradingTwist
      (GarsideBaxter.Transfer.isGradingTwist_prefundamental hfin hsimple hq i (hL 1).2 (hL a).2)
      hΘ h W b m
  refine ⟨fun a m m' => GarsideBaxter.Transfer.commute_transferSeriesMatrix_prefundamental hfin
      hsimple hq hΘ h (hL a).1 (hL a).2 W b m m', hscale, fun a w μ hw hμ => ?_⟩
  refine GarsideBaxter.Transfer.exists_rescale_polynomial
    (fun m => loweringSeries C b (twistedTrace C q (quasiRMatrix C q) h (L 1) W m))
    (fun m => loweringSeries C b (twistedTrace C q (quasiRMatrix C q) h (L a) W m)) a
    (fun m => hscale a m) (fun ν hν => ?_) hμ
  -- descent to a simple factor, and the polynomial for that factor
  obtain ⟨N, R, hR, D', b', w', hw', hν'⟩ :=
    GarsideBaxter.Transfer.exists_factor_transferSeriesMatrix hq (quasiRMatrix C q) h (L 1) W b hw
      hν
  obtain ⟨β, ω', hS, -⟩ :=
    GarsideBaxter.Transfer.exists_isHighestMonomial_factor hfin hsimple hq hW hm N R hR
  obtain ⟨Q, hQ⟩ :
      ∃ Q : Polynomial (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))),
        PowerSeries.mk ν = (baxterSeries C q (top.2 - aProduct C q β) i).map
          (algebraMap ℂ (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ)))) *
            (Q : PowerSeries (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ)))) := by
    have : IsSimpleModule (QuantumAffine C q) ((W.ofQuotient N).ofSubmodule hq R) := hR
    obtain ⟨v, hv0, -, hv, -⟩ := GarsideBaxter.Transfer.exists_top hfin hsimple hq (hL 1).2
    obtain ⟨w₀, hw₀, hw₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.1
    refine GarsideBaxter.Transfer.exists_polynomial_eigen_prefundamental hfin hsimple hq hΘ h
      (hL 1).2 hv0 hv hS hw₀0 hw₀
      (by rw [GarsideBaxter.Transfer.constantCoeff_baxterSeries]; exact one_ne_zero)
      (fun m => ?_) b' hw' hν'
    simpa using GarsideBaxter.Transfer.thetaMode_prefundamental_top hfin hsimple hcoprime hq hh hΘ
      hS hw₀0 hw₀ (hL 1).2 hv m
  obtain ⟨P, -, -, hP⟩ :=
    GarsideBaxter.Transfer.exists_polynomial_baxterSeries_sub_aProduct hfin hsimple hcoprime hq
      top.2 β i
  exact ⟨P.map (algebraMap ℂ (AlgebraicClosure (FractionRing (MvPowerSeries I ℂ)))) * Q, by
    rw [hQ, hP, map_mul, Polynomial.coe_mul, Polynomial.polynomial_map_coe, mul_assoc]⟩

end FurtherNotions
