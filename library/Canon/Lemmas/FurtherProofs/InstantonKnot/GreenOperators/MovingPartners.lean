/-
Partners of operators over a line, beside which the complex structure moves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovingStructures
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartnerPaths

/-!
# Partners and moving complex structures

Static operators beside their partners become complex linear.  If the complex structure moves, and
if this stays true, then the ratio of coherent signs and complex ones does not change.

## Main result

* `FurtherProofs.InstantonKnot.IsPathRatio.of_arePartnerPaths`: **moving complex structures.**
-/

open FurtherProofs.PropertyP
open AffineMap (lineMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}
  {J C : unitInterval → WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {p p' : unitInterval → H →L[ℝ] H} {q q' : unitInterval → H' →L[ℝ] H'}

private theorem continuous_besidePath_prod (hJ : Continuous J) (hC : Continuous C)
    (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x : unitInterval × unitInterval => besidePath (J x.1) (C x.1) p q x.2 := by
  have h1 (a : unitInterval → ℝ) (ha : Continuous a) :
      Continuous fun x : unitInterval × unitInterval =>
        Set.projIcc (0 : ℝ) 1 zero_le_one (a x.2) :=
    continuous_projIcc.comp (ha.comp continuous_snd)
  have h2 := h1 (fun z => 2 * z) (by fun_prop)
  have h3 := continuous_termSum (hp.comp h2) (hq.comp h2)
  have h4 := hJ.comp (continuous_fst (X := unitInterval) (Y := unitInterval))
  have h5 := hC.comp (continuous_fst (X := unitInterval) (Y := unitInterval))
  exact h3.lineMap ((h4.clm_comp (h3.clm_comp h4)).add (h4.clm_comp h5)).neg
    ((continuous_subtype_val.comp (h1 (fun z => 2 * z - 1) (by fun_prop))).div_const 2)

variable [CompleteSpace H] [CompleteSpace H']

/-- **The ratio of coherent signs and complex ones** for two pairs of partners does not change if
the complex structure moves. -/
theorem IsPathRatio.of_arePartnerPaths {σ : ℝ} (hσ : σ * σ = 1) (hR : IsGreen R) (hR' : IsGreen R')
    (hJ : Continuous J) (hC : Continuous C)
    (hJC : ∀ θ, IsComplexFor (greenSum R R') (J θ) (C θ))
    (hp : ∀ θ, ArePartnerPaths R R' (J θ) (C θ) p q)
    (hp' : ∀ θ, ArePartnerPaths R R' (J θ) (C θ) p' q')
    {τ : BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))} {c : ℤ}
    (h : IsPathRatio σ (greenSum R R') (J 0) (C 0) (besidePath (J 0) (C 0) p q)
      (besidePath (J 0) (C 0) p' q') τ c) :
    IsPathRatio σ (greenSum R R') (J 1) (C 1) (besidePath (J 1) (C 1) p q)
      (besidePath (J 1) (C 1) p' q') τ c := by
  have h1 {p : unitInterval → H →L[ℝ] H} {q : unitInterval → H' →L[ℝ] H'} (θ : unitInterval) :
      conjugateTerm (J θ) (C θ) (besidePath (J θ) (C θ) p q 1) = besidePath (J θ) (C θ) p q 1 := by
    rw [besidePath_one]
    exact (hJC θ).conjugateTerm_linearTerm _
  exact IsPathRatio.of_continuous hσ hJ hC
    (continuous_besidePath_prod hJ hC (hp 0).continuous_fst (hp 0).continuous_snd)
    (continuous_besidePath_prod hJ hC (hp' 0).continuous_fst (hp' 0).continuous_snd) h1 h1
    (hR.sum hR') hJC (fun θ => by simp only [besidePath_zero])
    (fun θ => by simp only [besidePath_zero])
    (fun x => (hp x.1).isInvertible (hJC x.1) x.2) (fun x => (hp' x.1).isInvertible (hJC x.1) x.2) h

end FurtherProofs.InstantonKnot
