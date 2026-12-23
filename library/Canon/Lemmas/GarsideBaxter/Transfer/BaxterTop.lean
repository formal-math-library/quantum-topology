/-
The series of the transfer matrices at the highest vector are Baxter's series.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterIdentify
import Canon.Lemmas.GarsideBaxter.Transfer.FundamentalScalars
import Canon.Lemmas.GarsideBaxter.Transfer.NodeSystemOfPair
import Canon.Lemmas.GarsideBaxter.Transfer.PrefundamentalScalars
import Canon.Lemmas.GarsideBaxter.Transfer.RMatrixFamily
import Canon.Lemmas.GarsideBaxter.Transfer.TopRatio
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Module

/-!
# The series at the highest vector are Baxter's

On the tensor of a top vector of `L^+_{i,a}` and the highest vector of a simple module with
highest monomial `top` the modes of the R-matrix act by the series `f_i(a z)` of `top`, and on
that with the top vector of the fundamental module of `Y_{l,b}` by `f_l(z b q_l⁻¹) / f_l(z b q_l)`.
Baxter's relation at the two top weights of the fundamental modules and the component equation of
the currents `x^-_{l,r}` determine the series.

## Main statements

* `GarsideBaxter.Transfer.prefundamentalScalars_eq`.
* `GarsideBaxter.Transfer.thetaMode_prefundamental_top`.
* `GarsideBaxter.Transfer.thetaMode_fundamental_top`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hgcd : Finset.univ.gcd C.d = 1)
  (hq : ¬ IsOfFinOrder q)
  {h : ℂ} (hh : Complex.exp h = q) {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
  {W : TypeOneModule C q} [IsSimpleModule (QuantumAffine C q) W]
  {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ} (hW : IsHighestMonomial C q W ω top)
  {w : W} (hw0 : w ≠ 0) (hw : w ∈ QuantumAffine.weightSpace C q W ω)

include hq in
/-- Fundamental modules exist. -/
theorem exists_fundamental (hC : C.IsFiniteType) (l : I) (b : ℂˣ) :
    ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V l 1 b := by
  obtain ⟨V, _, _, _, _, hV⟩ := QuantumGroup.QuantumAffine.exists_isKirillovReshetikhin (q := q) hC
    (fun n hn h1 => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h1⟩)) l 1 b
  have := hV.1
  exact ⟨⟨V, hV.2.1⟩, hV⟩

include hC hind hgcd hq hh hΘ hW hw0 hw

/-- **The series of the `L^+_{i,1}` at the highest vector are Baxter's series.** -/
theorem prefundamentalScalars_eq {g : I → PowerSeries ℂ}
    (hg : ∀ i, PowerSeries.constantCoeff (g i) = 1)
    (hgT : ∀ (i : I) (a : ℂˣ) (L : ModuleCat.{0} (borel C q)),
        QuantumAffine.Borel.IsSimpleOfLWeight C q L
          (QuantumAffine.Borel.prefundamentalLWeight i a 1) →
        ∀ m, twistedTrace C q Θ h L W m 0 w =
              ((a : ℂ) ^ m * PowerSeries.coeff m (g i)) • w ∧
          twistedTrace C q Θ h L W m (-C.toWeight (Pi.single i 1)) w =
            (((q ^ ((C.d i : ℤ) * ω i) : ℂˣ) : ℂ) *
              ((a : ℂ) ^ m * PowerSeries.coeff m (g i))) • w ∧
          ∀ k ≠ i, twistedTrace C q Θ h L W m (-C.toWeight (Pi.single k 1)) w = 0) :
    g = baxterSeries C q top := by
  have hline := weightSpace_highest_eq_span hC hind hq hW hw0 hw
  choose L hL _ using fun i a => Prefundamental.exists_prefundamental hC hind hq i a 1
  have hdet := (isNodeSystem_of_isNodeZeroPair hC hind hq (rMatrix_nodePair hΘ)).detectsLowering hq
  refine eq_baxterSeries_of_reflect hC hind hgcd hq hW.2.2.2 hg 1 fun l => ?_
  obtain ⟨V, hV⟩ := exists_fundamental hq hC l (qPow C q l)⁻¹
  obtain ⟨K, P, N, -, hP, hN, hPK, -, hPN, hφ, hrel⟩ :=
    exists_modeRecurrence hC hind hq hW hw0 hw l
  obtain ⟨F, D, hF0, -, hF, hD, heq⟩ := exists_fundamentalScalars (Θ := Θ) hC hind hq hh hΘ hV hW
    hw0 hline hP hN hPN hφ (by simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)] using hrel)
  have hr := (top_ratio hC hind hq hdet hΘ hh L hL hw0 hline hg
    (fun j => ((q ^ ((C.d j : ℤ) * ω j) : ℂˣ) : ℂ))
    (fun j c m => (hgT j c _ (hL j c) m).1) (fun j c m => (hgT j c _ (hL j c) m).2.1)
    (fun j c m k hk => (hgT j c _ (hL j c) m).2.2 k hk) hV hF hD).2
  rw [inv_mul_cancel] at heq hr
  refine ⟨K, P, N, F, D, hP, hN, hPK, hPN, hF0, heq, ?_⟩
  rw [hr, mul_comm (PowerSeries.C _) F, qPow, zpow_mul, zpow_natCast]

/-- **The eigenvalue of the modes at the top of `L^+_{i,a} ⊗ W`** is Baxter's series. -/
theorem thetaMode_prefundamental_top {L : ModuleCat.{0} (borel C q)} {i : I} {a : ℂˣ}
    (hL : QuantumAffine.Borel.IsSimpleOfLWeight C q L
      (QuantumAffine.Borel.prefundamentalLWeight i a 1))
    {v : L} (hv : v ∈ QuantumAffine.Borel.weightSpace C q L 1) (m : ℕ) :
    thetaMode L W Θ m (v ⊗ₜ w) =
      ((a : ℂ) ^ m * PowerSeries.coeff m (baxterSeries C q top i)) • (v ⊗ₜ w) := by
  obtain ⟨g, -, hθ, hT⟩ := exists_prefundamentalScalar hC hind hq hh hΘ hW hw0 hw hL
  obtain ⟨G, hG0, hG⟩ := exists_prefundamentalScalars hC hind hq hh hΘ hW hw0 hw
  have h1 := ((hT m).1).symm.trans (hG i a L hL m).1
  rw [prefundamentalScalars_eq hC hind hgcd hq hh hΘ hW hw0 hw hG0 hG] at h1
  rw [hθ v hv m, smul_left_injective ℂ hw0 h1]

/-- **The eigenvalue of the modes at the top of a fundamental module and `W`.** -/
theorem thetaMode_fundamental_top {V : TypeOneModule C q} {l : I} {b : ℂˣ}
    (hV : IsKirillovReshetikhin C q V l 1 b) {u : V}
    (hu : u ∈ QuantumAffine.weightSpace C q V (Pi.single l 1)) (m : ℕ) :
    thetaMode (Borel.restrict C q V) W Θ m (Baxter.toRestrict V u ⊗ₜ w) =
      PowerSeries.coeff m (monomialRatio C q (baxterSeries C q top)
        (constantCoeff_baxterSeries C q top) (Finsupp.single (l, b) 1) : PowerSeries ℂ) •
          (Baxter.toRestrict V u ⊗ₜ w) := by
  have hline := weightSpace_highest_eq_span hC hind hq hW hw0 hw
  choose L hL _ using fun i a => Prefundamental.exists_prefundamental hC hind hq i a 1
  have hdet := (isNodeSystem_of_isNodeZeroPair hC hind hq (rMatrix_nodePair hΘ)).detectsLowering hq
  obtain ⟨K, P, N, -, hP, hN, -, -, hPN, hφ, hrel⟩ :=
    exists_modeRecurrence hC hind hq hW hw0 hw l
  obtain ⟨F, D, -, hθ, hF, hD, -⟩ := exists_fundamentalScalars (Θ := Θ) hC hind hq hh hΘ hV hW
    hw0 hline hP hN hPN hφ (by simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℤ)] using hrel)
  obtain ⟨g, hg, hgT⟩ := exists_prefundamentalScalars hC hind hq hh hΘ hW hw0 hw
  obtain rfl := prefundamentalScalars_eq hC hind hgcd hq hh hΘ hW hw0 hw hg hgT
  have hr := (top_ratio hC hind hq hdet hΘ hh L hL hw0 hline hg
    (fun j => ((q ^ ((C.d j : ℤ) * ω j) : ℂˣ) : ℂ))
    (fun j c m => (hgT j c _ (hL j c) m).1) (fun j c m => (hgT j c _ (hL j c) m).2.1)
    (fun j c m k hk => (hgT j c _ (hL j c) m).2.2 k hk) hV hF hD).1
  rw [hθ u hu m, hr, PowerSeries.coeff_C_mul, ← mul_assoc, ← Complex.exp_add, neg_mul,
    add_neg_cancel, Complex.exp_zero, one_mul]

end GarsideBaxter.Transfer
