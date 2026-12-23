/-
Eigenvalues in Baxter form and the substituted q-character.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.CartanFactor
import Canon.Lemmas.GarsideBaxter.Transfer.EigenSeries
import Canon.Lemmas.GarsideBaxter.Transfer.Specialisation
import Canon.Lemmas.QuantumAffine.ScreeningDominant

/-!
# From Baxter's form to the substituted q-character

An eigenvalue of weight `z = ω - ∑ ht_i α_i` in Baxter's form is a sum over the monomials `M` of a
q-character of `u^{wt M} q^{-(wt M, z)}` times ratios of the eigenvalues `θ_j` of the Q-operators.
As `q^{-(ω_i, z)} = q_i^{ht_i} q^{-(ω_i, ω)}`, for `θ_j = Q_j f_j` it is the q-character with
`Y_{i,a}` replaced as the spectral theorem says.

## Main declarations

* `GarsideBaxter.Transfer.exp_weightPairing_single_eq`.
* `GarsideBaxter.Transfer.spectrumSeries_eq_sum`.
* `GarsideBaxter.Transfer.exists_extended_eigenvector`.
-/

open PowerSeries QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- At the weight `ω - ∑ ht_j α_j` the number `q^{-(ω_i, ·)}` is `q_i^{ht_i} q^{-(ω_i, ω)}`. -/
theorem exp_weightPairing_single_eq (hC : C.IsFiniteType) {h : ℂ} (hh : Complex.exp h = q)
    {ω y : I → ℤ} {ht : I → ℕ} (hht : ∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) (i : I) :
    Complex.exp (-h * (weightPairing C (Pi.single i 1) y : ℂ)) =
      ((q : ℂ) ^ C.d i) ^ ht i * Complex.exp (-h * (weightPairing C (Pi.single i 1) ω : ℂ)) := by
  have hy : ω = y + C.toWeight fun j => (ht j : ℤ) := funext fun j => by
    rw [Pi.add_apply, C.toWeight_apply]
    simp only [mul_comm _ (C.cartan j _)]
    rw [← hht]
    ring
  have hroot : weightPairing C (Pi.single i 1) (C.toWeight fun j => (ht j : ℤ)) =
      (((C.d i * ht i : ℕ) : ℤ) : ℚ) := by
    rw [weightPairing_toWeight_right hC]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [hy, weightPairing_add_right, hroot]
  push_cast
  rw [show ((q : ℂ) ^ C.d i) ^ ht i = Complex.exp ((C.d i * ht i : ℕ) * h) by
    rw [Complex.exp_nat_mul, hh, pow_mul], ← Complex.exp_add]
  push_cast
  ring_nf

/-- The exponential of the pairing with the weight of a monomial. -/
theorem exp_weightPairing_monomialWeight (h : ℂ) (y : I → ℤ) (M : I × ℂˣ →₀ ℤ) :
    Complex.exp (-h * (weightPairing C (monomialWeight M) y : ℂ)) =
      M.prod fun x e => Complex.exp (-h * (weightPairing C (Pi.single x.1 1) y : ℂ)) ^ e := by
  set L : (I → ℤ) →+ ℚ := AddMonoidHom.mk' (fun a => weightPairing C a y)
    fun a b => weightPairing_add_left a b y
  induction M using Finsupp.induction_linear with
  | zero => simp [show weightPairing C 0 y = 0 from L.map_zero]
  | add f g hf hg =>
    rw [map_add, weightPairing_add_left, Rat.cast_add, mul_add, Complex.exp_add, hf, hg,
      Finsupp.prod_add_index' (fun _ => zpow_zero _) fun x a b =>
        zpow_add₀ (Complex.exp_ne_zero _) a b]
  | single x n =>
    rw [Finsupp.prod_single_index (zpow_zero _), monomialWeight_single, ← Complex.exp_int_mul,
      show (Pi.single x.1 n : I → ℤ) = n • Pi.single x.1 1 by rw [← Pi.single_smul]; simp,
      show weightPairing C (n • Pi.single x.1 1) y = n • weightPairing C (Pi.single x.1 1) y from
        L.map_zsmul n _]
    rw [zsmul_eq_mul]
    push_cast
    ring_nf

section

variable {F : Type*} [Field F] [Algebra ℂ F]

omit [Algebra ℂ F] in
/-- The value of the weight of a monomial at a point of the torus. -/
theorem prod_zpow_monomialWeight (v : I → Fˣ) (M : I × ℂˣ →₀ ℤ) :
    ((∏ i, v i ^ monomialWeight M i : Fˣ) : F) = M.prod fun x e => (v x.1 : F) ^ e := by
  induction M using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.prod_add_index' (fun _ => zpow_zero _) fun x a b =>
      zpow_add₀ (v x.1).ne_zero a b, ← hf, ← hg, ← Units.val_mul, ← Finset.prod_mul_distrib]
    simp [zpow_add]
  | single x n =>
    rw [Finsupp.prod_single_index (zpow_zero _), monomialWeight_single,
      Finset.prod_eq_single x.1 (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same,
      Units.val_zpow_eq_zpow_val]

/-- **Baxter's form is the substituted q-character.** For `θ_j = Q_j f_j` the sum over the
monomials of `u^{wt M} q^{-(wt M, y)}` times the ratios of the `θ_j` is the spectral expression. -/
theorem spectrumSeries_eq_sum (hC : C.IsFiniteType) {h : ℂ} (hh : Complex.exp h = q) {ω : I → ℤ}
    (top : I × ℂˣ →₀ ℤ) {y : I → ℤ} {ht : I → ℕ}
    (hht : ∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) (v : I → Fˣ)
    {Q : I → Polynomial F} {θ : I → PowerSeries F}
    (hθ : ∀ j, θ j = (Q j : PowerSeries F) * (baxterSeries C q top j).map (algebraMap ℂ F))
    (V : TypeOneModule C q) :
    spectrumSeries C q h ω top ht (fun i => (v i : F)) Q V =
      (qCharacter C q V).coeff.sum fun M c => (c : LaurentSeries F) *
        (HahnSeries.ofPowerSeries ℤ F (PowerSeries.C
            (((∏ i, v i ^ monomialWeight M i : Fˣ) : F) *
              algebraMap ℂ F (Complex.exp (-h * (weightPairing C (monomialWeight M) y : ℂ))))) *
          M.prod fun x e =>
            (HahnSeries.ofPowerSeries ℤ F
                (rescale (algebraMap ℂ F ((x.2 : ℂ) * ((q : ℂ) ^ C.d x.1)⁻¹)) (θ x.1)) /
              HahnSeries.ofPowerSeries ℤ F
                (rescale (algebraMap ℂ F ((x.2 : ℂ) * (q : ℂ) ^ C.d x.1)) (θ x.1))) ^ e) := by
  rw [spectrumSeries]
  refine Finsupp.sum_congr fun M _ => congrArg _ ?_
  simp only [hθ]
  set k := (HahnSeries.ofPowerSeries ℤ F).comp (PowerSeries.C : F →+* PowerSeries F)
  have hk : HahnSeries.ofPowerSeries ℤ F (PowerSeries.C
      (((∏ i, v i ^ monomialWeight M i : Fˣ) : F) *
        algebraMap ℂ F (Complex.exp (-h * (weightPairing C (monomialWeight M) y : ℂ))))) =
      M.prod fun x e => HahnSeries.ofPowerSeries ℤ F (PowerSeries.C
        (algebraMap ℂ F (((q : ℂ) ^ C.d x.1) ^ ht x.1 *
          Complex.exp (-h * (weightPairing C (Pi.single x.1 1) ω : ℂ))) * v x.1)) ^ e := by
    rw [exp_weightPairing_monomialWeight, prod_zpow_monomialWeight, map_finsuppProd,
      ← Finsupp.prod_mul]
    change k _ = M.prod fun x e => k _ ^ e
    rw [map_finsuppProd]
    refine Finsupp.prod_congr fun x _ => ?_
    rw [← exp_weightPairing_single_eq hC hh hht, map_zpow₀, ← mul_zpow, map_zpow₀, mul_comm]
  rw [hk, ← Finsupp.prod_mul]
  exact Finsupp.prod_congr fun x _ => by rw [← mul_zpow, mul_div_assoc]

end

/-- A system of joint eigenvalues extends along a commuting family that commutes with the first. -/
theorem exists_extended_eigenvector {F : Type*} [Field F] [IsAlgClosed F] {X Y n : Type*}
    [Fintype n] [DecidableEq n] {A : X → Matrix n n F} {B : Y → Matrix n n F}
    (hB : ∀ y y', Commute (B y) (B y')) (hAB : ∀ x y, Commute (A x) (B y)) {μ : X → F}
    (hμ : IsEigenSystem A μ) :
    ∃ (w : n → F) (ν : Y → F), w ≠ 0 ∧
      (∀ x, (A x).mulVec w = μ x • w) ∧ ∀ y, (B y).mulVec w = ν y • w := by
  obtain ⟨w₀, hw₀, hμw⟩ := hμ
  obtain ⟨ν, w, hw, hw0, hν⟩ := GarsideBaxter.Borel.exists_common_eigenvector
    (f := fun y => Matrix.toLinAlgEquiv' (B y)) (fun y y' => (hB y y').map _)
    (⨅ x, Module.End.eigenspace (Matrix.toLinAlgEquiv' (A x)) (μ x))
    (fun y u hu => Submodule.mem_iInf _ |>.2 fun x =>
      Module.End.mapsTo_genEigenspace_of_comm ((hAB x y).map Matrix.toLinAlgEquiv') (μ x) 1
        ((Submodule.mem_iInf _).1 hu x))
    ((Submodule.ne_bot_iff _).2
      ⟨w₀, Submodule.mem_iInf _ |>.2 fun x => Module.End.mem_eigenspace_iff.2 (hμw x), hw₀⟩)
  exact ⟨w, ν, hw0, fun x => Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hw x), hν⟩

end GarsideBaxter.Transfer
