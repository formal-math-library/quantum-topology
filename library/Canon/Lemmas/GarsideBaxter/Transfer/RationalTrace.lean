/-
The eigenvalues of transfer matrices of finite-dimensional modules at infinity.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Infinity
import Canon.Lemmas.GarsideBaxter.Transfer.InfinityTrace
import Canon.Lemmas.GarsideBaxter.Transfer.LimitAtInfinity
import Canon.Lemmas.GarsideBaxter.Transfer.Numeric

/-!
# Eigenvalues at infinity

When an extremal pair generates `V ⊗ W` and the modes act on it by the scalar series `F`, on each
weight space `W_z` every eigenvalue of the transfer matrix of `V` is `F` times a rational
function, regular at infinity, whose value there is `∑_y u^y dim V_y q^{(y, z) - 2 (y₀, z₀)}`.

## Main declarations

* `GarsideBaxter.Transfer.infinityValue`.
* `GarsideBaxter.Transfer.hasLimit_eigen`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat Matrix

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The value at infinity on the weight `z` of a normalised transfer matrix, as a Laurent
polynomial in `u`. -/
noncomputable def infinityValue (hq : ¬ IsOfFinOrder q) (h : ℂ) (V : TypeOneModule C q)
    (y₀ z₀ z : I → ℤ) : TorusAlgebra I :=
  ∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
    AddMonoidAlgebra.single y (Complex.exp (-h * (weightPairing C y₀ z₀ : ℂ)) ^ 2 *
      (Complex.exp (h * (weightPairing C y z : ℂ)) *
        finrank ℂ (QuantumAffine.weightSpace C q V y)))

variable {V W : TypeOneModule C q} {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- **Eigenvalues are the series of the pair times rational functions with known values at
infinity.** -/
theorem hasLimit_eigen (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {h : ℂ}
    (hh : Complex.exp h = q) (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {y₀ z₀ : I → ℤ} {v : V} {w : W}
    (hv : QuantumAffine.weightSpace C q V y₀ = ℂ ∙ v)
    (hw : QuantumAffine.weightSpace C q W z₀ = ℂ ∙ w) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hline : ∀ γ : I → ℤ, QuantumAffine.weightSpace C q V (y₀ + C.toWeight γ) ≠ ⊥ →
      QuantumAffine.weightSpace C q W (z₀ - C.toWeight γ) ≠ ⊥ → γ = 0) {s : ℂ}
    (hspan : Submodule.span ℂ (Set.range fun l : List (Option I) =>
      (l.map (nodeAt V W e₀ s)).prod (Baxter.toRestrict V v ⊗ₜ w)) = ⊤)
    {F : PowerSeries ℂ}
    (hF : ∀ m, thetaMode (Borel.restrict C q V) W Θ m (Baxter.toRestrict V v ⊗ₜ w) =
      PowerSeries.coeff m F • (Baxter.toRestrict V v ⊗ₜ w))
    {z : I → ℤ} {n : Type} [Fintype n] [DecidableEq n]
    (bz : Basis n ℂ (QuantumAffine.weightSpace C q W z)) {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (t : I → Ωˣ) {μ : ℕ → Ω} {u : n → Ω} (hu : u ≠ 0)
    (hμ : ∀ m, ((coefficientMatrix Θ h W hq bz V m).map (torusEval t)) *ᵥ u = μ m • u) :
    HasLimit (HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.mk μ) /
        HahnSeries.ofPowerSeries ℤ Ω (F.map (algebraMap ℂ Ω)))
      (torusEval t (infinityValue hq h V y₀ z₀ z)) := by
  classical
  set x : Borel.restrict C q V ⊗[ℂ] W := Baxter.toRestrict V v ⊗ₜ w
  have hx : x ≠ 0 := by
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ (Borel.restrict C q V),
        f (Baxter.toRestrict V v) ≠ 0 := by
      by_contra! hall
      exact hv0 (by simpa using (Module.forall_dual_apply_eq_zero_iff ℂ _).1 hall)
    obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℂ W, g w ≠ 0 := by
      by_contra! hall
      exact hw0 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hall)
    intro h0
    have := congrArg (fun a => TensorProduct.lid ℂ ℂ (TensorProduct.map f g a)) h0
    simp [x, mul_eq_zero, hf, hg] at this
  obtain ⟨f, hf0, hf⟩ := exists_thetaMode_eigen hC hq hΘ hv hw hline
  have hF0 : PowerSeries.coeff 0 F = 1 :=
    (smul_left_injective ℂ hx ((hF 0).symm.trans (hf 0))).trans hf0
  obtain ⟨c, hc0, hc⟩ := exists_reversedMode_eigen hC hq hΘ hv hw hline
  have hκ : pairCartan V W h x = Complex.exp (-h * (weightPairing C y₀ z₀ : ℂ)) • x :=
    pairCartan_tmul hq h (hv ▸ Submodule.mem_span_singleton_self v)
      (hw ▸ Submodule.mem_span_singleton_self w)
  obtain ⟨D, N, hD, hNz, hrel, hlead⟩ := exists_rationalMode hC hq hh hΘ
    (Module.finBasis ℂ (Borel.restrict C q V ⊗[ℂ] W)) hx hspan hF hc0 hc hκ
  set S := (finite_setOf_weightSpace_ne_bot V hq).toFinset
  let Φ : End ℂ (Borel.restrict C q V ⊗[ℂ] W) → (n → Ω) := fun X =>
    (∑ y ∈ S, ((∏ i, t i ^ y i : Ωˣ) : Ω) • (LinearMap.toMatrix bz bz
      (weightBlock W z (partialTrace V W y X * cartanFactor C q h y W))).map (algebraMap ℂ Ω)) *ᵥ u
  have hΦadd : ∀ X Y, Φ (X + Y) = Φ X + Φ Y := fun X Y => by
    simp only [Φ, map_add, add_mul, Matrix.map_add _ (map_add _), smul_add, Finset.sum_add_distrib,
      Matrix.add_mulVec]
  have hΦsmul : ∀ (a : ℂ) X, Φ (a • X) = algebraMap ℂ Ω a • Φ X := fun a X => by
    have hmap : ∀ M : Matrix n n ℂ,
        (a • M).map (algebraMap ℂ Ω) = algebraMap ℂ Ω a • M.map (algebraMap ℂ Ω) := fun M => by
      ext i j
      simp
    simp only [Φ, map_smul, smul_mul_assoc, hmap, smul_comm (N := Ω) (α := Matrix n n Ω) _
      (algebraMap ℂ Ω a), ← Finset.smul_sum, Matrix.smul_mulVec]
  let Φl : End ℂ (Borel.restrict C q V ⊗[ℂ] W) →+ (n → Ω) := AddMonoidHom.mk' Φ hΦadd
  have hθ : ∀ m, Φ (thetaMode (Borel.restrict C q V) W Θ m) = μ m • u := fun m => by
    rw [← hμ m]
    simp only [Φ, partialTrace_thetaMode hC hq hΘ h m]
    congr 1
    rw [coefficientMatrix]
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, torusEval_single, Matrix.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun y _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm
  set A := algebraMap ℂ Ω
  have hrel' : ∀ m, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      A (D.coeff p.1) • (μ p.2 • u) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, A (PowerSeries.coeff p.1 F) • Φ (N p.2) :=
    fun m => by
    have h1 := congrArg Φl (hrel m)
    simp only [map_sum] at h1
    simpa only [Φl, AddMonoidHom.mk'_apply, hΦsmul, hθ, A] using h1
  set Fm : PowerSeries Ω := F.map A
  set Dm : PowerSeries Ω := ((D.map A : Polynomial Ω) : PowerSeries Ω)
  have hFu : IsUnit Fm := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, hF0, map_one]
    exact isUnit_one
  obtain ⟨Fu, hFu⟩ := hFu
  set P : PowerSeries Ω := (↑Fu⁻¹ : PowerSeries Ω) * (Dm * PowerSeries.mk μ)
  have hP : Fm * P = Dm * PowerSeries.mk μ := by
    rw [← hFu, Units.mul_inv_cancel_left]
  have hN : ∀ m, Φ (N m) = PowerSeries.coeff m P • u := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h1 := hrel' m
      have h2 := congrArg (fun f => PowerSeries.coeff m f • u) hP
      simp only [PowerSeries.coeff_mul, Finset.sum_smul] at h2
      have h3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, A (PowerSeries.coeff p.1 F) •
        Φ (N p.2) =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            A (PowerSeries.coeff p.1 F) • (PowerSeries.coeff p.2 P • u) := by
        rw [← h1]
        simpa [Fm, Dm, smul_smul] using h2.symm
      have hmem : ((0, m) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal m :=
        Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add m)
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem,
        Finset.sum_congr rfl fun p hp => by
          obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          rw [ih p.2 (by
            by_contra hlt
            exact hne (Prod.ext (by omega) (by omega)))], add_left_inj] at h3
      simpa [hF0] using h3
  have hPtop : ∀ k, D.natDegree < k → PowerSeries.coeff k P = 0 := fun k hk => by
    have h1 := hN k
    rw [hNz k hk, show Φ 0 = 0 from Φl.map_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_right hu
  set Q : Polynomial Ω := PowerSeries.trunc (D.natDegree + 1) P
  have hQP : (Q : PowerSeries Ω) = P := by
    ext k
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hk
    · rfl
    · exact (hPtop k (by omega)).symm
  have hlimit : PowerSeries.coeff D.natDegree P =
      A D.leadingCoeff * torusEval t (infinityValue hq h V y₀ z₀ z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    have h1 := hN D.natDegree
    rw [hlead, hΦsmul] at h1
    have hblock : ∀ y ∈ S, LinearMap.toMatrix bz bz (weightBlock W z (partialTrace V W y
        (pairCartan V W (-h) * Ring.inverse (reversedMode V W Θ 0) * pairCartan V W (-h)) *
          cartanFactor C q h y W)) = (Complex.exp (h * (weightPairing C y z : ℂ)) *
            finrank ℂ (QuantumAffine.weightSpace C q V y)) • (1 : Matrix n n ℂ) := by
      intro y _
      rw [← LinearMap.toMatrix_id bz, ← map_smul]
      congr 1
      refine LinearMap.ext fun a => Subtype.ext ?_
      rw [coe_weightBlock_apply hq (fun a ha => ?_), partialTrace_infinity hC hq hΘ h y a.2]
      · rfl
      · rw [partialTrace_infinity hC hq hΘ h y ha]
        exact Submodule.smul_mem _ _ ha
    simp only [Φ] at h1
    rw [Finset.sum_congr rfl fun y hy => by rw [hblock y hy]] at h1
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, A,
      apply_ite (algebraMap ℂ Ω), map_zero, Finset.sum_mul] at h2
    rw [Finset.sum_comm] at h2
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h2
    refine mul_right_cancel₀ hi (h2.symm.trans ?_)
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    rw [infinityValue, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [torusEval_single, Algebra.smul_def]
    simp only [map_mul, map_pow]
    ring
  refine ⟨Q, D.map A, (Polynomial.map_ne_zero_iff A.injective).2 hD, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_map]
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [← Polynomial.coeff_coe, hQP]
    exact hPtop k (by omega)
  · rw [div_mul_eq_mul_div, div_eq_iff]
    · change _ = HahnSeries.ofPowerSeries ℤ Ω (Q : PowerSeries Ω) * _
      rw [hQP, polyLaurent, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        ← map_mul, ← map_mul, mul_comm P, hP, mul_comm]
    · rw [map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective]
      exact (hFu ▸ Fu.ne_zero :)
  · rw [Polynomial.natDegree_map, ← Polynomial.coeff_coe, hQP, hlimit, Polynomial.leadingCoeff_map]

end GarsideBaxter.Transfer
