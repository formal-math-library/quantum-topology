/-
The spectra of transfer matrices on tensor products of simple modules from those on simple ones.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterSeries
import Canon.Lemmas.GarsideBaxter.Transfer.Commute
import Canon.Lemmas.GarsideBaxter.Transfer.FactorMonomial
import Canon.Lemmas.GarsideBaxter.Transfer.FactorSystem
import Canon.Lemmas.GarsideBaxter.Transfer.SpectrumGeneric
import Canon.Lemmas.GarsideBaxter.Transfer.TQ

/-!
# Spectra on tensor products of simple modules

At a generic point of the torus a system of joint eigenvalues of a tensor product of simple modules
is one of a simple factor, of top monomial `top - ∑ A_{i,a}`; the series `f_i` of the factor is that
of the whole times a polynomial of degree the number of `A_{i,·}`.  So the spectral clause follows
from polynomiality, with the degrees, on simple modules.

## Main declarations

* `GarsideBaxter.Transfer.exists_genericPoint_seriesField`.
* `GarsideBaxter.Transfer.commute_transferSeriesMatrix`.
* `GarsideBaxter.Transfer.spectrumSeries_eq_of_factor`.
* `GarsideBaxter.Transfer.exists_mvPolynomial_forall_spectrum_of_simple`.
-/

open Module Matrix QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsCategoryO IsSimpleOfLWeight prefundamentalLWeight
  weightCharacter)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → TensorProduct ℂ (borel C q) (QuantumLoop C q)}

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC

/-- An algebraically closed field receiving `ℂ⟦y⟧` injectively has a generic point of the torus
compatible with the `y_i`. -/
theorem exists_genericPoint_seriesField {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [Algebra ℂ Ω] (φ : MvPowerSeries I ℂ →ₐ[ℂ] Ω) (hφ : Function.Injective φ) :
    ∃ v : I → Ωˣ, Function.Injective (torusEval v) ∧
      ∀ n : I → ℕ, ((∏ i, v i ^ C.toWeight (fun i => (n i : ℤ)) i : Ωˣ) : Ω) *
        ∏ i, φ (MvPowerSeries.X i) ^ n i = 1 := by
  have hy : Function.Injective
      (MvPolynomial.aeval (R := ℂ) fun i => φ (MvPowerSeries.X i)) := by
    have : (MvPolynomial.aeval (R := ℂ) fun i => φ (MvPowerSeries.X i)) =
        φ.comp (MvPolynomial.coeToMvPowerSeries.algHom ℂ) := by
      ext i
      simp
    rw [this]
    exact hφ.comp fun p p' e => MvPolynomial.coe_injective I ℂ (by simpa using e)
  obtain ⟨v, hinj, hv⟩ := exists_genericPoint hC hy
  refine ⟨v, hinj, fun n => ?_⟩
  rw [hv, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have hne : φ (MvPowerSeries.X i) ≠ 0 := fun h0 => MvPolynomial.X_ne_zero (R := ℂ) i
    (hy (by rw [MvPolynomial.aeval_X, h0, map_zero]))
  rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hne)]

include hind hq

/-- The series matrices of objects with weights in `-Q⁺` commute. -/
theorem commute_transferSeriesMatrix (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ)
    {X X' : ModuleCat.{0} (borel C q)} (hX : IsCategoryO C q X) (hX' : IsCategoryO C q X')
    (hb : IsBelowZero C q X) (hb' : IsBelowZero C q X') {W : TypeOneModule C q} {D : ℕ}
    (b : Basis (Fin D) ℂ W) (m m' : ℕ) :
    Commute (loweringSeries C b (twistedTrace C q Θ h X W m))
      (loweringSeries C b (twistedTrace C q Θ h X' W m')) := by
  classical
  set wt : (I →₀ ℕ) → I → ℤ := fun n => -C.toWeight fun i => (n i : ℤ)
  have hadd : ∀ n n', wt (n + n') = wt n + wt n' := fun n n' => by
    simp only [wt, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, ← Pi.add_def, C.toWeight_add]
    abel
  have hinj : Function.Injective wt := fun n n' e =>
    Finsupp.ext fun i => Int.ofNat_inj.1 (congrFun (hC.toWeight_injective (neg_injective e)) i)
  have hcoeff : ∀ (Y : ModuleCat.{0} (borel C q)) (k : ℕ) (p : I →₀ ℕ) (r c : Fin D),
      MvPowerSeries.coeff p ((loweringSeries C b (twistedTrace C q Θ h Y W k)) r c) =
        LinearMap.toMatrix b b (twistedTrace C q Θ h Y W k (wt p)) r c := fun Y k p r c => by
    rw [LinearMap.toMatrix_apply, show wt p = _ from (neg_toWeight_eq p).symm,
      coeff_transferSeriesMatrix]
  refine Matrix.ext fun r c => MvPowerSeries.ext fun n => ?_
  set S := (Finset.HasAntidiagonal.antidiagonal n).image fun p => (wt p.1, wt p.2)
  have hinj' : Set.InjOn (fun p : (I →₀ ℕ) × (I →₀ ℕ) => (wt p.1, wt p.2))
      (Finset.HasAntidiagonal.antidiagonal n : Finset _) := fun p _ p' _ e =>
    Prod.ext (hinj (congrArg Prod.fst e)) (hinj (congrArg Prod.snd e))
  have key := sum_transferCoefficient_mul_comm hC hind hq hΘ h hX hX'
    (fun ω hω => let ⟨p, e⟩ := hb ω hω; ⟨_, e⟩) (fun ω hω => let ⟨p, e⟩ := hb' ω hω; ⟨_, e⟩)
    W m m' (wt n) (S := S)
    (fun p hp => by
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
      rw [← hadd, Finset.HasAntidiagonal.mem_antidiagonal.1 hp'])
    fun y₁ y₂ e h₁ h₂ => by
      obtain ⟨n₁, e₁⟩ := hb _ h₁
      obtain ⟨n₂, e₂⟩ := hb' _ h₂
      obtain rfl := weightCharacter_injective hq e₁
      obtain rfl := weightCharacter_injective hq e₂
      exact Finset.mem_image.2 ⟨(n₁, n₂), Finset.HasAntidiagonal.mem_antidiagonal.2
        (hinj ((hadd n₁ n₂).trans e)), rfl⟩
  rw [Finset.sum_image hinj', Finset.sum_image hinj'] at key
  have key' := congrArg (fun f => LinearMap.toMatrix b b f r c) key
  simp only [map_sum, Matrix.sum_apply, LinearMap.toMatrix_mul, Matrix.mul_apply] at key'
  simp only [Matrix.mul_apply, map_sum, MvPowerSeries.coeff_mul, hcoeff]
  rw [Finset.sum_comm, key', Finset.sum_comm]
  conv_rhs => arg 2; ext x; rw [← Finset.HasAntidiagonal.map_prodComm_antidiagonal, Finset.sum_map]
  rfl

/-- The coefficients of a restricted module and of an object with weights in `-Q⁺` have equal
convolutions in either order. -/
theorem sum_transferCoefficient_restrict_mul_comm (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ)
    (V : TypeOneModule C q) {X : ModuleCat.{0} (borel C q)} (hX : IsCategoryO C q X)
    (hb : IsBelowZero C q X) (W : TypeOneModule C q) (m m' : ℕ) (ν : I → ℤ) :
    ∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
        twistedTrace C q Θ h (QuantumAffine.Borel.restrict C q V) W m y *
          twistedTrace C q Θ h X W m' (ν - y) =
      ∑ y ∈ (finite_setOf_weightSpace_ne_bot V hq).toFinset,
        twistedTrace C q Θ h X W m' (ν - y) *
          twistedTrace C q Θ h (QuantumAffine.Borel.restrict C q V) W m y := by
  have key := sum_transferCoefficient_mul_comm hC hind hq hΘ h (Baxter.isCategoryO_restrict V) hX
    (fun _ => Baxter.exists_eq_weightCharacter_of_weightSpace_restrict_ne_bot V)
    (fun ω hω => let ⟨p, e⟩ := hb ω hω; ⟨_, e⟩)
    W m m' ν
    (S := (finite_setOf_weightSpace_ne_bot V hq).toFinset.map
      ⟨fun y => (y, ν - y), fun _ _ he => congrArg Prod.fst he⟩)
    (fun p hp => by obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hp; exact add_sub_cancel y ν)
    fun y₁ y₂ hy h₁ _ => Finset.mem_map.2 ⟨y₁, (Set.Finite.mem_toFinset _).2 fun hbot => h₁ (by
      rw [Baxter.weightSpace_restrict, hbot, Submodule.map_bot]),
        Prod.ext rfl (eq_sub_of_add_eq' hy).symm⟩
  rw [Finset.sum_map, Finset.sum_map] at key
  exact key

omit hind hq in
/-- The spectral expression of a factor is that of the whole: it sees `ω` and `top` only through
the weight `y` and the series `Q_i f_i`. -/
theorem spectrumSeries_eq_of_factor {h : ℂ} (hh : Complex.exp h = q) {F : Type*} [Field F]
    [Algebra ℂ F] {ω ω' y : I → ℤ} {top top' : I × ℂˣ →₀ ℤ} {ht ht' : I → ℕ}
    (hht : ∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ))
    (hht' : ∀ j, ω' j - y j = ∑ i, C.cartan j i * (ht' i : ℤ)) (v : I → Fˣ)
    {Q Q' : I → Polynomial F}
    (hQ : ∀ i, (Q i : PowerSeries F) * (baxterSeries C q top i).map (algebraMap ℂ F) =
      (Q' i : PowerSeries F) * (baxterSeries C q top' i).map (algebraMap ℂ F))
    (V : TypeOneModule C q) :
    spectrumSeries C q h ω top ht (fun i => (v i : F)) Q V =
      spectrumSeries C q h ω' top' ht' (fun i => (v i : F)) Q' V :=
  (spectrumSeries_eq_sum hC hh top hht v (fun _ => rfl) V).trans
    (spectrumSeries_eq_sum hC hh top' hht' v hQ V).symm

/-- **Spectra of a tensor product from its simple factors.** If on simple modules the eigenvalue
series of the `L^+_{i,1}` at a generic point are multiples of `Q_i f_i`, `deg Q_i` the height, then
at almost every point the eigenvalues on a tensor product of simple modules are given by the
q-characters. -/
theorem exists_mvPolynomial_forall_spectrum_of_simple (hgcd : Finset.univ.gcd C.d = 1) {h : ℂ}
    (hh : Complex.exp h = q) (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {Ω : Type*} [Field Ω]
    [IsAlgClosed Ω] [Algebra ℂ Ω] (φ : MvPowerSeries I ℂ →ₐ[ℂ] Ω) {v : I → Ωˣ}
    (hvinj : Function.Injective (torusEval v))
    (hv : ∀ n : I → ℕ, ((∏ i, v i ^ C.toWeight (fun i => (n i : ℤ)) i : Ωˣ) : Ω) *
      ∏ i, φ (MvPowerSeries.X i) ^ n i = 1)
    (L : I → ℂˣ → ModuleCat.{0} (borel C q))
    (hL : ∀ i a, IsSimpleOfLWeight C q (L i a) (prefundamentalLWeight i a 1))
    (hQ : ∀ S : TypeOneModule C q, IsSimpleModule (QuantumAffine C q) S →
      ∀ (ω : I → ℤ) (top : I × ℂˣ →₀ ℤ), IsHighestMonomial C q S ω top →
      ∀ (y : I → ℤ) (ht : I → ℕ), (∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) →
      ∀ (D : ℕ) (b : Basis (Fin D) ℂ S) (D' : ℕ)
        (bz : Basis (Fin D') ℂ (QuantumAffine.weightSpace C q S y))
        (μ : TypeOneModule C q → ℕ → Ω) (θ : I → PowerSeries Ω) (w : Fin D → Ω), w ≠ 0 →
      (∀ z : I → ℤ, (LinearMap.toMatrix b b (cartanFactor C q h z S)).map (algebraMap ℂ Ω) *ᵥ w =
        algebraMap ℂ Ω (Complex.exp (-h * (weightPairing C z y : ℂ))) • w) →
      (∀ j m, (loweringSeries C b (twistedTrace C q Θ h (L j 1) S m)).map φ *ᵥ w =
        PowerSeries.coeff m (θ j) • w) →
      (∀ V m, evalTransferMatrix Θ h S hq b V v m *ᵥ w = μ V m • w) →
      (∃ u : Fin D' → Ω, u ≠ 0 ∧
        ∀ V m, (coefficientMatrix Θ h S hq bz V m).map (torusEval v) *ᵥ u = μ V m • u) →
      ∃ Q : I → Polynomial Ω, ∀ i, ((Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
        ∃ c : Ω, c ≠ 0 ∧ θ i = PowerSeries.C c *
          ((Q i : PowerSeries Ω) * (baxterSeries C q top i).map (algebraMap ℂ Ω)))
    {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ}
    (htop : IsHighestMonomial C q W ω top) :
    ∃ P : MvPolynomial I ℂ, P ≠ 0 ∧ ∀ u : I → ℂˣ,
      MvPolynomial.eval (fun i => (u i : ℂ)) P ≠ 0 →
      ∀ (y : I → ℤ) (ht : I → ℕ), (∀ j, ω j - y j = ∑ i, C.cartan j i * (ht i : ℤ)) →
      ∀ (μ : TypeOneModule C q → ℕ → ℂ) (w : W), w ≠ 0 →
        w ∈ QuantumAffine.weightSpace C q W y →
        (∀ V m, w ∈ End.maxGenEigenspace
          (torusSum (twistedTrace C q Θ h (QuantumAffine.Borel.restrict C q V) W m) u) (μ V m)) →
        ∃ Q : I → Polynomial ℂ, (∀ i, (Q i).coeff 0 = 1 ∧ (Q i).natDegree = ht i) ∧
          ∀ V, HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk (μ V)) =
            spectrumSeries C q h ω top ht (fun i => (u i : ℂ)) Q V := by
  classical
  refine exists_mvPolynomial_forall_spectrum hq hC hΘ
    (fun u V V' m m' => commute_transferMatrix_restrict hC hind hq hΘ h W V V' u m m') hvinj
    fun y ht hht D b μ w hw hμ => ?_
  -- pass to a simple factor
  obtain ⟨N, R, hR, hsys⟩ := exists_factor_isEigenSystem hq hΘ h v W b hw hμ
  set S := (W.ofQuotient N).ofSubmodule hq R
  have hS : IsSimpleModule (QuantumAffine C q) S := hR
  obtain ⟨u, hu, hueig⟩ := hsys (Module.finBasis ℂ (QuantumAffine.weightSpace C q S y))
  have hyS : QuantumAffine.weightSpace C q S y ≠ ⊥ := fun hbot => hu <| funext fun i => by
    have h0 : finrank ℂ (QuantumAffine.weightSpace C q S y) = 0 := by rw [hbot, finrank_bot]
    exact absurd i.2 (by omega)
  obtain ⟨β, ω', hω', hdrop⟩ := exists_isHighestMonomial_factor hC hind hq hW htop N R hR
  obtain ⟨ht', hht'⟩ := hω'.2.1 y hyS
  have hsum : ∀ i, ht i = β.mapDomain Prod.fst i + ht' i := fun i => by
    have heq : (fun i => (ht i : ℤ)) = fun i => ((β.mapDomain Prod.fst i + ht' i : ℕ) : ℤ) :=
      hC.toWeight_injective <| funext fun j => by
        simp only [C.toWeight_apply, mul_comm _ (C.cartan j _), Nat.cast_add, mul_add,
          Finset.sum_add_distrib]
        rw [← hht, ← hdrop, ← hht']
        ring
    exact_mod_cast congrFun heq i
  have hLO : ∀ i a, IsCategoryO C q (L i a) := fun i a =>
    GarsideBaxter.Borel.IsSimpleOfLWeight.isCategoryO hC hind hq
      (Baxter.isRationalLWeight_prefundamentalLWeight _ _) (hL i a)
  have hLb : ∀ i a, IsBelowZero C q (L i a) := fun i a =>
    isBelowZero_prefundamental hC hind hq (hL i a)
  obtain ⟨Q', hQ', hid⟩ := exists_spectrum_of_baxterForm hq (Module.finBasis ℂ S)
    (Module.finBasis ℂ (QuantumAffine.weightSpace C q S y)) hC hh hΘ
    (top - aProduct C q β) hht' φ v hv (fun j => L j 1) (fun j => hLb j 1)
    (fun j j' m m' => commute_transferSeriesMatrix hC hind hq hΘ h (hLO j 1) (hLO j' 1) (hLb j 1)
      (hLb j' 1) _ m m')
    (fun V j m m' ν => sum_transferCoefficient_restrict_mul_comm hC hind hq hΘ h V (hLO j 1)
      (hLb j 1) S m m' ν)
    (fun μ θ w hw hz hθ hμ hbl => hQ S hS ω' _ hω' y ht' hht' _ _ _ _ μ θ w hw hz hθ hμ hbl)
    (fun V μ θ w hw hz hθ hθ0 hμ => tq_eigen hC hind hq
      ((isNodeSystem_of_isNodeZeroPair hC hind hq (rMatrix_nodePair hΘ)).detectsLowering hq)
        hΘ _ L hL φ hv hw hz hθ
      V hμ hθ0)
    μ u hu hueig
  choose P hP0 hPd hP using fun i =>
    exists_polynomial_baxterSeries_sub_aProduct hC hind hgcd hq top β i
  refine ⟨fun i => Q' i * (P i).map (algebraMap ℂ Ω), fun i => ⟨?_, ?_⟩, fun V => ?_⟩
  · rw [Polynomial.mul_coeff_zero, (hQ' i).1, Polynomial.coeff_map, hP0, map_one, one_mul]
  · rw [Polynomial.natDegree_mul (fun h0 => by simpa [h0] using (hQ' i).1)
      (fun h0 => by
        have := congrArg (Polynomial.coeff · 0) h0
        simp [hP0] at this),
      (hQ' i).2, Polynomial.natDegree_map, hPd, hsum, add_comm]
  · refine (hid V).trans (spectrumSeries_eq_of_factor hC hh hht' hht v (fun i => ?_) V)
    rw [Polynomial.coe_mul, hP i, map_mul, ← Polynomial.polynomial_map_coe]
    ring

end GarsideBaxter.Transfer
