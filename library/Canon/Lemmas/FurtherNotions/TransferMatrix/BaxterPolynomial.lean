/-
The transfer matrices of quantum affine sl(2) on Kirillov–Reshetikhin modules.
-/
import Canon.Lemmas.FurtherNotions.TransferMatrix.AscendingLegs
import Canon.Lemmas.FurtherNotions.TransferMatrix.AscendingValue
import Canon.Lemmas.FurtherNotions.TransferMatrix.StringModule
import Canon.Lemmas.FurtherNotions.TransferMatrix.StringValue

/-!
# The transfer matrix of `R^+_{1,1}` for `sl(2)`

On the weight spaces of the module `W_{N,q^{1-2N}}` the transfer matrix of `R^+_{1,1}` is Baxter's
series times Baxter's polynomials, at every point of the torus that is no pole.

## Main statements

* `FurtherNotions.TransferMatrix.isTorusValue_stringSum`: the values of the diagonal legs.
* `FurtherNotions.TransferMatrix.isTorusValue_string`: the transfer matrix.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Transfer
open QuantumGroup.CartanDatum (slTwo)
open scoped ModuleCat

namespace FurtherNotions.TransferMatrix

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q)

/-- A coefficient of a product with a sum. -/
theorem coeff_mul_stringSum (f : PowerSeries ℂ) (N j m : ℕ) (g : ℕ → ℂ) :
    PowerSeries.coeff m (f * stringSum q N PowerSeries.X j g) = ∑ r ∈ Finset.range (j + 1),
      g r * PowerSeries.coeff m (f * stringWeight q N j r •
        (PowerSeries.X ^ r * stringProd q PowerSeries.X (j - r))) := by
  rw [stringSum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_comm (stringWeight q N j r), mul_smul, mul_smul_comm, map_smul, smul_eq_mul]

/-- The value of the series of the diagonal legs. -/
theorem isTorusValue_stringSum (f : PowerSeries ℂ) (N : ℕ) {j : ℕ} (m : ℕ) {I : Type} [Fintype I]
    {y : I → ℤ} (hy : y ≠ 0) {a : ℂ} {u : I → ℂˣ}
    (hu : ∀ i ≤ j, 1 - a * ((∏ i, u i ^ y i : ℂˣ) : ℂ) / (q : ℂ) ^ (2 * i) ≠ 0) :
    IsTorusValue (powers y fun n => a ^ n * PowerSeries.coeff m
        (f * stringSum q N PowerSeries.X j (heightWeight q · n))) u
      (PowerSeries.coeff m (f * stringSum q N PowerSeries.X j
        (heightValue q (a * ((∏ i, u i ^ y i : ℂˣ) : ℂ))))) := by
  set A : ℕ → ℂ := fun r => PowerSeries.coeff m (f * stringWeight q N j r •
    (PowerSeries.X ^ r * stringProd q PowerSeries.X (j - r)))
  have h := isTorusValue_sum (s := Finset.range (j + 1)) fun r hr =>
    isTorusValue_map (LinearMap.toSpanSingleton ℂ ℂ (A r)) (isTorusValue_heightWeight (q := q)
      (r := r) hy fun i hi => hu i (hi.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))))
  simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  rw [coeff_mul_stringSum]
  convert h using 2 with z
  by_cases hz : ∃ n : ℕ, z = n • y
  · obtain ⟨n, rfl⟩ := hz
    simp only [(powers_apply hy _).1, coeff_mul_stringSum, Finset.mul_sum, mul_assoc]
    rfl
  · push Not at hz
    simp [(powers_apply hy _).2 z hz]

/-- The lines of a string are the weight spaces. -/
theorem weightSpace_string (hq : ¬ IsOfFinOrder q) {N : ℕ} {e₀ : borel slTwo q}
    {W : TypeOneModule slTwo q} {b : Basis (Fin (N + 1)) ℂ W} {w : ℕ → W} {ψ : ℕ → W →ₗ[ℂ] ℂ}
    (hw : IsString e₀ N w ψ) (hb : ∀ i : Fin (N + 1), w i = b i) (i : Fin (N + 1)) :
    QuantumAffine.weightSpace slTwo q W (fun _ => N - 2 * (i : ℤ)) = ℂ ∙ b i := by
  have hK (i : Fin (N + 1)) : Algebra.lsmul ℂ ℂ W (k slTwo q 1 0) (b i) =
      ((q ^ (N - 2 * (i : ℤ)) : ℂˣ) : ℂ) • b i := by
    refine (GarsideBaxter.Baxter.loopEnd_toLoop_apply W _ _).symm.trans ?_
    rw [← hb]
    exact (hw.k 1 i).trans (by simp)
  have hinj : Function.Injective fun i : Fin (N + 1) => q ^ (N - 2 * (i : ℤ)) := fun i j h => by
    have := injective_zpow_iff_not_isOfFinOrder.2 hq h
    exact Fin.ext (by omega)
  have h := (eigen_eq_span b hK hinj
    (p := fun c => (Algebra.lsmul ℂ ℂ W (k slTwo q 1 0)).eigenspace (c : ℂ))
    (fun c x => Module.End.mem_eigenspace_iff) i).1
  rw [← h]
  ext x
  rw [mem_weightSpace_slTwo, Module.End.mem_eigenspace_iff]

include hq in
/-- **The transfer matrix of `R^+_{1,1}` on the module `W_{N,q^{1-2N}}`.** -/
theorem isTorusValue_string {h : ℂ} (hh : Complex.exp h = q) {e₀ : borel slTwo q}
    {f₀ : QuantumLoop slTwo q} (hΘ : IsRaisingIntertwiner slTwo q e₀ f₀ (quasiRMatrix slTwo q))
    (he₀ : (e₀ : QuantumLoop slTwo q) = toLoop _ q (k slTwo q (-1) 0 * x slTwo q (-1) 0 1))
    {V : ModuleCat.{0} (borel slTwo q)} (v : Basis ℕ ℂ V)
    (hvk : ∀ n, Borel.k slTwo q 1 0 • v n = ((q ^ (2 * (n : ℤ)) : ℂˣ) : ℂ) • v n)
    (hve : ∀ n, Borel.e slTwo q 0 • v n = (q : ℂ) ^ (2 * n) • v (n + 1))
    (hvf : ∀ n : ℕ, e₀ • v n =
      ((q : ℂ) ^ 2 * ((q : ℂ) ^ (2 * n))⁻¹ * stepValue q (n - 1)) • v (n - 1))
    {N : ℕ} {W : TypeOneModule slTwo q}
    (hW : IsKirillovReshetikhin slTwo q W 0 N (q ^ (1 - 2 * N : ℤ))) {u : Fin 1 → ℂˣ}
    (hu : ∀ i ≤ N, 1 - (u 0 : ℂ) ^ 2 * (q : ℂ) ^ (N - 2 * i : ℤ) ≠ 0) {j : ℕ} (hj : j ≤ N) {y : W}
    (hy : y ∈ QuantumAffine.weightSpace slTwo q W fun _ => N - 2 * j) (m : ℕ) :
    IsTorusValue (fun z => transferCoefficient slTwo q hh V W m z y) u (PowerSeries.coeff m
      (baxterSeries slTwo q (stringExponent q 0 N (q ^ (1 - 2 * N : ℤ))) 0 *
        ((stringSum q N Polynomial.X j (heightValue q
          ((u 0 : ℂ) ^ 2 * (q : ℂ) ^ (2 * j - N : ℤ))) : Polynomial ℂ) : PowerSeries ℂ)) • y) := by
  have hC : slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  obtain ⟨b, w, ψ, hs, hb⟩ := exists_isString hq he₀ hW
  have := hW.2.2.1
  have htop := GarsideBaxter.hasTopMonomial_of_isKirillovReshetikhin hC hq hW
  have hhigh := isHighestMonomial_of_hasTopMonomial hC hq htop
  have hN : monomialWeight (stringExponent (qPow slTwo q 0) (0 : Fin 1) N (q ^ (1 - 2 * N : ℤ))) =
      fun _ => (N : ℤ) := by
    rw [stringExponent, map_sum]
    funext i
    simp [monomialWeight_single, Fin.eq_zero i]
  rw [hN, qPow_slTwo] at hhigh
  have hb0 : ψ 0 (w 0) = 1 := by
    have h0 := hb 0
    rw [Fin.val_zero] at h0
    rw [h0.1, h0.2]
    simp
  have hu2 : ((∏ i, u i ^ (fun _ => 2 : Fin 1 → ℤ) i : ℂˣ) : ℂ) = (u 0 : ℂ) ^ 2 := by
    simp
  have h2 : (fun _ => 2 : Fin 1 → ℤ) ≠ 0 := fun h => two_ne_zero (congrFun h 0)
  have h3 := weightSpace_string hq hs (fun i => (hb i).1) ⟨j, Nat.lt_succ_iff.2 hj⟩
  rw [h3, Submodule.mem_span_singleton] at hy
  obtain ⟨c, rfl⟩ := hy
  have h := isTorusValue_ascending hq hh hΘ v hvk b (m := m) (u := u)
    (weightSpace_string hq hs fun i => (hb i).1) (i := ⟨j, Nat.lt_succ_iff.2 hj⟩)
    (fun n => by
      rw [← (hb _).1, ← (hb _).2]
      exact leg_ascending hq hΘ hs he₀ hhigh hb0 hh v hve hvf hj m n)
    (isTorusValue_stringSum _ N m h2 fun l hl => ?_)
  · have h4 := isTorusValue_map (c • LinearMap.id) h
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at h4
    simp only [map_smul]
    rw [smul_comm _ c]
    convert h4 using 4
    rw [hu2, mul_comm _ ((u 0 : ℂ) ^ 2), neg_sub, Units.val_zpow_eq_zpow_val, coe_stringSum]
  · have h3 := hu (N - j + l) (by omega)
    rw [hu2]
    convert h3 using 2
    rw [mul_comm, mul_div_assoc, neg_sub, Units.val_zpow_eq_zpow_val, ← zpow_natCast (q : ℂ),
      ← zpow_sub₀ q.ne_zero]
    congr 2
    push_cast [hj]
    ring

end FurtherNotions.TransferMatrix
