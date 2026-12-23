/-
Values of transfer matrices of ladder modules of quantum affine sl(2).
-/
import Canon.Lemmas.FurtherNotions.TransferMatrix.AscendingTrace
import Canon.Lemmas.FurtherNotions.TransferMatrix.TorusPowers

/-!
# Values of the transfer matrices of ladder modules

For a module with a basis `v_n`, `n ≥ 0`, of weights `nα` on which the diagonal legs of the
quasi-R-matrix are scalars `c_n`, the transfer matrix has the values of the series of the `c_n`.

## Main statements

* `FurtherNotions.TransferMatrix.isTorusValue_ascending`: the values.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Transfer
open QuantumGroup.CartanDatum (slTwo)
open scoped ModuleCat

namespace FurtherNotions.TransferMatrix

/-- The weight spaces of a type 1 module over `U_q(sl(2)^)`. -/
theorem mem_weightSpace_slTwo {q : ℂˣ} {W : TypeOneModule slTwo q} (z : Fin 1 → ℤ)
    (b : W) : b ∈ QuantumAffine.weightSpace slTwo q W z ↔
      Algebra.lsmul ℂ ℂ W (k slTwo q 1 0) b = ((q ^ z 0 : ℂˣ) : ℂ) • b :=
  ⟨fun h => (h 0).trans (by rw [FurtherTheory.SlTwoNode.qPow_eq]), fun h i => by
    rw [Fin.eq_zero i, FurtherTheory.SlTwoNode.qPow_eq]; exact h⟩

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
  {e₀ : borel slTwo q} {f₀ : QuantumLoop slTwo q}
  (hΘ : IsRaisingIntertwiner slTwo q e₀ f₀ (quasiRMatrix slTwo q))
  {V : ModuleCat.{0} (borel slTwo q)} (v : Basis ℕ ℂ V)
  (hv : ∀ j, Borel.k slTwo q 1 0 • v j = ((q ^ (2 * (j : ℤ)) : ℂˣ) : ℂ) • v j)

include hq hΘ hv

/-- **The transfer matrix of a module with weights `nα`, `n ≥ 0`**, at a vector on which the
diagonal legs are scalars at each height: the value of the series of these scalars. -/
theorem isTorusValue_ascending {W : TypeOneModule slTwo q} {ι : Type*} (w : Basis ι ℂ W)
    {z : ι → Fin 1 → ℤ} (hw : ∀ i, QuantumAffine.weightSpace slTwo q W (z i) = ℂ ∙ w i) {i : ι}
    {c : ℕ → ℂ} {m : ℕ}
    (hleg : ∀ n, leg (thetaMode V W (quasiRMatrix slTwo q) m) (w.coord i) (w i) (v n) = c n • v n)
    {u : Fin 1 → ℂˣ} {X : ℂ}
    (hX : IsTorusValue (powers (fun _ => 2) fun n => ((q ^ (-(z i 0)) : ℂˣ) : ℂ) ^ n * c n) u X) :
    IsTorusValue (fun y => transferCoefficient slTwo q hh V W m y (w i)) u (X • w i) := by
  have hψ (z') (hz' : z' ≠ z i) (b) (hb : b ∈ QuantumAffine.weightSpace slTwo q W z') :
      w.coord i b = 0 := by
    by_contra h0
    have h1 := (mem_eigen_iff w (χ := fun i => q ^ z i 0) (fun i => (mem_weightSpace_slTwo _ _).1
      (hw i ▸ Submodule.mem_span_singleton_self (w i))) b _).1
        ((mem_weightSpace_slTwo _ _).1 hb) i h0
    exact hz' (funext fun j => by
      rw [Fin.eq_zero j]; exact (injective_zpow_iff_not_isOfFinOrder.2 hq h1).symm)
  have h2 : (fun _ => 2 : Fin 1 → ℤ) ≠ 0 := fun h => two_ne_zero (congrFun h 0)
  refine (congrArg (IsTorusValue · u _) (funext fun y => ?_)).mpr
    (isTorusValue_map (LinearMap.toSpanSingleton ℂ W (w i)) hX)
  rw [LinearMap.toSpanSingleton_apply]
  by_cases hy : ∃ n : ℕ, y = n • fun _ => 2
  · obtain ⟨n, rfl⟩ := hy
    rw [(powers_apply h2 _).1]
    exact twistedTrace_ascending hq v hv hh hΘ (hw i) (by simp) hψ (hleg n)
  · push Not at hy
    rw [(powers_apply h2 _).2 y hy, zero_smul, transferCoefficient,
      transferCoefficient_eq_zero h V W m ((Submodule.eq_bot_iff _).2 fun x hx => ?_),
      LinearMap.zero_apply]
    rw [borel_mem_weightSpace_iff v hv] at hx
    refine v.ext_elem fun j => ?_
    rw [map_zero, Finsupp.zero_apply, ← v.coord_apply]
    by_contra h0
    have h1 := hx j h0
    rw [Borel.weightCharacter, FurtherTheory.SlTwoNode.qPow_eq] at h1
    refine hy j (funext fun i => ?_)
    have := injective_zpow_iff_not_isOfFinOrder.2 hq h1
    rw [Fin.eq_zero i, ← this]
    simp [mul_comm]

end FurtherNotions.TransferMatrix
