/-
The ℓ-weights of an object of category O are rational.
-/
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Borel.Recurrence
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.Lemmas.GarsideBaxter.QChar.LWeight
import Canon.Lemmas.GarsideBaxter.QChar.LocalSeries

/-!
# The ℓ-weights of an object of category `O` are rational

On finite-dimensional weight spaces `r ↦ x^-_{i,r+1}` is the orbit of the commutator with
`h_{i,1}`, so it is recurrent, and with it the commutators with `e_i`, which are the multiples of
the `φ^+_{i,r+1}`.  So the coefficients of an ℓ-weight are recurrent.

## Main statements

* `GarsideBaxter.QChar.xMinus_mem_recurrent`
* `GarsideBaxter.QChar.isRationalLWeight_of_lWeightSpace_ne_bot`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **The modes of `x^-_i` on a weight vector are recurrent.** -/
theorem xMinus_mem_recurrent (hV : QuantumAffine.Borel.IsCategoryO C q V) (i : I)
    {ω : I → ℂˣ} {v : V} (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω) :
    (fun r : ℕ => GarsideBaxter.Borel.xMinus C q V i (r + 1 : ℕ) v) ∈ recurrent ℂ V := by
  set ω' := ω * rootWeight C q (-Pi.single i 1)
  set A := QuantumAffine.Borel.weightSpace C q V ω
  set B := QuantumAffine.Borel.weightSpace C q V ω'
  have : FiniteDimensional ℂ A := hV.2.1 ω
  have : FiniteDimensional ℂ B := hV.2.1 ω'
  set u := toLoop C q (QuantumAffine.h C q i ⟨1, one_ne_zero⟩)
  have hu : u ∈ borel C q := h_one_mem_borel hC hind hq i
  have hx : ∀ r : ℕ, toLoop C q (x C q (-1) i (r + 1 : ℕ)) ∈ borel C q := fun r =>
    xMinus_mem_borel hC hind hq i (by push_cast; omega)
  have hmove : ∀ ν, ∀ w ∈ QuantumAffine.Borel.weightSpace C q V ν,
      act C q V u w ∈ QuantumAffine.Borel.weightSpace C q V ν := fun ν w hw => by
    simpa using act_apply_mem_weightSpace hu (χ := 1)
      (fun j => by simp [u, ← map_mul, k_mul_h_comm]) hw
  set hA : End ℂ A := (act C q V u).restrict (hmove ω)
  set hB : End ℂ B := (act C q V u).restrict (hmove ω')
  let a : ℕ → A →ₗ[ℂ] B := fun r => (GarsideBaxter.Borel.xMinus C q V i (r + 1 : ℕ)).restrict
    fun w hw => xMinus_apply_mem_weightSpace (hx r) hw
  set c : ℂ := -qInt (qPow C q i) 2
  have hc : c ≠ 0 := neg_ne_zero.2 (qInt_ne_zero (not_isOfFinOrder_qPow hq i) two_ne_zero)
  let T : End ℂ (A →ₗ[ℂ] B) := c⁻¹ • (LinearMap.compRight ℂ hB - LinearMap.lcomp ℂ B hA)
  have ha : ∀ r, a (r + 1) = T (a r) := fun r => by
    have h := map_h_commutator_x (π := toLoop C q) toLoop_cHalf (-1) i i ⟨1, one_ne_zero⟩
      (r + 1 : ℕ)
    have hr : (1 : ℤ) + (r + 1 : ℕ) = (r + 1 + 1 : ℕ) := by push_cast; ring
    simp only [hr, C.cartan_diag] at h
    have h' := congrArg (act C q V) h
    rw [act_sub (mul_mem hu (hx r)) (mul_mem (hx r) hu), act_mul hu (hx r), act_mul (hx r) hu,
      act_smul _ (hx (r + 1))] at h'
    refine LinearMap.ext fun w => Subtype.ext ?_
    have hw := LinearMap.congr_fun h' (w : V)
    simp only [LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply] at hw
    simp only [T, a, hA, hB, GarsideBaxter.Borel.xMinus, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.compRight_apply, LinearMap.lcomp_apply', LinearMap.comp_apply,
      LinearMap.coe_restrict_apply, SetLike.val_smul, AddSubgroupClass.coe_sub, hw, smul_smul]
    rw [show c⁻¹ * _ = (1 : ℂ) from ?_, one_smul]
    simpa [c] using inv_mul_cancel₀ hc
  have hpow : ∀ r, a r = (T ^ r) (a 0) := fun r => by
    induction r with
    | zero => simp
    | succ r ih => rw [ha, ih, pow_succ', End.mul_apply]
  have hrec : a ∈ recurrent ℂ (A →ₗ[ℂ] B) := by
    rw [show a = fun r => (T ^ r) (a 0) from funext hpow]
    exact pow_apply_mem_recurrent T (a 0)
  exact map_mem_recurrent (N := V)
    (B.subtype ∘ₗ (LinearMap.applyₗ (⟨v, hv⟩ : A) : (A →ₗ[ℂ] B) →ₗ[ℂ] B)) hrec

/-- **The ℓ-weights of an object of category `O` are rational.** -/
theorem isRationalLWeight_of_lWeightSpace_ne_bot (hV : QuantumAffine.Borel.IsCategoryO C q V)
    {Ψ : I → PowerSeries ℂ} (hΨ : GarsideBaxter.Borel.lWeightSpace C q V Ψ ≠ ⊥) :
    QuantumAffine.Borel.IsRationalLWeight Ψ := by
  have hφ : ∀ (i : I) (m : ℕ), toLoop C q (phi C q 1 i m) ∈ borel C q :=
    fun i m => phi_mem_borel hC hind hq i m
  obtain ⟨ω, hω, hle⟩ := exists_weight_of_lWeightSpace_ne_bot hφ hV hΨ
  have : Module.Finite ℂ (GarsideBaxter.Borel.lWeightSpace C q V Ψ) :=
    finite_lWeightSpace hφ hV Ψ
  have heq := lWeightSpace_eq_phiSpace hφ hV Ψ
  -- a common eigenvector
  obtain ⟨v, hv, hv0, χ, hχ⟩ := exists_common_eigenvector_mod
    (fun t : I × ℕ => GarsideBaxter.Borel.phiPlus C q V t.1 t.2)
    (A := GarsideBaxter.Borel.lWeightSpace C q V Ψ) (B := ⊥) (fun h => hΨ (le_bot_iff.1 h))
    (fun t w hw => by
      simp only [heq, phiSpace, Submodule.mem_iInf] at hw ⊢
      exact fun y => End.mapsTo_maxGenEigenspace_of_comm (commute_phiPlus hφ y t) _ (hw y))
    (fun t w hw => by rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero])
    (fun s t w => LinearMap.congr_fun (commute_phiPlus hφ s t).eq w)
  rw [Submodule.mem_bot] at hv0
  have hval : ∀ i n,
      GarsideBaxter.Borel.phiPlus C q V i n v = PowerSeries.coeff n (Ψ i) • v := fun i n => by
    have h := hχ (i, n)
    rw [Submodule.mem_bot, sub_eq_zero] at h
    by_contra hne
    have hχne : χ (i, n) ≠ PowerSeries.coeff n (Ψ i) := fun e => hne (by rw [← e]; exact h)
    refine hv0 (Submodule.disjoint_def.1 (End.disjoint_genEigenspace _ hχne ⊤ ⊤) v
      (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 h)) ?_)
    have hv' := hv
    rw [heq, phiSpace, Submodule.mem_iInf] at hv'
    exact hv' (i, n)
  obtain ⟨f, hf⟩ := (LinearMap.toSpanSingleton ℂ V v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun a b h => smul_left_injective ℂ hv0 (by simpa using h))
  have hfv : f v = 1 := by simpa using LinearMap.congr_fun hf 1
  intro i
  refine ⟨by rw [hω i]; exact (ω i).ne_zero,
    (coeff_mem_recurrent_iff _).1 (mem_recurrent_of_seqShift ?_)⟩
  set δ : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)
  have hδ : δ ≠ 0 := by
    simp only [δ, Units.val_inv_eq_inv_val]
    exact sub_inv_ne_zero_of_not_isOfFinOrder (not_isOfFinOrder_qPow hq i)
  set E := GarsideBaxter.Borel.xPlus C q V i 0
  have hseq : ∀ n : ℕ, PowerSeries.coeff (n + 1) (Ψ i) = δ • (f.comp E)
      (GarsideBaxter.Borel.xMinus C q V i (n + 1 : ℕ) v) -
      δ • f (GarsideBaxter.Borel.xMinus C q V i (n + 1 : ℕ) (E v)) := fun n => by
    have hx := xMinus_mem_borel hC hind hq i (r := ((n + 1 : ℕ) : ℤ)) (by omega)
    have he := toLoop_x_zero_mem_borel (C := C) (q := q) i
    have h := map_x_commutator (π := toLoop C q) toLoop_cHalf i 0 ((n + 1 : ℕ) : ℤ)
    rw [zero_add, phi_eq_zero i (s := -1) (by simp; omega), map_zero, sub_zero] at h
    have h' := congrArg (fun a => f (act C q V a v)) h
    simp only [act_sub (mul_mem he hx) (mul_mem hx he), act_mul he hx, act_mul hx he,
      act_smul _ (hφ i (n + 1)), LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply,
      map_sub, map_smul] at h'
    rw [show act C q V (toLoop C q (phi C q 1 i ((n + 1 : ℕ) : ℤ))) v = _ from hval i (n + 1),
      map_smul, hfv] at h'
    rw [← smul_sub, LinearMap.comp_apply]
    change _ = δ • (f (act C q V _ (act C q V _ v)) - f (act C q V _ (act C q V _ v)))
    rw [h', smul_smul, mul_inv_cancel₀ hδ, one_smul, smul_eq_mul, mul_one]
  rw [show seqShift ℂ ℂ (fun n => PowerSeries.coeff n (Ψ i)) =
    fun n => PowerSeries.coeff (n + 1) (Ψ i) from rfl, funext hseq]
  refine sub_mem (Submodule.smul_mem _ δ (map_mem_recurrent (f.comp E)
    (xMinus_mem_recurrent hC hind hq hV i (hle hv)))) (Submodule.smul_mem _ δ
    (map_mem_recurrent f (xMinus_mem_recurrent hC hind hq hV i
      (xPlus_apply_mem_weightSpace (toLoop_x_zero_mem_borel i) (hle hv)))))

end GarsideBaxter.QChar
