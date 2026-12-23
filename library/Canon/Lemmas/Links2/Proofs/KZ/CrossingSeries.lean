import Canon.Bridge.Proofs.KZ.Phi
import Canon.Lemmas.Links2.Proofs.KZ.NonResonance
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexBraid
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.FormalConjugation
import Canon.Published2.KZ.CrossingSeries
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Crossings with the Knizhnik–Zamolodchikov associator at a complex parameter

The official value of a crossing of two strands is a power series in a formal parameter. The proofs
use operators on the tensor power of a module of finite dimension, which depend on a complex number
`ℏ`. For a symmetric tensor these operators are the analytic continuation of the sum of the series,
along the connected open set of all `ℏ` at which they are defined.

## Main results

* `Published2.Links.KZ.eqOn_assocBraid_iff`: the crossing of two strands after all strands to their
  left.
* `Published2.Links.KZ.eqOn_assocBraidFrom_iff`: the crossing of two strands after any block.
-/

open Set Topology
open scoped TensorProduct
open Canon.BraidGroup (left right)
open Canon.FiniteType.KZ
open Canon.SimplePole (complexPhi)
open Canon.LinearExpansion (mat)
open KZ (drinfeldAssociator)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

universe u

namespace Published2.Links.KZ

section Series

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- The Taylor series of the associator of multiples of two elements. -/
private theorem mk_taylor_complexPhi (a b : 𝔸) :
    PowerSeries.mk (Canon.Jet.taylor fun z : ℂ => complexPhi (z • a) (z • b)) =
      Associator.eval drinfeldAssociator a b := by
  ext k
  rw [PowerSeries.coeff_mk, Canon.SimplePole.taylor_complexPhi, ← Bridge.KZ.coeff_eval_phi]
  rfl

/-- The associator with its arguments exchanged is inverse to it. -/
private theorem eval_phi_mul_eval_phi (a b : 𝔸) :
    Associator.eval drinfeldAssociator a b * Associator.eval drinfeldAssociator b a = 1 := by
  rw [← mk_taylor_complexPhi, ← mk_taylor_complexPhi]
  exact Canon.NilpotentODE.mk_taylor_complexPhi_swap_mul b a

/-- The inverse in the value of a crossing. -/
private theorem inverse_eval_phi {S : Type*} [Ring S] [Algebra ℂ S]
    (h : ∀ a b : S,
      Associator.eval drinfeldAssociator a b * Associator.eval drinfeldAssociator b a = 1)
    (a b : S) : Ring.inverse (Associator.eval drinfeldAssociator a b) =
      Associator.eval drinfeldAssociator b a :=
  Ring.inverse_unit (⟨_, _, h a b, h b a⟩ : (PowerSeries S)ˣ)

/-- The value of a crossing is a Taylor series. -/
theorem crossingSeries_eq {n : ℕ} (T : Fin (n + 1) → Fin (n + 1) → 𝔸) {s : 𝔸} (i : Fin n)
    (hs : Commute s (T i.castSucc i.succ)) {a b : 𝔸}
    (ha : (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∑ j ∈ Finset.Iio i.castSucc, T j i.castSucc = a)
    (hb : (2 * Real.pi * Complex.I : ℂ)⁻¹ • T i.castSucc i.succ = b) :
    Published2.KZ.crossingSeries T s i = PowerSeries.mk (Canon.Jet.taylor fun z : ℂ =>
      complexPhi (z • b) (z • a) * (s * NormedSpace.exp (z • (2 : ℂ)⁻¹ • T i.castSucc i.succ)) *
        complexPhi (z • a) (z • b)) := by
  have h₁ := Canon.SimplePole.analyticAt_complexPhi_smul b a
  have h₂ := Canon.SimplePole.analyticAt_complexPhi_smul a b
  have h₃ := (Canon.SimplePole.differentiable_exp_smul
    ((2 : ℂ)⁻¹ • T i.castSucc i.succ)).analyticAt 0
  have h₄ : AnalyticAt ℂ
      (fun z : ℂ => s * NormedSpace.exp (z • (2 : ℂ)⁻¹ • T i.castSucc i.succ)) 0 :=
    analyticAt_const.fun_mul h₃
  rw [Canon.Jet.mk_taylor_mul (h₁.fun_mul h₄) h₂, Canon.Jet.mk_taylor_mul h₁ h₄,
    mk_taylor_complexPhi, mk_taylor_complexPhi, ← inverse_eval_phi eval_phi_mul_eval_phi a b]
  simp only [Published2.KZ.crossingSeries, ha, hb]
  congr 2
  ext k
  rw [Canon.Jet.mk_taylor_mul analyticAt_const h₃, Canon.Jet.mk_taylor_const,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
    Canon.Jet.taylor_exp_smul, Associator.expSeries, PowerSeries.coeff_mk, smul_pow, smul_smul,
    smul_mul_assoc, mul_smul_comm, (hs.pow_right k).eq]
  simp

end Series

section Operators

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The matrices of the terms of a value of the associator. -/
private theorem map_eval_phi (a b : Module.End ℂ W) :
    PowerSeries.map (RingHomClass.toRingHom (mat W)) (Associator.eval drinfeldAssociator a b) =
      Associator.eval drinfeldAssociator (mat W a) (mat W b) := by
  ext1 k
  rw [PowerSeries.coeff_map]
  refine (congrArg _ (Bridge.KZ.coeff_eval_phi a b k)).trans
    (Eq.trans ?_ (Bridge.KZ.coeff_eval_phi _ _ k).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [RingHom.coe_coe, map_smul, map_list_prod, List.map_ofFn]
  congr 3
  funext i
  rw [Function.comp_apply]
  generalize f i = j
  fin_cases j <;> rfl

/-- The matrices of the terms of the value of a crossing. -/
private theorem map_crossingSeries {n : ℕ} (T : Fin (n + 1) → Fin (n + 1) → Module.End ℂ W)
    (s : Module.End ℂ W) (i : Fin n) :
    PowerSeries.map (RingHomClass.toRingHom (mat W)) (Published2.KZ.crossingSeries T s i) =
      Published2.KZ.crossingSeries (fun a b => mat W (T a b)) (mat W s) i := by
  have h (a b : Module.End ℂ W) :
      Associator.eval drinfeldAssociator a b * Associator.eval drinfeldAssociator b a = 1 :=
    PowerSeries.map_injective (RingHomClass.toRingHom (mat W)) (mat W).injective <| by
      rw [map_mul, map_eval_phi, map_eval_phi, eval_phi_mul_eval_phi, map_one]
  simp only [Published2.KZ.crossingSeries]
  rw [inverse_eval_phi h, inverse_eval_phi eval_phi_mul_eval_phi, map_mul, map_mul, map_eval_phi,
    map_eval_phi, map_smul, map_smul, map_sum]
  congr 2
  ext1 k
  simp [Associator.expSeries]

/-! ### Crossings at a complex parameter -/

/-- The exchange `s` after an exponential, conjugated by the associator. -/
private def crossing (s A B : Module.End ℂ W) (ℏ : ℂ) : Module.End ℂ W :=
  endPhi ((ℏ / (2 * Real.pi * Complex.I)) • B) ((ℏ / (2 * Real.pi * Complex.I)) • A) *
    (s * endExp ((ℏ / 2) • B)) *
  endPhi ((ℏ / (2 * Real.pi * Complex.I)) • A) ((ℏ / (2 * Real.pi * Complex.I)) • B)

variable (s A B : Module.End ℂ W)

/-- The matrix of a crossing. -/
private theorem mat_crossing (ℏ : ℂ) :
    let a := (2 * Real.pi * Complex.I : ℂ)⁻¹ • mat W A
    let b := (2 * Real.pi * Complex.I : ℂ)⁻¹ • mat W B
    mat W (crossing s A B ℏ) = complexPhi (ℏ • b) (ℏ • a) *
      (mat W s * NormedSpace.exp (ℏ • (2 : ℂ)⁻¹ • mat W B)) * complexPhi (ℏ • a) (ℏ • b) := by
  simp only [crossing, endPhi, endExp, map_mul, AlgEquiv.apply_symm_apply, map_smul,
    div_eq_mul_inv, mul_smul]

/-- The parameters for which a crossing is defined. -/
private theorem domain_eq :
    {ℏ : ℂ | NonResonance.IsNonResonant (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ • A))} ∩
      {ℏ : ℂ | NonResonance.IsNonResonant (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ • B))} =
    Canon.SimplePole.phiDomain ((2 * Real.pi * Complex.I : ℂ)⁻¹ • mat W A)
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ • mat W B) := by
  rw [← endNonResonant_eq, ← endNonResonant_eq, endNonResonant,
    endNonResonant, map_smul, map_smul]
  rfl

/-- The matrix of a crossing is holomorphic in the parameter. -/
private theorem differentiableOn_mat_crossing :
    DifferentiableOn ℂ (fun ℏ => mat W (crossing s A B ℏ))
      ({ℏ : ℂ | NonResonance.IsNonResonant (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ • A))} ∩
        {ℏ : ℂ | NonResonance.IsNonResonant (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ • B))}) := by
  simp only [mat_crossing, domain_eq]
  refine ((Canon.SimplePole.differentiableOn_complexPhi_smul _ _).mono ?_ |>.mul
    ((Canon.SimplePole.differentiable_exp_smul _).differentiableOn.const_mul _)).mul
    (Canon.SimplePole.differentiableOn_complexPhi_smul _ _)
  exact fun z hz => ⟨hz.2, hz.1⟩

variable {s A B} {n : ℕ} {T : Fin (n + 1) → Fin (n + 1) → Module.End ℂ W} {i : Fin n}

/-- The Taylor series of a crossing is the official series. -/
private theorem taylor_crossing (hs : Commute s B)
    (hA : ∑ j ∈ Finset.Iio i.castSucc, T j i.castSucc = A) (hB : T i.castSucc i.succ = B)
    (L : Module.End ℂ W →ₗ[ℂ] ℂ) (k : ℕ) :
    Canon.Jet.taylor (fun ℏ => L (crossing s A B ℏ)) k =
      L (PowerSeries.coeff k (Published2.KZ.crossingSeries T s i)) := by
  subst hA hB
  have hd := (differentiableOn_mat_crossing s (∑ j ∈ Finset.Iio i.castSucc, T j i.castSucc)
    (T i.castSucc i.succ)).analyticAt (z := 0) (by
      rw [domain_eq]
      exact (Canon.SimplePole.isOpen_phiDomain _ _).mem_nhds
        (Canon.SimplePole.zero_mem_phiDomain _ _))
  have h := Canon.Jet.taylor_clm
    (LinearMap.toContinuousLinearMap (L ∘ₗ (mat W).symm.toLinearEquiv.toLinearMap)) hd k
  have e := congrArg (PowerSeries.coeff k) (map_crossingSeries T s i)
  rw [crossingSeries_eq _ _ (hs.map (mat W)) rfl rfl, PowerSeries.coeff_map,
    PowerSeries.coeff_mk] at e
  refine Eq.trans ?_ (h.trans ?_)
  · simp
  · simp only [mat_crossing, map_sum]
    refine (congrArg _ e.symm).trans ?_
    simp

/-- A function is a linear function of the crossing exactly if it is holomorphic and near zero the
sum of the official series. -/
private theorem eqOn_crossing_iff (hs : Commute s B)
    (hA : ∑ j ∈ Finset.Iio i.castSucc, T j i.castSucc = A) (hB : T i.castSucc i.succ = B)
    (L : Module.End ℂ W →ₗ[ℂ] ℂ) (F : ℂ → ℂ) :
    let U := {ℏ : ℂ | NonResonance.IsNonResonant (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ • A))} ∩
      {ℏ : ℂ | NonResonance.IsNonResonant (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ • B))}
    EqOn F (fun ℏ => L (crossing s A B ℏ)) U ↔ DifferentiableOn ℂ F U ∧
      ∀ᶠ ℏ in 𝓝 (0 : ℂ), HasSum (fun k =>
        ℏ ^ k * L (PowerSeries.coeff k (Published2.KZ.crossingSeries T s i))) (F ℏ) := by
  intro U
  have hUe : U = _ := domain_eq A B
  have hU : IsOpen U := hUe ▸ Canon.SimplePole.isOpen_phiDomain _ _
  have h0 : (0 : ℂ) ∈ U := hUe ▸ Canon.SimplePole.zero_mem_phiDomain _ _
  have hU' : IsPreconnected U := by
    have h := isPreconnected_iInter_endNonResonant ![(2 * Real.pi * Complex.I : ℂ)⁻¹ • A,
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • B]
    simp only [endNonResonant_eq] at h
    convert h using 1
    ext z
    simp [U, Fin.forall_fin_two]
  have hd : DifferentiableOn ℂ (fun ℏ => L (crossing s A B ℏ)) U :=
    (differentiableOn_linearMap (L ∘ₗ (mat W).symm.toLinearEquiv.toLinearMap)
      (differentiableOn_mat_crossing s A B)).congr fun z _ => by simp
  have hsum : ∀ᶠ ℏ in 𝓝 (0 : ℂ), HasSum (fun k =>
      ℏ ^ k * L (PowerSeries.coeff k (Published2.KZ.crossingSeries T s i)))
        (L (crossing s A B ℏ)) := by
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 h0
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    refine (Complex.hasSum_taylorSeries_on_ball (hd.mono hrU) hz).congr_fun fun k => ?_
    rw [← taylor_crossing hs hA hB, Canon.Jet.taylor, sub_zero, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    ring
  constructor
  · intro h
    refine ⟨hd.congr h, ?_⟩
    filter_upwards [hsum, hU.mem_nhds h0] with z hz hzU
    rwa [h hzU]
  · rintro ⟨hF, hF'⟩
    refine (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd hU) hU' h0
      ?_
    filter_upwards [hF', hsum] with z h₁ h₂
    exact h₁.unique h₂

end Operators

section Braid

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {t : g ⊗[ℂ] g}

/-- The chord of a symmetric tensor does not depend on the order of its ends. -/
private theorem chord_comm (ht : TensorProduct.comm ℂ g g t = t) {n : ℕ} (a b : Fin n) :
    chord V t a b = chord V t b a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [chord, chord, if_neg h, if_neg h.symm,
      ← Canon.FiniteType.EnvelopingPower.placeTwo_comm_apply h.symm, ht]

/-- The exchange commutes with the chord of a symmetric tensor. -/
private theorem commute_exchange (ht : TensorProduct.comm ℂ g g t = t) {n : ℕ} (i : Fin (n - 1)) :
    Commute (exchange V i) (chord V t (left i) (right i)) := by
  rw [Commute, SemiconjBy, exchange_mul_chord, Equiv.swap_apply_left, Equiv.swap_apply_right,
    chord_comm ht]

variable [FiniteDimensional ℂ V]

/-- **The crossings behind a block of strands agree.** Let the tensor `t` be symmetric. Let `T` be a
family of operators such that those from the places before `j` to `j` add up to the chords from the
block `S` to the place `i`, and the one from `j` to `j + 1` is the chord of `i` and `i + 1`. A
function of `ℏ` is the value of the linear function `L` at `assocBraidFrom V t S i ℏ`, for all `ℏ`
at which the two operators are non-resonant, exactly if it is holomorphic there and near zero the
sum of the values of `L` at the terms of `Published2.KZ.crossingSeries`. -/
theorem eqOn_assocBraidFrom_iff (ht : TensorProduct.comm ℂ g g t = t) {n m : ℕ}
    (S : Finset (Fin n)) (i : Fin (n - 1))
    {T : Fin (m + 1) → Fin (m + 1) → Module.End ℂ (⨂[ℂ] _ : Fin n, V)} {j : Fin m}
    (hS : ∑ a ∈ Finset.Iio j.castSucc, T a j.castSucc = blockSum V t S {left i})
    (hT : T j.castSucc j.succ = chord V t (left i) (right i))
    (L : Module.End ℂ (⨂[ℂ] _ : Fin n, V) →ₗ[ℂ] ℂ) (F : ℂ → ℂ) :
    let U := {ℏ : ℂ | NonResonance.IsNonResonant
        (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ • blockSum V t S {left i}))} ∩
      {ℏ : ℂ | NonResonance.IsNonResonant
        (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ • chord V t (left i) (right i)))}
    EqOn F (fun ℏ => L (assocBraidFrom V t S i ℏ)) U ↔ DifferentiableOn ℂ F U ∧
      ∀ᶠ ℏ in 𝓝 (0 : ℂ), HasSum (fun k =>
        ℏ ^ k * L (PowerSeries.coeff k (Published2.KZ.crossingSeries T (exchange V i) j))) (F ℏ) :=
  eqOn_crossing_iff (commute_exchange ht i) hS hT L F

/-- **The crossings with the associator agree.** Let the tensor `t` be symmetric and `L` a linear
function of operators, for instance a matrix coefficient. A function of `ℏ` is the value of `L` at
`assocBraid V t i ℏ`, for all `ℏ` at which the chords to the place `i` from the places before it and
the chord of `i` and `i + 1` are non-resonant, exactly if it is holomorphic there and near zero the
sum of the values of `L` at the terms of `Published2.KZ.crossingSeries`. -/
theorem eqOn_assocBraid_iff (ht : TensorProduct.comm ℂ g g t = t) {n : ℕ} (i : Fin n)
    (L : Module.End ℂ (⨂[ℂ] _ : Fin (n + 1), V) →ₗ[ℂ] ℂ) (F : ℂ → ℂ) :
    let U := {ℏ : ℂ | NonResonance.IsNonResonant (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∑ a ∈ Finset.Iio i.castSucc, chord V t a i.castSucc))} ∩
      {ℏ : ℂ | NonResonance.IsNonResonant
        (ℏ • ((2 * Real.pi * Complex.I : ℂ)⁻¹ • chord V t i.castSucc i.succ))}
    EqOn F (fun ℏ => L (assocBraid V t i ℏ)) U ↔ DifferentiableOn ℂ F U ∧
      ∀ᶠ ℏ in 𝓝 (0 : ℂ), HasSum (fun k => ℏ ^ k *
        L (PowerSeries.coeff k (Published2.KZ.crossingSeries (chord V t) (exchange V i) i)))
          (F ℏ) := by
  have h : ∑ a ∈ Finset.Iio i.castSucc, chord V t a i.castSucc =
      blockSum V t (Finset.Iio (left (n := n + 1) i)) {left (n := n + 1) i} :=
    Finset.sum_congr rfl fun a _ => (Finset.sum_singleton _ _).symm
  rw [h]
  exact eqOn_assocBraidFrom_iff (n := n + 1) ht (Finset.Iio (left (n := n + 1) i)) i h rfl L F

end Braid

end Published2.Links.KZ
