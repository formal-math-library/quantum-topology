/-
Slices transversal to a family with a kink.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Slices transversal to a family with a kink

A function of two groups of variables has a derivative that depends only on the first group and is
injective there.  On a complex line transversal to the image of the derivative the first group of
variables is small compared with the second, and so are the changes of functions of the same kind.

## Main results

* `FurtherTheory.Faithful.exists_transversal`: a transversal line.
* `FurtherTheory.Faithful.eventually_lt_of_slice`: the estimate on it.
-/

open Filter Topology Module
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A real subspace of codimension two has a transversal complex line. -/
theorem exists_transversal [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {L : E →L[ℝ] V}
    (hL : Function.Injective L) (h : finrank ℝ E + 1 < finrank ℝ V) :
    ∃ v : V, ∀ (a : ℂ) t, a • v = L t → a = 0 ∧ t = 0 := by
  have h1 : ContDiff ℝ 1 fun x : ℝ × E => Complex.exp (x.1 * Complex.I) • L x.2 :=
    (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp).smul
      (L.contDiff.comp contDiff_snd)
  obtain ⟨v, hv⟩ := (h1.dense_compl_range_of_finrank_lt_finrank (by
    rwa [finrank_prod, finrank_self, add_comm])).nonempty
  refine ⟨v, fun a t hat => ?_⟩
  have ha : a = 0 := by
    by_contra ha
    refine hv ⟨(-a.arg, ‖a‖⁻¹ • t), ?_⟩
    have h2 : Complex.exp (((-a.arg : ℝ) : ℂ) * Complex.I) * ((‖a‖⁻¹ : ℝ) : ℂ) * a = 1 := by
      conv_lhs => arg 2; rw [← Complex.norm_mul_exp_arg_mul_I a]
      rw [mul_assoc, ← mul_assoc ((‖a‖⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 ha), Complex.ofReal_one, one_mul, ← Complex.exp_add]
      simp
    show Complex.exp (((-a.arg : ℝ) : ℂ) * Complex.I) • L (‖a‖⁻¹ • t) = v
    rw [map_smul, ← hat, ← Complex.coe_smul, smul_smul, smul_smul, h2, one_smul]
  exact ⟨ha, hL (by rw [← hat, ha, zero_smul, map_zero])⟩

/-- A linear map that vanishes on the second group of variables depends on the first one. -/
theorem apply_eq_of_forall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : E × E' →L[ℝ] X} (hA : ∀ η, A (0, η) = 0) (y : E × E') : A y = A (y.1, 0) := by
  rw [← add_zero (A (y.1, 0)), ← hA y.2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- **The estimate on a transversal line**: where `F` takes a value on the line the growth of a
function with a kink is larger than the change of a function without. -/
theorem eventually_lt_of_slice [FiniteDimensional ℝ E] {F : E × E' → V} {F' : E × E' →L[ℝ] V}
    (hF : HasFDerivAt F F' 0) (hF0 : ∀ η, F' (0, η) = 0) {v : V}
    (hv : ∀ (a : ℂ) t, a • v = F' (t, 0) → a = 0 ∧ t = 0) {φ ψ κ : E × E' → ℝ}
    {φ' ψ' : E × E' →L[ℝ] ℝ} (hφ : HasFDerivAt φ φ' 0) (hφ0 : ∀ η, φ' (0, η) = 0)
    (hψ : HasFDerivAt ψ ψ' 0) (hψ0 : ∀ η, ψ' (0, η) = 0) {c : ℝ} (hc : 0 < c)
    (hκ : ∀ᶠ y in 𝓝 0, c * ‖y.2‖ ≤ κ y) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ y in 𝓝 0, ∀ a : ℂ, a ≠ 0 → F y = F 0 + a • v → ψ 0 - ψ y < ζ * (κ y + φ y - φ 0) := by
  -- the coefficients are controlled by their image
  let Ψ : ℂ × E →L[ℝ] V :=
    ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).comp
      (ContinuousLinearMap.fst ℝ ℂ E) -
      F'.comp ((ContinuousLinearMap.inl ℝ E E').comp (ContinuousLinearMap.snd ℝ ℂ E))
  have hΨ : ∀ a t, Ψ (a, t) = a • v - F' (t, 0) := fun a t => by simp [Ψ]
  obtain ⟨K, hK, hΨK⟩ := (Ψ.toLinearMap.injective_iff_antilipschitz).1
    ((injective_iff_map_eq_zero Ψ).2 fun x hx => by
      obtain ⟨h1, h2⟩ := hv x.1 x.2 (sub_eq_zero.1 ((hΨ x.1 x.2).symm.trans hx))
      exact Prod.ext h1 h2)
  have hK0 : (0 : ℝ) < K := hK
  -- the size of the errors
  set D := ‖ψ'‖ + 1 + ζ * (‖φ'‖ + 1) with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨δ, hδ, hδ1, hδD⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ * D < ζ * c := by
    refine ⟨min (1 / 2) (ζ * c / (2 * D)), by positivity,
      (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos hζ hc) hD0]
  filter_upwards [hF.isLittleO.def (div_pos hδ hK0), hφ.isLittleO.def hδ, hψ.isLittleO.def hδ, hκ]
    with y h1 h2 h3 h4 a ha hy
  rw [sub_zero] at h1 h2 h3
  rw [hy, add_sub_cancel_left, apply_eq_of_forall hF0, ← hΨ] at h1
  have h5 : ‖(a, y.1)‖ ≤ δ * ‖y‖ := by
    refine (Ψ.bound_of_antilipschitz hΨK (a, y.1)).trans
      ((mul_le_mul_of_nonneg_left h1 hK0.le).trans_eq ?_)
    field_simp
  have h6 : 0 < ‖y‖ := by
    by_contra h0
    have h7 := (norm_fst_le (a, y.1)).trans (h5.trans (mul_nonpos_of_nonneg_of_nonpos hδ.le
      (not_lt.1 h0)))
    exact ha (norm_le_zero_iff.1 h7)
  have h7 : ‖y.1‖ ≤ δ * ‖y‖ := (norm_snd_le (a, y.1)).trans h5
  have h8 : ‖y‖ = ‖y.2‖ := by
    rw [Prod.norm_def] at h6 h7 ⊢
    refine max_eq_right (le_of_not_gt fun h0 => ?_)
    rw [max_eq_left h0.le] at h6 h7
    nlinarith
  have h9 : ∀ (A : E × E' →L[ℝ] ℝ), (∀ η, A (0, η) = 0) → |A y| ≤ ‖A‖ * (δ * ‖y‖) := fun A hA => by
    rw [apply_eq_of_forall hA, ← Real.norm_eq_abs]
    refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg A))
    rwa [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  have h10 := abs_le.1 (h9 φ' hφ0)
  have h11 := abs_le.1 (h9 ψ' hψ0)
  rw [Real.norm_eq_abs] at h2 h3
  have h12 := abs_le.1 h2
  have h13 := abs_le.1 h3
  rw [← h8] at h4
  have h14 : ψ 0 - ψ y ≤ δ * (‖ψ'‖ + 1) * ‖y‖ := by linarith [h11.1, h13.1]
  have h15 : ζ * ((c - δ * (‖φ'‖ + 1)) * ‖y‖) ≤ ζ * (κ y + φ y - φ 0) :=
    mul_le_mul_of_nonneg_left (by linarith [h10.1, h12.1]) hζ.le
  refine h14.trans_lt (lt_of_lt_of_le ?_ h15)
  rw [← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ h6
  rw [hD] at hδD
  linarith

end FurtherTheory.Faithful
