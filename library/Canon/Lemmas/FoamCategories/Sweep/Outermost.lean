/-
The outermost point of an arc of a link outside the unit ball.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Interface
import Canon.Lemmas.FoamCategories.UnknottedArc

/-!
# The outermost point of an arc

An arc of a link runs outside the unit ball, and the rest of the link lies in the ball.  Seen from
the point at infinity, the outermost point of the arc is the nearest one; a short piece of the arc
around it runs across the direction of this point, and the rest of the arc stays away from it.

## Main definitions

* `FoamCat.SweepExists.inward x`: the point `x` outside the unit ball, seen from infinity.

## Main results

* `FoamCat.SweepExists.exists_top`: the outermost point and a frame.
* `FoamCat.SweepExists.exists_apart`: the rest of the arc stays away from it.
-/

open Knot Metric Set Real FloerLinks.SphereLoops
open scoped Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FoamCat.SweepExists

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The point `2 x / (‖x‖² - 1)`: it lies on the ray of `x`, and it runs to the origin as `x` runs
to infinity. -/
def inward (x : E₃) : E₃ := (2 / (‖x‖ ^ 2 - 1)) • x

/-- Points farther away have images closer to the origin. -/
theorem norm_inward_le {x : E₃} {M : ℝ} (h1 : 1 < ‖x‖) (hM : ‖x‖ ≤ M) :
    2 * M / (M ^ 2 - 1) ≤ ‖inward x‖ := by
  have hx : 0 < ‖x‖ ^ 2 - 1 := by nlinarith
  have hm : 0 < M ^ 2 - 1 := by nlinarith
  have h0 : 0 ≤ M := (norm_nonneg x).trans hM
  rw [inward, norm_smul, norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_div_iff₀ hm hx]
  nlinarith [mul_nonneg (sub_nonneg.2 hM) (by positivity : 0 ≤ M * ‖x‖ + 1)]

/-- Points outside the unit ball are determined by what is seen of them. -/
theorem injOn_inward : InjOn inward {x | 1 < ‖x‖} := by
  intro x (hx : 1 < ‖x‖) x' (hx' : 1 < ‖x'‖) e
  have h : 0 < ‖x‖ ^ 2 - 1 := by nlinarith
  have h' : 0 < ‖x'‖ ^ 2 - 1 := by nlinarith
  have e1 := congrArg norm e
  rw [inward, inward, norm_smul, norm_smul, norm_of_nonneg (by positivity),
    norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff h.ne' h'.ne'] at e1
  have e2 : (‖x'‖ - ‖x‖) * (‖x‖ * ‖x'‖ + 1) = 0 := by linear_combination e1 / 2
  have e3 : ‖x‖ = ‖x'‖ := by linarith [(mul_eq_zero.1 e2).resolve_right (by positivity)]
  rw [inward, inward, e3] at e
  exact smul_right_injective _ (div_pos two_pos h').ne' e

variable {n : ℕ} {L : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ}

/-- The outermost point of an arc, with a frame: the arc runs there in the third direction. -/
theorem exists_top (hab : a < b) (hper : b < a + 2 * π) (hout : ∀ θ ∈ Ioo a b, 1 < ‖L i θ‖)
    (hoff : ∀ j θ, OffArc i a b j θ → ‖L j θ‖ ≤ 1) :
    ∃ (B : OrthonormalBasis (Fin 3) ℝ E₃) (θ₀ r M : ℝ), 0 < r ∧ 1 < M ∧ L i θ₀ = M • B 0 ∧
      Icc (θ₀ - r) (θ₀ + r) ⊆ Ioo a b ∧ (∀ θ ∈ Ioo a b, ‖L i θ‖ ≤ M) ∧
      ∀ θ ∈ Icc (θ₀ - r) (θ₀ + r), ⟪B 2, L i θ⟫ * deriv (fun s => ‖L i s‖ ^ 2) θ <
        (‖L i θ‖ ^ 2 - 1) * ⟪B 2, deriv (L i) θ⟫ := by
  have hLc : Continuous (L i) := (L.contDiff i).continuous
  obtain ⟨θ₀, hθ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le)
    hLc.norm.continuousOn
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hM : 1 < ‖L i θ₀‖ := (hout _ hmid).trans_le (hmax (Ioo_subset_Icc_self hmid))
  have ha : ‖L i a‖ ≤ 1 := by
    rw [← L.periodic i a]
    exact hoff i _ (Or.inr ⟨hper.le, le_rfl⟩)
  have hb : ‖L i b‖ ≤ 1 := hoff i _ (Or.inr ⟨le_rfl, hper.le⟩)
  have hmem : θ₀ ∈ Ioo a b := ⟨hθ₀.1.lt_of_ne (by rintro rfl; linarith),
    hθ₀.2.lt_of_ne (by rintro rfl; linarith)⟩
  have hd : ∀ θ, HasDerivAt (fun s => ‖L i s‖ ^ 2) (2 * ⟪L i θ, deriv (L i) θ⟫) θ := fun θ =>
    (((L.contDiff i).differentiable (by simp) θ).hasDerivAt).norm_sq
  have horth : ⟪L i θ₀, deriv (L i) θ₀⟫ = 0 := by
    have h : IsLocalMax (fun s => ‖L i s‖ ^ 2) θ₀ := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
      exact pow_le_pow_left₀ (norm_nonneg _) (hmax (Ioo_subset_Icc_self hs)) 2
    have := h.hasDerivAt_eq_zero (hd θ₀)
    linarith
  have hx0 := (zero_lt_one.trans hM).ne'
  have hx1 := norm_ne_zero_iff.2 (L.deriv_ne_zero i θ₀)
  let v : Fin 3 → E₃ := ![‖L i θ₀‖⁻¹ • L i θ₀, 0, ‖deriv (L i) θ₀‖⁻¹ • deriv (L i) θ₀]
  have hv : Orthonormal ℝ (({0, 2} : Set (Fin 3)).domRestrict v) := by
    have h02 : ⟪v 0, v 2⟫ = 0 := by simp [v, inner_smul_left, inner_smul_right, horth]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl | rfl⟩
      · exact norm_smul_inv_norm (norm_ne_zero_iff.1 hx0)
      · exact norm_smul_inv_norm (norm_ne_zero_iff.1 hx1)
    · rintro ⟨k, rfl | rfl⟩ ⟨l, rfl | rfl⟩ hkl
      exacts [absurd rfl hkl, h02, (real_inner_comm _ _).trans h02, absurd rfl hkl]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hB0 : L i θ₀ = ‖L i θ₀‖ • B 0 := by
    rw [hB 0 (by simp)]
    exact (smul_inv_smul₀ hx0 _).symm
  have hB2 : deriv (L i) θ₀ = ‖deriv (L i) θ₀‖ • B 2 := by
    rw [hB 2 (by simp)]
    exact (smul_inv_smul₀ hx1 _).symm
  have hpos : 0 < (‖L i θ₀‖ ^ 2 - 1) * ⟪B 2, deriv (L i) θ₀⟫ -
      ⟪B 2, L i θ₀⟫ * (2 * ⟪L i θ₀, deriv (L i) θ₀⟫) := by
    rw [horth, hB2, inner_smul_right, real_inner_self_eq_norm_sq, B.norm_eq_one]
    have := norm_pos_iff.2 (L.deriv_ne_zero i θ₀)
    have h1 : 0 < ‖L i θ₀‖ ^ 2 - 1 := by nlinarith
    simpa using mul_pos h1 this
  have hc : Continuous fun θ => (‖L i θ‖ ^ 2 - 1) * ⟪B 2, deriv (L i) θ⟫ -
      ⟪B 2, L i θ⟫ * (2 * ⟪L i θ, deriv (L i) θ⟫) := by
    have := (L.contDiff i).continuous_deriv (by simp)
    fun_prop
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem (isOpen_Ioo.mem_nhds hmem) (hc.continuousAt.eventually (lt_mem_nhds hpos)))
  rw [Real.closedBall_eq_Icc] at hsub
  refine ⟨B, θ₀, r, ‖L i θ₀‖, hr, hM, hB0, fun θ hθ => (hsub hθ).1,
    fun θ hθ => hmax (Ioo_subset_Icc_self hθ), fun θ hθ => ?_⟩
  rw [(hd θ).deriv]
  exact sub_pos.1 (hsub hθ).2

/-- Off the outermost point the images stay away from its image. -/
theorem exists_apart (hab : a < b) (hper : b < a + 2 * π) (hout : ∀ θ ∈ Ioo a b, 1 < ‖L i θ‖)
    {e : E₃} (he : ‖e‖ = 1) {θ₀ r M : ℝ} (hr : 0 < r) (hM : 1 < M) (htop : L i θ₀ = M • e)
    (hsub : Icc (θ₀ - r) (θ₀ + r) ⊆ Ioo a b) (hle : ∀ θ ∈ Ioo a b, ‖L i θ‖ ≤ M) :
    ∃ κ > 0, ∀ θ ∈ Ioo a b, θ ∉ Icc (θ₀ - r) (θ₀ + r) →
      κ ≤ ‖inward (L i θ) - (2 * M / (M ^ 2 - 1)) • e‖ := by
  have hLc : Continuous (L i) := (L.contDiff i).continuous
  have hθ₀ : θ₀ ∈ Ioo a b := hsub ⟨by linarith, by linarith⟩
  have hm : 0 < M ^ 2 - 1 := by nlinarith
  have h1 : ∀ θ ∈ Icc a b, 1 ≤ ‖L i θ‖ := by
    have : closure (Ioo a b) ⊆ {θ | 1 ≤ ‖L i θ‖} :=
      closure_minimal (fun θ hθ => (hout θ hθ).le) (isClosed_le continuous_const hLc.norm)
    rwa [closure_Ioo hab.ne] at this
  set F : ℝ → ℝ := fun θ => ‖(2 : ℝ) • L i θ - ((‖L i θ‖ ^ 2 - 1) * (2 * M / (M ^ 2 - 1))) • e‖
  have hF : Continuous F := by fun_prop
  obtain ⟨θ₁, hθ₁, hmin⟩ := (isCompact_Icc.diff isOpen_Ioo).exists_isMinOn
    (s := Icc a b \ Ioo (θ₀ - r) (θ₀ + r)) ⟨a, ⟨le_rfl, hab.le⟩, fun h => by
      have := (hsub ⟨le_rfl, by linarith⟩).1
      linarith [h.1]⟩ hF.continuousOn
  have hpos : 0 < F θ₁ := by
    refine norm_pos_iff.2 fun h => hθ₁.2 ?_
    have h2 := h1 θ₁ hθ₁.1
    have hw : 0 ≤ ‖L i θ₁‖ ^ 2 - 1 := by nlinarith
    have h3 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_smul, norm_smul, he, mul_one, norm_two, norm_of_nonneg (by positivity),
      mul_div_assoc', eq_div_iff hm.ne'] at h3
    have h4 : ‖L i θ₁‖ = M := by
      have : (M - ‖L i θ₁‖) * (M * ‖L i θ₁‖ + 1) = 0 := by linear_combination h3 / 2
      linarith [(mul_eq_zero.1 this).resolve_right (by positivity)]
    have h5 : L i θ₁ = L i θ₀ := by
      rw [htop, ← inv_smul_smul₀ (two_ne_zero (α := ℝ)) (L i θ₁), sub_eq_zero.1 h, h4, smul_smul]
      congr 1
      field_simp
    rw [SweepAround.Witnesses.injOn_of_lt L i hper hθ₁.1 (Ioo_subset_Icc_self hθ₀) h5]
    exact ⟨by linarith, by linarith⟩
  refine ⟨F θ₁ / (M ^ 2 - 1), by positivity, fun θ hθ hθ' => ?_⟩
  have hw : 0 < ‖L i θ‖ ^ 2 - 1 := by nlinarith [hout θ hθ]
  have e1 : inward (L i θ) - (2 * M / (M ^ 2 - 1)) • e = (‖L i θ‖ ^ 2 - 1)⁻¹ •
      ((2 : ℝ) • L i θ - ((‖L i θ‖ ^ 2 - 1) * (2 * M / (M ^ 2 - 1))) • e) := by
    rw [smul_sub, smul_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul, inward,
      inv_mul_eq_div]
  rw [e1, norm_smul, norm_inv, norm_of_nonneg hw.le, ← div_eq_inv_mul]
  exact div_le_div₀ (norm_nonneg _) (hmin ⟨Ioo_subset_Icc_self hθ, fun h =>
    hθ' (Ioo_subset_Icc_self h)⟩) hw (by nlinarith [hle θ hθ, norm_nonneg (L i θ)])

end FoamCat.SweepExists

end
