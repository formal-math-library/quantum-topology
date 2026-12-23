/-
Smooth functions with support near an irreducible class of the moduli space of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.EntryFunction
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth functions with support near an irreducible class

Two quadruples of unit quaternions are conjugate exactly when some linear equations have a solution.
The determinant of these equations is a function on the moduli space of genus two that is polynomial
in the representation and vanishes at one class only, so there are smooth functions of it with
support near this class.

## Main definitions

* `FurtherTheory.Faithful.Tip.intertwiner`: the linear equations.

## Main results

* `FurtherTheory.Faithful.exists_cutoff`: the smooth functions.
-/

open Quaternion Filter Topology FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

namespace Tip

variable {a b : Quadruple} {k : ℍ[ℝ]}

/-- Linear equations for a quaternion `q` that hold when `a x * q = q * b x` for all `x`. -/
def intertwiner (b a : Quadruple) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  ∑ x, ((2 : ℝ) • LinearMap.id - LinearMap.mulLeftRight ℝ (star (a x), b x) -
    LinearMap.mulLeftRight ℝ (a x, star (b x)))

theorem intertwiner_apply (b a : Quadruple) (q : ℍ[ℝ]) : intertwiner b a q =
    ∑ x, ((2 : ℝ) • q - star (a x) * q * b x - a x * q * star (b x)) := by
  simp [intertwiner]

/-- The equations have a solution for equal quadruples. -/
theorem det_intertwiner_self (hb : IsUnitary b) : LinearMap.det (intertwiner b b) = 0 := by
  by_contra h
  have h1 : intertwiner b b 1 = 0 := by
    rw [intertwiner_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [mul_one, mul_one, star_mul_of_norm (hb x), mul_star_of_norm (hb x), two_smul]
    abel
  exact one_ne_zero ((LinearMap.equivOfDetNeZero _ h).injective (h1.trans (map_zero _).symm))

/-- If the equations have a solution, the quadruples are conjugate. -/
theorem exists_conjQuad_eq_of_det (ha : IsUnitary a) (hb : IsUnitary b)
    (h : LinearMap.det (intertwiner b a) = 0) : ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ conjQuad k b = a := by
  obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
  rw [LinearMap.mem_ker, intertwiner_apply] at hq
  have h1 : ∀ u : ℍ[ℝ], ‖u‖ = ‖q‖ → ‖q - u‖ ^ 2 = 2 * inner ℝ q (q - u) := fun u hu => by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hu]
    ring
  have h2 : ∀ x, ‖star (a x) * q * b x‖ = ‖q‖ ∧ ‖a x * q * star (b x)‖ = ‖q‖ := fun x => by
    simp [ha x, hb x]
  have h3 : ∑ x, (‖q - star (a x) * q * b x‖ ^ 2 + ‖q - a x * q * star (b x)‖ ^ 2) = 0 := by
    have h4 := congrArg (fun v => 2 * inner ℝ q v) hq
    simp only [inner_sum, inner_zero_right, mul_zero, Finset.mul_sum] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [h1 _ (h2 x).1, h1 _ (h2 x).2, ← mul_add, ← inner_add_right, two_smul]
    congr 2
    abel
  have h5 : ∀ x, a x * q = q * b x := fun x => by
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by positivity).1 h3 x
      (Finset.mem_univ x)
    have h7 : q - star (a x) * q * b x = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]
      nlinarith [sq_nonneg ‖q - star (a x) * q * b x‖, sq_nonneg ‖q - a x * q * star (b x)‖]
    calc a x * q = a x * (star (a x) * q * b x) := by rw [← sub_eq_zero.1 h7]
      _ = q * b x := by rw [← mul_assoc, ← mul_assoc, mul_star_of_norm (ha x), one_mul]
  have hk : ‖‖q‖⁻¹ • q‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hq0
  refine ⟨‖q‖⁻¹ • q, hk, funext fun x => ?_⟩
  rw [conjQuad, smul_mul_assoc, ← h5 x, ← mul_smul_comm, mul_assoc, mul_star_of_norm hk, mul_one]

/-- The determinant of the equations depends only on the class. -/
theorem det_intertwiner_conjQuad (hk : ‖k‖ = 1) (b a : Quadruple) :
    LinearMap.det (intertwiner b (conjQuad k a)) = LinearMap.det (intertwiner b a) := by
  have h1 : intertwiner b (conjQuad k a) =
      LinearMap.mulLeft ℝ k ∘ₗ intertwiner b a ∘ₗ LinearMap.mulLeft ℝ (star k) := by
    refine LinearMap.ext fun q => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, intertwiner_apply, Finset.mul_sum,
      conjQuad]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_sub, mul_smul_comm, ← mul_assoc, mul_star_of_norm hk, one_mul, star_mul,
      star_star]
  rw [h1, LinearMap.det_comp, LinearMap.det_comp, mul_left_comm, ← LinearMap.det_comp,
    ← LinearMap.mulLeft_mul, mul_star_of_norm hk, LinearMap.mulLeft_one, LinearMap.det_id, mul_one]

theorem contDiff_det_intertwiner (b : Quadruple) :
    ContDiff ℝ ∞ fun a => LinearMap.det (intertwiner b a) := by
  let e := Module.finBasis ℝ ℍ[ℝ]
  simp only [← LinearMap.det_toMatrix e, Matrix.det_apply', LinearMap.toMatrix_apply]
  refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => ?_)
  refine (LinearMap.toContinuousLinearMap (e.coord (σ i))).contDiff.comp ?_
  simp only [intertwiner_apply]
  refine ContDiff.sum fun x _ => (contDiff_const.sub (((contDiff_star.comp
    (contDiff_apply ℝ _ x)).mul contDiff_const).mul contDiff_const)).sub
      (((contDiff_apply ℝ _ x).mul contDiff_const).mul contDiff_const)

/-- A function of the class that is smooth in the quadruple is smooth in the matrix entries. -/
theorem isEntrySmoothAt_of_quad {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (t : T)
    {ρ : Rep} {G : SpecialUnitaryModuli 2 2 0 → ℝ} {F : Quadruple → ℝ}
    (hG : ∀ ρ : Rep, G (Quotient.mk'' ρ) = F (quad ρ)) (hF : ContDiffAt ℝ ∞ F (quad ρ)) :
    IsEntrySmoothAt (fun (_ : T) ρ => G (Quotient.mk'' ρ)) t ρ := by
  let A : (Fin 2 × Fin 2 → Fin 2 → Fin 2 → ℂ) → Quadruple := fun e x => ofMatrixCLM (.of (e x))
  have hA : ContDiff ℝ ∞ A := contDiff_pi.2 fun x =>
    ofMatrixCLM.contDiff.comp (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) x)
  exact ⟨fun y => F (A y.2), ContDiffAt.comp (g := F) (t, entries ρ) hF
    (hA.comp contDiff_snd).contDiffAt, Eventually.of_forall fun y => hG y.2⟩

end Tip

open Tip

/-- **Smooth functions with support near an irreducible class.** -/
theorem exists_cutoff (Q : QuantumModuli 2 2 0) {O : Set (SpecialUnitaryModuli 2 2 0)}
    (hO : IsOpen O) {m : SpecialUnitaryModuli 2 2 0} (hm : m ∈ O)
    (hi : m ∈ irreducibleModuli 2 2 0) :
    ∃ (f : SpecialUnitaryModuli 2 2 0 → ℝ) (L : ℝ), Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ᶠ x in 𝓝 m, f x = 1) ∧
      (∃ K ⊆ O ∩ irreducibleModuli 2 2 0, IsClosed K ∧ ∀ x ∉ K, f x = 0) ∧
      Q.IsSmoothFunction (fun x : irreducibleModuli 2 2 0 => f x) ∧
      ∀ ρ ρ' : Rep,
        |f (Quotient.mk'' ρ) - f (Quotient.mk'' ρ')| ≤ L * ‖quad ρ - quad ρ'‖ := by
  obtain ⟨ρ₀, rfl⟩ := isOpenQuotientMap_mk.surjective m
  let E : Quadruple → ℝ := fun a => LinearMap.det (intertwiner (quad ρ₀) a) ^ 2
  have hE : ContDiff ℝ ∞ E := (contDiff_det_intertwiner _).pow 2
  have hmk : ∀ (F : ℝ → ℝ) (ρ : Rep), F (E (quad (Quotient.out
      (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0)))) = F (E (quad ρ)) := fun F ρ => by
    obtain ⟨k, hk, h⟩ := mk_eq_iff.1 (Quotient.out_eq' (Quotient.mk'' ρ :
      SpecialUnitaryModuli 2 2 0))
    simp only [E, ← h, det_intertwiner_conjQuad hk]
  have hcont : ∀ F : ℝ → ℝ, Continuous F →
      Continuous fun x : SpecialUnitaryModuli 2 2 0 => F (E (quad (Quotient.out x))) := fun F hF =>
    isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
      (((hF.comp hE.continuous).comp continuous_quad).congr fun ρ => (hmk F ρ).symm)
  have hU : IsOpen (O ∩ irreducibleModuli 2 2 0) := hO.inter isOpen_irreducibleModuli
  obtain ⟨δ, hδ, h⟩ := hU.isClosed_compl.isCompact.exists_forall_le'
    (hcont id continuous_id).continuousOn (a := 0) fun x hx => by
      obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective x
      refine (sq_pos_iff.2 fun h0 => hx ?_).trans_eq (hmk id ρ).symm
      exact mk_eq_iff.2 (exists_conjQuad_eq_of_det (isUnitary_quad ρ) (isUnitary_quad ρ₀) h0) ▸
        ⟨hm, hi⟩
  let F : ℝ → ℝ := fun s => Real.smoothTransition (2 - 3 / δ * s)
  have hF : ContDiff ℝ ∞ F :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hδ' : 3 / δ * δ = 3 := div_mul_cancel₀ 3 hδ.ne'
  have hδ3 : 0 < 3 / δ := by positivity
  obtain ⟨L, hL⟩ := (hF.comp hE).contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : Quadruple) 1) (isCompact_closedBall 0 1)
  have hb : ∀ ρ : Rep, quad ρ ∈ Metric.closedBall 0 1 := fun ρ => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun x => (isUnitary_quad ρ x).le
  let f : SpecialUnitaryModuli 2 2 0 → ℝ := fun x => F (E (quad (Quotient.out x)))
  have hf : ∀ ρ, f (Quotient.mk'' ρ) = (F ∘ E) (quad ρ) := hmk F
  refine ⟨f, L, hcont F hF.continuous,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_,
    ⟨{x | E (quad (Quotient.out x)) ≤ 2 / 3 * δ}, fun x hx => ?_,
      isClosed_le (hcont id continuous_id) continuous_const, fun x hx => ?_⟩, fun x => ?_,
    fun ρ ρ' => ?_⟩
  · have h0 : E (quad ρ₀) = 0 := by simp [E, det_intertwiner_self (isUnitary_quad ρ₀)]
    have h1 : E (quad (Quotient.out (Quotient.mk'' ρ₀ : SpecialUnitaryModuli 2 2 0))) < δ / 3 :=
      ((hmk id ρ₀).trans h0).trans_lt (by positivity)
    filter_upwards [(hcont id continuous_id).continuousAt.eventually (gt_mem_nhds h1)] with x hx
    refine Real.smoothTransition.one_of_one_le ?_
    have := mul_lt_mul_of_pos_left hx hδ3
    simp only [id] at this
    linarith
  · by_contra h1
    have h2 := h x h1
    simp only [id] at h2
    linarith [Set.mem_ofPred.1 hx]
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have := mul_lt_mul_of_pos_left (not_le.1 hx) hδ3
    linarith
  · let := Q.charted
    obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective x
    exact ((isEntrySmoothAt_of_quad (0 : ℝ) hf (hF.comp hE).contDiffAt).contMDiffAt
      (G := fun _ => f) Q.smooth_iff two_pos).comp ρ.toModuli
        (contMDiffAt_const.prodMk contMDiffAt_id)
  · rw [hf, hf]
    simpa [dist_eq_norm] using hL.dist_le_mul _ (hb ρ) _ (hb ρ')

end FurtherTheory.Faithful
