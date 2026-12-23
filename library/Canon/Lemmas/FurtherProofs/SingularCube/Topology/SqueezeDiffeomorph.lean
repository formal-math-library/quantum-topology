/-
The contraction of the picture of a crossing agrees on a ball with a diffeomorphism.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Squeeze

/-!
# The contraction of the picture of a crossing as a diffeomorphism

In other coordinates the contraction is linear and the two arcs lie on two lines.  So it extends
from a ball to a diffeomorphism which keeps the arcs.

## Main results

* `FurtherProofs.SingularCube.norm_squeeze_le`: the contraction carries the unit ball into itself.
* `FurtherProofs.SingularCube.exists_diffeomorph_squeeze`: the diffeomorphism.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- The heights of the arcs change less than the squares of the coordinates. -/
private theorem abs_pictureHeight_sub_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (u : ℝ) :
    |pictureHeight u - pictureHeight (s * u)| ≤ (1 - s ^ 2) * u ^ 2 := by
  have h := abs_sq_pictureHeight_sub_le u (s * u)
  have hu : 1 / 2 ≤ pictureHeight u := by
    nlinarith [one_le_four_mul_sq_pictureHeight u, pictureHeight_pos u]
  have hv : 1 / 2 ≤ pictureHeight (s * u) := by
    nlinarith [one_le_four_mul_sq_pictureHeight (s * u), pictureHeight_pos (s * u)]
  have hs : s ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < pictureHeight u + pictureHeight (s * u)),
    show u ^ 2 - (s * u) ^ 2 = (1 - s ^ 2) * u ^ 2 by ring,
    abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg u))] at h
  nlinarith [abs_nonneg (pictureHeight u - pictureHeight (s * u))]

/-- **The contraction carries the unit ball into itself.** -/
theorem norm_squeeze_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ ≤ 1) : ‖squeeze s p‖ ≤ ‖p‖ := by
  have ha := abs_pictureHeight_sub_le h0 h1 ((p 1 + p 2) / 2)
  have hb := abs_pictureHeight_sub_le h0 h1 ((p 2 - p 1) / 2)
  have hs : s ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have hn : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≤ 1 := by
    have := pow_le_one₀ (norm_nonneg p) hp (n := 2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have hT : 0 ≤ p 1 ^ 2 + p 2 ^ 2 := by positivity
  have hx : |squeeze s p 0| ≤ |p 0| + (1 - s ^ 2) * (p 1 ^ 2 + p 2 ^ 2) / 2 := by
    rw [abs_le] at ha hb ⊢
    have h2 := neg_abs_le (p 0)
    have h3 := le_abs_self (p 0)
    have h4 : squeeze s p 0 = p 0 - (pictureHeight ((p 1 + p 2) / 2) -
        pictureHeight (s * ((p 1 + p 2) / 2))) + (pictureHeight ((p 2 - p 1) / 2) -
          pictureHeight (s * ((p 2 - p 1) / 2))) := by
      simp only [squeeze, PiLp.toLp_apply, Matrix.cons_val_zero]
      ring
    rw [h4]
    constructor <;> linarith
  have h5 : |p 0| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h6 : |p 0| ^ 2 = p 0 ^ 2 := sq_abs _
  have h7 : squeeze s p 1 = s * p 1 := rfl
  have h8 : squeeze s p 2 = s * p 2 := rfl
  set m := 1 - s ^ 2 with hm
  set T := p 1 ^ 2 + p 2 ^ 2 with hT'
  have h9 : m * T ≤ T := mul_le_of_le_one_left hT (by linarith [sq_nonneg s])
  have h10 : 0 ≤ m * T := mul_nonneg (by linarith) hT
  have h11 : squeeze s p 0 ^ 2 ≤ (|p 0| + m * T / 2) ^ 2 := by
    rw [← sq_abs (squeeze s p 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h12 : 0 ≤ m * T * (1 - |p 0| - m * T / 4) := mul_nonneg h10 (by nlinarith [abs_nonneg (p 0)])
  have h13 : (s * p 1) ^ 2 + (s * p 2) ^ 2 = T - m * T := by
    rw [hm, hT']
    ring
  rw [h7, h8]
  linarith

/-- The heights of the arcs over a point of the plane. -/
private def heights (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  pictureHeight ((p 1 + p 2) / 2) - pictureHeight ((p 2 - p 1) / 2)

private theorem contDiff_heights : ContDiff ℝ ∞ heights := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i :=
    contDiff_piLp_apply 2
  exact (contDiff_pictureHeight.comp (((hc 1).add (hc 2)).div_const 2)).sub
    (contDiff_pictureHeight.comp (((hc 2).sub (hc 1)).div_const 2))

/-- Space with the arcs on two lines. -/
private def shear (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + (c * heights p) • EuclideanSpace.single 0 1

private theorem contDiff_shear (c : ℝ) : ContDiff ℝ ∞ (shear c) :=
  contDiff_id.add ((contDiff_const.mul contDiff_heights).smul contDiff_const)

private theorem heights_shear (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    heights (shear c p) = heights p := by
  simp [heights, shear]

private theorem shear_shear (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shear (-c) (shear c p) = p := by
  rw [shear, heights_shear, shear]
  module

/-- The contraction towards the first axis. -/
private def contract (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  c • p + ((1 - c) * p 0) • EuclideanSpace.single 0 1

private theorem contract_zero (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : contract c p 0 = p 0 := by
  simp [contract]
  ring

private theorem contract_contract {c : ℝ} (hc : c ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    contract c⁻¹ (contract c p) = p := by
  ext i
  fin_cases i
  · simp [contract_zero]
  · simp [contract, hc]
  · simp [contract, hc]

private theorem contDiff_contract : ContDiff ℝ ∞ (Function.uncurry contract) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 0 :=
    (contDiff_piLp_apply 2).comp contDiff_snd
  exact (contDiff_fst.smul contDiff_snd).add
    (((contDiff_const.sub contDiff_fst).mul h).smul contDiff_const)

private theorem bijective_fderiv_contract {c : ℝ} (hc : c ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (fderiv ℝ (contract c) p) := by
  have h : contract c = (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
      (1 - c) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    funext fun p => by simp [contract, mul_smul]
  rw [h, ContinuousLinearMap.fderiv, ← h]
  exact Function.bijective_iff_has_inverse.2 ⟨contract c⁻¹, contract_contract hc, fun q => by
    simpa using contract_contract (inv_ne_zero hc) q⟩

private theorem squeeze_eq (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    squeeze s p = shear 1 (contract s (shear (-1) p)) := by
  ext i
  fin_cases i
  · simp [squeeze, shear, heights, contract]
    ring_nf
  · simp [squeeze, shear, contract]
  · simp [squeeze, shear, contract]

/-- The arcs lie on two lines. -/
private theorem mem_longArcs_iff_shear (p : EuclideanSpace ℝ (Fin 3)) : p ∈ longArcs ↔
    (shear (-1) p 0 = pictureHeight 0 ∧ shear (-1) p 1 = shear (-1) p 2) ∨
      (shear (-1) p 0 = -pictureHeight 0 ∧ shear (-1) p 1 = -shear (-1) p 2) := by
  have h1 : shear (-1) p 1 = p 1 := by simp [shear]
  have h2 : shear (-1) p 2 = p 2 := by simp [shear]
  have h3 : shear (-1) p 0 = p 0 - heights p := by
    simp [shear]
    ring
  rw [mem_longArcs_iff, h1, h2, h3, and_comm, and_comm (b := p 0 = _)]
  refine or_congr (and_congr_left fun h => ?_) (and_congr_left fun h => ?_) <;> rw [heights, h]
  · rw [show (p 2 + p 2) / 2 = p 2 by ring, sub_self, zero_div]
    constructor <;> intro h' <;> linarith
  · rw [neg_add_cancel, zero_div, show (p 2 - -p 2) / 2 = p 2 by ring]
    constructor <;> intro h' <;> linarith

/-- **The contraction of a crossing** agrees on a ball with a diffeomorphism of space that moves
only points of the unit ball and keeps the picture of the crossing. -/
theorem exists_diffeomorph_squeeze {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ (Θ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (C : Set (EuclideanSpace ℝ (Fin 3))), IsCompact C ∧ C ⊆ ball 0 1 ∧ (∀ p ∉ C, Θ p = p) ∧
        (∀ p, Θ p ∈ longArcs ↔ p ∈ longArcs) ∧ ∀ p, ‖p‖ ≤ 31 / 32 → Θ p = squeeze δ p := by
  have hS (p : EuclideanSpace ℝ (Fin 3)) : shear 1 (shear (-1) p) = p := by
    simpa using shear_shear (-1) p
  have hpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 - t + t * δ ∧ 1 - t + t * δ ≤ 1 := by
    constructor <;> nlinarith [ht.1, ht.2]
  have hf : ContDiff ℝ ∞ (Function.uncurry fun t => contract (1 - t + t * δ)) :=
    contDiff_contract.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (1 - q.1 + q.1 * δ, q.2))
      (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).prodMk
        contDiff_snd)
  obtain ⟨Θ, τ, hΘ, hside, hkeep, -, -, hτ1, -, hgerm⟩ :=
    Manifold.exists_supportedFamily_extending_keeping
      (K := shear (-1) '' closedBall 0 (31 / 32)) (W := univ) (O := shear 1 ⁻¹' ball 0 1) (V := ∅)
      (f := fun t => contract (1 - t + t * δ))
      ((isCompact_closedBall _ _).image (contDiff_shear (-1)).continuous) isOpen_univ
      (subset_univ _) hf.contDiffOn
      (fun y _ => by simp [contract])
      (isOpen_ball.preimage (contDiff_shear 1).continuous) isOpen_empty (fun _ _ h => h.1.elim)
      (fun t ht x _ y _ h => by
        rw [← contract_contract (hpos ht).1.ne' x, ← contract_contract (hpos ht).1.ne' y]
        exact congrArg _ h)
      (fun t ht y _ => bijective_fderiv_contract (hpos ht).1.ne' y)
      (fun t ht => by
        rintro _ ⟨p, hp, rfl⟩
        refine Or.inl (mem_ball_zero_iff.2 ?_)
        rw [← squeeze_eq]
        rw [mem_closedBall_zero_iff] at hp
        refine (norm_squeeze_le (hpos ht).1.le (hpos ht).2 ?_).trans_lt ?_ <;> linarith)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
  let G : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => shear 1 (Θ 1 (shear (-1) p))
      invFun := fun p => shear 1 (Θ' 1 (shear (-1) p))
      left_inv := fun p => by simp only [shear_shear, (hinv 1 _).1, hS]
      right_inv := fun p => by simp only [shear_shear, (hinv 1 _).2, hS]
      contMDiff_toFun := ((contDiff_shear 1).comp
        ((hΘ.contDiff 1).comp (contDiff_shear (-1)))).contMDiff
      contMDiff_invFun := ((contDiff_shear 1).comp
        ((hΘ'.contDiff 1).comp (contDiff_shear (-1)))).contMDiff }
  have hG (p) : G p = shear 1 (Θ 1 (shear (-1) p)) := rfl
  have hzero (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Θ 1 q 0 = a ↔ q 0 = a := by
    have hn : ‖(EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        simpa using PiLp.norm_apply_le x 0
    have h : SignType.sign (Θ 1 q 0 - a) = SignType.sign (q 0 - a) :=
      hside (EuclideanSpace.proj 0) a (EuclideanSpace.single 0 1) (by simp) (by simpa)
        (fun r _ y _ => by simp [contract_zero]) 1 q
    rw [← sub_eq_zero, ← sign_eq_zero_iff, h, sign_eq_zero_iff, sub_eq_zero]
  have hplane (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Θ 1 q 1 = c * Θ 1 q 2 ↔ q 1 = c * q 2 := by
    have h := hkeep (LinearMap.ker ((EuclideanSpace.proj 1 - c • EuclideanSpace.proj 2 :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ))
      (fun r hr y _ => by
        have e : (1 - r + r * δ) * y 1 - c * ((1 - r + r * δ) * y 2) =
            (1 - r + r * δ) * (y 1 - c * y 2) := by ring
        simp [contract, e, (hpos hr).1.ne']) 1 q
    simpa [sub_eq_zero] using h
  refine ⟨G, shear 1 '' C, hC.image (contDiff_shear 1).continuous, ?_, fun p hp => ?_, fun p => ?_,
    fun p hp => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hCO hq
  · rw [hG, hid 1 _ fun h => hp ⟨_, h, hS p⟩, hS]
  · have h1 := hplane 1 (shear (-1) p)
    have h2 := hplane (-1) (shear (-1) p)
    simp only [one_mul, neg_one_mul] at h1 h2
    rw [mem_longArcs_iff_shear, mem_longArcs_iff_shear, hG, shear_shear, hzero, hzero, h1, h2]
  · rw [hG, squeeze_eq, hgerm.self_of_nhdsSet _ ⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩, hτ1]
    simp

end FurtherProofs.SingularCube
