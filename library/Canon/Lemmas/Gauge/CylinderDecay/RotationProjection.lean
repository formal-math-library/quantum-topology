/-
A smooth projection onto the rotations of the fibre, equivariant on both sides.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Frames
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The orthogonal factor of a map near a rotation

An endomorphism `M` of the fibre near a rotation is `O P` with `P` near one and `P ^ 2 = M* M`.
Squaring has a smooth inverse near one, so `O` is smooth in `M`, and as `P` is unique the passage
from `M` to `O` commutes with rotations from both sides.

## Main results

* `Gauge.CylinderDecay.isRot_of_isometry`: an isometry with positive triple product is a rotation.
* `Gauge.CylinderDecay.exists_rot_projection`: the projection onto the rotations.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set ContinuousLinearMap Metric

noncomputable section

namespace Gauge.CylinderDecay

/-- The triple product of the images of the standard basis. -/
def tripleProduct (L : Fib →L[ℝ] Fib) : ℝ :=
  ⟪br (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)),
    L (EuclideanSpace.single 2 1)⟫

/-- The triple product is continuous. -/
theorem continuous_tripleProduct : Continuous tripleProduct := by
  have hev : ∀ v : Fib, Continuous fun L : Fib →L[ℝ] Fib => L v := fun v =>
    (ContinuousLinearMap.apply ℝ Fib v).continuous
  exact (((br.continuous.comp (hev _))).clm_apply (hev _)).inner (hev _)

/-- (Fib →L[ℝ] Fib) linear map multiplies the triple product by that of the images of the standard basis. -/
theorem inner_br_map (L : Fib →L[ℝ] Fib) (u v w : Fib) :
    ⟪br (L u) (L v), L w⟫ = tripleProduct L * ⟪br u v, w⟫ := by
  have hx : ∀ z : Fib, L z = z 0 • L (EuclideanSpace.single 0 1) +
      z 1 • L (EuclideanSpace.single 1 1) + z 2 • L (EuclideanSpace.single 2 1) := by
    intro z
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext k
    fin_cases k <;> simp
  rw [hx u, hx v, hx w, tripleProduct]
  generalize L (EuclideanSpace.single 0 1) = p
  generalize L (EuclideanSpace.single 1 1) = q
  generalize L (EuclideanSpace.single 2 1) = r
  simp [PiLp.inner_apply, br_apply_apply, Fin.sum_univ_three]
  ring

/-- An isometry of the fibre with positive triple product is a rotation. -/
theorem isRot_of_isometry {L : Fib →L[ℝ] Fib} (h : ∀ v w, ⟪L v, L w⟫ = ⟪v, w⟫)
    (hpos : 0 < tripleProduct L) : IsRot L := by
  have hinj : Function.Injective L := fun v w hvw => by
    have h0 : ⟪v - w, v - w⟫ = 0 := by rw [← h, map_sub, hvw, sub_self, inner_zero_left]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  have hsurj : Function.Surjective L :=
    LinearMap.surjective_of_injective (f := L.toLinearMap) hinj
  have hone : tripleProduct L = 1 := by
    obtain ⟨z, hz⟩ :=
      hsurj (br (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)))
    have hcomp : ∀ i : Fin 3, z i = ⟪br (L (EuclideanSpace.single 0 1))
        (L (EuclideanSpace.single 1 1)), L (EuclideanSpace.single i 1)⟫ := fun i => by
      rw [← hz, h]
      simp [EuclideanSpace.inner_single_right]
    have h0 : z 0 = 0 := by
      rw [hcomp, inner_br_map]
      simp [PiLp.inner_apply, br_apply_apply]
    have h1 : z 1 = 0 := by
      rw [hcomp, inner_br_map]
      simp [PiLp.inner_apply, br_apply_apply]
    have h2 : z 2 = tripleProduct L := hcomp 2
    have hsq : ⟪z, z⟫ = 1 := by
      have hgram : ∀ p q : Fib, ⟪br p q, br p q⟫ = ⟪p, p⟫ * ⟪q, q⟫ - ⟪p, q⟫ * ⟪p, q⟫ := by
        intro p q
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, br_apply_apply,
          Fin.sum_univ_three, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
          show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
          show (2 : Fin 3) + 2 = 1 from rfl]
        ring
      rw [← h, hz, hgram, h, h, h]
      simp [PiLp.inner_apply]
    have hsq' : tripleProduct L * tripleProduct L = 1 := by
      rw [← hsq, ← h2]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, h0, h1]
      ring
    nlinarith
  refine ⟨h, fun v w => ext_inner_right ℝ fun u => ?_⟩
  obtain ⟨u, rfl⟩ := hsurj u
  rw [h, inner_br_map, hone, one_mul]

/-- Taking the adjoint preserves the norm. -/
theorem norm_star_eq (X : Fib →L[ℝ] Fib) : ‖star X‖ = ‖X‖ :=
  LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint X

/-- Multiplication by a rotation from the left preserves the norm. -/
theorem IsRot.norm_mul {R : Fib →L[ℝ] Fib} (h : IsRot R) (X : Fib →L[ℝ] Fib) : ‖R * X‖ = ‖X‖ := by
  refine le_antisymm ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) h.norm_le_one)) ?_
  calc ‖X‖ = ‖star R * (R * X)‖ := by rw [← mul_assoc, h.star_mul_self, one_mul]
    _ ≤ ‖R * X‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) h.star_isRot.norm_le_one)

/-- Multiplication by a rotation from the right preserves the norm. -/
theorem IsRot.mul_norm {R : Fib →L[ℝ] Fib} (h : IsRot R) (X : Fib →L[ℝ] Fib) : ‖X * R‖ = ‖X‖ := by
  rw [← norm_star_eq (X * R), star_mul, h.star_isRot.norm_mul, norm_star_eq]

/-- The product of rotations is a rotation. -/
theorem IsRot.mul {R R' : Fib →L[ℝ] Fib} (h : IsRot R) (h' : IsRot R') : IsRot (R * R') :=
  h.comp h'

/-- The squaring map near one has a smooth inverse that commutes with conjugation and star. -/
theorem exists_sqrt_near_one :
    ∃ η > 0, ∃ σ : (Fib →L[ℝ] Fib) → (Fib →L[ℝ] Fib), σ 1 = 1 ∧
      ∀ S, ‖S - 1‖ < η → ContDiffAt ℝ ∞ σ S ∧ IsUnit (σ S) ∧ σ S * σ S = S ∧
        σ (star S) = star (σ S) ∧ ∀ R, IsRot R → σ (star R * S * R) = star R * σ S * R := by
  let sq : (Fib →L[ℝ] Fib) → (Fib →L[ℝ] Fib) := fun P => P * P
  have hsq : ContDiff ℝ ∞ sq := contDiff_id.mul contDiff_id
  have hder : ∀ a : (Fib →L[ℝ] Fib), ∃ D : (Fib →L[ℝ] Fib) →L[ℝ] (Fib →L[ℝ] Fib), HasStrictFDerivAt sq D a ∧ ∀ X, D X = a * X + X * a := by
    intro a
    exact ⟨_, (hasStrictFDerivAt_id (𝕜 := ℝ) a).mul' (hasStrictFDerivAt_id a), fun X => rfl⟩
  -- the derivative near one is invertible
  have hequiv : ∀ a : (Fib →L[ℝ] Fib), ‖a - 1‖ < 1 → ∃ D : (Fib →L[ℝ] Fib) ≃L[ℝ] (Fib →L[ℝ] Fib),
      HasStrictFDerivAt sq (D : (Fib →L[ℝ] Fib) →L[ℝ] (Fib →L[ℝ] Fib)) a := by
    intro a ha
    obtain ⟨D, hD, hDX⟩ := hder a
    have hinj : Function.Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun X hX => ?_
      rw [hDX] at hX
      have h2 : (2 : ℝ) • X = -((a - 1) * X + X * (a - 1)) := by
        rw [sub_mul, mul_sub, one_mul, mul_one]
        refine (two_smul ℝ X).trans ?_
        rw [← eq_neg_iff_add_eq_zero] at hX
        rw [hX]
        abel
      by_contra hne
      have := congrArg norm h2
      rw [norm_smul, norm_neg, Real.norm_two] at this
      have h3 := (norm_add_le ((a - 1) * X) (X * (a - 1))).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      nlinarith [norm_pos_iff.2 hne]
    let e : (Fib →L[ℝ] Fib) ≃ₗ[ℝ] (Fib →L[ℝ] Fib) := LinearEquiv.ofBijective D.toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩
    exact ⟨e.toContinuousLinearEquiv, by convert hD; ext1 X; rfl⟩
  obtain ⟨D₁, hD₁⟩ := hequiv 1 (by simp)
  let e := hD₁.toOpenPartialHomeomorph sq
  have he : ∀ P, e P = P * P := fun P => rfl
  have h1s : (1 : (Fib →L[ℝ] Fib)) ∈ e.source := hD₁.mem_toOpenPartialHomeomorph_source
  obtain ⟨ρ₀, hρ₀, hsub₀⟩ := Metric.isOpen_iff.1 e.open_source 1 h1s
  set ρ := min ρ₀ 1
  have hρ : 0 < ρ := lt_min hρ₀ one_pos
  have hsub : ball (1 : (Fib →L[ℝ] Fib)) ρ ⊆ e.source := (ball_subset_ball (min_le_left _ _)).trans hsub₀
  have himg : IsOpen (e '' ball (1 : (Fib →L[ℝ] Fib)) ρ) := e.isOpen_image_of_subset_source isOpen_ball hsub
  have h1i : (1 : (Fib →L[ℝ] Fib)) ∈ e '' ball (1 : (Fib →L[ℝ] Fib)) ρ := ⟨1, mem_ball_self hρ, by rw [he, mul_one]⟩
  obtain ⟨η, hη, hηi⟩ := Metric.isOpen_iff.1 himg 1 h1i
  refine ⟨η, hη, e.symm, ?_, fun S hS => ?_⟩
  · have h := e.left_inv h1s
    rwa [he, mul_one] at h
  obtain ⟨P, hP, hPS⟩ := hηi (mem_ball_iff_norm.2 hS)
  have hσ : e.symm S = P := by rw [← hPS]; exact e.left_inv (hsub hP)
  have huniq : ∀ P' : (Fib →L[ℝ] Fib), ‖P' - 1‖ < ρ → e.symm (P' * P') = P' := fun P' hP' =>
    e.left_inv (hsub (mem_ball_iff_norm.2 hP'))
  rw [mem_ball_iff_norm] at hP
  have hP1 : ‖P - 1‖ < 1 := hP.trans_le (min_le_right _ _)
  rw [he] at hPS
  refine ⟨?_, ?_, by rw [hσ, hPS], ?_, fun R hR => ?_⟩
  · obtain ⟨D, hD⟩ := hequiv P hP1
    exact e.contDiffAt_symm
      (hPS ▸ e.map_source (hsub (mem_ball_iff_norm.2 hP)))
      (hσ.symm ▸ hD.hasFDerivAt) hsq.contDiffAt
  · rw [hσ]
    have : IsUnit (1 - (1 - P)) := (Units.oneSub (1 - P) (by rwa [norm_sub_rev])).isUnit
    simpa using this
  · rw [hσ, ← hPS, star_mul, huniq]
    have hsub1 : star P - 1 = star (P - 1) :=
      ((map_sub ContinuousLinearMap.adjoint P 1).trans (by rw [← star_eq_adjoint,
        ← star_eq_adjoint, star_one])).symm
    rwa [hsub1, norm_star_eq]
  · rw [hσ, ← hPS]
    have hmul : star R * (P * P) * R = (star R * P * R) * (star R * P * R) := by
      simp only [mul_assoc]
      rw [← mul_assoc R (star R), hR.self_mul_star, one_mul]
    rw [hmul, huniq]
    have : star R * P * R - 1 = star R * (P - 1) * R := by
      rw [mul_sub, sub_mul, mul_one, hR.star_mul_self]
    rwa [this, hR.mul_norm, hR.star_isRot.norm_mul]

/-- **The projection onto the rotations.**  Near the rotations there is a smooth map to the
rotations that commutes with the action of rotations from both sides. -/
theorem exists_rot_projection :
    ∃ η > 0, ∃ r : (Fib →L[ℝ] Fib) → (Fib →L[ℝ] Fib), ∀ R M, IsRot R → ‖M - R‖ < η →
      IsRot (r M) ∧ ContDiffAt ℝ ∞ r M ∧
        ∀ R₁ R₂, IsRot R₁ → IsRot R₂ → r (R₁ * M * R₂) = R₁ * r M * R₂ := by
  obtain ⟨η₀, hη₀, σ, hσ1, hσ⟩ := exists_sqrt_near_one
  let r : (Fib →L[ℝ] Fib) → (Fib →L[ℝ] Fib) := fun M => M * Ring.inverse (σ (star M * M))
  let S : (Fib →L[ℝ] Fib) ≃L[ℝ] (Fib →L[ℝ] Fib) := starL' ℝ
  have hprod : ContDiff ℝ ∞ fun M : (Fib →L[ℝ] Fib) => star M * M := S.contDiff.mul contDiff_id
  have hsmooth : ∀ M : (Fib →L[ℝ] Fib), ‖star M * M - 1‖ < η₀ → ContDiffAt ℝ ∞ r M := fun M hM => by
    obtain ⟨hd, ⟨u, hu⟩, -, -, -⟩ := hσ _ hM
    have hinv : ContDiffAt ℝ ∞ Ring.inverse (σ (star M * M)) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    exact contDiffAt_id.mul (hinv.comp (f := fun M : Fib →L[ℝ] Fib => σ (star M * M)) M
      (ContDiffAt.comp (f := fun M : Fib →L[ℝ] Fib => star M * M) M hd hprod.contDiffAt))
  have hev1 : ∀ᶠ M in 𝓝 (1 : (Fib →L[ℝ] Fib)), ‖star M * M - 1‖ < η₀ :=
    (hprod.continuous.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const
      (by simpa using hη₀)
  have hr1 : r 1 = 1 := by simp [r, hσ1]
  have hev2 : ∀ᶠ M in 𝓝 (1 : (Fib →L[ℝ] Fib)), 0 < tripleProduct (r M) := by
    refine continuousAt_const.eventually_lt
      (continuous_tripleProduct.continuousAt.comp (hsmooth 1 hev1.self_of_nhds).continuousAt) ?_
    simp [hr1, tripleProduct, PiLp.inner_apply, br_apply_apply]
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
  -- equivariance
  have heq : ∀ M : (Fib →L[ℝ] Fib), ‖star M * M - 1‖ < η₀ → ∀ R₁ R₂, IsRot R₁ → IsRot R₂ →
      r (R₁ * M * R₂) = R₁ * r M * R₂ := by
    intro M hM R₁ R₂ h₁ h₂
    obtain ⟨-, hu, -, -, hc⟩ := hσ _ hM
    have hS : star (R₁ * M * R₂) * (R₁ * M * R₂) = star R₂ * (star M * M) * R₂ := by
      simp only [star_mul, mul_assoc]
      rw [← mul_assoc (star R₁) R₁, h₁.star_mul_self, one_mul]
    let u₂ : (Fib →L[ℝ] Fib)ˣ := ⟨R₂, star R₂, h₂.self_mul_star, h₂.star_mul_self⟩
    obtain ⟨v, hv⟩ := hu
    show _ * Ring.inverse _ = _
    rw [hS, hc R₂ h₂]
    show R₁ * M * R₂ * Ring.inverse (star R₂ * σ (star M * M) * R₂) =
      R₁ * (M * Ring.inverse (σ (star M * M))) * R₂
    rw [← hv, show star R₂ * (v : (Fib →L[ℝ] Fib)) * R₂ = ((u₂⁻¹ * v * u₂ : (Fib →L[ℝ] Fib)ˣ) : (Fib →L[ℝ] Fib)) from rfl,
      Ring.inverse_unit, Ring.inverse_unit]
    simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
    rw [show R₂ * (((u₂⁻¹ : (Fib →L[ℝ] Fib)ˣ) : (Fib →L[ℝ] Fib)) * ((((v⁻¹ : (Fib →L[ℝ] Fib)ˣ) : (Fib →L[ℝ] Fib))) * (u₂ : (Fib →L[ℝ] Fib)))) =
      (R₂ * star R₂) * ((((v⁻¹ : (Fib →L[ℝ] Fib)ˣ) : (Fib →L[ℝ] Fib))) * R₂) from (mul_assoc _ _ _).symm, h₂.self_mul_star,
      one_mul]
  refine ⟨η, hη, r, fun R M hR hM => ?_⟩
  have hN : dist (star R * M) 1 < η := by
    rwa [dist_eq_norm, ← hR.star_mul_self, ← mul_sub, hR.star_isRot.norm_mul]
  obtain ⟨hN1, hN2⟩ := hball hN
  have hMN : star (star R * M) * (star R * M) = star M * M := by
    rw [star_mul, star_star, mul_assoc, ← mul_assoc R, hR.self_mul_star, one_mul]
  have hM1 : ‖star M * M - 1‖ < η₀ := hMN ▸ hN1
  refine ⟨?_, hsmooth M hM1, heq M hM1⟩
  have hiso : ∀ v w, ⟪r (star R * M) v, r (star R * M) w⟫ = ⟪v, w⟫ := by
    intro v w
    obtain ⟨-, hu, hsq, hst, -⟩ := hσ _ hN1
    obtain ⟨u, hu⟩ := hu
    rw [← hu] at hsq hst
    have hsym : star (u : (Fib →L[ℝ] Fib)) = u := by
      rw [← hst, star_mul, star_star, ← hu]
    have h1 : star (r (star R * M)) * r (star R * M) = 1 := by
      show star (_ * Ring.inverse _) * (_ * Ring.inverse _) = _
      rw [← hu, star_mul, ← Ring.inverse_star, hsym, Ring.inverse_unit, mul_assoc,
        ← mul_assoc (star (star R * M)), ← hsq, ← mul_assoc, ← mul_assoc, Units.inv_mul,
        one_mul, Units.mul_inv]
    rw [← adjoint_inner_left (r (star R * M)), ← star_eq_adjoint, ← mul_apply_eq_comp, h1]
    rfl
  have hrot : IsRot (r (star R * M)) := isRot_of_isometry hiso hN2
  have : r M = R * r (star R * M) * 1 := by
    rw [← heq _ hN1 R 1 hR IsRot.id, ← mul_assoc R, hR.self_mul_star, one_mul, mul_one]
  rw [this, mul_one]
  exact hR.mul hrot

end Gauge.CylinderDecay

end
