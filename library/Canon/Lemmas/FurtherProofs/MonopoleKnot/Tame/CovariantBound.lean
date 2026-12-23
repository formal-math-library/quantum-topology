/-
Bounds of maps of pairs in the covariant norms of tame perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.CovariantNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Terms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TimeFactor
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathNorm
import Canon.Lemmas.SeibergWitten.Direction

/-!
# Bounds in covariant norms

The value of a tame perturbation is bounded in the covariant norm of order one on the cylinder, for
the connection of the argument, by a function of the covariant norm of the argument.  This follows
from a bound in the ordinary norm of order one if the spinors of the values are bounded: then the
product of the connection with the spinor is bounded in square mean.

## Main results

* `FurtherProofs.MonopoleKnot.covariantSq_le_add`: covariant norms for two connections.
* `FurtherProofs.MonopoleKnot.exists_pathNormNat_le_of_covariantNormSq_le`: ordinary norms.
* `FurtherProofs.MonopoleKnot.exists_covariantNormSq_le`: the bound of tame perturbations.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- The densities of the covariant norms for two connections. -/
theorem covariantSq_le_add (hu0 : ∀ y, u y ≠ 0) (c c' : ℝ → Y → ℝ) (a a' : ℝ → Y → Fin 3 → ℝ)
    (w : ℝ → MonopoleFloer.Field Y) (t : ℝ) (y : Y) :
    covariantSq he u c a w t y ≤ 2 * covariantSq he u c' a' w t y +
      ((c t y - c' t y) ^ 2 + ∑ i, (a t y i - a' t y i) ^ 2) / 2 * ‖(w t).2 y‖ ^ 2 := by
  have hn := direction_sq_add_sq_add_sq he u (hu0 y)
  have h0 := norm_spinorSMul hn Complex.norm_I ((w t).2 y)
  have key {v v' x : ℍ[ℝ]} {r : ℝ} (h : v = v' + (r / 2) • x) (hx : ‖x‖ = ‖(w t).2 y‖) :
      ‖v‖ ^ 2 ≤ 2 * ‖v'‖ ^ 2 + r ^ 2 / 2 * ‖(w t).2 y‖ ^ 2 := by
    rw [h]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans_eq ?_)
    rw [norm_smul, hx, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h1 := key (v := deriv (fun s => (w s).2 y) t + (c t y / 2) •
    spinorSMul (direction he u y) Complex.I ((w t).2 y)) (v' := deriv (fun s => (w s).2 y) t +
      (c' t y / 2) • spinorSMul (direction he u y) Complex.I ((w t).2 y)) (r := c t y - c' t y)
        (by module) h0
  have h2 (i : Fin 3) := key (v := spinorDeriv he u y (a t y) ((w t).2 y)
    (fun j => frameDeriv e j (w t).2 y) i) (v' := spinorDeriv he u y (a' t y) ((w t).2 y)
      (fun j => frameDeriv e j (w t).2 y) i) (r := a t y i - a' t y i) (by
        simp only [spinorDeriv, spinorSMul_I]
        module) h0
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at h3
  simp only [covariantSq]
  have h4 : 0 ≤ ‖(w t).2 y‖ ^ 2 + ∑ i, (w t).1 y i ^ 2 := by positivity
  have h5 : 0 ≤ ∑ i, deriv (fun s => (w s).1 y i) t ^ 2 +
    ∑ i, ∑ j, frameDeriv e j (fun p => (w t).1 p i) y ^ 2 := by positivity
  linarith

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

include he in
/-- The norm of a path and the Sobolev norm over the cylinder. -/
theorem exists_pathNormNat_le_slabField (k : ℕ) : ∃ C : ℝ≥0, ∀ w : ℝ → MonopoleFloer.Field Y,
    IsSmoothFamily w → ENNReal.ofReal (pathNormNat e k w) ≤
        C * sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k (slabField 0 w) ∧
      sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k (slabField 0 w) ≤
        C * ENNReal.ofReal (pathNormNat e k w) := by
  obtain ⟨C, hC⟩ := exists_pathNormNat_sub_le he k
  refine ⟨C, fun w hw => ?_⟩
  have h1 := hC 0 w 0 hw ⟨contMDiff_const, contMDiff_const⟩
  have h2 : slabField 0 (0 : ℝ → MonopoleFloer.Field Y) = 0 := by
    funext p
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
    exact Fin.cases rfl (fun i => rfl) i
  simpa only [h2, sub_zero, zero_add, add_zero, Pi.zero_apply, ← Pi.zero_def] using h1

/-- The ordinary norm of a path is bounded by the covariant norm for a smooth connection. -/
theorem exists_pathNormNat_le_of_covariantNormSq_le
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {c : ℝ → Y → ℝ}
    {a : ℝ → Y → Fin 3 → ℝ}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
    (r : ℝ≥0) : ∃ R : ℝ, ∀ v : ℝ → MonopoleFloer.Field Y, IsSmoothFamily v →
      covariantNormSq he u c a v ≤ r ^ 2 → pathNormNat e 1 v ≤ R := by
  obtain ⟨C, hC⟩ := exists_pathNormNat_le_slabField he 1
  obtain ⟨C', hC'⟩ := exists_norm_slabTwist_le (he := he) hn
  have hz : IsSmoothFamily fun t => ((a t, 0) : MonopoleFloer.Field Y) := ⟨ha, contMDiff_const⟩
  have hF := (contMDiff_slabField hc hz).continuous
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (0 : ℝ) 1 ×ˢ
    (univ : Set Y))).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨(C * (r + 4 * (r + (C' * (1 + B.toNNReal)) * r)) : ℝ≥0), fun v hv hr => ?_⟩
  obtain ⟨h1, h2⟩ := eLpNorm_le_of_covariantNormSq_le (he := he) hn hF hv hr
  have hV := contMDiff_slabField (c := 0) contMDiff_const hv
  have h3 (k : Fin 4) : eLpNorm (frameDeriv (cylinderFrame e) k (slabField 0 v)) 2
      ((frameVolume (cylinderFrame e)).restrict (Icc 0 1 ×ˢ univ)) ≤
        r + (C' * (1 + B.toNNReal) : ℝ≥0) * r := by
    have h4 : Continuous fun p => slabTwist he u (slabField c (fun t => ((a t, 0) :
        MonopoleFloer.Field Y)) p).fst p.2 (slabField 0 v p) k :=
      continuous_slabTwist hn ((WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ)
        ℍ[ℝ]).continuous.comp hF) hV.continuous k
    have h5 := (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn
      (isLocalFrameOn_cylinderFrame he) k) hV).continuous
    have h6 := eLpNorm_sub_le (p := 2) (h5.add h4).aestronglyMeasurable h4.aestronglyMeasurable
      (μ := (frameVolume (cylinderFrame e)).restrict (Icc 0 1 ×ˢ univ)) one_le_two
    rw [add_sub_cancel_right] at h6
    refine h6.trans (add_le_add (h2 k) ((eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)).2
        (ae_of_all _ fun p hp => ?_)) 2).trans (mul_le_mul_right h1 _)))
    rw [← NNReal.coe_le_coe]
    refine (hC' _ _ _ k).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    change _ ≤ (C' : ℝ) * (1 + B.toNNReal)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((WithLp.norm_fst_le _ _).trans
      ((hB p hp).trans (Real.le_coe_toNNReal B)))) C'.coe_nonneg
  refine ENNReal.ofReal_le_coe.1 ((hC v hv).1.trans ?_)
  rw [sobolevSize_succ, ENNReal.coe_mul]
  refine mul_le_mul_right ((add_le_add h1 (Finset.sum_le_sum fun k _ => h3 k)).trans_eq ?_) _
  push_cast
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- **Bounds in covariant norms.**  A map of pairs which is bounded in the norm of order one on the
cylinder and takes values with bounded spinors is bounded in covariant norms. -/
theorem exists_covariantNormSq_le
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ x, u x ≠ 0) {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hq : IsSmoothMap q)
    (h1 : ∀ R : ℝ, ∃ C : ℝ, ∀ z : ℝ → MonopoleFloer.Field Y, IsSmoothFamily z →
      pathNormNat e 1 z ≤ R → pathNormNat e 1 (fun t => q (z t)) ≤ C)
    (h2 : ∃ C : ℝ, ∀ x, IsSmoothField x → ∀ y, ‖(q x).2 y‖ ≤ C) (c₀ : ℝ → Y → ℝ)
    (a₀ : ℝ → Y → Fin 3 → ℝ)
    (hc₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c₀ p.1 p.2)
    (ha₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a₀ p.1 p.2) :
    ∃ μ : ℝ → ℝ, ∀ (c : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) →
      IsSmoothFamily z →
      √(covariantNormSq he u c (fun t => (z t).1) fun t => q (z t)) ≤
        μ √(covariantNormSq he u c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) +
          functionNormSq e (c - c₀)) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨M, hM⟩ := h2
  have hf (c : ℝ → Y → ℝ) : 0 ≤ functionNormSq e c :=
    integral_nonneg fun t => integral_nonneg fun y => by positivity
  have hg (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) (w : ℝ → MonopoleFloer.Field Y) :
      0 ≤ covariantNormSq he u c a w :=
    integral_nonneg fun t => integral_nonneg fun y => by positivity
  suffices h : ∀ r : ℝ, ∃ m : ℝ, ∀ (c : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => c p.1 p.2) → IsSmoothFamily z →
      covariantNormSq he u c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) + functionNormSq e (c - c₀) ≤
        r ^ 2 → √(covariantNormSq he u c (fun t => (z t).1) fun t => q (z t)) ≤ m by
    choose μ hμ using h
    exact ⟨μ, fun c z hc hz => hμ _ c z hc hz (Real.sq_sqrt (add_nonneg (hg _ _ _) (hf _))).ge⟩
  intro r
  have hz₀ : IsSmoothFamily fun t => ((a₀ t, 0) : MonopoleFloer.Field Y) := ⟨ha₀, contMDiff_const⟩
  obtain ⟨R₁, hR₁⟩ := exists_pathNormNat_le_of_covariantNormSq_le he hn hc₀ ha₀ ‖r‖₊
  obtain ⟨C₁, hC₁⟩ := h1 (R₁ + pathNormNat e 1 fun t => ((a₀ t, 0) : MonopoleFloer.Field Y))
  obtain ⟨C₂, hC₂⟩ := exists_pathNormNat_le_slabField he 1
  obtain ⟨R₂, hR₂⟩ := exists_covariantNormSq_add_le (he := he) hn (C₂ * C₁.toNNReal)
  refine ⟨√(2 * R₂ + M ^ 2 * (r ^ 2 + cylinderIntegral e fun p => c₀ p.1 p.2 ^ 2 +
    ∑ i, a₀ p.1 p.2 i ^ 2)), fun c z hc hz hr => Real.sqrt_le_sqrt ?_⟩
  have hv : IsSmoothFamily fun t => (((z t).1 - a₀ t, (z t).2) : MonopoleFloer.Field Y) :=
    ⟨hz.1.sub ha₀, hz.2⟩
  have hw : IsSmoothFamily fun t => q (z t) := hq.isSmoothFamily hz
  have h3 := hR₁ _ hv (by
    rw [coe_nnnorm, Real.norm_eq_abs, sq_abs]
    linarith [hf (c - c₀)])
  have h4 : pathNormNat e 1 z ≤ R₁ + pathNormNat e 1 fun t => ((a₀ t, 0) : MonopoleFloer.Field Y) :=
    le_trans (le_of_eq (congrArg _ (funext fun t => Prod.ext (sub_add_cancel _ _).symm
      (add_zero _).symm))) ((pathNormNat_add_le he 1 hv hz₀).trans (by gcongr))
  have h5 := hR₂ 0 _ contMDiff_const hw ((hC₂ _ hw).2.trans (by
    rw [ENNReal.coe_mul]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hC₁ z hz h4)) _))
  -- the integrands
  have hd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => (c - c₀) p.1 p.2 :=
    hc.sub hc₀
  set F₁ : ℝ × Y → ℝ := fun p => covariantSq he u 0 0 (fun t => q (z t)) p.1 p.2
  set F₂ : ℝ × Y → ℝ := fun p => covariantSq he u c₀ a₀ (fun t => ((z t).1 - a₀ t, (z t).2)) p.1 p.2
  set F₃ : ℝ × Y → ℝ := fun p => (c - c₀) p.1 p.2 ^ 2 + deriv (fun s => (c - c₀) s p.2) p.1 ^ 2 +
    ∑ j, frameDeriv e j ((c - c₀) p.1) p.2 ^ 2
  set F₄ : ℝ × Y → ℝ := fun p => c₀ p.1 p.2 ^ 2 + ∑ i, a₀ p.1 p.2 i ^ 2
  have hF₁ : Continuous F₁ := continuous_covariantSq hn continuous_const contMDiff_const hw
  have hF₂ : Continuous F₂ := continuous_covariantSq hn hc₀.continuous ha₀ hv
  have hF₃ : Continuous F₃ := ((hd.continuous.pow 2).add
    ((contMDiff_deriv_family hd).continuous.pow 2)).add (continuous_finsetSum _ fun j _ =>
      (contMDiff_frameDeriv_family he j hd).continuous.pow 2)
  have hF₄ : Continuous F₄ := (hc₀.continuous.pow 2).add (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp ha₀.continuous).pow 2)
  have hF₀ := continuous_covariantSq (he := he) hn (a := fun t => (z t).1) hc.continuous hz.1 hw
  have h6 := cylinderIntegral_mono he hF₀ (G' := fun p => 2 * F₁ p + M ^ 2 * (1 * (1 * F₂ p +
    1 * F₃ p) + 1 * F₄ p)) (by fun_prop) fun p => ?_
  · rw [cylinderIntegral_add_mul he hF₁ (by fun_prop),
      cylinderIntegral_add_mul he (by fun_prop) hF₄, cylinderIntegral_add_mul he hF₂ hF₃] at h6
    refine h6.trans ?_
    have h7 : cylinderIntegral e F₁ ≤ R₂ := (le_add_of_nonneg_right (hf 0)).trans h5
    have h8 : cylinderIntegral e F₂ + cylinderIntegral e F₃ ≤ r ^ 2 := hr
    simp only [one_mul]
    gcongr
  · have h7 := covariantSq_le_add he hu0 c 0 (fun t => (z t).1) 0 (fun t => q (z t)) p.1 p.2
    refine h7.trans (add_le_add le_rfl ?_)
    have h8 := pow_le_pow_left₀ (norm_nonneg _) (hM _ (isSmoothField_slice hz p.1) p.2) 2
    have h9 : ‖(z p.1).2 p.2‖ ^ 2 + ∑ i, ((z p.1).1 - a₀ p.1) p.2 i ^ 2 ≤ F₂ p :=
      sq_le_covariantSq he (c := c₀) (a := a₀) (w := fun t => ((z t).1 - a₀ t, (z t).2)) p.1 p.2
    have h10 : (c - c₀) p.1 p.2 ^ 2 ≤ F₃ p := by
      simp only [F₃, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    have h11 : ∑ i, (z p.1).1 p.2 i ^ 2 ≤ 2 * ∑ i, ((z p.1).1 - a₀ p.1) p.2 i ^ 2 +
        2 * ∑ i, a₀ p.1 p.2 i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg ((z p.1).1 p.2 i - 2 * a₀ p.1 p.2 i)]
    have h12 : c p.1 p.2 ^ 2 ≤ 2 * (c - c₀) p.1 p.2 ^ 2 + 2 * c₀ p.1 p.2 ^ 2 := by
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (c p.1 p.2 - 2 * c₀ p.1 p.2)]
    rw [mul_comm]
    refine mul_le_mul h8 ?_ (by positivity) (sq_nonneg M)
    simp only [Pi.zero_apply, sub_zero, F₄]
    linarith [sq_nonneg ‖(z p.1).2 p.2‖]

end FurtherProofs.MonopoleKnot
