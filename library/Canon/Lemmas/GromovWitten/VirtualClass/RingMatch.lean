/-
The parameters of the annuli that a map to the sphere has over an annulus are unique.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Coordinate
import Canon.Lemmas.GromovWitten.VirtualClass.Cut
import Canon.Lemmas.GromovWitten.VirtualClass.GluedConnected
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Match

/-!
# The annuli of a map to the sphere

The part of a curve over `R⁻¹ < |f| < R` is a union of annuli with parameters in which the map `f`
is `u ^ (-μ i)`.  These parameters are unique up to a renumbering and up to roots of unity.

## Main results

* `GromovWitten.IsRingCover.exists_match`
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} {C : NodalCurve 0}
  {f : C.carrier → OnePoint ℂ} {R : ℝ} {B : Fin n → ℂ → C.carrier} {B' : Fin n' → ℂ → C.carrier}

/-- **The annuli are unique.**  Two families of parameters of the annuli over `R⁻¹ < |f| < R` differ
by a renumbering and by roots of unity. -/
theorem IsRingCover.exists_match (hR : 1 < R) (hμ : ∀ i, 0 < μ i) (hμ' : ∀ i, 0 < μ' i)
    (hB : IsRingCover f μ R B) (hB' : IsRingCover f μ' R B') :
    ∃ σ : Fin n ≃ Fin n', (∀ i, μ' (σ i) = μ i) ∧ ∃ ζ : Fin n → ℂ, (∀ i, ζ i ^ μ i = 1) ∧
      ∀ i, ∀ u ∈ rootRing (μ i) R, B i u = B' (σ i) (ζ i * u) := by
  have hR0 : 0 < R := one_pos.trans hR
  set G : C.carrier → ℂ := fun y => (R * FixedMaps.coordinate (f y))⁻¹ with hG
  set a : ℕ → ℂ := fun m => ((R ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) with ha
  have ha0 : ∀ m, a m ≠ 0 := fun m =>
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hR0 _).ne'
  have ham : ∀ {m}, 0 < m → a m ^ m = R := fun {m} hm => by
    simp only [ha]
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow hR0.le hm.ne']
  have hGr : ∀ y, G y ∈ ring (R ^ 2)⁻¹ 1 ↔
      f y ∈ sphereDisc R ∧ sphereInv (f y) ∈ sphereDisc R := fun y => by
    rw [mem_sphereDisc_and_iff hR0]
    have h : ∀ z : ℂ, z = f y → (G y ∈ ring (R ^ 2)⁻¹ 1 ↔ R⁻¹ < ‖z‖ ∧ ‖z‖ < R) := fun z hz => by
      simp only [hG, ← hz, FixedMaps.coordinate_coe, ring, mem_ofPred, norm_inv, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hR0.le]
      rcases eq_or_ne z 0 with rfl | h0
      · simp [hR0.not_gt, (sq_nonneg R).not_gt]
      · have h1 : 0 < ‖z‖ := norm_pos_iff.2 h0
        rw [inv_lt_inv₀ (by positivity) (by positivity), sq, mul_lt_mul_iff_right₀ hR0,
          inv_lt_one₀ (by positivity), inv_lt_iff_one_lt_mul₀' hR0, and_comm]
    constructor
    · intro hy
      have hi : f y ≠ (∞ : OnePoint ℂ) := fun hi => by
        have h1 := hy.1
        simp only [hG, hi, FixedMaps.coordinate_infty, mul_zero, inv_zero, norm_zero] at h1
        exact h1.not_gt (by positivity)
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hi
      exact ⟨z, hz, (h z hz).1 hy⟩
    · rintro ⟨z, hz, h1⟩
      exact (h z hz).2 h1
  set t : ℕ → ℝ := fun m => (R ^ 2)⁻¹ ^ ((m : ℝ)⁻¹) with ht
  have hring : ∀ {m : ℕ} {v : ℂ}, 0 < m → (a m * v ∈ rootRing m R ↔ v ∈ ring (t m) 1) :=
    fun hm => mul_mem_rootRing_iff hm hR0
  -- the scaled annuli
  have key : ∀ {m : ℕ} {ν : Fin m → ℕ} {A : Fin m → ℂ → C.carrier}, (∀ i, 0 < ν i) →
      IsRingCover f ν R A →
      (∀ i, ∀ v ∈ ring (t (ν i)) 1, G (A i (a (ν i) * v)) = v ^ ν i) ∧
      (∀ i, ∀ v ∈ ring (t (ν i)) 1,
        IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v => A i (a (ν i) * v)) v) ∧
      (∀ i, InjOn (fun v => A i (a (ν i) * v)) (ring (t (ν i)) 1)) ∧
      ∀ i, (fun v => A i (a (ν i) * v)) '' ring (t (ν i)) 1 = A i '' rootRing (ν i) R := by
    intro m ν A hν hA
    refine ⟨fun i v hv => ?_, fun i v hv => ?_, fun i v hv w hw h => ?_, fun i => ?_⟩
    · simp only [hG, hA.apply_eq_coe ((hring (hν i)).2 hv), FixedMaps.coordinate_coe]
      rw [inv_pow, mul_pow, ham (hν i), mul_inv, inv_inv, inv_mul_cancel_left₀]
      exact_mod_cast hR0.ne'
    · exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) C.carrier (isLocalDiffeomorphAt_of_deriv_ne_zero
        (h := fun v => a (ν i) * v) (Eventually.of_forall fun v =>
          contDiffAt_const.mul contDiffAt_id) (by simpa using ha0 (ν i)))
            (hA.isLocalDiffeomorphAt i _ ((hring (hν i)).2 hv))
    · exact mul_left_cancel₀ (ha0 _) (hA.injOn i ((hring (hν i)).2 hv) ((hring (hν i)).2 hw) h)
    · ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨_, (hring (hν i)).2 hv, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have h : a (ν i) * ((a (ν i))⁻¹ * u) = u := mul_inv_cancel_left₀ (ha0 _) u
        exact ⟨(a (ν i))⁻¹ * u, (hring (hν i)).1 (h.symm ▸ hu), congrArg (A i) h⟩
  have hU : ∀ {m : ℕ} {ν : Fin m → ℕ} {A : Fin m → ℂ → C.carrier}, IsRingCover f ν R A →
      ∀ y, (∃ i, y ∈ A i '' rootRing (ν i) R) ↔ G y ∈ ring (R ^ 2)⁻¹ 1 := fun hA y => by
    refine ⟨?_, fun h => hA.exists_apply_eq y ((hGr y).1 h).1 ((hGr y).1 h).2⟩
    rintro ⟨i, u, hu, rfl⟩
    refine (hGr _).2 ⟨?_, ?_⟩
    · rw [hA.apply_eq_coe hu, coe_pow_mem_sphereDisc]
      exact hu.2.1
    · rw [hA.apply i u hu, sphereInv_sphereInv, coe_pow_mem_sphereDisc]
      exact hu.1
  obtain ⟨hG1, hd1, hi1, him1⟩ := key hμ hB
  obtain ⟨hG2, hd2, hi2, him2⟩ := key hμ' hB'
  simp only [ht] at him1 him2
  have h1 : ∀ m : ℕ, (1 : ℝ) ^ ((m : ℝ)⁻¹) = 1 := fun m => Real.one_rpow _
  obtain ⟨σ, hσ, hσμ, ξ, hξ, h⟩ := StableMappingClass.Moduli.exists_match (G := G)
    (t := (R ^ 2)⁻¹) (a₀ := (R ^ 2)⁻¹) (b₀ := 1) (V := univ) (by positivity) le_rfl
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hR two_ne_zero)) le_rfl hμ' hG2 hd2 hi2
    (by simpa only [onFun, him2] using hB'.disjoint)
    (fun y hy => by simpa only [him2, mem_univ, true_iff] using (hU hB' y).2 hy) μ hμ
    (fun i v => B i (a (μ i) * v))
    (fun i v hv => (hd1 i v (by rwa [h1] at hv)).contMDiffAt.continuousAt.continuousWithinAt)
    (fun i v hv => hG1 i v (by rwa [h1] at hv))
    (fun i => by rw [h1]; exact hi1 i)
    (by simpa only [onFun, h1, him1] using hB.disjoint)
    (fun i => by
      rw [h1]
      exact isOpen_image_of_isLocalDiffeomorphAt (isOpen_ring _ _) (hd1 i))
    (fun y => by simpa only [h1, him1, mem_univ, true_and] using hU hB y)
  refine ⟨Equiv.ofBijective σ hσ, hσμ, ξ, hξ, fun i u hu => ?_⟩
  have h2 : a (μ i) * ((a (μ i))⁻¹ * u) = u := mul_inv_cancel_left₀ (ha0 _) u
  have h3 := h i ((a (μ i))⁻¹ * u) (by
    rw [h1]
    exact (hring (hμ i)).1 (h2.symm ▸ hu))
  simp only [hσμ, h2] at h3
  rw [h3, mul_left_comm, h2]
  rfl

end GromovWitten
