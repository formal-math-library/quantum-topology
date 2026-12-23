/-
The solid torus about the great circle in a lens space, and the exponents as monodromies.
-/
import Canon.Lemmas.FloerLinks.Greene.DualClass
import Canon.Lemmas.FloerLinks.Greene.Gamma.LensUnknot
import Canon.Lemmas.FloerLinks.Greene.Torsion.Monodromy

/-!
# The lens space around the great circle

The solid torus `coreMap` of the lens space is injective up to whole turns, its core misses the
complement of the great circle, and its core has exponent one.  The projection of the sphere is a
covering with cyclic group, in which the exponent of a loop is its monodromy.

## Main results

* `FloerLinks.Greene.coreMap_eq_iff`, `FloerLinks.Greene.coreMap_core_ne_upMap`.
* `FloerLinks.Greene.exists_lensMonodromy`: exponents as monodromies.
-/

open scoped Manifold ContDiff Real
open Metric Set Manifold3 Manifold3.UnknotSurgery Knot.SphereTube

noncomputable section

namespace FloerLinks.Greene

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
  finrank_real_complexPlane_eq_three_add_one

variable {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {n : ℕ} {q : ℤ} {π₀ : S3 → L}

/-- The coordinates of a point of the solid torus about the great circle. -/
theorem coreMap_coords (n : ℕ) (q : ℤ) (p : ℝ × ℂ) :
    zCoord (tubeMap q (angleChange (1 / n : ℝ) 0 0 1 p) : EuclideanSpace ℝ (Fin 4)) =
        ((Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) * Complex.exp (((p.1 / n : ℝ) : ℂ) * Complex.I) ∧
      wCoord (tubeMap q (angleChange (1 / n : ℝ) 0 0 1 p) : EuclideanSpace ℝ (Fin 4)) =
        ((Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) *
          (Complex.exp (((q * (p.1 / n) : ℝ) : ℂ) * Complex.I) * p.2) := by
  rw [coe_tubeMap, zCoord_tubeFun, wCoord_tubeFun, angleChange_scale]
  refine ⟨rfl, ?_⟩
  simp only [rho, twist]
  congr 3
  push_cast
  ring

/-- The solid torus is injective up to whole turns. -/
theorem coreMap_eq_iff (hπ : IsLensSpaceProjection (𝓡 3) n q (π₀ ∘ complexCoordinates))
    (hn : 0 < n) (p p' : ℝ × ℂ) :
    coreMap π₀ n q p = coreMap π₀ n q p' ↔
      p.2 = p'.2 ∧ ∃ m : ℤ, p.1 - p'.1 = m * (2 * π) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨hz, hw⟩ := coreMap_coords n q p
  obtain ⟨hz', hw'⟩ := coreMap_coords n q p'
  rw [coreMap, coreMap, apply_eq_iff hπ, hz, hw, hz', hw']
  set r := (Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹
  set r' := (Real.sqrt (1 + ‖p'.2‖ ^ 2))⁻¹
  have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hr' : 0 < r' := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  constructor
  · rintro ⟨k, hzk, hwk⟩
    have hrr : r' = r := by
      have := congrArg norm hzk
      simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, abs_of_pos hr', one_mul, mul_one] using this
    rw [hrr, mul_left_comm (Complex.exp _)] at hwk hzk
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    replace hwk := mul_left_cancel₀ hrC hwk
    replace hzk := mul_left_cancel₀ hrC hzk
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at hzk
    obtain ⟨m, hm⟩ := hzk
    have hm' : p'.1 / n = 2 * π * k / n + p.1 / n + m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    have hp : p'.1 = p.1 + (k + m * n : ℤ) * (2 * π) := by
      push_cast at hm' ⊢
      field_simp at hm'
      linarith
    refine ⟨?_, -(k + m * n), by push_cast at hp ⊢; linarith⟩
    rw [← mul_assoc, ← Complex.exp_add] at hwk
    have he : Complex.exp (((2 * π * (q * k : ℤ) / n : ℝ) : ℂ) * Complex.I +
          ((q * (p.1 / n) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((q * (p'.1 / n) : ℝ) : ℂ) * Complex.I) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(q * m), ?_⟩
      have hreal : 2 * π * (q * k : ℤ) / n + q * (p.1 / n) =
          q * (p'.1 / n) + (-(q * m) : ℤ) * (2 * π) := by
        rw [hp]
        push_cast
        field_simp
        ring
      rw [← add_mul, ← Complex.ofReal_add, hreal]
      push_cast
      ring
    rw [he] at hwk
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) hwk).symm
  · rintro ⟨h2, m, hm⟩
    have hrr : r' = r := by simp only [r, r', h2]
    have hp : p'.1 = p.1 - m * (2 * π) := by linarith
    refine ⟨-m, ?_, ?_⟩
    · rw [hrr, mul_left_comm (Complex.exp _), ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      congr 4
      rw [hp]
      push_cast
      field_simp
      ring
    · rw [hrr, mul_left_comm (Complex.exp _) (r : ℂ), ← mul_assoc (Complex.exp _),
        ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← h2]
      congr 5
      rw [hp]
      push_cast
      field_simp
      ring

/-- The core misses the complement of the great circle. -/
theorem coreMap_core_ne_upMap (hπ : IsLensSpaceProjection (𝓡 3) n q (π₀ ∘ complexCoordinates))
    (t : ℝ) (a : ℤ) (p : ℝ × ℂ) : coreMap π₀ n q (t, 0) ≠ upMap π₀ n a p := by
  intro h
  rw [coreMap, upMap, apply_eq_iff hπ, (coreMap_coords n q (t, 0)).2, (upMap_coords n a p).2] at h
  obtain ⟨k, -, hk⟩ := h
  simp only [mul_zero, mul_eq_zero, Complex.ofReal_eq_zero, inv_eq_zero] at hk
  rcases hk with hk | hk
  · exact (Real.sqrt_pos.2 (by positivity)).ne' hk
  · exact Complex.exp_ne_zero _ hk

/-- **Exponents as monodromies**: the projection is a covering with a cyclic group, whose
generator is the monodromy of the loops of exponent one; the core has exponent one. -/
theorem exists_lensMonodromy (hπ : IsLensSpaceProjection (𝓡 3) n q (π₀ ∘ complexCoordinates))
    (hn : 0 < n) :
    ∃ (G : Type) (_ : CommGroup G)
      (_ : MulAction G (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) (z : G),
      IsQuotientCoveringMap (π₀ ∘ complexCoordinates) G ∧ (∀ g : G, ∃ e : ℤ, g = z ^ e) ∧
      (∀ e : ℤ, z ^ e = 1 ↔ (n : ℤ) ∣ e) ∧
      (∀ (f : ℝ → L) (e : ℤ), HasMonodromy (π₀ ∘ complexCoordinates) f (z ^ e) →
        HasExponent (π₀ ∘ complexCoordinates) n q (fun t => f (t / (2 * π))) e) ∧
      HasMonodromy (π₀ ∘ complexCoordinates) (fun x => coreMap π₀ n q (2 * π * x, 0)) z := by
  set P := π₀ ∘ complexCoordinates with hP
  set ζ := Circle.exp (2 * π / n) with hζdef
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div n hn.ne'
  have hfib : ∀ x y, P x = P y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun x y => (hπ.2.2 x y).trans (LensSpace.mk_eq_mk_iff n q x y)
  let _ : MulAction (Subgroup.zpowers ζ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ComplexSphere.cyclicMulAction ζ q
  have hq := ComplexSphere.isQuotientCoveringMap_of_cyclic hπ.isQuotientMap hζ hn
      (hπ.isCoprime hn) hfib
  let z : Subgroup.zpowers ζ := ⟨ζ, Subgroup.mem_zpowers ζ⟩
  have hz : ∀ e : ℤ, ((z ^ e : Subgroup.zpowers ζ) : Circle) = ζ ^ e := fun e =>
    Subgroup.coe_zpow _ z e
  have hsmul : ∀ (e : ℤ) x, (z ^ e) • x = ComplexSphere.rot (ζ ^ e) (ζ ^ (q * e)) x := by
    intro e x
    show ComplexSphere.rot ((z ^ e : Subgroup.zpowers ζ) : Circle)
      (((z ^ e : Subgroup.zpowers ζ) : Circle) ^ q) x = _
    rw [hz, ← zpow_mul, mul_comm e q]
  refine ⟨Subgroup.zpowers ζ, inferInstance, inferInstance, z, hq, ?_, ?_, ?_, ?_⟩
  · rintro ⟨g, e, rfl⟩
    exact ⟨e, Subtype.ext (hz e).symm⟩
  · intro e
    rw [← hζ.zpow_eq_one_iff_dvd, ← hz, Subtype.ext_iff]
    rfl
  · rintro f e ⟨Λ, hΛ, ht⟩
    refine ⟨Λ.comp ⟨fun t => t / (2 * π), by fun_prop⟩, fun t _ => hΛ _, ?_⟩
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_div,
      div_self Real.two_pi_pos.ne']
    rw [← hsmul, ← ht 0, zero_add]
  · let Γ : C(ℝ, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
      ⟨fun x => ComplexSphere.mk (Circle.exp (2 * π * x / n) : ℂ) 0
        (by rw [Circle.norm_coe, norm_zero]; norm_num), by
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
          (continuous_pi fun i => ?_)) _
        fin_cases i <;> dsimp <;> fun_prop⟩
    refine hasMonodromy_of_lift hq (Λ := Γ) (fun x => congrArg π₀ ?_) (fun x => ?_) ?_
    · refine Subtype.ext (LensSurgery.ext_coords ?_ ?_)
      · rw [(coreMap_coords n q (2 * π * x, 0)).1]
        apply Complex.ext <;>
          simp [Γ, complexCoordinates, zCoord, Circle.coe_exp]
      · rw [(coreMap_coords n q (2 * π * x, 0)).2]
        apply Complex.ext <;> simp [Γ, complexCoordinates, wCoord]
    · exact (coreMap_eq_iff hπ hn _ _).2 ⟨rfl, 1, by push_cast; ring⟩
    · have h := hsmul 1 (Γ 0)
      rw [zpow_one] at h
      rw [h]
      refine ((ComplexSphere.rot_eq_iff).2 ⟨?_, ?_⟩).symm
      · simp [Γ, hζdef]
      · simp [Γ]

end FloerLinks.Greene

end
