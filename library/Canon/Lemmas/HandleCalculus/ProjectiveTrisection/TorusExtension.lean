/-
Extending maps from the boundary of a solid torus and of a ball.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps extended from spheres

A map on the unit sphere of a normed space, with parameters in a compact space, extends to the
ball by its product with the norm.  A map of the torus to the circle whose first circle bounds a
disc is, up to a map of the second circle, the exponential of a real function, so it extends to
the solid torus.

* `HandleCalculus.exists_radial_extension`, `HandleCalculus.exists_real_lift`.
-/

open Set Metric Function Topology
open scoped Real unitInterval

noncomputable section

namespace HandleCalculus

/-- **Extension by the norm.** -/
theorem exists_radial_extension {V W A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace A] [CompactSpace A]
    {F : sphere (0 : V) 1 × A → W} (hF : Continuous F) :
    ∃ G : closedBall (0 : V) 1 × A → W, Continuous G ∧
      (∀ (u : sphere (0 : V) 1) a, G (⟨u, sphere_subset_closedBall u.2⟩, a) = F (u, a)) ∧
      (∀ r, (∀ p, ‖F p‖ = r) → ∀ q, ‖G q‖ = ‖(q.1 : V)‖ * r) ∧
        ∀ r, (∀ p, ‖F p‖ ≤ r) → ∀ q, ‖G q‖ ≤ ‖(q.1 : V)‖ * r := by
  classical
  let G : closedBall (0 : V) 1 × A → W := fun q =>
    if h : (q.1 : V) = 0 then 0
    else ‖(q.1 : V)‖ • F (⟨‖(q.1 : V)‖⁻¹ • (q.1 : V), by simp [norm_smul, h]⟩, q.2)
  refine ⟨G, continuous_iff_continuousAt.2 fun q => ?_, fun u a => ?_, fun r hr q => ?_,
    fun r hr q => ?_⟩
  · by_cases h : (q.1 : V) = 0
    · obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
      have hG : G q = 0 := dif_pos h
      rw [ContinuousAt, hG]
      refine squeeze_zero_norm (a := fun x => ‖(x.1 : V)‖ * max C 0) (fun x => ?_) ?_
      · by_cases hx : (x.1 : V) = 0
        · simp [G, hx]
        · rw [show G x = _ from dif_neg hx]
          simp only [norm_smul, norm_norm]
          exact mul_le_mul_of_nonneg_left ((hC _ (mem_range_self _)).trans (le_max_left C 0))
            (norm_nonneg _)
      · have := ((continuous_subtype_val.comp continuous_fst).norm.mul
          (continuous_const (y := max C 0))).tendsto q
        simpa [h, Pi.mul_def] using this
    · have hU : IsOpen {x : closedBall (0 : V) 1 × A | (x.1 : V) ≠ 0} :=
        isOpen_ne_fun (continuous_subtype_val.comp continuous_fst) continuous_const
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun x : {x : closedBall (0 : V) 1 × A | (x.1 : V) ≠ 0} => (x.1.1 : V) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have := hc.norm.smul (hF.comp
        ((((hc.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2).smul hc).subtype_mk fun x => by
          simp [norm_smul, show (x.1.1 : V) ≠ 0 from x.2]).prodMk
            (continuous_snd.comp continuous_subtype_val)))
      refine this.congr fun x => ?_
      show _ = G x.1
      rw [show G x.1 = _ from dif_neg x.2]
      rfl
  · have hu : (u : V) ≠ 0 := ne_zero_of_mem_unit_sphere u
    rw [show G (⟨(u : V), _⟩, a) = _ from dif_neg hu]
    simp [norm_eq_of_mem_sphere u]
  · by_cases h : (q.1 : V) = 0
    · simp [G, h]
    · rw [show G q = _ from dif_neg h]
      simp only [norm_smul, norm_norm, hr]
  · by_cases h : (q.1 : V) = 0
    · simp [G, h]
    · rw [show G q = _ from dif_neg h]
      simp only [norm_smul, norm_norm]
      exact mul_le_mul_of_nonneg_left (hr _) (norm_nonneg _)

/-- A family of loops in the circle lifts to paths which all end at the same point. -/
theorem exists_lift_loops {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (H : C(I × A, Circle)) (h0 : ∀ a, H (0, a) = 1) (h1 : ∀ a, H (1, a) = 1) :
    ∃ Φ : C(I × A, ℝ), (∀ x, Circle.exp (Φ x) = H x) ∧ (∀ a, Φ (0, a) = 0) ∧
      ∀ a b, Φ (1, a) = Φ (1, b) := by
  have cov := Circle.isCoveringMap_exp
  have h : ∀ a, H (0, a) = Circle.exp ((ContinuousMap.const A (0 : ℝ)) a) := fun a => by simp [h0]
  refine ⟨cov.liftHomotopy H (.const A 0) h, congrFun (cov.liftHomotopy_lifts H _ h),
    fun a => cov.liftHomotopy_zero H _ h a, fun a b => ?_⟩
  refine congrFun (cov.eq_of_comp_eq (A := A)
    (g₁ := fun a => cov.liftHomotopy H (.const A 0) h (1, a))
    (g₂ := fun _ => cov.liftHomotopy H (.const A 0) h (1, b))
    ((map_continuous _).comp (Continuous.prodMk_right 1)) continuous_const
    (funext fun x => ?_) b rfl) a
  exact ((congrFun (cov.liftHomotopy_lifts H _ h) (1, x)).trans (h1 x)).trans
    ((congrFun (cov.liftHomotopy_lifts H _ h) (1, b)).trans (h1 b)).symm

/-- The circle map of angle `2π t`. -/
theorem continuous_exp_two_pi_mul : Continuous fun t : I => Circle.exp (2 * π * (t : ℝ)) :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)

/-- **A map of the torus whose first circle bounds a disc is an exponential up to a map of the
second circle.** -/
theorem exists_real_lift {lam : Circle × Circle → Circle} (hlam : Continuous lam) (b : Circle)
    {L : closedBall (0 : ℂ) 1 → Circle} (hL : Continuous L)
    (hLb : ∀ u : Circle, L ⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩ = lam (u, b)) :
    ∃ ψ : Circle × Circle → ℝ, Continuous ψ ∧
      ∀ u v, lam (u, v) = lam (1, v) * Circle.exp (ψ (u, v)) := by
  let H : C(I × Circle, Circle) :=
    ⟨fun x => lam (Circle.exp (2 * π * (x.1 : ℝ)), x.2) / lam (1, x.2),
      (hlam.comp ((continuous_exp_two_pi_mul.comp continuous_fst).prodMk continuous_snd)).div'
        (hlam.comp (continuous_const.prodMk continuous_snd))⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := exists_lift_loops H (fun a => by simp [H]) (fun a => by simp [H])
  let pt : I × I → closedBall (0 : ℂ) 1 := fun x =>
    ⟨((x.2 : ℝ) : ℂ) * Circle.exp (2 * π * (x.1 : ℝ)), mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg x.2.2.1]
      exact x.2.2.2)⟩
  have hpt : Continuous pt :=
    (((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (continuous_exp_two_pi_mul.comp continuous_fst)))).subtype_mk _
  let K : C(I × I, Circle) :=
    ⟨fun x => L (pt x) / L (pt (0, x.2)), (hL.comp hpt).div'
      (hL.comp (hpt.comp (continuous_const.prodMk continuous_snd)))⟩
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := exists_lift_loops K (fun a => by simp [K]) (fun a => by simp [K, pt])
  have hzero : ∀ v, Φ (1, v) = 0 := fun v => by
    have e1 : (fun t : I => Φ (t, b)) = fun t => Ψ (t, 1) := by
      refine Circle.isCoveringMap_exp.eq_of_comp_eq (A := I) ((map_continuous Φ).comp
        (continuous_id.prodMk continuous_const)) ((map_continuous Ψ).comp
        (continuous_id.prodMk continuous_const)) (funext fun t => ?_) 0
        ((hΦ0 b).trans (hΨ0 1).symm)
      simp [hΦ, hΨ, H, K, pt, ← hLb]
    have e2 : (fun t : I => Ψ (t, 0)) = fun _ => 0 :=
      Circle.isCoveringMap_exp.eq_of_comp_eq (A := I) ((map_continuous Ψ).comp
        (continuous_id.prodMk continuous_const)) continuous_const
        (funext fun t => by simp [hΨ, K, pt]) 0 (hΨ0 0)
    rw [hΦ1 v b, congrFun e1 1, hΨ1 1 0, congrFun e2 1]
  let q : I × Circle → Circle × Circle := fun x => (Circle.exp (2 * π * (x.1 : ℝ)), x.2)
  have hq : Continuous q :=
    (continuous_exp_two_pi_mul.comp continuous_fst).prodMk continuous_snd
  have hsurj : Surjective q := fun p => by
    obtain ⟨t, ht, htp⟩ : ∃ t ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * t) = p.1 := by
      obtain ⟨s, hs⟩ := Circle.exp_surjective p.1
      obtain ⟨t, ht, k, hk⟩ : ∃ t ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, 2 * π * t = s + k * (2 * π) := by
        refine ⟨Int.fract (s / (2 * π)), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          -⌊s / (2 * π)⌋, ?_⟩
        rw [Int.fract]
        push_cast
        field_simp
        ring
      exact ⟨t, ht, by rw [hk, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hs]⟩
    exact ⟨(⟨t, ht⟩, p.2), Prod.ext htp rfl⟩
  have hfac : ∀ x y, q x = q y → Φ x = Φ y := by
    rintro ⟨t, v⟩ ⟨t', v'⟩ h
    obtain ⟨h1, rfl : v = v'⟩ := Prod.mk.injEq .. ▸ h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    have hk' : (t : ℝ) - t' = k := by
      have := Real.two_pi_pos
      nlinarith [hk]
    have hk1 : -1 ≤ k ∧ k ≤ 1 := by
      constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;>
        linarith [t.2.1, t.2.2, t'.2.1, t'.2.2]
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · obtain rfl : t = 0 := Subtype.ext (by
        push_cast at hk'; simp only [Icc.coe_zero]; linarith [t.2.1, t'.2.2])
      obtain rfl : t' = 1 := by norm_num at hk'; exact hk'
      rw [hΦ0, hzero]
    · obtain rfl : t = t' := Subtype.ext (by push_cast at hk'; linarith)
      rfl
    · obtain rfl : t' = 0 := Subtype.ext (by
        push_cast at hk'; simp only [Icc.coe_zero]; linarith [t.2.2, t'.2.1])
      obtain rfl : t = 1 := by norm_num at hk'; exact hk'
      rw [hΦ0, hzero]
  refine ⟨fun p => Φ (surjInv hsurj p), ?_, fun u v => ?_⟩
  · refine ((hq.isClosedMap.isQuotientMap hq hsurj).continuous_iff).2 ?_
    exact (map_continuous Φ).congr fun x => hfac _ _ (surjInv_eq hsurj (q x)).symm
  · have h := surjInv_eq hsurj (u, v)
    simp only [q, Prod.mk.injEq] at h
    rw [hΦ]
    simp [H, h.1, h.2]

end HandleCalculus

end
