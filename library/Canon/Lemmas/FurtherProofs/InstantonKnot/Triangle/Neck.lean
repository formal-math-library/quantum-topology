/-
The necks of the closed four-manifold of a triangle of surgeries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Orientation

/-!
# The necks of the closed four-manifold of a triangle of surgeries

The times of the universal cover of the circle are chosen such that the middles of the three arcs
are the times `0`, `1` and `2`.  Over each arc the closed four-manifold is a neck, the product of an
interval with a filling.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.clock`: the universal cover of the circle.
* `FurtherProofs.InstantonKnot.Circuit.neck`: the necks.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.preservesAt_neck`: they keep the orientations.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

/-- The universal cover of the circle.  The middle of the arc `k` is the time `k`, and three units
of time are one turn. -/
def clock (u : ℝ) : Circle := Circle.exp ((2 * u / 3 + 1) * Real.pi)

theorem isLocalDiffeomorph_clock {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t => clock (b + a * t) := fun t => by
  let e : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun t => (2 * (b + a * t) / 3 + 1) * Real.pi
      invFun := fun v => (3 * (v / Real.pi - 1) / 2 - b) / a
      left_inv := fun t => by field_simp; ring
      right_inv := fun v => by field_simp; ring
      contMDiff_toFun := ContDiff.contMDiff
        (f := fun t : ℝ => (2 * (b + a * t) / 3 + 1) * Real.pi) (by fun_prop)
      contMDiff_invFun := ContDiff.contMDiff
        (f := fun v : ℝ => (3 * (v / Real.pi - 1) / 2 - b) / a) (by fun_prop) }
  exact (e.isLocalDiffeomorph t).comp _ _ (isLocalDiffeomorph_circleExp _)

theorem preserves_clock {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Manifold3.realLine.Preserves Surface.circleOrientation fun t => clock (b + a * t) := fun t =>
  Orientation.PreservesAt.comp (f := fun t => (2 * (b + a * t) / 3 + 1) * Real.pi)
    (Surface.preserves_circleExp _)
    (Orientation.preservesAt_ofModel_of_hasDerivAt_pos (u := 2 * a / 3 * Real.pi)
      ((((((hasDerivAt_id t).const_mul a).const_add b).const_mul 2).div_const 3).add_const
        1 |>.mul_const Real.pi |>.congr_deriv (by ring)) (by positivity) _)
    (isLocalDiffeomorph_circleExp.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (DifferentiableAt.mdifferentiableAt (by fun_prop))

theorem clock_add_half (k : Fin 3) (t : ℝ) :
    clock (k + t / 2) = root k * Circle.exp (Real.pi / 3 * t + Real.pi) := by
  rw [clock, root, ← Circle.exp_add]
  congr 1
  ring

theorem half_lt_cos_iff {t : ℝ} (ht : |t| ≤ 3) :
    1 / 2 < Real.cos (Real.pi / 3 * t) ↔ |t| < 1 := by
  have h0 := Real.pi_pos
  have h1 : Real.cos (Real.pi / 3 * t) = Real.cos (Real.pi / 3 * |t|) := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity)]
  rw [h1, ← Real.cos_pi_div_three, Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by linarith⟩
    ⟨by positivity, by nlinarith⟩, mul_lt_iff_lt_one_right (by positivity)]

theorem root_mul_exp_mem_arc_iff {k : Fin 3} {s : ℝ} :
    root k * Circle.exp (s + Real.pi) ∈ arc k ↔ 1 / 2 < Real.cos s := by
  have h : ((root k * Circle.exp (s + Real.pi) : Circle) * conj (root k : ℂ)).re =
      -Real.cos s := by
    rw [Circle.coe_mul, mul_right_comm, Complex.mul_conj', Circle.norm_coe, coe_exp_add_pi]
    simp
  show _ < (-1 / 2 : ℝ) ↔ _
  rw [h]
  constructor <;> intro h <;> linarith

theorem injOn_clock (k : Fin 3) : InjOn (fun t => clock (k + t / 2)) (Ioo (-1) 1) := by
  intro t ht t' ht' h
  have h0 := Real.pi_pos
  simp only [clock_add_half, Circle.exp_add, ← mul_assoc, mul_left_inj, mul_right_inj] at h
  have h1 : Complex.arg (Circle.exp (Real.pi / 3 * t)) =
      Complex.arg (Circle.exp (Real.pi / 3 * t')) := congrArg (fun z : Circle => Complex.arg z) h
  rw [Circle.arg_exp (by nlinarith [ht.1]) (by nlinarith [ht.2]),
    Circle.arg_exp (by nlinarith [ht'.1]) (by nlinarith [ht'.2])] at h1
  exact mul_left_cancel₀ (by positivity) h1

/-- The times of the arcs. -/
theorem image_clock (k : Fin 3) : (fun t => clock (k + t / 2)) '' Ioo (-1) 1 = arc k := by
  have h0 := Real.pi_pos
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : |t| < 1 := abs_lt.2 ht
    show clock (k + t / 2) ∈ arc k
    rw [clock_add_half, root_mul_exp_mem_arc_iff, half_lt_cos_iff (by linarith)]
    exact h1
  · set w : Circle := (root k)⁻¹ * z * (Circle.exp Real.pi)⁻¹ with hw
    have h1 : z = root k * Circle.exp (Real.pi / 3 * (3 / Real.pi * Complex.arg w) + Real.pi) := by
      rw [Circle.exp_add, ← mul_assoc (Real.pi / 3), div_mul_div_cancel₀ (by norm_num),
        div_self h0.ne', one_mul, Circle.exp_arg, hw]
      group
    have h2 : |3 / Real.pi * Complex.arg w| ≤ 3 := by
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ h0]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (by norm_num)
    rw [h1, root_mul_exp_mem_arc_iff, half_lt_cos_iff h2] at hz
    exact ⟨_, abs_lt.1 hz, (clock_add_half k _).trans h1.symm⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y} (hτ : IsTube τ) {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {k : Fin 3}
  {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'} (h : IsFilling k τ ψ τ')

include h

theorem exists_neck : ∃ c : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (ℝ × Y') (Circuit hτ) ∞,
    c.source = Ioo (-1) 1 ×ˢ univ ∧ c.target = height hτ ⁻¹' arc k ∧
      ∀ p ∈ c.source, levelMap hτ ψ τ' k (c p) = (clock (k + p.1 / 2), p.2) := by
  obtain ⟨Φ, hΦ, h2, h3⟩ := exists_level hτ h
  have h4 : (fun t : ℝ => clock (k + t / 2)) = fun t => clock (k + 1 / 2 * t) := by
    funext t
    rw [div_eq_inv_mul, one_div]
  obtain ⟨e, he, he', he''⟩ := exists_partialDiffeomorph_of_injOn
    (fun t _ => isLocalDiffeomorph_clock one_half_pos.ne' k t) (h4 ▸ injOn_clock k) isOpen_Ioo
  rw [← h4, image_clock] at he'
  rw [← h4] at he''
  have h5 : (e.prod (Diffeomorph.refl (𝓡 3) Y' ∞).toPartialDiffeomorph).source =
      Ioo (-1) 1 ×ˢ univ := congrArg (· ×ˢ univ) he
  have h6 : (e.prod (Diffeomorph.refl (𝓡 3) Y' ∞).toPartialDiffeomorph).target = Φ.target :=
    (congrArg (· ×ˢ univ) he').trans h3.symm
  refine ⟨(e.prod (Diffeomorph.refl (𝓡 3) Y' ∞).toPartialDiffeomorph).trans Φ.symm, ?_, ?_,
    fun p hp => ?_⟩
  · refine (inter_eq_left.2 fun p hp => ?_).trans h5
    exact h6.le (PartialEquiv.map_source _ hp)
  · refine (inter_eq_left.2 fun x hx => ?_).trans h2
    exact h6.ge (Φ.map_source hx)
  · exact (hΦ _).symm.trans ((Φ.right_inv hp.2).trans (Prod.ext (congrFun he'' p.1) rfl))

/-- **The neck over an arc.** -/
def neck : OpenPartialHomeomorph (ℝ × Y') (Circuit hτ) :=
  (exists_neck hτ h).choose.toOpenPartialHomeomorph

theorem source_neck : (neck hτ h).source = Ioo (-1) 1 ×ˢ univ :=
  (exists_neck hτ h).choose_spec.1

theorem target_neck : (neck hτ h).target = height hτ ⁻¹' arc k :=
  (exists_neck hτ h).choose_spec.2.1

theorem levelMap_neck {p : ℝ × Y'} (hp : p ∈ (neck hτ h).source) :
    levelMap hτ ψ τ' k (neck hτ h p) = (clock (k + p.1 / 2), p.2) :=
  (exists_neck hτ h).choose_spec.2.2 p hp

theorem contMDiffOn_neck :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (neck hτ h) (neck hτ h).source :=
  (exists_neck hτ h).choose.contMDiffOn_toFun

theorem contMDiffOn_neck_symm :
    ContMDiffOn (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (neck hτ h).symm (neck hτ h).target :=
  (exists_neck hτ h).choose.contMDiffOn_invFun

/-- **The necks keep the orientations.** -/
theorem preservesAt_neck [IsManifold (𝓡 3) ∞ Y'] {o : Manifold.Orientation (𝓡 3) Y}
    {o' : Manifold.Orientation (𝓡 3) Y'} {oC : Manifold.Orientation (𝓡 4) (Circuit hτ)}
    (hC : (Surface.circleOrientation.prod (o.restrictOpens hτ.exterior)).Preserves oC (outer hτ))
    (hψ : ∀ y ∈ hτ.exterior, o.PreservesAt o' ψ y) {p : ℝ × Y'} (hp : p ∈ (neck hτ h).source) :
    (Manifold3.realLine.prod o').PreservesAt oC (neck hτ h) p := by
  have h1 : height hτ (neck hτ h p) ∈ arc k := (target_neck hτ h).le ((neck hτ h).map_source hp)
  obtain ⟨Φ, hΦ, h2, -⟩ := exists_level hτ h
  have h3 : MDifferentiableAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) (levelMap hτ ψ τ' k) (neck hτ h p) :=
    funext hΦ ▸ (Φ.isLocalDiffeomorphAt _ _ _ (h2.ge h1)).contMDiffAt.mdifferentiableAt (by simp)
  refine Orientation.PreservesAt.of_comp_left (preservesAt_levelMap hτ hC h hψ h1)
    ((Orientation.PreservesAt.prodMap (preserves_clock one_half_pos k p.1) (o'.preservesAt_id p.2)
      ((isLocalDiffeomorph_clock one_half_pos.ne' k).contMDiff.mdifferentiableAt (by simp))
      mdifferentiableAt_id).congr_of_eventuallyEq ?_) h3
    (((contMDiffOn_neck hτ h).contMDiffAt ((neck hτ h).open_source.mem_nhds hp)).mdifferentiableAt
      (by simp))
  filter_upwards [(neck hτ h).open_source.mem_nhds hp] with q hq
  rw [Function.comp_apply, levelMap_neck hτ h hq]
  exact Prod.ext (congrArg (fun u => clock (k + u)) (one_div_mul_eq_div 2 q.1)) rfl

end FurtherProofs.InstantonKnot.Circuit
