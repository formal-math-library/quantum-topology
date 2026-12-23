/-
Differentiable changes of parameter of the circles of a plane diagram.
-/
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants

/-!
# Differentiable changes of parameter of the circle

A differentiable homeomorphism of the plane that carries one diagram onto another changes the
parameters of the curves by maps `φ` of the parameter line which commute with the shift by `2π` and
have a positive derivative, but which need not be smooth.  Such maps form a group, and the crossings
of a diagram and their signs are carried along.

## Main results

* `Published.Diagram.crossings_eq_image`, `Published.Diagram.localWrithe_image`: the crossings and
  their signs under a map of the plane.
* `Published.Diagram.contDiff_of_comp_eq`: the change of parameter is smooth if the map of the plane
  is a diffeomorphism.
* `Published.Diagram.not_apply_roundCurve_eq_roundCurve_neg`: an orientation preserving
  differentiable homeomorphism of the plane does not reverse the unit circle.
-/

open Set Filter
open scoped Topology ContDiff

namespace Published.Diagram

open _root_.Diagram _root_.Diagram.PlaneDiagram

/-! ### One change of parameter -/

section Param

variable {φ : ℝ → ℝ}

/-- A map with a positive derivative is differentiable. -/
theorem hasDerivAt_of_deriv_pos (hd : ∀ t, 0 < deriv φ t) (t : ℝ) :
    HasDerivAt φ (deriv φ t) t :=
  (differentiableAt_of_deriv_ne_zero (hd t).ne').hasDerivAt

/-- A map with a positive derivative that commutes with the shift by `2π` is onto. -/
theorem surjective_of_deriv_pos (hs : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi)
    (hd : ∀ t, 0 < deriv φ t) : Function.Surjective φ := by
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_of_deriv_pos hd t).continuousAt
  refine fun y => mem_range_of_exists_le_of_exists_ge hc ?_ ?_
  · obtain ⟨k, hk⟩ := exists_nat_gt ((φ 0 - y) / (2 * Real.pi))
    refine ⟨0 + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi), ?_⟩
    rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi hs]
    have := (div_lt_iff₀ Real.two_pi_pos).1 hk
    push_cast
    linarith
  · obtain ⟨k, hk⟩ := exists_nat_gt ((y - φ 0) / (2 * Real.pi))
    refine ⟨0 + ((k : ℤ) : ℝ) * (2 * Real.pi), ?_⟩
    rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi hs]
    have := (div_lt_iff₀ Real.two_pi_pos).1 hk
    push_cast
    linarith

/-- The inverse of a change of parameter of the circle. -/
theorem exists_inverse (hs : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi)
    (hd : ∀ t, 0 < deriv φ t) : ∃ ψ : ℝ → ℝ, (∀ t, φ (ψ t) = t) ∧
      ∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi ∧ 0 < deriv ψ t := by
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  set e := hm.orderIsoOfSurjective φ (surjective_of_deriv_pos hs hd) with he
  have h1 (t : ℝ) : φ (e.symm t) = t := e.apply_symm_apply t
  refine ⟨e.symm, h1, fun t => ⟨hm.injective ?_, ?_⟩⟩
  · rw [hs, h1, h1]
  · have h2 : HasDerivAt e.symm (deriv φ (e.symm t))⁻¹ t :=
      (hasDerivAt_of_deriv_pos hd _).of_local_left_inverse e.symm.continuous.continuousAt
        (hd _).ne' (Eventually.of_forall h1)
    rw [h2.deriv]
    exact inv_pos.2 (hd _)

/-- A continuous map `φ` of the line is smooth if it carries the parameter of a smooth curve to the
parameter of another one that passes through the same points with nonzero velocity. -/
theorem contDiff_of_comp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ κ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ s, deriv γ s ≠ 0) (hκ : ContDiff ℝ ∞ κ)
    (hφ : Continuous φ) (h : ∀ t, γ (φ t) = κ t) : ContDiff ℝ ∞ φ := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  -- the component of the first curve in the direction of its velocity has a local inverse
  have hf : ContDiffAt ℝ ∞ (fun s => inner ℝ (deriv γ (φ t)) (γ s)) (φ t) :=
    contDiffAt_const.inner ℝ hγ.contDiffAt
  have hd : HasDerivAt (fun s => inner ℝ (deriv γ (φ t)) (γ s))
      (inner ℝ (deriv γ (φ t)) (deriv γ (φ t))) (φ t) :=
    (innerSL ℝ (deriv γ (φ t))).hasFDerivAt.comp_hasDerivAt _
      ((hγ.differentiable (by simp)) (φ t)).hasDerivAt
  have hf' := hd.hasFDerivAt_equiv (inner_self_ne_zero.2 (h0 (φ t)))
  have h1 := (hf.hasStrictFDerivAt' hf' (by simp)).eventually_left_inverse
  have h2 := hf.to_localInverse hf' (by simp)
  rw [h t] at h2
  have h3 : ContDiffAt ℝ ∞ (fun u => inner ℝ (deriv γ (φ t)) (κ u)) t :=
    contDiffAt_const.inner ℝ hκ.contDiffAt
  refine (ContDiffAt.comp t h2 h3).congr_of_eventuallyEq ?_
  filter_upwards [hφ.continuousAt.eventually h1] with u hu
  rw [Function.comp_apply, ← h u]
  exact hu.symm

end Param

/-! ### The crossings and their signs -/

section Crossings

variable {n : ℕ} {D D' : PlaneDiagram n} {φ : Fin n → ℝ → ℝ}
  {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- Changes of parameter of the circles preserve and reflect the relation of being the same point of
the circles. -/
theorem sameParam_iff (hφ : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi ∧ 0 < deriv (φ i) t)
    {i j : Fin n} {s t : ℝ} : SameParam i j (φ i s) (φ j t) ↔ SameParam i j s t := by
  have hs (i : Fin n) (t : ℝ) (k : ℤ) :
      φ i (t + k * (2 * Real.pi)) = φ i t + k * (2 * Real.pi) :=
    Knot.Link.add_int_mul_two_pi_of_add_two_pi (fun t => (hφ i t).1) t k
  constructor
  · rintro ⟨rfl, k, hk⟩
    have h1 : φ i s = φ i (t + k * (2 * Real.pi)) := by
      rw [hs]
      linarith
    exact ⟨rfl, k, by linarith [(strictMono_of_deriv_pos fun t => (hφ i t).2).injective h1]⟩
  · rintro ⟨rfl, k, hk⟩
    have h1 : s = t + k * (2 * Real.pi) := by linarith
    exact ⟨rfl, k, by rw [h1, hs]; ring⟩

/-- If the curves of `D'` are the images, under an injective map `g` of the plane, of the curves of
`D` with changed parameters, then the crossings of `D'` are the images of the crossings of `D`. -/
theorem crossings_eq_image
    (hφ : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi ∧ 0 < deriv (φ i) t)
    (hg : Function.Injective g) (hD' : ∀ i t, D' i t = g (D i (φ i t))) :
    D'.crossings = g '' D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    rw [hD'] at h1 h2
    exact ⟨D i (φ i s), ⟨i, j, φ i s, φ j t, rfl, hg (h2.trans h1.symm),
      fun h => hne ((sameParam_iff hφ).1 h)⟩, h1⟩
  · rintro ⟨p, ⟨i, j, s, t, h1, h2, hne⟩, rfl⟩
    obtain ⟨s, rfl⟩ := surjective_of_deriv_pos (fun t => (hφ i t).1) (fun t => (hφ i t).2) s
    obtain ⟨t, rfl⟩ := surjective_of_deriv_pos (fun t => (hφ j t).1) (fun t => (hφ j t).2) t
    exact ⟨i, j, s, t, by rw [hD', h1], by rw [hD', h2], fun h => hne ((sameParam_iff hφ).2 h)⟩

/-- If the curves of `D'` are the images, under an orientation preserving differentiable injective
map `g` of the plane, of the curves of `D` with changed parameters, and the overcrossings
correspond, then the sign of the image of a point is the sign of the point. -/
theorem localWrithe_image
    (hφ : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi ∧ 0 < deriv (φ i) t)
    (hg : Function.Injective g) (hgd : Differentiable ℝ g)
    (hpos : ∀ x, 0 < planeDet (fderiv ℝ g x (EuclideanSpace.single 0 1))
      (fderiv ℝ g x (EuclideanSpace.single 1 1)))
    (hD' : ∀ i t, D' i t = g (D i (φ i t))) (ho : ∀ i t, D'.IsOver i t ↔ D.IsOver i (φ i t))
    (p : EuclideanSpace ℝ (Fin 2)) : D'.localWrithe (g p) = D.localWrithe p := by
  by_cases hp : p ∈ D.crossings
  · obtain ⟨i, j, s, t, rfl, h2, hne, hi, -⟩ := D.exists_over_of_mem_crossings hp
    obtain ⟨s, rfl⟩ := surjective_of_deriv_pos (fun t => (hφ i t).1) (fun t => (hφ i t).2) s
    obtain ⟨t, rfl⟩ := surjective_of_deriv_pos (fun t => (hφ j t).1) (fun t => (hφ j t).2) t
    have hder (k : Fin n) (u : ℝ) : deriv (D' k) u =
        fderiv ℝ g (D k (φ k u)) (deriv (φ k) u • deriv (D k) (φ k u)) := by
      have h3 : HasDerivAt (fun v => D k (φ k v)) (deriv (φ k) u • deriv (D k) (φ k u)) u :=
        ((D.contDiff k).differentiable (by simp) _).hasDerivAt.scomp u
          (hasDerivAt_of_deriv_pos (fun t => (hφ k t).2) u)
      rw [show D' k = g ∘ fun v => D k (φ k v) from funext (hD' k)]
      exact ((hgd _).hasFDerivAt.comp_hasDerivAt u h3).deriv
    have h3 := D'.localWrithe_of_over ((hD' i s).trans ((congrArg g h2.symm).trans (hD' j t).symm))
      (fun h => hne ((sameParam_iff hφ).2 h)) ((ho i s).2 hi)
    rw [hD'] at h3
    rw [h3, D.localWrithe_of_over h2.symm hne hi, hder, hder, h2, planeDet_map]
    have h4 : planeDet (deriv (φ i) s • deriv (D i) (φ i s))
        (deriv (φ j) t • deriv (D j) (φ j t)) = deriv (φ i) s * deriv (φ j) t *
          planeDet (deriv (D i) (φ i s)) (deriv (D j) (φ j t)) := by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [h4, mul_pos_iff_of_pos_left (hpos _),
      mul_pos_iff_of_pos_left (mul_pos (hφ i s).2 (hφ j t).2)]
  · rw [D.localWrithe_eq_zero hp, D'.localWrithe_eq_zero]
    rwa [crossings_eq_image hφ hg hD', hg.mem_set_image]

end Crossings

/-! ### The direction of a circle -/

/-- An orientation preserving differentiable homeomorphism of the plane does not carry the unit
circle, run through counterclockwise, to the unit circle run through clockwise. -/
theorem not_apply_roundCurve_eq_roundCurve_neg
    (g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (hg : Differentiable ℝ g)
    (hpos : ∀ x, 0 < planeDet (fderiv ℝ g x (EuclideanSpace.single 0 1))
      (fderiv ℝ g x (EuclideanSpace.single 1 1)))
    {φ : ℝ → ℝ} (hs : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) (hd : ∀ t, 0 < deriv φ t) :
    ¬ ∀ t, g (roundCurve (φ t)) = roundCurve (-t) := by
  intro h
  have hS (x : EuclideanSpace ℝ (Fin 2)) : ‖g x‖ = 1 ↔ ‖x‖ = 1 := by
    constructor <;> intro hx
    · obtain ⟨u, hu⟩ := exists_roundCurve_eq hx
      rw [g.injective (hu.symm.trans ((neg_neg u ▸ h (-u)).symm)), norm_roundCurve]
    · obtain ⟨s, rfl⟩ := exists_roundCurve_eq hx
      obtain ⟨t, rfl⟩ := surjective_of_deriv_pos hs hd s
      rw [h, norm_roundCurve]
  have hp : ‖roundCurve (φ 0)‖ = 1 := norm_roundCurve _
  have h0 : g (roundCurve (φ 0)) = roundCurve 0 := by simpa using h 0
  set A := fderiv ℝ g (roundCurve (φ 0))
  -- the image of the outer normal vector does not point into the disc
  have hrad : 0 ≤ A (roundCurve (φ 0)) 0 := by
    have hmax : IsMaxOn (fun x => ‖g x‖ ^ 2) (Metric.closedBall 0 1) (roundCurve (φ 0)) := by
      intro x hx
      have h1 := norm_apply_le_one_of_circle g hS (mem_closedBall_zero_iff.1 hx)
      change ‖g x‖ ^ 2 ≤ ‖g (roundCurve (φ 0))‖ ^ 2
      rw [(hS _).2 hp]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcone : -roundCurve (φ 0) ∈
        posTangentConeAt (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (roundCurve (φ 0)) := by
      refine mem_posTangentConeAt_of_segment_subset ((convex_closedBall 0 1).segment_subset
        (mem_closedBall_zero_iff.2 hp.le) ?_)
      rw [add_neg_cancel]
      exact Metric.mem_closedBall_self zero_le_one
    have hle := hmax.localize.hasFDerivWithinAt_nonpos
      (hg _).hasFDerivAt.norm_sq.hasFDerivWithinAt hcone
    have hin : inner ℝ (roundCurve 0) (A (roundCurve (φ 0))) = A (roundCurve (φ 0)) 0 := by
      simp [roundCurve, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [h0, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
      Function.comp_apply, map_neg, nsmul_eq_mul, innerSL_apply_apply] at hle
    rw [hin] at hle
    norm_num at hle
    exact hle
  -- the image of the velocity points clockwise
  have htan : deriv φ 0 • A !₂[-Real.sin (φ 0), Real.cos (φ 0)] = !₂[0, -1] := by
    have h1 := (hg _).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_roundCurve (φ 0)).scomp 0 (hasDerivAt_of_deriv_pos hd 0))
    have h2 := (hasDerivAt_roundCurve (-0)).scomp 0 (hasDerivAt_neg (0 : ℝ))
    rw [← map_smul]
    refine (h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall h))).trans ?_
    ext i
    fin_cases i <;> simp
  have h1 : deriv φ 0 * planeDet (A !₂[-Real.sin (φ 0), Real.cos (φ 0)]) (A (roundCurve (φ 0))) =
      A (roundCurve (φ 0)) 0 := by
    have h2 (u v : EuclideanSpace ℝ (Fin 2)) : deriv φ 0 * planeDet u v =
        planeDet (deriv φ 0 • u) v := by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2, htan]
    simp [planeDet]
  have h3 : planeDet !₂[-Real.sin (φ 0), Real.cos (φ 0)] (roundCurve (φ 0)) = -1 := by
    simp only [planeDet, roundCurve]
    simp
    linarith [Real.sin_sq_add_cos_sq (φ 0)]
  rw [planeDet_map, h3] at h1
  nlinarith [mul_pos (hd 0) (hpos (roundCurve (φ 0)))]

end Published.Diagram
