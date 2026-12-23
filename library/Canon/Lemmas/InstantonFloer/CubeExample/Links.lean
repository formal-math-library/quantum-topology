/-
The three links of the example as parametrized smooth links.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Arc
import Canon.Lemmas.Knot.UnorientedSkeinTriple.Model

/-!
# The links of the example

The link `2` has the two components `doubleCurve` and its half turn: each is an inner arc and its
inverse in the sphere.  The links `1` and `0` are knots: `knotCurve j` runs at twice the speed
through the four arcs, with the sign `turnSign j` fixing the sense of the second inner arc.

## Main statements

* `InstantonFloer.CubeExample.exists_link_exampleSet`: each of the three sets is the carrier of a
  link.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace InstantonFloer.CubeExample

/-! ### The outer arcs -/

/-- The half turn commutes with the inversion. -/
theorem invPoint_halfTurn (p : EuclideanSpace ℝ (Fin 3)) :
    invPoint (halfTurn p) = halfTurn (invPoint p) := by
  rw [invPoint, invPoint, norm_halfTurn]
  ext k
  fin_cases k <;> simp [halfTurn]

/-- A turned point of the curve is not the origin. -/
theorem halfTurn_arcPoint_ne_zero (τ : ℝ) : halfTurn (arcPoint τ) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_halfTurn, norm_ne_zero_iff]
  exact arcPoint_ne_zero τ

/-- The inversion is injective off the origin. -/
theorem invPoint_inj {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : invPoint p = invPoint q) : p = q := by
  rw [← invPoint_invPoint hp, h, invPoint_invPoint hq]

/-- The inversion takes the punctured open ball out of the closed one. -/
theorem one_lt_norm_invPoint {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) (h : ‖p‖ < 1) :
    1 < ‖invPoint p‖ := by
  rw [norm_invPoint hp]
  exact (one_lt_inv₀ (norm_pos_iff.2 hp)).2 h

/-- **The outer arcs are the inverses of the inner arcs.** -/
theorem mem_outerArcs_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ outerArcs ↔ ∃ τ, |τ| ≤ 1 ∧
      (p = invPoint (arcPoint τ) ∨ p = invPoint (halfTurn (arcPoint τ))) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hne : p ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
    obtain ⟨τ, hτ, h | h⟩ := (mem_innerArcs_iff (invPoint p)).1
      ⟨by rw [norm_invPoint hne]; exact inv_le_one_of_one_le₀ h1, h2⟩
    · exact ⟨τ, hτ, .inl (by rw [← h, invPoint_invPoint hne])⟩
    · exact ⟨τ, hτ, .inr (by rw [← h, invPoint_invPoint hne])⟩
  · rintro ⟨τ, hτ, h⟩
    have key : ∀ q : EuclideanSpace ℝ (Fin 3), q ∈ innerArcs → q ≠ 0 →
        invPoint q ∈ outerArcs := fun q hq hne => by
      refine ⟨?_, by rw [invPoint_invPoint hne]; exact hq.2⟩
      rw [norm_invPoint hne]
      exact (one_le_inv₀ (norm_pos_iff.2 hne)).2 hq.1
    rcases h with rfl | rfl
    · exact key _ ((mem_innerArcs_iff _).2 ⟨τ, hτ, .inl rfl⟩) (arcPoint_ne_zero τ)
    · exact key _ ((mem_innerArcs_iff _).2 ⟨τ, hτ, .inr rfl⟩) (halfTurn_arcPoint_ne_zero τ)

/-! ### Velocities -/

/-- A map with a differentiable left inverse keeps velocities non-zero. -/
theorem deriv_comp_ne_zero_of_leftInverse {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (hh : DifferentiableAt ℝ h α) (hf : DifferentiableAt ℝ f (h α))
    (hg : DifferentiableAt ℝ g (f (h α))) (hgf : ∀ᶠ r in 𝓝 α, g (f (h r)) = h r)
    (hd : deriv h α ≠ 0) : deriv (fun r => f (h r)) α ≠ 0 := fun h0 => by
  have h1 := (hf.hasFDerivAt.comp_hasDerivAt α hh.hasDerivAt)
  have h2 : HasDerivAt (fun r => g (f (h r))) (fderiv ℝ g (f (h α)) 0) α := by
    have := hg.hasFDerivAt.comp_hasDerivAt α h1
    rwa [show fderiv ℝ f (h α) (deriv h α) = 0 from h1.deriv.symm.trans h0] at this
  rw [map_zero] at h2
  exact hd (h2.congr_of_eventuallyEq (hgf.mono fun r e => e.symm)).deriv

/-- The curve at an affine angle. -/
def sweptPoint (c s d α : ℝ) : EuclideanSpace ℝ (Fin 3) := arcPoint (c * sweep (s * α + d))

/-- The swept curve is smooth. -/
theorem contDiff_sweptPoint (c s d : ℝ) : ContDiff ℝ ∞ (sweptPoint c s d) :=
  contDiff_arcPoint.comp (contDiff_const.mul
    (contDiff_sweep.comp ((contDiff_const.mul contDiff_id).add contDiff_const)))

/-- The swept curve has a non-zero velocity while the cosine is non-negative. -/
theorem deriv_sweptPoint_ne_zero {c s d α : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (h : 0 ≤ Real.cos (s * α + d)) : deriv (sweptPoint c s d) α ≠ 0 := by
  have h1 : HasDerivAt (fun r => c * sweep (s * r + d))
      (c * (deriv sweep (s * α + d) * s)) α :=
    ((contDiff_sweep.differentiable (by simp) _).hasDerivAt.comp α
      (((hasDerivAt_id α).const_mul s).add_const d |>.congr_deriv (mul_one s))).const_mul c
  have h2 := (contDiff_arcPoint.differentiable (by simp) _).hasDerivAt.scomp α h1
  rw [show deriv (sweptPoint c s d) α = _ from h2.deriv]
  exact smul_ne_zero (mul_ne_zero hc (mul_ne_zero (deriv_sweep_ne_zero h) hs))
    (deriv_arcPoint_ne_zero _)

/-- The half turn of the swept curve has a non-zero velocity. -/
theorem deriv_halfTurn_sweptPoint_ne_zero {c s d α : ℝ} (hc : c ≠ 0) (hs : s ≠ 0)
    (h : 0 ≤ Real.cos (s * α + d)) : deriv (fun r => halfTurn (sweptPoint c s d r)) α ≠ 0 :=
  deriv_comp_ne_zero_of_leftInverse ((contDiff_sweptPoint c s d).differentiable (by simp) α)
    (contDiff_halfTurn.differentiable (by simp) _) (contDiff_halfTurn.differentiable (by simp) _)
    (.of_forall fun _ => halfTurn_halfTurn _) (deriv_sweptPoint_ne_zero hc hs h)

/-- Inverting a regular curve off the origin gives a regular curve. -/
theorem deriv_invPoint_comp_ne_zero {h : ℝ → EuclideanSpace ℝ (Fin 3)} {α : ℝ}
    (hh : DifferentiableAt ℝ h α) (hne : ∀ r, h r ≠ 0) (hd : deriv h α ≠ 0) :
    deriv (fun r => invPoint (h r)) α ≠ 0 := by
  have hi : invPoint (h α) ≠ 0 := fun h0 => hne α (by
    rw [← invPoint_invPoint (hne α), h0]; simp [invPoint])
  exact deriv_comp_ne_zero_of_leftInverse hh
    ((contDiffAt_invPoint (hne α)).differentiableAt (by simp))
    ((contDiffAt_invPoint hi).differentiableAt (by simp))
    (.of_forall fun r => invPoint_invPoint (hne r)) hd

/-- Inverting a smooth curve off the origin gives a smooth curve. -/
theorem contDiffAt_invPoint_comp {h : ℝ → EuclideanSpace ℝ (Fin 3)} (hh : ContDiff ℝ ∞ h)
    {α : ℝ} (hne : h α ≠ 0) : ContDiffAt ℝ ∞ (fun r => invPoint (h r)) α :=
  ContDiffAt.comp (g := invPoint) (f := h) α (contDiffAt_invPoint hne) hh.contDiffAt

/-- Turning a regular curve gives a regular curve. -/
theorem deriv_turn_comp_ne_zero
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    {h : ℝ → EuclideanSpace ℝ (Fin 3)} {α : ℝ} (hh : DifferentiableAt ℝ h α)
    (hd : deriv h α ≠ 0) : deriv (fun r => R (h r)) α ≠ 0 :=
  deriv_comp_ne_zero_of_leftInverse hh R.toContinuousLinearEquiv.differentiableAt
    R.symm.toContinuousLinearEquiv.differentiableAt (.of_forall fun _ => R.symm_apply_apply _) hd

/-! ### Near the sphere -/

/-- The radial form of the curve near the sphere. -/
theorem arcPoint_mul_sweep {α c : ℝ} (h : 1 / 2 < Real.sin α ^ 2) (hc : c = 1 ∨ c = -1) :
    arcPoint (c * sweep α) = ((√3)⁻¹ * Real.exp (-(Real.cos α / 20))) •
      !₂[1, c * (if 0 < Real.sin α then 1 else -1), c * (if 0 < Real.sin α then 1 else -1)] := by
  rw [sweep_of_sin_sq h, ← mul_assoc]
  refine arcPoint_radial (Real.cos_le_one α) ?_
  rcases hc with rfl | rfl <;> split <;> norm_num

/-- The inverse of the opposite point is the point itself. -/
theorem invPoint_arcPoint_mul_sweep {α c : ℝ} (h : 1 / 2 < Real.sin α ^ 2) (hc : c = 1 ∨ c = -1) :
    invPoint (arcPoint (c * sweep (Real.pi - α))) = arcPoint (c * sweep α) := by
  rcases hc with rfl | rfl
  · simpa using invPoint_arcPoint_sweep h
  · have := invPoint_arcPoint_sweep (α := -α) (by rwa [Real.sin_neg, neg_sq])
    rw [show Real.pi - -α = -(Real.pi - α) + 2 * Real.pi by ring, sweep_add_two_pi, sweep_neg,
      sweep_neg] at this
    simpa using this

/-- The cosine is determined by the sine and its sign. -/
theorem cos_eq_of_sin_eq {α β : ℝ} (hα : 0 ≤ Real.cos α) (hβ : 0 ≤ Real.cos β)
    (h : Real.sin α = Real.sin β) : Real.cos α = Real.cos β := by
  have := Real.sin_sq_add_cos_sq α
  have := Real.sin_sq_add_cos_sq β
  rw [← pow_left_inj₀ hα hβ two_ne_zero]
  rw [h] at *
  linarith

/-! ### The link `2` -/

/-- One component of the link `2`. -/
def doubleCurve (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if 0 ≤ Real.cos θ then arcPoint (sweep θ) else invPoint (arcPoint (sweep (Real.pi - θ)))

/-- Locally the component is one smooth regular curve. -/
theorem exists_doubleCurve_eventuallyEq (θ : ℝ) : ∃ f, ContDiffAt ℝ ∞ f θ ∧
    doubleCurve =ᶠ[𝓝 θ] f ∧ deriv f θ ≠ 0 := by
  rcases le_or_gt 0 (Real.cos θ) with h | h
  · refine ⟨sweptPoint 1 1 0, (contDiff_sweptPoint _ _ _).contDiffAt, ?_,
      deriv_sweptPoint_ne_zero one_ne_zero one_ne_zero (by simpa using h)⟩
    have h0 : 0 < Real.cos θ ∨ 1 / 2 < Real.sin θ ^ 2 := by
      rcases h.eq_or_lt with h' | h'
      · right
        nlinarith [Real.sin_sq_add_cos_sq θ]
      · exact .inl h'
    filter_upwards [((isOpen_lt continuous_const Real.continuous_cos).union
      (isOpen_lt continuous_const (Real.continuous_sin.pow 2))).mem_nhds h0] with x hx
    simp only [doubleCurve, sweptPoint, one_mul, add_zero]
    split
    · rfl
    · rename_i hc
      exact invPoint_arcPoint_sweep (hx.resolve_left fun h1 => hc h1.le)
  · refine ⟨fun x => invPoint (sweptPoint 1 (-1) Real.pi x),
      contDiffAt_invPoint_comp (contDiff_sweptPoint 1 (-1) Real.pi) (arcPoint_ne_zero _),
      ?_, deriv_invPoint_comp_ne_zero ((contDiff_sweptPoint _ _ _).differentiable (by simp) _)
        (fun _ => arcPoint_ne_zero _) (deriv_sweptPoint_ne_zero one_ne_zero (by norm_num) ?_)⟩
    · filter_upwards [(isOpen_lt Real.continuous_cos continuous_const).mem_nhds h] with x hx
      rw [doubleCurve, if_neg (not_le.2 hx), sweptPoint, one_mul, neg_one_mul, neg_add_eq_sub]
    · rw [neg_one_mul, neg_add_eq_sub, Real.cos_pi_sub]
      linarith

/-- The component is periodic. -/
theorem periodic_doubleCurve : Function.Periodic doubleCurve (2 * Real.pi) := fun θ => by
  rw [doubleCurve, doubleCurve, Real.cos_add_two_pi, sweep_add_two_pi,
    show sweep (Real.pi - (θ + 2 * Real.pi)) = sweep (Real.pi - θ) by
      rw [← sweep_add_two_pi, show Real.pi - (θ + 2 * Real.pi) + 2 * Real.pi = Real.pi - θ by ring]]

/-- The two sides of a component. -/
theorem doubleCurve_cases (θ : ℝ) :
    (0 ≤ Real.cos θ ∧ doubleCurve θ = arcPoint (sweep θ) ∧ ‖doubleCurve θ‖ ≤ 1) ∨
      (Real.cos θ < 0 ∧ doubleCurve θ = invPoint (arcPoint (sweep (Real.pi - θ))) ∧
        1 < ‖doubleCurve θ‖) := by
  rcases le_or_gt 0 (Real.cos θ) with h | h
  · refine .inl ⟨h, if_pos h, ?_⟩
    rw [doubleCurve, if_pos h]
    exact (norm_arcPoint_le_one_iff _).1.2 (abs_sweep_le h).1
  · refine .inr ⟨h, if_neg h.not_ge, ?_⟩
    rw [doubleCurve, if_neg h.not_ge]
    have hc : 0 < Real.cos (Real.pi - θ) := by rw [Real.cos_pi_sub]; linarith
    exact one_lt_norm_invPoint (arcPoint_ne_zero _)
      ((norm_arcPoint_le_one_iff _).2 ((abs_sweep_le hc.le).2 hc))

/-- A point of a component is not on the other one, and determines the angle. -/
theorem doubleCurve_injective {s t : ℝ} :
    doubleCurve s ≠ halfTurn (doubleCurve t) ∧
      (doubleCurve s = doubleCurve t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) := by
  constructor
  · intro h
    have hn := congrArg norm h
    rw [norm_halfTurn] at hn
    rcases doubleCurve_cases s with ⟨h1, e1, n1⟩ | ⟨h1, e1, n1⟩ <;>
      rcases doubleCurve_cases t with ⟨h2, e2, n2⟩ | ⟨h2, e2, n2⟩
    · exact arcPoint_ne_halfTurn _ _ (e1 ▸ e2 ▸ h)
    · linarith
    · linarith
    · rw [e1, e2, ← invPoint_halfTurn] at h
      exact arcPoint_ne_halfTurn _ _
        (invPoint_inj (arcPoint_ne_zero _) (halfTurn_arcPoint_ne_zero _) h)
  · intro h
    have hn := congrArg norm h
    rcases doubleCurve_cases s with ⟨h1, e1, n1⟩ | ⟨h1, e1, n1⟩ <;>
      rcases doubleCurve_cases t with ⟨h2, e2, n2⟩ | ⟨h2, e2, n2⟩
    · rw [e1, e2] at h
      have hs := sin_eq_of_sweep_eq h1 h2 (arcPoint_injective h)
      exact Knot.exists_int_of_cos_sin_eq (cos_eq_of_sin_eq h1 h2 hs) hs
    · linarith
    · linarith
    · rw [e1, e2] at h
      have c1 : 0 ≤ Real.cos (Real.pi - s) := by rw [Real.cos_pi_sub]; linarith
      have c2 : 0 ≤ Real.cos (Real.pi - t) := by rw [Real.cos_pi_sub]; linarith
      have hs := sin_eq_of_sweep_eq c1 c2
        (arcPoint_injective (invPoint_inj (arcPoint_ne_zero _) (arcPoint_ne_zero _) h))
      have hc := cos_eq_of_sin_eq c1 c2 hs
      rw [Real.sin_pi_sub, Real.sin_pi_sub] at hs
      rw [Real.cos_pi_sub, Real.cos_pi_sub, neg_inj] at hc
      exact Knot.exists_int_of_cos_sin_eq hc hs

/-- The component covers the inner and the outer arc. -/
theorem mem_range_doubleCurve {τ : ℝ} (hτ : |τ| ≤ 1) :
    arcPoint τ ∈ range doubleCurve ∧ invPoint (arcPoint τ) ∈ range doubleCurve := by
  obtain ⟨α, hα, rfl⟩ := exists_sweep_eq hτ
  refine ⟨⟨α, if_pos hα⟩, Real.pi - α, ?_⟩
  rcases hα.eq_or_lt with h | h
  · have hsq : 1 / 2 < Real.sin α ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq α]
    rw [doubleCurve, if_pos (by rw [Real.cos_pi_sub, ← h]; simp)]
    have e := invPoint_arcPoint_sweep (α := Real.pi - α) (by rwa [Real.sin_pi_sub])
    rw [sub_sub_cancel] at e
    exact e.symm
  · rw [doubleCurve, if_neg (by rw [Real.cos_pi_sub]; linarith), sub_sub_cancel]

/-- The link `2` is a link with two components. -/
theorem exists_link_exampleSet_two : ∃ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    K.carrier = exampleSet 2 := by
  let γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := ![doubleCurve, fun θ => halfTurn (doubleCurve θ)]
  have hγ : ∀ θ, ContDiffAt ℝ ∞ doubleCurve θ ∧ deriv doubleCurve θ ≠ 0 := fun θ => by
    obtain ⟨f, hf, he, hd⟩ := exists_doubleCurve_eventuallyEq θ
    exact ⟨hf.congr_of_eventuallyEq he, by rwa [he.deriv_eq]⟩
  have hs : ContDiff ℝ ∞ doubleCurve := contDiff_iff_contDiffAt.2 fun θ => (hγ θ).1
  refine ⟨2, Knot.Link.ofContDiff γ ?_ ?_ ?_ ?_, ?_⟩
  · exact Fin.forall_fin_two.2 ⟨hs, contDiff_halfTurn.comp hs⟩
  · exact Fin.forall_fin_two.2 ⟨periodic_doubleCurve,
      fun θ => congrArg halfTurn (periodic_doubleCurve θ)⟩
  · exact Fin.forall_fin_two.2 ⟨fun θ => (hγ θ).2, fun θ => deriv_comp_ne_zero_of_leftInverse
      (hs.differentiable (by simp) θ) (contDiff_halfTurn.differentiable (by simp) _)
      (contDiff_halfTurn.differentiable (by simp) _) (.of_forall fun _ => halfTurn_halfTurn _)
      (hγ θ).2⟩
  · intro i j s t h
    fin_cases i <;> fin_cases j <;> simp only [γ, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h ⊢
    · exact ⟨trivial, doubleCurve_injective.2 h⟩
    · exact absurd h doubleCurve_injective.1
    · exact absurd h.symm doubleCurve_injective.1
    · exact ⟨trivial, doubleCurve_injective.2
        (by rw [← halfTurn_halfTurn (doubleCurve s), h, halfTurn_halfTurn])⟩
  ext p
  simp only [Knot.Link.carrier, mem_iUnion, Fin.exists_fin_two, mem_range,
    Knot.Link.ofContDiff_apply, γ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [exampleSet, show Knot.saddleTurn 2 '' innerArcs = innerArcs from image_id _, mem_union,
    mem_innerArcs_iff, mem_outerArcs_iff]
  constructor
  · rintro (⟨θ, rfl⟩ | ⟨θ, rfl⟩) <;> rcases doubleCurve_cases θ with ⟨h, e, -⟩ | ⟨h, e, -⟩ <;>
      rw [e]
    · exact .inl ⟨_, (abs_sweep_le h).1, .inl rfl⟩
    · exact .inr ⟨_, (abs_sweep_le (by rw [Real.cos_pi_sub]; linarith)).1, .inl rfl⟩
    · exact .inl ⟨_, (abs_sweep_le h).1, .inr rfl⟩
    · exact .inr ⟨_, (abs_sweep_le (by rw [Real.cos_pi_sub]; linarith)).1,
        .inr (invPoint_halfTurn _).symm⟩
  · rintro (⟨τ, hτ, rfl | rfl⟩ | ⟨τ, hτ, rfl | rfl⟩)
    · exact .inl (mem_range_doubleCurve hτ).1
    · obtain ⟨θ, e⟩ := (mem_range_doubleCurve hτ).1
      exact .inr ⟨θ, by rw [e]⟩
    · exact .inl (mem_range_doubleCurve hτ).2
    · obtain ⟨θ, e⟩ := (mem_range_doubleCurve hτ).2
      exact .inr ⟨θ, by rw [e, invPoint_halfTurn]⟩

/-! ### The links `1` and `0` -/

/-- The sense in which a knot runs through the second inner arc. -/
def turnSign (j : ZMod 3) : ℝ := if j = 0 then -1 else 1

/-- The sense is a sign. -/
theorem turnSign_eq (j : ZMod 3) : turnSign j = 1 ∨ turnSign j = -1 := by
  rw [turnSign]
  split <;> simp

/-- The sense is not zero. -/
theorem turnSign_ne_zero (j : ZMod 3) : turnSign j ≠ 0 := by
  rcases turnSign_eq j with h | h <;> rw [h] <;> norm_num

/-- The first inner arc of a knot. -/
def innerFirst (j : ZMod 3) (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Knot.saddleTurn j (arcPoint (sweep α))

/-- The second inner arc of a knot. -/
def innerSecond (j : ZMod 3) (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Knot.saddleTurn j (halfTurn (arcPoint (turnSign j * sweep α)))

/-- The first outer arc of a knot. -/
def outerFirst (α : ℝ) : EuclideanSpace ℝ (Fin 3) := invPoint (arcPoint (sweep (Real.pi - α)))

/-- The second outer arc of a knot. -/
def outerSecond (j : ZMod 3) (α : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  invPoint (halfTurn (arcPoint (-turnSign j * sweep (Real.pi - α))))

/-- The parametrization of the link `j` for `j ≠ 2`. -/
def knotCurve (j : ZMod 3) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if 0 ≤ Real.cos (2 * θ) then
    if 0 ≤ Real.cos θ then innerFirst j (2 * θ) else innerSecond j (2 * θ)
  else if 0 ≤ Real.sin θ then outerFirst (2 * θ) else outerSecond j (2 * θ)

/-- The four junctions on the sphere. -/
theorem arcs_agree {j : ZMod 3} (hj : j ≠ 2) {α : ℝ} (h : 1 / 2 < Real.sin α ^ 2) :
    (0 < Real.sin α → innerFirst j α = outerFirst α ∧ innerSecond j α = outerSecond j α) ∧
      (Real.sin α < 0 → innerFirst j α = outerSecond j α ∧ innerSecond j α = outerFirst α) := by
  have hε := turnSign_eq j
  have e1 : innerFirst j α = Knot.saddleTurn j (arcPoint (1 * sweep α)) := by
    rw [innerFirst, one_mul]
  have e2 : outerFirst α = arcPoint (1 * sweep α) := by
    rw [← invPoint_arcPoint_mul_sweep h (.inl rfl), one_mul, outerFirst]
  have e3 : outerSecond j α = halfTurn (arcPoint (-turnSign j * sweep α)) := by
    rw [outerSecond, invPoint_halfTurn, invPoint_arcPoint_mul_sweep h]
    rcases hε with hε | hε <;> rw [hε] <;> norm_num
  have hε' : -turnSign j = 1 ∨ -turnSign j = -1 := by
    rcases hε with hε | hε <;> rw [hε] <;> norm_num
  rw [e1, e2, e3, innerSecond, arcPoint_mul_sweep h (.inl rfl), arcPoint_mul_sweep h hε,
    arcPoint_mul_sweep h hε']
  obtain rfl | rfl : j = 0 ∨ j = 1 :=
    (by decide : ∀ k : ZMod 3, k ≠ 2 → k = 0 ∨ k = 1) j hj
  all_goals
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    all_goals
      first | rw [if_pos hs] | rw [if_neg hs.not_gt]
      constructor <;> ext k <;> fin_cases k <;>
        simp [Knot.saddleTurn, Knot.thirdTurn_apply, halfTurn, turnSign]

/-- A doubled angle with non-negative cosine. -/
theorem cos_ne_zero_of_double {θ : ℝ} (h : 0 ≤ Real.cos (2 * θ)) : Real.cos θ ≠ 0 := fun h0 => by
  rw [Real.cos_two_mul, h0] at h
  norm_num at h

/-- A doubled angle with non-positive cosine. -/
theorem sin_ne_zero_of_double {θ : ℝ} (h : Real.cos (2 * θ) ≤ 0) : Real.sin θ ≠ 0 := fun h0 => by
  rw [Real.cos_two_mul, Real.cos_sq', h0] at h
  norm_num at h

/-- On the outer side, the sphere included, the knot is given by the outer arcs. -/
theorem knotCurve_outer {j : ZMod 3} (hj : j ≠ 2) {θ : ℝ} (h : Real.cos (2 * θ) ≤ 0) :
    knotCurve j θ = if 0 ≤ Real.sin θ then outerFirst (2 * θ) else outerSecond j (2 * θ) := by
  rcases h.eq_or_lt with h0 | h0
  · have hsq : 1 / 2 < Real.sin (2 * θ) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
    obtain ⟨hp, hm⟩ := arcs_agree hj hsq
    have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    rw [knotCurve, if_pos h0.ge]
    rcases (cos_ne_zero_of_double h0.ge).lt_or_gt with hc | hc <;>
      rcases (sin_ne_zero_of_double h).lt_or_gt with hs | hs
    · rw [if_neg hc.not_ge, if_neg hs.not_ge, (hp (by rw [h2]; nlinarith)).2]
    · rw [if_neg hc.not_ge, if_pos hs.le, (hm (by rw [h2]; nlinarith)).2]
    · rw [if_pos hc.le, if_neg hs.not_ge, (hm (by rw [h2]; nlinarith)).1]
    · rw [if_pos hc.le, if_pos hs.le, (hp (by rw [h2]; nlinarith)).1]
  · rw [knotCurve, if_neg h0.not_ge]

/-- Locally the knot is one smooth regular curve. -/
theorem exists_knotCurve_eventuallyEq {j : ZMod 3} (hj : j ≠ 2) (θ : ℝ) :
    ∃ f, ContDiffAt ℝ ∞ f θ ∧ knotCurve j =ᶠ[𝓝 θ] f ∧ deriv f θ ≠ 0 := by
  have hdiff : ∀ c s d, DifferentiableAt ℝ (sweptPoint c s d) θ := fun c s d =>
    (contDiff_sweptPoint c s d).differentiable (by simp) θ
  have hε := turnSign_ne_zero j
  rcases le_or_gt 0 (Real.cos (2 * θ)) with h | h
  · have h0 : 0 < Real.cos (2 * θ) ∨ 1 / 2 < Real.sin (2 * θ) ^ 2 := by
      rcases h.eq_or_lt with h' | h'
      · right
        nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
      · exact .inl h'
    have hU : ∀ᶠ x in 𝓝 θ, 0 < Real.cos (2 * x) ∨ 1 / 2 < Real.sin (2 * x) ^ 2 :=
      ((isOpen_lt (g := fun x => Real.cos (2 * x)) continuous_const (by fun_prop)).union
        (isOpen_lt (g := fun x => Real.sin (2 * x) ^ 2) continuous_const
          (by fun_prop))).mem_nhds h0
    rcases (cos_ne_zero_of_double h).lt_or_gt with hc | hc
    · refine ⟨fun x => Knot.saddleTurn j (halfTurn (sweptPoint (turnSign j) 2 0 x)),
        ((Knot.saddleTurn j).toContinuousLinearEquiv.contDiff.comp
          (contDiff_halfTurn.comp (contDiff_sweptPoint _ _ _))).contDiffAt, ?_,
        deriv_turn_comp_ne_zero _ ((contDiff_halfTurn.differentiable (by simp) _).comp θ
            (hdiff _ _ _))
          (deriv_halfTurn_sweptPoint_ne_zero hε two_ne_zero (by simpa using h))⟩
      filter_upwards [hU,
        (isOpen_lt Real.continuous_cos continuous_const).mem_nhds hc] with x hx hcx
      simp only [sweptPoint, add_zero]
      change knotCurve j x = innerSecond j (2 * x)
      rcases le_or_gt 0 (Real.cos (2 * x)) with h1 | h1
      · rw [knotCurve, if_pos h1, if_neg (not_le.2 hcx)]
      · obtain ⟨hp, hm⟩ := arcs_agree hj (hx.resolve_left h1.not_gt)
        rw [knotCurve_outer hj h1.le]
        rcases (sin_ne_zero_of_double h1.le).lt_or_gt with hs | hs
        · rw [if_neg hs.not_ge, (hp (by rw [Real.sin_two_mul]; nlinarith [show _ from hcx])).2]
        · rw [if_pos hs.le, (hm (by rw [Real.sin_two_mul]; nlinarith [show _ from hcx])).2]
    · refine ⟨fun x => Knot.saddleTurn j (sweptPoint 1 2 0 x),
        ((Knot.saddleTurn j).toContinuousLinearEquiv.contDiff.comp
          (contDiff_sweptPoint _ _ _)).contDiffAt, ?_,
        deriv_turn_comp_ne_zero _ (hdiff _ _ _)
          (deriv_sweptPoint_ne_zero one_ne_zero two_ne_zero (by simpa using h))⟩
      filter_upwards [hU,
        (isOpen_lt continuous_const Real.continuous_cos).mem_nhds hc] with x hx hcx
      simp only [sweptPoint, add_zero, one_mul]
      change knotCurve j x = innerFirst j (2 * x)
      rcases le_or_gt 0 (Real.cos (2 * x)) with h1 | h1
      · rw [knotCurve, if_pos h1, if_pos (le_of_lt hcx)]
      · obtain ⟨hp, hm⟩ := arcs_agree hj (hx.resolve_left h1.not_gt)
        rw [knotCurve_outer hj h1.le]
        rcases (sin_ne_zero_of_double h1.le).lt_or_gt with hs | hs
        · rw [if_neg hs.not_ge, (hm (by rw [Real.sin_two_mul]; nlinarith [show _ from hcx])).1]
        · rw [if_pos hs.le, (hp (by rw [Real.sin_two_mul]; nlinarith [show _ from hcx])).1]
  · have hU : ∀ᶠ x in 𝓝 θ, Real.cos (2 * x) < 0 :=
      (isOpen_lt (f := fun x => Real.cos (2 * x)) (by fun_prop) continuous_const).mem_nhds h
    have hc' : 0 ≤ Real.cos (-2 * θ + Real.pi) := by
      rw [Real.cos_add_pi, neg_mul, Real.cos_neg]
      linarith
    rcases (sin_ne_zero_of_double h.le).lt_or_gt with hs | hs
    · refine ⟨fun x => invPoint (halfTurn (sweptPoint (-turnSign j) (-2) Real.pi x)),
        contDiffAt_invPoint_comp
          (contDiff_halfTurn.comp (contDiff_sweptPoint (-turnSign j) (-2) Real.pi))
          (halfTurn_arcPoint_ne_zero _), ?_,
        deriv_invPoint_comp_ne_zero
          ((contDiff_halfTurn.differentiable (by simp) _).comp θ (hdiff _ _ _))
          (fun _ => halfTurn_arcPoint_ne_zero _)
          (deriv_halfTurn_sweptPoint_ne_zero (neg_ne_zero.2 hε) (by norm_num) hc')⟩
      filter_upwards [hU,
        (isOpen_lt Real.continuous_sin continuous_const).mem_nhds hs] with x hx hsx
      rw [knotCurve, if_neg hx.not_ge, if_neg (not_le.2 hsx), outerSecond, sweptPoint,
        show -2 * x + Real.pi = Real.pi - 2 * x by ring]
    · refine ⟨fun x => invPoint (sweptPoint 1 (-2) Real.pi x),
        contDiffAt_invPoint_comp (contDiff_sweptPoint 1 (-2) Real.pi)
          (arcPoint_ne_zero _), ?_,
        deriv_invPoint_comp_ne_zero (hdiff _ _ _) (fun _ => arcPoint_ne_zero _)
          (deriv_sweptPoint_ne_zero one_ne_zero (by norm_num) hc')⟩
      filter_upwards [hU,
        (isOpen_lt continuous_const Real.continuous_sin).mem_nhds hs] with x hx hsx
      rw [knotCurve, if_neg hx.not_ge, if_pos (le_of_lt hsx), outerFirst, sweptPoint, one_mul,
        show -2 * x + Real.pi = Real.pi - 2 * x by ring]

/-- The knot is periodic. -/
theorem periodic_knotCurve (j : ZMod 3) : Function.Periodic (knotCurve j) (2 * Real.pi) := by
  intro θ
  have e1 : sweep (2 * (θ + 2 * Real.pi)) = sweep (2 * θ) := by
    rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring, sweep_add_two_pi,
      sweep_add_two_pi]
  have e2 : sweep (Real.pi - 2 * (θ + 2 * Real.pi)) = sweep (Real.pi - 2 * θ) := by
    rw [← sweep_add_two_pi, ← sweep_add_two_pi (_ + _)]
    ring_nf
  have e3 : Real.cos (2 * (θ + 2 * Real.pi)) = Real.cos (2 * θ) := by
    rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  simp only [knotCurve, innerFirst, innerSecond, outerFirst, outerSecond, e1, e2, e3,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The parameter of an outer arc lies inside. -/
theorem abs_sweep_pi_sub {α : ℝ} (h : Real.cos α < 0) :
    0 < Real.cos (Real.pi - α) ∧ |sweep (Real.pi - α)| < 1 := by
  have hc : 0 < Real.cos (Real.pi - α) := by rw [Real.cos_pi_sub]; linarith
  exact ⟨hc, (abs_sweep_le hc.le).2 hc⟩

/-- The size of a signed parameter. -/
theorem abs_sign_mul {c x : ℝ} (hc : c = 1 ∨ c = -1) : |c * x| = |x| := by
  rcases hc with rfl | rfl <;> simp

/-- The two sides of a knot. -/
theorem knotCurve_norm (j : ZMod 3) (θ : ℝ) :
    (0 ≤ Real.cos (2 * θ) → ‖knotCurve j θ‖ ≤ 1) ∧
      (Real.cos (2 * θ) < 0 → 1 < ‖knotCurve j θ‖) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [knotCurve, if_pos h]
    split
    · rw [innerFirst, LinearIsometryEquiv.norm_map]
      exact (norm_arcPoint_le_one_iff _).1.2 (abs_sweep_le h).1
    · rw [innerSecond, LinearIsometryEquiv.norm_map, norm_halfTurn]
      exact (norm_arcPoint_le_one_iff _).1.2
        (by rw [abs_sign_mul (turnSign_eq j)]; exact (abs_sweep_le h).1)
  · rw [knotCurve, if_neg h.not_ge]
    split
    · exact one_lt_norm_invPoint (arcPoint_ne_zero _)
        ((norm_arcPoint_le_one_iff _).2 (abs_sweep_pi_sub h).2)
    · refine one_lt_norm_invPoint (halfTurn_arcPoint_ne_zero _) ?_
      rw [norm_halfTurn]
      exact (norm_arcPoint_le_one_iff _).2 (by
        rw [neg_mul, abs_neg, abs_sign_mul (turnSign_eq j)]
        exact (abs_sweep_pi_sub h).2)

/-- A point of the knot determines the angle. -/
theorem knotCurve_injective (j : ZMod 3) {s t : ℝ} (h : knotCurve j s = knotCurve j t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hn := congrArg norm h
  have hiff : 0 ≤ Real.cos (2 * s) ↔ 0 ≤ Real.cos (2 * t) := by
    constructor <;> intro hh <;> by_contra hh' <;> push Not at hh'
    · linarith [(knotCurve_norm j s).1 hh, (knotCurve_norm j t).2 hh']
    · linarith [(knotCurve_norm j t).1 hh, (knotCurve_norm j s).2 hh']
  rcases le_or_gt 0 (Real.cos (2 * s)) with h1 | h1
  · have h2 := hiff.1 h1
    have fin : Real.sin (2 * s) = Real.sin (2 * t) → 0 < Real.cos s * Real.cos t →
        ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun hs hp => by
      have hc := cos_eq_of_sin_eq h1 h2 hs
      rw [Real.cos_two_mul, Real.cos_two_mul] at hc
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show Real.cos s ^ 2 = Real.cos t ^ 2 by linarith)
        with e | e
      · rw [Real.sin_two_mul, Real.sin_two_mul, e] at hs
        exact Knot.exists_int_of_cos_sin_eq e (by
          have := right_ne_zero_of_mul hp.ne'
          field_simp at hs
          linarith)
      · rw [e] at hp
        nlinarith
    simp only [knotCurve, if_pos h1, if_pos h2, innerFirst, innerSecond] at h
    rcases (cos_ne_zero_of_double h1).lt_or_gt with a | a <;>
      rcases (cos_ne_zero_of_double h2).lt_or_gt with b | b
    · rw [if_neg a.not_ge, if_neg b.not_ge] at h
      have e := (Knot.saddleTurn j).injective h
      have e' := arcPoint_injective (by simpa only [halfTurn_halfTurn] using congrArg halfTurn e)
      exact fin (sin_eq_of_sweep_eq h1 h2 (mul_left_cancel₀ (turnSign_ne_zero j) e'))
        (mul_pos_of_neg_of_neg a b)
    · rw [if_neg a.not_ge, if_pos b.le] at h
      exact absurd ((Knot.saddleTurn j).injective h).symm (arcPoint_ne_halfTurn _ _)
    · rw [if_pos a.le, if_neg b.not_ge] at h
      exact absurd ((Knot.saddleTurn j).injective h) (arcPoint_ne_halfTurn _ _)
    · rw [if_pos a.le, if_pos b.le] at h
      exact fin (sin_eq_of_sweep_eq h1 h2 (arcPoint_injective ((Knot.saddleTurn j).injective h)))
        (mul_pos a b)
  · have h2 : Real.cos (2 * t) < 0 := lt_of_not_ge fun hh => h1.not_ge (hiff.2 hh)
    have c1 := (abs_sweep_pi_sub h1).1.le
    have c2 := (abs_sweep_pi_sub h2).1.le
    have fin : sweep (Real.pi - 2 * s) = sweep (Real.pi - 2 * t) → 0 < Real.sin s * Real.sin t →
        ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun he hp => by
      have hs := sin_eq_of_sweep_eq c1 c2 he
      have hc := cos_eq_of_sin_eq c1 c2 hs
      rw [Real.sin_pi_sub, Real.sin_pi_sub] at hs
      rw [Real.cos_pi_sub, Real.cos_pi_sub, neg_inj, Real.cos_two_mul, Real.cos_two_mul,
        Real.cos_sq', Real.cos_sq'] at hc
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show Real.sin s ^ 2 = Real.sin t ^ 2 by linarith)
        with e | e
      · rw [Real.sin_two_mul, Real.sin_two_mul, e] at hs
        exact Knot.exists_int_of_cos_sin_eq (by
          have := right_ne_zero_of_mul hp.ne'
          field_simp at hs
          linarith) e
      · rw [e] at hp
        nlinarith
    simp only [knotCurve, if_neg h1.not_ge, if_neg h2.not_ge, outerFirst, outerSecond] at h
    rcases (sin_ne_zero_of_double h1.le).lt_or_gt with a | a <;>
      rcases (sin_ne_zero_of_double h2.le).lt_or_gt with b | b
    · rw [if_neg a.not_ge, if_neg b.not_ge] at h
      have e := invPoint_inj (halfTurn_arcPoint_ne_zero _) (halfTurn_arcPoint_ne_zero _) h
      have e' := arcPoint_injective (by simpa only [halfTurn_halfTurn] using congrArg halfTurn e)
      exact fin (mul_left_cancel₀ (neg_ne_zero.2 (turnSign_ne_zero j)) e')
        (mul_pos_of_neg_of_neg a b)
    · rw [if_neg a.not_ge, if_pos b.le] at h
      exact absurd (invPoint_inj (halfTurn_arcPoint_ne_zero _) (arcPoint_ne_zero _) h).symm
        (arcPoint_ne_halfTurn _ _)
    · rw [if_pos a.le, if_neg b.not_ge] at h
      exact absurd (invPoint_inj (arcPoint_ne_zero _) (halfTurn_arcPoint_ne_zero _) h)
        (arcPoint_ne_halfTurn _ _)
    · rw [if_pos a.le, if_pos b.le] at h
      exact fin (arcPoint_injective (invPoint_inj (arcPoint_ne_zero _) (arcPoint_ne_zero _) h))
        (mul_pos a b)

/-- A half of an angle with either sign of the cosine and either of the sine. -/
theorem exists_half (α : ℝ) :
    (∃ θ, 0 ≤ Real.cos θ ∧ sweep (2 * θ) = sweep α ∧ Real.cos (2 * θ) = Real.cos α) ∧
      (∃ θ, Real.cos θ ≤ 0 ∧ sweep (2 * θ) = sweep α ∧ Real.cos (2 * θ) = Real.cos α) := by
  have e1 : 2 * (α / 2) = α := by ring
  have e2 : 2 * (α / 2 + Real.pi) = α + 2 * Real.pi := by ring
  have a : sweep (2 * (α / 2 + Real.pi)) = sweep α ∧
      Real.cos (2 * (α / 2 + Real.pi)) = Real.cos α := by
    rw [e2, sweep_add_two_pi, Real.cos_add_two_pi]
    exact ⟨rfl, rfl⟩
  rcases le_total 0 (Real.cos (α / 2)) with h | h
  · exact ⟨⟨α / 2, h, by rw [e1], by rw [e1]⟩,
      α / 2 + Real.pi, by rw [Real.cos_add_pi]; linarith, a.1, a.2⟩
  · exact ⟨⟨α / 2 + Real.pi, by rw [Real.cos_add_pi]; linarith, a.1, a.2⟩,
      α / 2, h, by rw [e1], by rw [e1]⟩

/-- The links `1` and `0` are knots. -/
theorem exists_link_exampleSet_of_ne {j : ZMod 3} (hj : j ≠ 2) :
    ∃ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      K.carrier = exampleSet j := by
  have hγ : ∀ θ, ContDiffAt ℝ ∞ (knotCurve j) θ ∧ deriv (knotCurve j) θ ≠ 0 := fun θ => by
    obtain ⟨f, hf, he, hd⟩ := exists_knotCurve_eventuallyEq hj θ
    exact ⟨hf.congr_of_eventuallyEq he, by rwa [he.deriv_eq]⟩
  refine ⟨1, Knot.Link.ofContDiff (fun _ => knotCurve j)
    (fun _ => contDiff_iff_contDiffAt.2 fun θ => (hγ θ).1) (fun _ => periodic_knotCurve j)
    (fun _ θ => (hγ θ).2)
    fun i i' s t h => ⟨Subsingleton.elim i i', knotCurve_injective j h⟩, ?_⟩
  ext p
  simp only [Knot.Link.carrier, mem_iUnion, mem_range, Knot.Link.ofContDiff_apply,
    exists_const]
  rw [exampleSet, mem_union, mem_outerArcs_iff]
  have hε := turnSign_eq j
  constructor
  · rintro ⟨θ, rfl⟩
    rcases le_or_gt 0 (Real.cos (2 * θ)) with h | h
    · left
      rw [knotCurve, if_pos h]
      split
      · exact mem_image_of_mem _ ((mem_innerArcs_iff _).2 ⟨_, (abs_sweep_le h).1, .inl rfl⟩)
      · exact mem_image_of_mem _ ((mem_innerArcs_iff _).2
          ⟨_, by rw [abs_sign_mul hε]; exact (abs_sweep_le h).1, .inr rfl⟩)
    · right
      rw [knotCurve, if_neg h.not_ge]
      split
      · exact ⟨_, (abs_sweep_pi_sub h).2.le, .inl rfl⟩
      · exact ⟨_, by rw [neg_mul, abs_neg, abs_sign_mul hε]; exact (abs_sweep_pi_sub h).2.le,
          .inr rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨τ, hτ, rfl | rfl⟩)
    · obtain ⟨τ, hτ, rfl | rfl⟩ := (mem_innerArcs_iff q).1 hq
      · obtain ⟨α, hα, rfl⟩ := exists_sweep_eq hτ
        obtain ⟨θ, hc, e, ec⟩ := (exists_half α).1
        exact ⟨θ, by rw [knotCurve, if_pos (ec ▸ hα), if_pos hc, innerFirst, e]⟩
      · obtain ⟨α, hα, e0⟩ := exists_sweep_eq (τ := turnSign j * τ)
          (by rwa [abs_sign_mul hε])
        obtain ⟨θ, hc, e, ec⟩ := (exists_half α).2
        have hc' : Real.cos θ < 0 := hc.lt_of_ne (cos_ne_zero_of_double (ec ▸ hα))
        refine ⟨θ, ?_⟩
        rw [knotCurve, if_pos (ec ▸ hα), if_neg hc'.not_ge, innerSecond, e, e0, ← mul_assoc]
        rcases hε with h | h <;> rw [h] <;> norm_num
    · obtain ⟨α, hα, rfl⟩ := exists_sweep_eq hτ
      -- the half of `π - α` with non-negative sine
      obtain ⟨⟨θ, hθ, e, ec⟩, -⟩ := exists_half (-α)
      refine ⟨Real.pi / 2 + θ, ?_⟩
      have ht : 2 * (Real.pi / 2 + θ) = Real.pi + 2 * θ := by ring
      have hc : Real.cos (2 * (Real.pi / 2 + θ)) ≤ 0 := by
        rw [ht, add_comm, Real.cos_add_pi, ec, Real.cos_neg]
        linarith
      rw [knotCurve_outer hj hc, if_pos (by rwa [add_comm, Real.sin_add_pi_div_two]), outerFirst, ht,
        show Real.pi - (Real.pi + 2 * θ) = -(2 * θ) by ring, sweep_neg, e, sweep_neg, neg_neg]
    · obtain ⟨α, hα, e0⟩ := exists_sweep_eq (τ := -turnSign j * τ)
        (by rwa [neg_mul, abs_neg, abs_sign_mul hε])
      obtain ⟨-, θ, hθ, e, ec⟩ := exists_half (-α)
      refine ⟨Real.pi / 2 + θ, ?_⟩
      have ht : 2 * (Real.pi / 2 + θ) = Real.pi + 2 * θ := by ring
      have hc : Real.cos (2 * (Real.pi / 2 + θ)) ≤ 0 := by
        rw [ht, add_comm, Real.cos_add_pi, ec, Real.cos_neg]
        linarith
      have hs := (sin_ne_zero_of_double hc)
      rw [add_comm, Real.sin_add_pi_div_two] at hs
      rw [knotCurve_outer hj hc, if_neg (by rw [add_comm, Real.sin_add_pi_div_two]; exact
          (hθ.lt_of_ne hs).not_ge), outerSecond, ht,
        show Real.pi - (Real.pi + 2 * θ) = -(2 * θ) by ring, sweep_neg, e, sweep_neg, neg_neg, e0,
        ← mul_assoc]
      rcases hε with h | h <;> rw [h] <;> norm_num

/-- **Each of the three sets is the carrier of a link.** -/
theorem exists_link_exampleSet (j : ZMod 3) :
    ∃ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      K.carrier = exampleSet j := by
  rcases eq_or_ne j 2 with rfl | hj
  · exact exists_link_exampleSet_two
  · exact exists_link_exampleSet_of_ne hj

end InstantonFloer.CubeExample
