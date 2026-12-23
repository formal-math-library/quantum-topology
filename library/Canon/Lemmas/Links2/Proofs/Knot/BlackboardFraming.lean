import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Other.Proofs.Knot.Framed.Blackboard

/-!
# The two fields of the blackboard framing

`Canon.Link.blackboard` frames a link with immersed vertical projection by the horizontal field at
right angles to the projection, and the official `Knot.FramedLink.IsBlackboard` asks for the
vertical unit field. The vertical field is a framing exactly when the projection is immersed, that
is, on the links to which `Canon.Link.blackboard` applies, and on each of them the two fields give
isotopic framed links.

## Main results

* `Published2.Links.BlackboardFraming.exists_isBlackboard_iff`: the two framings belong to the same
  links.
* `Published2.Links.BlackboardFraming.isotopicB_blackboard`: they are isotopic framings.
-/

open scoped Manifold ContDiff

namespace Published2.Links.BlackboardFraming

variable {n : ℕ} {M : Canon.Link}

/-- The velocity of a component read in period `2π`. -/
theorem deriv_ofPeriodOne (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) (i : Fin n) (t : ℝ) :
    deriv (Knot.Link.ofPeriodOne M e i) t =
      (2 * Real.pi)⁻¹ • deriv (M.curve (e i)) ((2 * Real.pi)⁻¹ * t) :=
  Knot.Link.deriv_curve_comp_const_mul (M.curve (e i)) (2 * Real.pi)⁻¹ t

/-- No combination of the vertical unit vector and the horizontal field at right angles to the
projection is tangent to a link with immersed projection. -/
theorem add_smul_blackboardField_ne (h : ∀ i t, deriv (M.shadow i) t ≠ 0) (i : Fin M.numComponents)
    (t a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    a • Canon.blackboardField (M.curve i) t + b • EuclideanSpace.single 2 1 ≠
      c • deriv (M.curve i) t := by
  intro hc
  have hs := h i t
  rw [Canon.Link.deriv_shadow, Ne, Prod.mk_eq_zero] at hs
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hc
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hc
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hc
  simp [Canon.blackboardField] at e0 e1 e2
  set x := deriv (M.curve i) t 0
  set y := deriv (M.curve i) t 1
  have hxy : 0 < x ^ 2 + y ^ 2 := by
    by_contra hn
    exact hs ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  have ha : a = 0 := by
    have : a * (x ^ 2 + y ^ 2) = 0 := by linear_combination x * e1 - y * e0
    exact (mul_eq_zero.1 this).resolve_right hxy.ne'
  have hc0 : c = 0 := by
    have : c * (x ^ 2 + y ^ 2) = 0 := by linear_combination -x * e0 - y * e1
    exact (mul_eq_zero.1 this).resolve_right hxy.ne'
  exact hab.elim (fun h => h ha) fun h => h (by rw [e2, hc0, zero_mul])

/-- The vertical projection of a link is immersed exactly when the link, read in period `2π` with
any numbering of its components, carries the vertical unit field as a framing. -/
theorem exists_isBlackboard_iff (e : Fin n ≃ Fin M.numComponents) :
    (∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n,
      K.toLink = Knot.Link.ofPeriodOne M e ∧ K.IsBlackboard) ↔
        ∀ i t, deriv (M.shadow i) t ≠ 0 := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · rintro ⟨K, hK, hb⟩ i t h0
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [Canon.Link.deriv_shadow, Prod.mk_eq_zero] at h0
    have hd := deriv_ofPeriodOne M e i (2 * Real.pi * t)
    rw [inv_mul_cancel_left₀ hπ] at hd
    set v := deriv (M.curve (e i)) t with hv
    have h2 : v 2 ≠ 0 := fun h2 => M.deriv_ne_zero (e i) t <| by
      rw [← hv]
      ext j
      fin_cases j
      exacts [h0.1, h0.2, h2]
    refine K.not_tangent' i (2 * Real.pi * t) (2 * Real.pi * (v 2)⁻¹) ?_
    rw [hb i, hK]
    refine Eq.trans ?_ (congrArg _ hd.symm)
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hπ, one_mul]
    ext j
    fin_cases j <;> simp [h0.1, h0.2, h2]
  · intro h
    refine ⟨{ toLink := Knot.Link.ofPeriodOne M e
              framing := fun _ _ => EuclideanSpace.single 2 1
              contDiff_framing' := fun _ => contDiff_const
              periodic_framing' := fun _ _ => rfl
              not_tangent' := fun i t c hc => ?_ }, rfl, fun _ _ => rfl⟩
    have hc' := hc.trans (congrArg (c • ·) (deriv_ofPeriodOne M e i t))
    rw [smul_smul] at hc'
    exact add_smul_blackboardField_ne h (e i) _ 0 1 _ (.inr one_ne_zero) (by simpa using hc')

/-- On a link with immersed vertical projection the vertical unit field and the horizontal field at
right angles to the projection are isotopic framings: the framed link `K` with the one is isotopic,
with its underlying link at rest, to the framed link with the other. -/
theorem isotopicB_blackboard (h : ∀ i t, deriv (M.shadow i) t ≠ 0)
    (e : Fin n ≃ Fin M.numComponents) {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (hK : K.toLink = Knot.Link.ofPeriodOne M e) (hb : K.IsBlackboard) :
    K.IsotopicB (Knot.FramedLink.ofPeriodOneFramed (M.blackboard h) e) := by
  refine Knot.FramedLink.isotopic_of_framing_segment _ _ (fun i t => by rw [hK]; rfl)
    fun u _ i t c hc => ?_
  have hd : deriv (K.toFun i) t = _ := (by rw [hK] : deriv (K.toFun i) t =
    deriv (Knot.Link.ofPeriodOne M e i) t).trans (deriv_ofPeriodOne M e i t)
  rw [hb i t, hd, smul_smul, add_comm] at hc
  refine add_smul_blackboardField_ne h (e i) ((2 * Real.pi)⁻¹ * t) u (1 - u) _ ?_ hc
  by_contra! h0
  linarith [h0.1, h0.2]

end Published2.Links.BlackboardFraming
