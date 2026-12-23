/-
A complex curve near a transverse link on the boundary of the Siegel domain.
-/
import Canon.Lemmas.Knot.Filling.Cayley
import Canon.Lemmas.Knot.Filling.Curve.Fitted
import Canon.Lemmas.Knot.Transverse.InscribedPolygon

/-!
# Tubes about a transverse ℂ-link

* `Knot.Filling.curveSlope`: the slope of the curve along the link.
* `Knot.IsHalfspaceCLink.exists_hasSlopes`: its bounds.
* `Knot.Filling.exists_radius`: uniform continuity near the lift of a link.
* `Knot.IsHalfspaceCLink.exists_separation`: small values of `F` and of the height occur only
  near the lift of the link.
-/

open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open Topology PolyLink

noncomputable section

namespace Knot

namespace Filling

variable {n : ℕ}

/-- The slope of the zero set of `F` at the lift of a point of the link. -/
def curveSlope (F : ℂ × ℂ → ℂ) (K : Link (𝓡 3) R3 n) (i : Fin n) (t : ℝ) : ℂ :=
  kernelSlope (fderiv ℂ F (halfspaceLift (K i t)))

/-- The lift to the boundary is continuous. -/
theorem continuous_halfspaceLift : Continuous halfspaceLift := by
  unfold halfspaceLift
  have h1 := continuous_proj
  have e : (fun X : R3 => (⟨X 2, (X 0 ^ 2 + X 1 ^ 2) / 2⟩ : ℂ)) = fun X : R3 =>
      Complex.equivRealProdCLM.symm (X 2, (X 0 ^ 2 + X 1 ^ 2) / 2) := by
    funext X
    apply Complex.ext <;> simp
  refine h1.prodMk ?_
  rw [e]
  fun_prop

/-- The image of the link in the boundary is compact. -/
theorem isCompact_lift_link (K : Link (𝓡 3) R3 n) :
    IsCompact (⋃ i, Set.range fun t => halfspaceLift (K i t)) :=
  isCompact_iUnion fun i => Function.Periodic.compact_of_continuous
    (f := fun t => halfspaceLift (K i t)) (c := 2 * Real.pi)
    (fun t => congrArg halfspaceLift (K.periodic i t)) Real.two_pi_pos.ne'
    (continuous_halfspaceLift.comp (K.contDiff i).continuous)

/-- The lift of the link is bounded. -/
theorem exists_norm_lift_le (K : Link (𝓡 3) R3 n) :
    ∃ R, 1 ≤ R ∧ ∀ i t, ‖halfspaceLift (K i t)‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_lift_link K).isBounded.exists_norm_le
  exact ⟨max R 1, le_max_right _ _,
    fun i t => (hR _ (Set.mem_iUnion.2 ⟨i, t, rfl⟩)).trans (le_max_left _ _)⟩

/-- **Uniform continuity near the lift of a link.** -/
theorem exists_radius {E : Type*} [NormedAddCommGroup E] (K : Link (𝓡 3) R3 n) {f : ℂ × ℂ → E}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ i t x, ‖x - halfspaceLift (K i t)‖ ≤ r →
      ‖f x - f (halfspaceLift (K i t))‖ ≤ ε := by
  have h := (isCompact_lift_link K).uniformContinuousAt_of_continuousAt f
    (fun _ _ => hf.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_uniformity_dist.1 h
  refine ⟨r / 2, half_pos hr, fun i t x hx => ?_⟩
  have := hball (show dist (halfspaceLift (K i t)) x < r by
    rw [dist_eq_norm, norm_sub_rev]; linarith) (Set.mem_iUnion.2 ⟨i, t, rfl⟩)
  rw [norm_sub_rev, ← dist_eq_norm]
  exact le_of_lt this

end Filling

namespace IsHalfspaceCLink

open Filling

variable {F : ℂ × ℂ → ℂ} {n : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The function vanishes on the lift of the link. -/
theorem eq_zero (h : IsHalfspaceCLink F K) (i : Fin n) (t : ℝ) :
    F (halfspaceLift (K i t)) = 0 := by
  have h1 : K i t ∈ K.carrier := K.apply_mem_carrier i t
  rwa [h.carrier_eq] at h1

/-- **The lift of the velocity lies along the curve.** -/
theorem curveSlope_mul (h : IsHalfspaceCLink F K) (i : Fin n) (t : ℝ) :
    curveSlope F K i t * proj (deriv (K i) t) =
      ⟨deriv (K i) t 2, (conj (proj (K i t)) * proj (deriv (K i) t)).re⟩ := by
  set V := deriv (K i) t
  have hd : HasDerivAt (K i) V t := (((K.contDiff i).differentiable (by simp)) t).hasDerivAt
  have hk : ∀ k : Fin 3, HasDerivAt (fun s => K i s k) (V k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd
  set ζ' : ℂ := (V 0 : ℂ) + (V 1 : ℂ) * Complex.I
  set η' : ℂ := (V 2 : ℂ) + ((K i t 0 * V 0 + K i t 1 * V 1 : ℝ) : ℂ) * Complex.I
  have hlift : ∀ s, halfspaceLift (K i s) = ((K i s 0 : ℂ) + (K i s 1 : ℂ) * Complex.I,
      (K i s 2 : ℂ) + (((K i s 0 ^ 2 + K i s 1 ^ 2) / 2 : ℝ) : ℂ) * Complex.I) := fun s => by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [halfspaceLift, -Complex.ofReal_div]
  have hc : HasDerivAt (fun s => halfspaceLift (K i s)) (ζ', η') t := by
    simp only [hlift]
    refine HasDerivAt.prodMk ((hk 0).ofReal_comp.add ((hk 1).ofReal_comp.mul_const Complex.I))
      ((hk 2).ofReal_comp.add (HasDerivAt.mul_const (HasDerivAt.ofReal_comp ?_) Complex.I))
    refine (((hk 0).pow 2).add ((hk 1).pow 2)).div_const 2 |>.congr_deriv ?_
    ring
  have hcomp := (((h.contDiff.differentiable (by simp)) _).hasFDerivAt.restrictScalars
    ℝ).comp_hasDerivAt t hc
  have h0 : (fderiv ℂ F (halfspaceLift (K i t))) (ζ', η') = 0 :=
    hcomp.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => h.eq_zero i s))
  rw [apply_eq_mul_sub_kernelSlope (h.deriv_ne_zero i t)] at h0
  have h1 : η' - curveSlope F K i t * ζ' = 0 :=
    (mul_eq_zero.1 h0).resolve_left (h.deriv_ne_zero i t)
  have e1 : proj V = ζ' := by apply Complex.ext <;> simp [proj, ζ']
  rw [e1, ← sub_eq_zero.1 h1]
  apply Complex.ext <;> simp [η', ζ', proj]

/-- **Bounds for the curve along the link.** -/
theorem exists_hasSlopes (h : IsHalfspaceCLink F K) :
    ∃ m D e M b₀, HasSlopes K (curveSlope F K) m D e M ∧ 0 < b₀ ∧
      ∀ i t, b₀ ≤ ‖fderiv ℂ F (halfspaceLift (K i t)) (0, 1)‖ := by
  obtain ⟨m, D, hm, hD, hrate, hspeed, -⟩ := h.transverse.exists_bounds
  obtain ⟨R, hR1, hR⟩ := exists_norm_lift_le K
  have hdc : ∀ i, Continuous (deriv (K i)) := fun i => (K.contDiff i).continuous_deriv (by simp)
  have hper : ∀ i, Function.Periodic (deriv (K i)) (2 * Real.pi) := fun i =>
    Perturbation.periodic_deriv (K.periodic i)
  have hF : ∀ i, Continuous fun t => fderiv ℂ F (halfspaceLift (K i t)) := fun i =>
    (h.contDiff.continuous_fderiv (by simp)).comp
      (continuous_halfspaceLift.comp (K.contDiff i).continuous)
  have hFper : ∀ i, Function.Periodic (fun t => fderiv ℂ F (halfspaceLift (K i t)))
      (2 * Real.pi) := fun i t => congrArg (fun X => fderiv ℂ F (halfspaceLift X)) (K.periodic i t)
  have he : ∀ i, ∃ e > 0, ∀ t, e ≤ ‖proj (deriv (K i) t)‖ := fun i =>
    Perturbation.exists_pos_le_of_periodic Real.two_pi_pos
      ((continuous_proj.comp (hdc i)).norm) (fun t => congrArg (fun V => ‖proj V‖) (hper i t))
      fun t => norm_pos_iff.2 fun h0 => K.deriv_ne_zero i t <| by
        have h1 := congrArg Complex.re (h.curveSlope_mul i t)
        rw [h0, mul_zero] at h1
        refine ext3 ?_ ?_ ?_
        · simpa [proj] using congrArg Complex.re h0
        · simpa [proj] using congrArg Complex.im h0
        · simpa using h1.symm
  have hb : ∀ i, ∃ b > 0, ∀ t, b ≤ ‖fderiv ℂ F (halfspaceLift (K i t)) (0, 1)‖ := fun i =>
    Perturbation.exists_pos_le_of_periodic Real.two_pi_pos
      (((hF i).clm_apply continuous_const).norm)
      (fun t => congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ => ‖L (0, 1)‖) (hFper i t))
      fun t => norm_pos_iff.2 (h.deriv_ne_zero i t)
  have hA : ∀ i, ∃ M, ∀ t, ‖curveSlope F K i t‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := ((hFper i).comp (fun L : ℂ × ℂ →L[ℂ] ℂ =>
      ‖kernelSlope L‖)).compact_of_continuous Real.two_pi_pos.ne'
      ((((hF i).clm_apply continuous_const).neg.div ((hF i).clm_apply continuous_const)
        (h.deriv_ne_zero i)).norm) |>.bddAbove
    exact ⟨M, fun t => hM ⟨t, rfl⟩⟩
  choose e he0 he using he
  choose b hb0 hb using hb
  choose M hM using hA
  obtain ⟨e₀, he₀, hele⟩ := exists_pos_forall_le_of_finite e he0
  obtain ⟨b₀, hb₀, hble⟩ := exists_pos_forall_le_of_finite b hb0
  obtain ⟨M₀, hM₀⟩ := (Set.finite_range M).bddAbove
  refine ⟨m, D, e₀, max M₀ R, b₀, ⟨hm, hD, he₀, hR1.trans (le_max_right _ _), hrate, hspeed,
    fun i t => (hele i).trans (he i t), fun i t => ?_,
    fun i t => ((hM i t).trans (hM₀ ⟨i, rfl⟩)).trans (le_max_left _ _), h.curveSlope_mul⟩,
    hb₀, fun i t => (hble i).trans (hb i t)⟩
  exact ((norm_fst_le (halfspaceLift (K i t))).trans (hR i t)).trans (le_max_right _ _)

/-- **Separation.**  In a ball, `F` and the height are both small only near the lift of the
link. -/
theorem exists_separation (h : IsHalfspaceCLink F K) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, ∀ x, ‖x‖ ≤ R → ‖F x‖ ≤ s → |halfspaceHeight x| ≤ s →
      ∃ i t, ‖x - halfspaceLift (K i t)‖ ≤ r := by
  set U := ⋃ i, ⋃ t, Metric.ball (halfspaceLift (K i t)) r with hU
  have hUo : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun t => Metric.isOpen_ball
  set g : ℂ × ℂ → ℝ := fun x => max ‖F x‖ |halfspaceHeight x|
  have hg : Continuous g := by
    have := h.contDiff.continuous
    unfold g halfspaceHeight
    fun_prop
  have hin : ∀ x, x ∈ U → ∃ i t, ‖x - halfspaceLift (K i t)‖ ≤ r := fun x hx => by
    simp only [hU, Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hx
    obtain ⟨i, t, hit⟩ := hx
    exact ⟨i, t, hit.le⟩
  obtain ⟨s, hs, hsle⟩ := ((isCompact_closedBall (0 : ℂ × ℂ) R).diff hUo).exists_forall_le'
    hg.continuousOn (a := 0) fun x hx => by
      by_contra hle
      push Not at hle
      obtain ⟨hF0, hh0⟩ := max_le_iff.1 hle
      rw [norm_le_zero_iff] at hF0
      rw [abs_nonpos_iff] at hh0
      have hX : halfspaceProj x ∈ K.carrier := by
        rw [h.carrier_eq, Set.mem_ofPred_eq, halfspaceLift_proj hh0]
        exact hF0
      obtain ⟨i, t, hit⟩ := Link.mem_carrier.1 hX
      refine hx.2 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨t, ?_⟩⟩)
      rw [hit, halfspaceLift_proj hh0]
      exact Metric.mem_ball_self hr
  refine ⟨s / 2, half_pos hs, fun x hx hFx hhx => hin x (by_contra fun hxU => ?_)⟩
  have hg' : s ≤ g x := hsle x ⟨mem_closedBall_zero_iff.2 hx, hxU⟩
  have : g x ≤ s / 2 := max_le hFx hhx
  linarith

end IsHalfspaceCLink

end Knot
