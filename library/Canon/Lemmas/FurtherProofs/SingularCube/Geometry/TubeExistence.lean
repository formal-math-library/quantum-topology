/-
Tubes around the curves of a plane model and around a Hopf link far away.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.HopfCurves

/-!
# Tubes around the curves of a plane model

The curves of a plane model and the two circles of the Hopf link of a ball far away have disjoint
tubes.  Each of their equations can be changed to a constant far away.

## Main result

* `FurtherProofs.SingularCube.IsPlaneModel.exists_tubeSystem`: the statement.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- An equation in space can be changed to a constant far from a point, if there the segments from
its values to the constant do not contain zero. -/
private theorem exists_eq_const {z : EuclideanSpace ℝ (Fin 3) → ℂ} (hz : ContDiff ℝ ∞ z)
    (c : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : 0 ≤ ρ) {e : ℂ}
    (h : ∀ p, ρ ≤ ‖p - c‖ → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • z p + t • e ≠ 0) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ F ∧ (∀ p, ρ + 1 ≤ ‖p - c‖ → F p = e) ∧
      (∀ p, F p = 0 → z p = 0) ∧ ∀ p, ‖p - c‖ ≤ ρ → F p = z p := by
  have hβ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
      Real.smoothTransition (‖p - c‖ ^ 2 - ρ ^ 2) :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub
      contDiff_const)
  have h0 : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p - c‖ ≤ ρ →
      Real.smoothTransition (‖p - c‖ ^ 2 - ρ ^ 2) = 0 := fun p hp =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg (p - c)])
  refine ⟨fun p => (1 - Real.smoothTransition (‖p - c‖ ^ 2 - ρ ^ 2)) • z p +
    Real.smoothTransition (‖p - c‖ ^ 2 - ρ ^ 2) • e, ((contDiff_const.sub hβ).smul hz).add
      (hβ.smul contDiff_const), fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only
    rw [Real.smoothTransition.one_of_one_le (by nlinarith), sub_self, zero_smul, zero_add, one_smul]
  · by_contra hp0
    rcases le_total ρ ‖p - c‖ with hc | hc
    · exact h p hc _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) hp
    · dsimp only at hp
      rw [h0 p hc, sub_zero, one_smul, zero_smul, add_zero] at hp
      exact hp0 hp
  · dsimp only
    rw [h0 p hp, sub_zero, one_smul, zero_smul, add_zero]

/-- The norm of a point over the plane. -/
private theorem norm_sq_eq (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = ‖Diagram.vertProj p‖ ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Diagram.vertProj]

/-- The projection to the plane is not longer. -/
private theorem norm_vertProj_le (p : EuclideanSpace ℝ (Fin 3)) : ‖Diagram.vertProj p‖ ≤ ‖p‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq p]
  exact le_add_of_nonneg_right (sq_nonneg _)

section Curve

variable {ι : Type*} [Fintype ι] {C : PlaneCurve ι}

/-- The complex equation of a moving curve is smooth. -/
private theorem contDiff_zeta (he : ContDiff ℝ ∞ (Function.uncurry C.equation))
    (hh : ContDiff ℝ ∞ C.height) : ContDiff ℝ ∞ (Function.uncurry C.zeta) := by
  have h1 : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => Diagram.vertProj q.2 :=
    Diagram.vertProjL.contDiff.comp contDiff_snd
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    ((((contDiff_euclidean.1 contDiff_id 2).comp contDiff_snd).sub (hh.comp h1)).prodMk
      (he.comp (contDiff_fst.prodMk h1)).neg)

/-- The velocity of a moving curve is continuous. -/
private theorem continuous_velocity (he : ContDiff ℝ ∞ (Function.uncurry C.equation))
    (hr : ContDiff ℝ ∞ (Function.uncurry C.rate)) :
    Continuous fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      C.velocity q.1 (Diagram.vertProj q.2) := by
  have h1 : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => Diagram.vertProj q.2 :=
    Diagram.vertProjL.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ (C.equation q.1) (Diagram.vertProj q.2) :=
    ContDiff.fderiv (f := fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => C.equation q.1)
      (he.comp (contDiff_fst.fst.prodMk contDiff_snd)) h1 (by simp)
  refine (contDiff_euclidean (n := ∞).2 fun k => ?_).continuous
  fin_cases k
  · exact h2.clm_apply contDiff_const
  · exact (h2.clm_apply contDiff_const).neg
  · exact hr.comp (contDiff_fst.prodMk h1)

end Curve

section Hopf

variable {ι : Type*} {a p : EuclideanSpace ℝ (Fin 3)} {τ : ι → ℝ}

/-- The two components of the equation of a circle are small in its tube. -/
private theorem hopf_lt {b : Bool} (h : ‖(hopfCurve a b).zeta τ p‖ ^ 2 < 1 / 10000) :
    |p 2 - a 2 - (if b then -1 else 1) * (p 1 - a 1)| < 1 / 100 ∧
      |(p 0 - a 0 - if b then 1 / 4 else 0) ^ 2 + (p 1 - a 1) ^ 2 - 1 / 16| < 1 / 100 := by
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  have h0 : (Diagram.vertProj p) 0 = p 0 := rfl
  have h1 : (Diagram.vertProj p) 1 = p 1 := rfl
  simp only [PlaneCurve.zeta, hopfCurve, h0, h1] at h
  constructor
  · refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    nlinarith [sq_nonneg ((p 0 - a 0 - if b then 1 / 4 else 0) ^ 2 + (p 1 - a 1) ^ 2 - 1 / 16)]
  · refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    nlinarith [sq_nonneg (p 2 - a 2 - (if b then -1 else 1) * (p 1 - a 1))]

/-- The points at which the components of the equation of a circle are small lie in the ball. -/
private theorem hopf_norm_lt {b : Bool}
    (h1 : |p 2 - a 2 - (if b then -1 else 1) * (p 1 - a 1)| < 1 / 100)
    (h3 : (p 0 - a 0 - if b then 1 / 4 else 0) ^ 2 + (p 1 - a 1) ^ 2 - 1 / 16 < 1 / 100) :
    ‖p - a‖ < 1 := by
  have hs : |(if b then 1 / 4 else 0 : ℝ)| ≤ 1 / 4 := by cases b <;> norm_num [abs_of_pos]
  have he : |(if b then -1 else 1 : ℝ)| = 1 := by cases b <;> norm_num
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  generalize p 0 - a 0 = u at *
  generalize p 1 - a 1 = v at *
  generalize p 2 - a 2 = w at *
  generalize (if b then 1 / 4 else 0 : ℝ) = s at *
  generalize (if b then -1 else 1 : ℝ) = ε at *
  have hv : |v| < 27 / 100 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (u - s)]) (by norm_num)
  have hu : |u - s| < 27 / 100 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg v]) (by norm_num)
  have hu' : |u| < 52 / 100 := by linarith [abs_sub_abs_le_abs_sub u s]
  have hw : |w| < 28 / 100 := by
    have := abs_sub_abs_le_abs_sub w (ε * v)
    rw [abs_mul, he, one_mul] at this
    linarith
  nlinarith [abs_nonneg u, abs_nonneg v, abs_nonneg w]

/-- Outside the ball the segments from the values of the equation of a circle to `i` do not contain
zero. -/
private theorem hopf_segment_ne {b : Bool} (h : 3 ≤ ‖p - a‖) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) • (hopfCurve a b).zeta τ p + t • Complex.I ≠ 0 := fun hz => by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  have h2 : (Diagram.vertProj p) 0 = p 0 := rfl
  have h3 : (Diagram.vertProj p) 1 = p 1 := rfl
  simp only [PlaneCurve.zeta, hopfCurve, h2, h3, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im, mul_zero, mul_one, add_zero] at hre him
  have ht : 1 - t ≠ 0 := fun ht => by
    rw [ht, zero_mul, zero_add] at him
    linarith
  have h4 := (mul_eq_zero.1 hre).resolve_left ht
  have h5 : 0 < 1 - t := lt_of_le_of_ne (sub_nonneg.2 h1) ht.symm
  refine (hopf_norm_lt (b := b) ?_ ?_).not_ge (le_trans (by norm_num) h)
  · rw [show p 2 - a 2 - (if b then -1 else 1) * (p 1 - a 1) = 0 by linarith, abs_zero]
    norm_num
  · have h6 : (1 - t) *
        ((p 0 - a 0 - if b then 1 / 4 else 0) ^ 2 + (p 1 - a 1) ^ 2 - 1 / 16) ≤ 0 := by
      linarith
    have := nonpos_of_mul_nonpos_right h6 h5
    linarith

/-- The tubes of the two circles are disjoint. -/
private theorem hopf_disjoint (h : ‖(hopfCurve a false).zeta τ p‖ ^ 2 < 1 / 10000)
    (h' : ‖(hopfCurve a true).zeta τ p‖ ^ 2 < 1 / 10000) : False := by
  obtain ⟨h1, h2⟩ := hopf_lt h
  obtain ⟨h3, h4⟩ := hopf_lt h'
  simp only [Bool.false_eq_true, if_false, if_true, sub_zero, one_mul, abs_lt] at h1 h2 h3 h4
  generalize p 0 - a 0 = u at *
  generalize p 1 - a 1 = v at *
  generalize p 2 - a 2 = w at *
  nlinarith

/-- The velocity of a circle. -/
private theorem hopf_velocity {b : Bool} (x : EuclideanSpace ℝ (Fin 2)) :
    (hopfCurve a b).velocity τ x =
      !₂[-(2 * (x 1 - a 1)), 2 * (x 0 - a 0 - if b then 1 / 4 else 0), 0] := by
  have h (k : Fin 2) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) => x k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt ((hopfCurve (ι := ι) a b).equation τ) _ x :=
    (((((h 0).sub_const (a 0)).sub_const (if b then 1 / 4 else 0)).pow 2).const_sub
      (1 / 16)).sub (((h 1).sub_const (a 1)).pow 2)
  rw [PlaneCurve.velocity, h1.fderiv]
  ext k
  fin_cases k <;> simp [hopfCurve]

/-- The velocity of a circle is nowhere vertical in its tube. -/
private theorem hopf_velocity_ne {b : Bool} (h : ‖(hopfCurve a b).zeta τ p‖ ^ 2 < 1 / 10000)
    (r : ℝ) : (hopfCurve a b).velocity τ (Diagram.vertProj p) ≠
      -(r • EuclideanSpace.single 2 1) := fun h0 => by
  rw [hopf_velocity] at h0
  have h3 := (hopf_lt h).2
  generalize (if b then 1 / 4 else 0 : ℝ) = s at *
  have h1 : p 1 - a 1 = 0 := by
    simpa [Diagram.vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
  have h2 : p 0 - a 0 - s = 0 := by
    simpa [Diagram.vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
  rw [h1, h2] at h3
  norm_num [abs_of_neg] at h3

/-- The equation of a circle is smooth. -/
private theorem contDiff_hopf [Fintype ι] (b : Bool) :
    ContDiff ℝ ∞ (Function.uncurry (hopfCurve (ι := ι) a b).equation) ∧
      ContDiff ℝ ∞ (hopfCurve (ι := ι) a b).height := by
  have h (k : Fin 2) : ContDiff ℝ ∞ fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 2) => q.2 k :=
    contDiff_euclidean.1 contDiff_snd k
  have h' (k : Fin 2) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x k :=
    contDiff_euclidean.1 contDiff_id k
  exact ⟨(contDiff_const.sub ((((h 0).sub contDiff_const).sub contDiff_const).pow 2)).sub
    (((h 1).sub contDiff_const).pow 2),
    contDiff_const.add (contDiff_const.mul ((h' 1).sub contDiff_const))⟩

end Hopf

/-- In a bounded part of space the curves of a plane model have tubes: over the parts of the plane
where the curves change the tubes lie in the charts, and in the tubes the velocity is nowhere
opposite to the vector field on the side. -/
private theorem IsPlaneModel.exists_size {n : ℕ} {ι : Type*} [Fintype ι]
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {c : EuclideanSpace ℝ (Fin 2) → Bool}
    {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ} {C : PlaneCurve ι}
    {side : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S : ι → Set (EuclideanSpace ℝ (Fin 2))} (h : IsPlaneModel K c φ σ C side S)
    (hφ : ∀ i, IsOpen (φ i '' ball 0 1)) (R : ℝ) :
    ∃ δ > 0, ∀ τ p, ‖p‖ ≤ R → ‖C.zeta τ p‖ ^ 2 < δ →
      (∀ i, Diagram.vertProj p ∈ S i → p ∈ φ i '' ball 0 1) ∧
        ∀ r : ℝ, 0 ≤ r → C.velocity τ (Diagram.vertProj p) ≠ -(r • side p) := by
  have hv := continuous_velocity h.contDiff_equation h.contDiff_rate
  have hz := (contDiff_zeta h.contDiff_equation h.contDiff_height).continuous
  have hs : Continuous fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => side q.2 :=
    h.contDiff_side.continuous.comp continuous_snd
  have hx : Continuous fun q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3) => Diagram.vertProj q.2 :=
    Diagram.vertProjL.continuous.comp continuous_snd
  let G (q : (ι → ℝ) × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    ‖side q.2‖ • C.velocity q.1 (Diagram.vertProj q.2) +
      ‖C.velocity q.1 (Diagram.vertProj q.2)‖ • side q.2
  have hG : Continuous G := (hs.norm.smul hv).add (hv.norm.smul hs)
  let B : Set ((ι → ℝ) × EuclideanSpace ℝ (Fin 3)) := {q | G q = 0} ∪
    ⋃ i, {q | Diagram.vertProj q.2 ∈ S i} ∩ {q | q.2 ∈ φ i '' ball 0 1}ᶜ
  have hB : IsClosed B := (isClosed_singleton.preimage hG).union
    (isClosed_iUnion_of_finite fun i => ((h.isClosed i).preimage hx).inter
      ((hφ i).preimage continuous_snd).isClosed_compl)
  have hK : IsCompact ((Icc 0 1 ×ˢ closedBall 0 R) ∩ B) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right hB
  obtain ⟨δ, hδ, hδB⟩ := hK.exists_forall_le' (f := fun q => ‖C.zeta q.1 q.2‖ ^ 2)
    (hz.norm.pow 2).continuousOn (a := 0) fun q hq => by
      refine pow_pos (norm_pos_iff.2 fun h0 => ?_) 2
      have h1 : q.2 2 = C.height (Diagram.vertProj q.2) := sub_eq_zero.1 (congrArg Complex.re h0)
      have h2 : C.equation q.1 (Diagram.vertProj q.2) = 0 := neg_eq_zero.1 (congrArg Complex.im h0)
      rcases hq.2 with hq | hq
      · refine h.velocity_ne q.1 q.2 h2 h1 (‖C.velocity q.1 (Diagram.vertProj q.2)‖ / ‖side q.2‖)
          (by positivity) ?_
        have hs0 := norm_ne_zero_iff.2 (h.side_ne_zero q.2)
        rw [div_eq_inv_mul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ hs0]
        exact eq_neg_of_add_eq_zero_left hq
      · obtain ⟨i, hi, hi'⟩ := mem_iUnion.1 hq
        exact hi' (h.mem_ball i q.1 q.2 hi h2 h1)
  refine ⟨δ, hδ, fun τ p hp hlt => ?_⟩
  obtain ⟨h1, h2⟩ := h.clamp τ
  set τ' : ι → ℝ := fun i => max (1 / 8) (min (7 / 8) (τ i)) with hτ'
  have hτ : τ' ∈ Icc (0 : ι → ℝ) 1 := ⟨fun i => le_max_of_le_left (by norm_num), fun i =>
    max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩
  have hz' : C.zeta τ' p = C.zeta τ p := by rw [PlaneCurve.zeta, PlaneCurve.zeta, h1]
  have hv' : C.velocity τ' (Diagram.vertProj p) = C.velocity τ (Diagram.vertProj p) := by
    rw [PlaneCurve.velocity, PlaneCurve.velocity, h1, h2]
  have hB' : (τ', p) ∉ B := fun hb => (hδB (τ', p) ⟨⟨hτ, mem_closedBall_zero_iff.2 hp⟩, hb⟩).not_gt
    (by rwa [hz'])
  refine ⟨fun i hi => by_contra fun hi' => hB' (Or.inr (mem_iUnion.2 ⟨i, hi, hi'⟩)),
    fun r hr hv0 => hB' (Or.inl ?_)⟩
  change ‖side p‖ • C.velocity τ' (Diagram.vertProj p) +
    ‖C.velocity τ' (Diagram.vertProj p)‖ • side p = 0
  rw [hv', hv0, norm_neg, norm_smul, Real.norm_of_nonneg hr, smul_neg, smul_smul, mul_comm,
    neg_add_cancel]

/-- **Tubes around the curves of a plane model and around a Hopf link far away.** -/
theorem IsPlaneModel.exists_tubeSystem {n : ℕ} {ι : Type*} [Fintype ι]
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {c : EuclideanSpace ℝ (Fin 2) → Bool}
    {φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {σ : ι → ℝ} {C : PlaneCurve ι}
    {side : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S : ι → Set (EuclideanSpace ℝ (Fin 2))} (h : IsPlaneModel K c φ σ C side S)
    (hφ : ∀ i, IsOpen (φ i '' ball 0 1)) :
    ∃ R : ℝ, ∀ a : EuclideanSpace ℝ (Fin 3), R ≤ ‖Diagram.vertProj a‖ →
      ∃ T : TubeSystem ι (Option Bool), (∀ j, T.curve j = j.elim C (hopfCurve a)) ∧
        (∀ i τ p, Diagram.vertProj p ∈ S i → ‖C.zeta τ p‖ ^ 2 < T.size → p ∈ φ i '' ball 0 1) ∧
        ∀ j τ, ∃ (F : EuclideanSpace ℝ (Fin 3) → ℂ) (e : ℂ), ContDiff ℝ ∞ F ∧
          (∀ p, T.radius ≤ ‖p‖ → F p = e) ∧ (∀ p, F p = 0 → (T.curve j).zeta τ p = 0) ∧
            ∀ p, ‖(T.curve j).zeta τ p‖ ^ 2 < T.size → F p = (T.curve j).zeta τ p := by
  obtain ⟨R', e, he, hfar, hside⟩ := h.exists_far
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ x, |C.height x| ≤ H := by
    obtain ⟨H, hH⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      R').exists_bound_of_continuousOn h.contDiff_height.continuous.continuousOn
    refine ⟨max H 0, fun x => ?_⟩
    rcases le_total R' ‖x‖ with hx | hx
    · rw [(hfar x hx).2, abs_zero]
      exact le_max_right _ _
    · exact (hH x (mem_closedBall_zero_iff.2 hx)).trans (le_max_left _ _)
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  set R₀ := max R' 1 with hR₀
  set R₁ := R₀ + H + 2 with hR₁
  have hR₀1 : 1 ≤ R₀ := le_max_right _ _
  -- far away the equation of the model is not small
  have hA (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hp : R₁ ≤ ‖p‖) :
      (C.zeta τ p).im = -e ∨ 1 ≤ |(C.zeta τ p).re| := by
    rcases le_or_gt R₀ ‖Diagram.vertProj p‖ with hx | hx
    · exact Or.inl (congrArg (- ·) ((hfar _ ((le_max_left _ _).trans hx)).1 τ))
    · refine Or.inr ?_
      have h1 : |p 2| - |C.height (Diagram.vertProj p)| ≤ |(C.zeta τ p).re| :=
        abs_sub_abs_le_abs_sub _ _
      have h2 : ‖p‖ ≤ ‖Diagram.vertProj p‖ + |p 2| := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [norm_sq_eq]
        nlinarith [sq_abs (p 2), mul_nonneg (norm_nonneg (Diagram.vertProj p)) (abs_nonneg (p 2))]
      linarith [hH (Diagram.vertProj p)]
  obtain ⟨δ, hδ, hδC⟩ := h.exists_size hφ R₁
  set s := min (min (e ^ 2) 1) (min δ (1 / 10000)) with hs
  have hs0 : 0 < s := by positivity
  have hsδ : s ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hs1 : s ≤ 1 / 10000 := (min_le_right _ _).trans (min_le_right _ _)
  have hside' (p : EuclideanSpace ℝ (Fin 3)) (hp : R₀ ≤ ‖p‖) : side p = EuclideanSpace.single 2 1 :=
    hside p ((le_max_left _ _).trans hp)
  have hsC (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖C.zeta τ p‖ ^ 2 < s) : ‖p‖ < R₁ := by
    by_contra hp'
    rw [Complex.sq_norm, Complex.normSq_apply] at hp
    rcases hA τ p (not_lt.1 hp') with h1 | h1
    · have : s ≤ e ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
      rw [h1] at hp
      nlinarith [sq_nonneg (C.zeta τ p).re]
    · have : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      nlinarith [sq_nonneg (C.zeta τ p).im, sq_abs (C.zeta τ p).re]
  have hsC' (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3)) (hp : ‖C.zeta τ p‖ ^ 2 < s) :
      ‖Diagram.vertProj p‖ < R₀ := by
    by_contra hp'
    rw [Complex.sq_norm, Complex.normSq_apply, show (C.zeta τ p).im = -e from
      congrArg (- ·) ((hfar _ ((le_max_left _ _).trans (not_lt.1 hp'))).1 τ)] at hp
    have : s ≤ e ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith [sq_nonneg (C.zeta τ p).re]
  refine ⟨R₀ + 1, fun a ha => ?_⟩
  have hsH (b : Bool) (τ : ι → ℝ) (p : EuclideanSpace ℝ (Fin 3))
      (hp : ‖(hopfCurve a b).zeta τ p‖ ^ 2 < s) : ‖p - a‖ < 1 ∧ R₀ ≤ ‖Diagram.vertProj p‖ := by
    have h1 := hopf_lt (hp.trans_le hs1)
    have h2 := hopf_norm_lt h1.1 (abs_lt.1 h1.2).2
    have h3 := norm_vertProj_le (p - a)
    have h4 : Diagram.vertProj (p - a) = Diagram.vertProj p - Diagram.vertProj a :=
      map_sub Diagram.vertProjL p a
    rw [h4] at h3
    exact ⟨h2, by linarith [norm_sub_norm_le (Diagram.vertProj a) (Diagram.vertProj p),
      norm_sub_rev (Diagram.vertProj a) (Diagram.vertProj p)]⟩
  refine ⟨{ curve := fun j => j.elim C (hopfCurve a)
            side := side
            size := s
            radius := R₁ + ‖a‖ + 5
            size_pos := hs0
            radius_nonneg := by positivity
            contDiff_equation := fun j => ?_
            contDiff_rate := fun j => ?_
            contDiff_height := fun j => ?_
            contDiff_side := h.contDiff_side
            eq_of_lt := fun τ p j k hj hk => ?_
            side_ne_zero := h.side_ne_zero
            velocity_ne := fun j τ p hj r hr => ?_
            far := fun p hp => ?_ }, fun j => rfl, fun i τ p hi hp => ?_, fun j τ => ?_⟩
  · rcases j with _ | b
    · exact h.contDiff_equation
    · exact (contDiff_hopf b).1
  · rcases j with _ | b
    · exact h.contDiff_rate
    · exact contDiff_const
  · rcases j with _ | b
    · exact h.contDiff_height
    · exact (contDiff_hopf (ι := ι) b).2
  · rcases j with _ | b <;> rcases k with _ | b'
    · rfl
    · exact absurd (hsH b' τ p hk).2 (hsC' τ p hj).not_ge
    · exact absurd (hsH b τ p hj).2 (hsC' τ p hk).not_ge
    · have hj' := hj.trans_le hs1
      have hk' := hk.trans_le hs1
      cases b <;> cases b'
      exacts [rfl, (hopf_disjoint hj' hk').elim, (hopf_disjoint hk' hj').elim, rfl]
  · rcases j with _ | b
    · exact (hδC τ p (hsC τ p hj).le (hj.trans_le hsδ)).2 r hr
    · rw [hside' p ((hsH b τ p hj).2.trans (norm_vertProj_le p))]
      exact hopf_velocity_ne (hj.trans_le hs1) r
  · refine ⟨hside' p (by linarith [norm_nonneg a]), fun j τ => not_lt.1 fun hj => ?_⟩
    rcases j with _ | b
    · linarith [hsC τ p hj, norm_nonneg a]
    · linarith [(hsH b τ p hj).1, norm_sub_norm_le p a]
  · exact (hδC τ p (hsC τ p hp).le (hp.trans_le hsδ)).1 i hi
  · rcases j with _ | b
    · obtain ⟨F, hF, hF1, hF2, hF3⟩ := exists_eq_const (z := C.zeta τ)
        ((contDiff_zeta h.contDiff_equation h.contDiff_height).comp
          (contDiff_const.prodMk contDiff_id)) 0 (ρ := R₁) (by linarith) (e := ⟨0, -e⟩)
        fun p hp t h0 h1 hz => by
          rw [sub_zero] at hp
          have hre := congrArg Complex.re hz
          have him := congrArg Complex.im hz
          simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
            Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im, mul_zero, add_zero] at hre him
          rcases hA τ p hp with h2 | h2
          · rw [h2] at him
            exact he (by linarith)
          · have h3 := (mul_eq_zero.1 hre).resolve_right fun h3 => by
              rw [h3, abs_zero] at h2
              linarith
            rw [h3, zero_mul, zero_add, show t = 1 by linarith] at him
            exact he (by linarith)
      refine ⟨F, _, hF, fun p hp => hF1 p ?_, hF2, fun p hp => hF3 p ?_⟩
      · rw [sub_zero]
        dsimp only at hp
        linarith [norm_nonneg a]
      · rw [sub_zero]
        exact (hsC τ p hp).le
    · obtain ⟨F, hF, hF1, hF2, hF3⟩ := exists_eq_const (z := (hopfCurve a b).zeta τ)
        ((contDiff_zeta (contDiff_hopf b).1 (contDiff_hopf (ι := ι) b).2).comp
          (contDiff_const.prodMk contDiff_id)) a (ρ := 3) (by norm_num) fun p hp t h0 h1 =>
            hopf_segment_ne hp t h0 h1
      refine ⟨F, _, hF, fun p hp => hF1 p ?_, hF2, fun p hp => hF3 p ?_⟩
      · dsimp only at hp
        linarith [norm_sub_norm_le p a]
      · linarith [(hsH b τ p hp).1]

end FurtherProofs.SingularCube
