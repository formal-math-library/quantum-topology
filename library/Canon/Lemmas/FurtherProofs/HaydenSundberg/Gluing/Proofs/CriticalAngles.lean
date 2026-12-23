import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.EdgeCycles
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Gluing.AngleMaximum

/-!
# Critical angles give complete shapes

If the logarithms of the sines of the dihedral angles are combinations of the conditions on the
angles, their coefficients at the edges are the logarithms of lengths between horospheres that
fit, so the ideal tetrahedra with these angles are glued to a complete manifold.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isFitted_of_critical`
-/

noncomputable section

open Finset Canon Canon.IdealTetrahedron TuraevViro SpineCalculus
open scoped MatrixGroups Real

namespace FurtherProofs.HaydenSundberg

/-- The shape of the ideal tetrahedron with given dihedral angles. -/
def angleShape (β : Fin 3 → ℝ) : ℂ :=
  ((Real.sin (β 1) / Real.sin (β 2) : ℝ) : ℂ) * Complex.exp (β 0 * Complex.I)

/-- The three parameters of the shape with given angles have these angles as arguments, and
quotients of their sines as absolute values. -/
theorem edgeParameters_angleShape {β : Fin 3 → ℝ} (hβ : ∀ j, 0 < β j) (hsum : ∑ j, β j = π)
    (j : Fin 3) : UpperHalfSpace.edgeParameters (angleShape β) j =
      ((Real.sin (β (j + 1)) / Real.sin (β (j + 2)) : ℝ) : ℂ) * Complex.exp (β j * Complex.I) := by
  have hs : ∀ j, Real.sin (β j) ≠ 0 := fun j =>
    (Real.sin_pos_of_pos_of_lt_pi (hβ j) (lt_pi_of_sum_eq hβ hsum j)).ne'
  rw [Fin.sum_univ_three] at hsum
  have e2 : β 2 = π - (β 0 + β 1) := by linarith
  have hE : ∀ x : ℝ, Complex.exp (x * Complex.I) =
      (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := fun x => by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : Complex.exp (β 2 * Complex.I) *
      (Complex.exp (β 0 * Complex.I) * Complex.exp (β 1 * Complex.I)) = -1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
    congr 1
    rw [e2]
    push_cast
    ring
  have h1 : (Real.sin (β 2) : ℂ) - Real.sin (β 1) * Complex.exp (β 0 * Complex.I) =
      Real.sin (β 0) * Complex.exp (-(β 1 * Complex.I)) := by
    have := hE (-β 1)
    rw [Complex.ofReal_neg, neg_mul] at this
    rw [this, hE, e2, Real.sin_pi_sub, Real.sin_add, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hc : ∀ j, (Real.sin (β j) : ℂ) ≠ 0 := fun j => by exact_mod_cast hs j
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hz : 1 - angleShape β = Real.sin (β 0) * Complex.exp (-(β 1 * Complex.I)) /
      Real.sin (β 2) := by
    rw [← h1, angleShape, sub_div, div_self hc2]
    push_cast
    ring
  rw [Complex.exp_neg] at hz
  have hn := Complex.exp_ne_zero (β 1 * Complex.I)
  have hn0 := Complex.exp_ne_zero (β 0 * Complex.I)
  fin_cases j
  · rfl
  · show 1 / (1 - angleShape β) = ((Real.sin (β 2) / Real.sin (β 0) : ℝ) : ℂ) *
      Complex.exp (β 1 * Complex.I)
    rw [hz, Complex.ofReal_div]
    field_simp
  · show 1 - 1 / angleShape β = ((Real.sin (β 0) / Real.sin (β 1) : ℝ) : ℂ) *
      Complex.exp (β 2 * Complex.I)
    have hz0 : angleShape β ≠ 0 := mul_ne_zero
      (by exact_mod_cast div_ne_zero (hs 1) (hs 2)) hn0
    have : 1 - 1 / angleShape β = -(1 - angleShape β) / angleShape β := by field_simp; ring
    rw [this, hz, angleShape, Complex.ofReal_div, Complex.ofReal_div]
    have h3 : Complex.exp (β 2 * Complex.I) =
        -(Complex.exp (β 0 * Complex.I) * Complex.exp (β 1 * Complex.I))⁻¹ := by
      rw [eq_neg_iff_add_eq_zero, ← mul_left_inj' (mul_ne_zero hn0 hn), add_mul, h2,
        inv_mul_cancel₀ (mul_ne_zero hn0 hn)]
      ring
    rw [h3]
    field_simp

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {z : T.Tet → ℂ}
  {c : T.Tet → Fin 4 → ℂ}

/-- Every edge is the edge of a wedge. -/
theorem exists_edgeAtWedge_eq (e : T.Edge) : ∃ s : T.Wedge, edgeAtWedge s = e := by
  obtain ⟨t, d⟩ := e
  obtain ⟨a, b, hab, hd⟩ := card_eq_two.1 d.2
  obtain ⟨τ, hτ, h0, h1⟩ := GluedTetrahedra.exists_even_ordering a b hab
  refine ⟨(t, ⟨τ, hτ⟩), congrArg (T.edge t) (Subtype.ext ?_)⟩
  simp [leadingEdge, h0, h1, hd]

/-- The absolute values of the parameters round an edge have product one when horospheres fit. -/
theorem prod_norm_edgeParameters (hf : IsFitted T z c) (e : T.Edge) :
    ∏ t, ∏ j, ‖UpperHalfSpace.edgeParameters (z t) j‖ ^ T.edgeCount e t j = 1 := by
  obtain ⟨s, rfl⟩ := exists_edgeAtWedge_eq e
  set v := placedVector T z (fun _ => 1) c with hv
  let R : T.Wedge → ℝ := fun s =>
    ‖vecDet (v s.1 (s.2.1 0)) (v s.1 (s.2.1 3))‖ / ‖vecDet (v s.1 (s.2.1 1)) (v s.1 (s.2.1 3))‖
  have hne : ∀ t {a b : Fin 4}, a ≠ b → ‖vecDet (v t a) (v t b)‖ ≠ 0 := fun t _ _ hab =>
    norm_ne_zero_iff.2 (hf.vecDet_placedVector_ne_zero _ t hab)
  have hd : ∀ t a b b', b ≠ a → b' ≠ a → ‖vecDet (v (T.neighbourSide t a).1 (T.gluingPerm t a b))
      (v (T.neighbourSide t a).1 (T.gluingPerm t a b'))‖ = ‖vecDet (v t b) (v t b')‖ :=
    fun t a b b' hb hb' => by
      rw [hv, vecDet_placedVector, vecDet_placedVector]
      exact (hf.norm_eq t a b b' hb hb').symm
  have hstep : ∀ s : T.Wedge, ‖UpperHalfSpace.edgeParameters (z s.1)
      (leadingEdge s.2.1).parameterIndex‖ = R (wedgeStep hf.oriented s) / R s := fun s => by
    have hnext := next_wedgeFlag hf.oriented z (fun _ => 1) c s
    have h1 : (wedgeStep hf.oriented s).1 = (T.neighbourSide s.1 (s.2.1 3)).1 :=
      (congrArg Prod.fst hnext).symm
    have h2 : (wedgeStep hf.oriented s).2.1 =
        T.gluingPerm s.1 (s.2.1 3) * s.2.1 * Equiv.swap 2 3 := (congrArg Prod.snd hnext).symm
    obtain ⟨t, τ, hτ⟩ := s
    simp only at h1 h2
    have hR : R (wedgeStep hf.oriented (t, ⟨τ, hτ⟩)) =
        ‖vecDet (v t (τ 0)) (v t (τ 2))‖ / ‖vecDet (v t (τ 1)) (v t (τ 2))‖ := by
      have hτ3 := fun i (hi : i ≠ 3) => τ.injective.ne hi
      simp only [R, h1, h2, Equiv.Perm.mul_apply, show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide,
        show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide,
        show Equiv.swap (2 : Fin 4) 3 3 = 2 by decide]
      rw [hd t _ _ _ (hτ3 0 (by decide)) (hτ3 2 (by decide)),
        hd t _ _ _ (hτ3 1 (by decide)) (hτ3 2 (by decide))]
    rw [hR, ← hf.crossRatio_placedVector (fun _ => 1) t hτ, crossRatio]
    simp only [R, norm_div, norm_mul]
    have h12 := hne t (τ.injective.ne (show (1 : Fin 4) ≠ 2 by decide))
    have h03 := hne t (τ.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
    have h13 := hne t (τ.injective.ne (show (1 : Fin 4) ≠ 3 by decide))
    rw [← hv]
    field_simp
  rw [← prod_wedge_cycle hf.oriented (fun t j => ‖UpperHalfSpace.edgeParameters (z t) j‖) s]
  have hR0 : ∀ s, R s ≠ 0 := fun s => div_ne_zero (hne _ (s.2.1.injective.ne (by decide)))
    (hne _ (s.2.1.injective.ne (by decide)))
  have htel : ∀ n, ∏ i ∈ range n, ‖UpperHalfSpace.edgeParameters
      (z ((wedgeStep hf.oriented)^[i] s).1)
      (leadingEdge ((wedgeStep hf.oriented)^[i] s).2.1).parameterIndex‖ =
      R ((wedgeStep hf.oriented)^[n] s) / R s := fun n => by
    induction n with
    | zero => simp [hR0]
    | succ n ih =>
      rw [prod_range_succ, ih, hstep, Function.iterate_succ_apply']
      field_simp [hR0]
  rw [htel, Function.iterate_minimalPeriod, div_self (hR0 s)]

/-- With angles of one full turn at every edge the parameters round it have product one when
horospheres fit. -/
theorem prod_edgeParameters (hf : IsFitted T z c) {e : T.Edge}
    (he : ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * (UpperHalfSpace.edgeParameters (z t) j).arg =
      2 * π) :
    ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ T.edgeCount e t j = 1 := by
  have h : ∀ t j, UpperHalfSpace.edgeParameters (z t) j ^ T.edgeCount e t j =
      ((‖UpperHalfSpace.edgeParameters (z t) j‖ ^ T.edgeCount e t j : ℝ) : ℂ) *
        Complex.exp ((((T.edgeCount e t j : ℝ) * (UpperHalfSpace.edgeParameters (z t) j).arg : ℝ) :
          ℂ) * Complex.I) := fun t j => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (UpperHalfSpace.edgeParameters (z t) j)]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp only [h, prod_mul_distrib, ← Complex.ofReal_prod, prod_norm_edgeParameters hf,
    ← Complex.exp_sum, ← sum_mul, ← Complex.ofReal_sum, he]
  push_cast
  rw [one_mul, Complex.exp_two_pi_mul_I]

open Classical in
/-- A combination of the conditions at the edges is, at a pair of opposite edges of a tetrahedron,
the sum of the two coefficients there. -/
theorem sum_mul_edgeCount (m : T.Edge → ℝ) (t : T.Tet) (j : Fin 3) :
    ∑ e, m e * T.edgeCount e t j =
      ∑ d : TetEdge with d.parameterIndex = j, m (T.edge t d) := by
  rw [← sum_fiberwise (g := fun d => T.edge t d)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_congr rfl (g := fun _ => m e) fun d hd => by rw [(mem_filter.1 hd).2], sum_const,
    nsmul_eq_mul, mul_comm, filter_filter, GluedTetrahedra.edgeCount]
  simp only [and_comm]

/-- The two opposite edges of a tetrahedron with a given parameter. -/
def edgePair (j : Fin 3) : TetEdge × TetEdge :=
  (![⟨{0, 1}, rfl⟩, ⟨{0, 2}, rfl⟩, ⟨{0, 3}, rfl⟩] j,
    ![⟨{2, 3}, rfl⟩, ⟨{1, 3}, rfl⟩, ⟨{1, 2}, rfl⟩] j)

/-- A sum over the edges with a given parameter has two terms. -/
theorem sum_parameterIndex (f : TetEdge → ℝ) (j : Fin 3) :
    ∑ d : TetEdge with d.parameterIndex = j, f d = f (edgePair j).1 + f (edgePair j).2 := by
  have h : ∀ j, (univ.filter fun d : TetEdge => d.parameterIndex = j) =
      {(edgePair j).1, (edgePair j).2} ∧ (edgePair j).1 ≠ (edgePair j).2 := by decide +kernel
  rw [(h j).1, sum_pair (h j).2]

/-- **Critical angles give complete shapes.** If the angles are positive, with sum `π` in each
tetrahedron and `2π` at each edge, and the logarithms of their sines are a combination of these
conditions, then the tetrahedra have horospheres that fit. -/
theorem exists_isFitted_of_critical (hT : T.IsOrientedIdeal) {b : T.Tet → Fin 3 → ℝ}
    {ν : T.Tet → ℝ} {m : T.Edge → ℝ} (hb : ∀ t j, 0 < b t j) (hsum : ∀ t, ∑ j, b t j = π)
    (hlog : ∀ t j, Real.log (2 * Real.sin (b t j)) = ν t + ∑ e, m e * T.edgeCount e t j) :
    ∃ c, IsFitted T (fun t => angleShape (b t)) c := by
  have hs : ∀ t j, 0 < Real.sin (b t j) := fun t j =>
    Real.sin_pos_of_pos_of_lt_pi (hb t j) (lt_pi_of_sum_eq (hb t) (hsum t) j)
  have hlen : ∀ t j, Real.exp (m (T.edge t (edgePair j).1)) *
      Real.exp (m (T.edge t (edgePair j).2)) = 2 * Real.sin (b t j) * Real.exp (-ν t) :=
    fun t j => by
      rw [← Real.exp_add, ← sum_parameterIndex (fun d => m (T.edge t d)), ← sum_mul_edgeCount,
        ← Real.exp_log (mul_pos two_pos (hs t j)), ← Real.exp_add, hlog]
      congr 1
      ring
  have hp := fun t => edgeParameters_angleShape (hb t) (hsum t)
  have hexp : ∀ x : ℝ, ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hz0 : ∀ t, ‖angleShape (b t)‖ = Real.sin (b t 1) / Real.sin (b t 2) := fun t => by
    rw [angleShape, norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (hs t 1) (hs t 2))]
  have hz1 : ∀ t, ‖1 - angleShape (b t)‖ = Real.sin (b t 0) / Real.sin (b t 2) := fun t => by
    have h := congrArg (fun x => ‖x‖⁻¹) (hp t 1)
    simp only [norm_mul, hexp, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
    rw [abs_of_pos (div_pos (hs t _) (hs t _)), inv_div] at h
    calc ‖1 - angleShape (b t)‖ = ‖1 / (1 - angleShape (b t))‖⁻¹ := by
          rw [norm_div, norm_one, one_div, inv_inv]
      _ = _ := h
  have hne := fun t => (hs t 2).ne'
  refine exists_isFitted hT (fun t => ?_) (fun e => Real.exp (m e)) (fun e => Real.exp_pos _)
    (fun t => ?_) fun t => ?_
  · rw [angleShape, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos (div_pos (hs t 1) (hs t 2)) (hs t 0)
  · refine (hlen t 0).trans ?_
    rw [hz1]
    refine Eq.trans ?_ (congrArg _ (hlen t 2).symm)
    field_simp [hne t]
  · refine (hlen t 1).trans ?_
    rw [hz0]
    refine Eq.trans ?_ (congrArg _ (hlen t 2).symm)
    field_simp [hne t]

/-- **Nearly critical angles.** Angles at which the total volume has a small slope on all allowed
changes lie near those of tetrahedra that satisfy the conditions of Poincaré's theorem,
horospheres included. -/
theorem exists_isGauge_of_nearly_critical (hT : T.IsOrientedIdeal)
    (hconn : ∀ t t', Relation.EqvGen (fun t t' => ∃ a, (T.neighbourSide t a).1 = t') t t')
    {a : T.Tet → Fin 3 → ℝ} {μ : T.Tet → ℝ} {l : T.Edge → ℝ} {ε r : ℝ} (hr : 0 < r)
    (ha : ∀ t j, 2 * r ≤ a t j) (hsum : ∀ t, ∑ j, a t j = π)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * a t j = 2 * π)
    (hε : ∀ t j, |Real.log (2 * Real.sin (a t j)) - (μ t + ∑ e, l e * T.edgeCount e t j)| ≤ ε)
    (hsmall : 18 * Fintype.card T.Tet * ε < r ^ 2) :
    ∃ z g c, IsFitted T z c ∧
      (idealGluing T z g c).IsGauge (idealGluing T z g c).pairingIsometry := by
  obtain ⟨b, ν, m, hb, hbsum, hbedge, hlog⟩ :=
    exists_critical_angles (fun e t j => (T.edgeCount e t j : ℝ)) hr ha hsum hε hsmall
  obtain ⟨c, hf⟩ := exists_isFitted_of_critical hT hb hbsum hlog
  obtain ⟨g, hg⟩ := exists_connected_frames hf hconn
  have hlt := fun t => lt_pi_of_sum_eq (hb t) (hbsum t)
  have hs := fun t j => Real.sin_pos_of_pos_of_lt_pi (hb t j) (hlt t j)
  have harg : ∀ t j, (UpperHalfSpace.edgeParameters (angleShape (b t)) j).arg = b t j :=
    fun t j => by
      rw [edgeParameters_angleShape (hb t) (hbsum t), Complex.exp_mul_I,
        Complex.arg_mul_cos_add_sin_mul_I (div_pos (hs t _) (hs t _))
          ⟨by linarith [hb t j, Real.pi_pos], (hlt t j).le⟩]
  have hturn : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℝ) *
      (UpperHalfSpace.edgeParameters (angleShape (b t)) j).arg = 2 * π := fun e => by
    simp only [harg, hbedge, hedge]
  exact ⟨_, g, c, hf, isGauge_idealGluing hf (fun e => prod_edgeParameters hf (hturn e)) hturn hg⟩

end FurtherProofs.HaydenSundberg

end
