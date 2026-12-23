/-
The holonomy of the flat model of the Hopf link with its arc around a loop of the complement, in
terms of the periods of its two closed 1-forms.
-/
import Canon.Lemmas.InstantonFloer.HolonomySeries
import Canon.Lemmas.InstantonFloer.HopfModel.Connection
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Int

/-!
# The holonomy of the Hopf model around loops

Along a loop the two 1-forms integrate to lifts of the two potentials, and at every time one of
the lifts is an integer and nearly constant, as the half bands are disjoint.  So the parallel
transport is, up to sign, a product of the powers `cos (π r / 2) - sin (π r / 2) u` of `u = j`
and of `u = i`, and the real part of the holonomy is `± cos (π n / 2) cos (π m / 2)` for the
integer periods `n` and `m`.  A period is the winding number of the corresponding coordinate.
-/

open scoped Quaternion ContDiff Topology Real
open Metric Filter

noncomputable section

namespace SingularInstanton

/-! ### Quarter turns -/

/-- The element `cos (π r / 2) - sin (π r / 2) u`, the power `r` of `-u` for an imaginary unit
`u`. -/
def quarterTurn (u : ℍ[ℝ]) (r : ℝ) : ℍ[ℝ] :=
  Real.cos (π / 2 * r) • (1 : ℍ[ℝ]) - Real.sin (π / 2 * r) • u

/-- The zeroth power is `1`. -/
theorem quarterTurn_zero (u : ℍ[ℝ]) : quarterTurn u 0 = 1 := by simp [quarterTurn]

/-- The powers multiply by adding exponents. -/
theorem quarterTurn_mul (a : Fin 3) (r s : ℝ) :
    quarterTurn (imUnit a) r * quarterTurn (imUnit a) s = quarterTurn (imUnit a) (r + s) := by
  simp only [quarterTurn, mul_add, Real.cos_add, Real.sin_add, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, imUnit_mul_self, smul_neg]
  module

/-- The conjugate of a power is the opposite power. -/
theorem star_quarterTurn (a : Fin 3) (r : ℝ) :
    star (quarterTurn (imUnit a) r) = quarterTurn (imUnit a) (-r) := by
  simp [quarterTurn, star_imUnit]

/-- The powers are unit quaternions. -/
theorem star_quarterTurn_mul (a : Fin 3) (r : ℝ) :
    star (quarterTurn (imUnit a) r) * quarterTurn (imUnit a) r = 1 := by
  rw [star_quarterTurn, quarterTurn_mul, neg_add_cancel, quarterTurn_zero]

/-- The chain rule for the powers. -/
theorem hasDerivAt_quarterTurn (a : Fin 3) {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => quarterTurn (imUnit a) (f s))
      (-((π / 2 * f') • imUnit a) * quarterTurn (imUnit a) (f t)) t := by
  have h := ((hf.const_mul (π / 2)).cos.smul_const (1 : ℍ[ℝ])).sub
    ((hf.const_mul (π / 2)).sin.smul_const (imUnit a))
  refine h.congr_deriv ?_
  simp only [quarterTurn, neg_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one,
    imUnit_mul_self, smul_smul, smul_neg]
  module

/-- The products in the two orders of integer powers of `-j` and of `-i` agree up to sign. -/
theorem quarterTurn_int_comm {p q : ℝ} (hp : Int.fract p = 0) (hq : Int.fract q = 0) :
    quarterTurn (imUnit 1) p * quarterTurn (imUnit 0) q =
        quarterTurn (imUnit 0) q * quarterTurn (imUnit 1) p ∨
      quarterTurn (imUnit 1) p * quarterTurn (imUnit 0) q =
        -(quarterTurn (imUnit 0) q * quarterTurn (imUnit 1) p) := by
  have key : ∀ {r : ℝ}, Int.fract r = 0 →
      Real.cos (π / 2 * r) = 0 ∨ Real.sin (π / 2 * r) = 0 := by
    intro r hr
    obtain ⟨k, rfl⟩ := Int.fract_eq_zero_iff.1 hr
    have h := Real.sin_int_mul_pi k
    rw [show (k : ℝ) * π = 2 * (π / 2 * k) by ring, Real.sin_two_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  have hij : imUnit 1 * imUnit 0 = -(imUnit 0 * imUnit 1) := by
    rw [show imUnit 1 * imUnit 0 = -imUnit 2 from imUnit_mul_pred 2,
      show imUnit 0 * imUnit 1 = imUnit 2 from imUnit_mul_succ 2]
  rcases key hp with h1 | h1
  · rcases key hq with h2 | h2
    · refine Or.inr ?_
      simp [quarterTurn, h1, h2, hij]
      module
    · refine Or.inl ?_
      simp [quarterTurn, h1, h2]
      exact smul_comm _ _ _
  · exact Or.inl (by simp [quarterTurn, h1])

/-- The real part of a product does not depend on the order of the factors. -/
theorem re_mul_comm (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

/-- The real part of the product of a power of `-j` and a power of `-i`. -/
theorem re_quarterTurn_mul (n m : ℝ) :
    (quarterTurn (imUnit 1) n * quarterTurn (imUnit 0) m).re =
      Real.cos (π / 2 * n) * Real.cos (π / 2 * m) := by
  simp [quarterTurn, Quaternion.re_mul, show (imUnit 1).imI = 0 from rfl,
    show (imUnit 0).imJ = 0 from rfl, show (imUnit 1).imK = 0 from rfl,
    show (imUnit 0).imK = 0 from rfl, re_imUnit]

/-! ### Loops -/

/-- A loop of period `2π`, continuously differentiable, in the complement of the Hopf link with
its arc. -/
structure IsHopfLoop (c : ℝ → ℍ[ℝ]) : Prop where
  /-- The loop is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 c
  /-- The loop has period `2π`. -/
  periodic : Function.Periodic c (2 * π)
  /-- The loop stays in the complement. -/
  mem : ∀ τ, c τ ∈ greatHopf.complement

variable {c : ℝ → ℍ[ℝ]}

/-- Both pairs of coordinates of a loop lie in the domain. -/
theorem IsHopfLoop.coord_mem (hc : IsHopfLoop c) (τ : ℝ) :
    coordPair (c τ) ∈ twoCone ∧ coordPairSwap (c τ) ∈ twoCone :=
  ⟨(mem_complement_greatHopf_iff.1 (hc.mem τ)).2,
    coordPairSwap_mem_twoCone (mem_complement_greatHopf_iff.1 (hc.mem τ)).2⟩

/-- On the velocity of a differentiable curve on the sphere an abelian piece takes the value of
the 1-form on the velocity. -/
theorem alongCurve_twistForm (T : ℍ[ℝ] →L[ℝ] ℂ × ℂ) (u : ℍ[ℝ]) {τ : ℝ} {c' : ℍ[ℝ]}
    (hd : HasDerivAt c c' τ) (hn : ∀ t, ‖c t‖ = 1) :
    alongCurve (twistForm T u) c τ = (π / 2 * potentialForm (T (c τ)) (T c')) • u := by
  have hre : (star (c τ) * c').re = 0 := by
    have h1 := hd.norm_sq
    have h2 : HasDerivAt (fun t => ‖c t‖ ^ 2) 0 τ := by
      simpa [hn] using hasDerivAt_const τ (1 : ℝ)
    have h3 := h1.unique h2
    rw [inner_eq_components] at h3
    simp [Quaternion.re_mul]
    linarith
  have hw : (star (c τ) * c').imI • (c τ * imUnit 0) + (star (c τ) * c').imJ • (c τ * imUnit 1) +
      (star (c τ) * c').imK • (c τ * imUnit 2) = c' := by
    have hsum : (star (c τ) * c').imI • imUnit 0 + (star (c τ) * c').imJ • imUnit 1 +
        (star (c τ) * c').imK • imUnit 2 = star (c τ) * c' := by
      ext
      · simpa [re_imUnit] using hre.symm
      all_goals simp [show (imUnit 0).imI = 1 from rfl, show (imUnit 0).imJ = 0 from rfl,
        show (imUnit 0).imK = 0 from rfl, show (imUnit 1).imI = 0 from rfl,
        show (imUnit 1).imJ = 1 from rfl, show (imUnit 1).imK = 0 from rfl,
        show (imUnit 2).imI = 0 from rfl, show (imUnit 2).imJ = 0 from rfl,
        show (imUnit 2).imK = 1 from rfl]
    rw [← mul_smul_comm, ← mul_smul_comm, ← mul_smul_comm, ← mul_add, ← mul_add, hsum, ← mul_assoc,
      mul_star_of_norm_eq_one (hn τ), one_mul]
  simp only [alongCurve, hd.deriv, twistForm, smul_smul, ← add_smul]
  congr 1
  conv_rhs => rw [← hw]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- On the velocity of a loop the model takes the values of the two 1-forms on the velocity. -/
theorem IsHopfLoop.alongCurve_hopfModel (hc : IsHopfLoop c) (τ : ℝ) :
    alongCurve hopfModel c τ =
      (π / 2 * potentialForm (coordPair (c τ)) (coordPair (deriv c τ))) • imUnit 1 +
        (π / 2 * potentialForm (coordPairSwap (c τ)) (coordPairSwap (deriv c τ))) • imUnit 0 := by
  have hd := ((hc.contDiff.differentiable (by simp)) τ).hasDerivAt
  have hn : ∀ t, ‖c t‖ = 1 := fun t => (hc.mem t).1
  rw [← alongCurve_twistForm coordPair (imUnit 1) hd hn,
    ← alongCurve_twistForm coordPairSwap (imUnit 0) hd hn]
  simp only [alongCurve, hopfModel, smul_add]
  abel

/-- The value of the model on the velocity of a loop is continuous and bounded. -/
theorem IsHopfLoop.alongCurve_bounded (hc : IsHopfLoop c) :
    Continuous (alongCurve hopfModel c) ∧ ∃ M, ∀ τ, ‖alongCurve hopfModel c τ‖ ≤ M := by
  have hd := hc.contDiff.continuous_deriv le_rfl
  have hone : ∀ T : ℍ[ℝ] →L[ℝ] ℂ × ℂ, (∀ τ, T (c τ) ∈ twoCone) →
      Continuous fun τ => potentialForm (T (c τ)) (T (deriv c τ)) := fun T hT =>
    (continuous_iff_continuousAt.2 fun τ => (contDiffAt_potentialForm (hT τ)).continuousAt.comp
      (f := fun t => T (c t)) (T.continuous.comp hc.contDiff.continuous).continuousAt).clm_apply
        (T.continuous.comp hd)
  have hcont : Continuous (alongCurve hopfModel c) := by
    rw [funext hc.alongCurve_hopfModel]
    exact ((continuous_const.mul (hone _ fun τ => (hc.coord_mem τ).1)).smul continuous_const).add
      ((continuous_const.mul (hone _ fun τ => (hc.coord_mem τ).2)).smul continuous_const)
  have hp : Function.Periodic (alongCurve hopfModel c) (2 * π) := fun τ => by
    have hpd : deriv c (τ + 2 * π) = deriv c τ := by
      conv_rhs => rw [show c = fun t => c (t + 2 * π) from (funext hc.periodic).symm]
      rw [deriv_comp_add_const]
    simp only [alongCurve, hpd, hc.periodic τ]
  obtain ⟨M, hM⟩ := (hp.compact_of_continuous (by positivity) hcont).exists_bound_of_continuousOn
    continuousOn_id
  exact ⟨hcont, M, fun τ => hM _ (Set.mem_range_self τ)⟩

/-- The lift of the potential along a loop: the integral of the 1-form. -/
def potentialLift (T : ℍ[ℝ] →L[ℝ] ℂ × ℂ) (c : ℝ → ℍ[ℝ]) (τ : ℝ) : ℝ :=
  potential (T (c 0)) + ∫ σ in (0 : ℝ)..τ, potentialForm (T (c σ)) (T (deriv c σ))

variable {T : ℍ[ℝ] →L[ℝ] ℂ × ℂ}

/-- The derivative of the lift is the value of the 1-form on the velocity. -/
theorem hasDerivAt_potentialLift (hc : IsHopfLoop c) (hT : ∀ τ, T (c τ) ∈ twoCone) (τ : ℝ) :
    HasDerivAt (potentialLift T c) (potentialForm (T (c τ)) (T (deriv c τ))) τ := by
  have h : Continuous fun t => potentialForm (T (c t)) (T (deriv c t)) :=
    (continuous_iff_continuousAt.2 fun τ => (contDiffAt_potentialForm (hT τ)).continuousAt.comp
      (f := fun t => T (c t)) (T.continuous.comp hc.contDiff.continuous).continuousAt).clm_apply
        (T.continuous.comp (hc.contDiff.continuous_deriv le_rfl))
  exact (h.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_add _

/-- A real function that has derivative zero near a time is constant near it. -/
theorem eventually_eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {τ : ℝ} (h : ∀ᶠ t in 𝓝 τ, HasDerivAt f 0 t) : ∀ᶠ t in 𝓝 τ, f t = f τ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Metric.ball_mem_nhds τ hε] with t ht
  exact (convex_ball τ ε).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hball s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_of_isOpen isOpen_ball hs, (hball s hs).hasFDerivAt.fderiv]
      ext
      simp) ht (mem_ball_self hε)

/-- The lift differs from the potential by an integer. -/
theorem fract_potentialLift_sub (hc : IsHopfLoop c) (hT : ∀ τ, T (c τ) ∈ twoCone) (τ : ℝ) :
    Int.fract (potentialLift T c τ - potential (T (c τ))) = 0 := by
  suffices h : IsLocallyConstant fun t => Int.fract (potentialLift T c t - potential (T (c t))) by
    rw [h.apply_eq_of_preconnectedSpace τ 0]
    simp [potentialLift]
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun t => ?_
  have hTc : ContinuousAt (fun s => T (c s)) t :=
    (T.continuous.comp hc.contDiff.continuous).continuousAt
  rcases potential_cases (hT t) with h | h
  · have h' := hTc.eventually h
    have hl := eventually_eq_of_hasDerivAt_zero (f := potentialLift T c) (τ := t) <| by
      filter_upwards [h'] with s hs
      simpa [hs.2] using hasDerivAt_potentialLift hc hT s
    filter_upwards [h', hl] with s hs hls
    rw [hls, Int.fract_eq_fract]
    rcases h.self_of_nhds.1 with e | e <;> rcases hs.1 with e' | e' <;>
      [use 0; use -1; use 1; use 0] <;> push_cast <;> rw [e, e'] <;> ring
  · have hl := eventually_eq_of_hasDerivAt_zero
      (f := fun s => potentialLift T c s - potential (T (c s))) (τ := t) <| by
      filter_upwards [hTc.eventually h] with s hs
      have h2 := hs.comp_hasDerivAt s (T.hasFDerivAt.comp_hasDerivAt s
        ((hc.contDiff.differentiable (by simp)) s).hasDerivAt)
      exact ((hasDerivAt_potentialLift hc hT s).sub h2).congr_deriv (sub_self _)
    filter_upwards [hl] with s hs using congrArg Int.fract hs

/-- The period of the lift over the loop is an integer. -/
theorem exists_period_eq (hc : IsHopfLoop c) (hT : ∀ τ, T (c τ) ∈ twoCone) :
    ∃ n : ℤ, potentialLift T c (2 * π) = potentialLift T c 0 + n := by
  obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 (fract_potentialLift_sub hc hT (2 * π))
  refine ⟨n, ?_⟩
  rw [hn, hc.periodic.eq]
  simp [potentialLift]

/-- Where the 1-form vanishes nearby the lift is an integer that is constant nearby. -/
theorem eventually_potentialLift (hc : IsHopfLoop c) (hT : ∀ τ, T (c τ) ∈ twoCone) {τ : ℝ}
    (h : OffBand (T (c τ))) :
    ∀ᶠ t in 𝓝 τ, potentialForm (T (c t)) = 0 ∧
      potentialLift T c t = potentialLift T c τ ∧ Int.fract (potentialLift T c t) = 0 := by
  have h' := (T.continuous.comp hc.contDiff.continuous).continuousAt.eventually
    (h.eventually (hT τ))
  have hl := eventually_eq_of_hasDerivAt_zero (f := potentialLift T c) (τ := τ) <| by
    filter_upwards [h'] with s hs
    simpa [show potentialForm (T (c s)) = 0 from hs.2] using hasDerivAt_potentialLift hc hT s
  filter_upwards [h', hl] with t ht htl
  obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.1 (fract_potentialLift_sub hc hT t)
  refine ⟨ht.2, htl, Int.fract_eq_zero_iff.2 ?_⟩
  rcases (show potential (T (c t)) = 0 ∨ potential (T (c t)) = 1 from ht.1) with e | e
  · exact ⟨k, by linarith⟩
  · exact ⟨k + 1, by push_cast; linarith⟩

/-- The product of the two powers for the lifts, in the order in which the last is constant. -/
def transportGuess (P Q : ℝ) : ℍ[ℝ] :=
  if Int.fract Q = 0 then quarterTurn (imUnit 1) P * quarterTurn (imUnit 0) Q
  else quarterTurn (imUnit 0) Q * quarterTurn (imUnit 1) P

/-- The product of the two powers is a unit quaternion. -/
theorem star_transportGuess_mul (P Q : ℝ) : star (transportGuess P Q) * transportGuess P Q = 1 := by
  unfold transportGuess
  split_ifs <;> rw [star_mul, mul_assoc, ← mul_assoc (star _) _ (quarterTurn _ _),
    star_quarterTurn_mul, one_mul, star_quarterTurn_mul]

/-- Two solutions of `u' = -β u` near a time, the first with `β` imaginary, have a quotient that
is constant there. -/
theorem eventually_star_mul_eq {β w v : ℝ → ℍ[ℝ]} {τ : ℝ}
    (h : ∀ᶠ t in 𝓝 τ, (β t).re = 0 ∧ HasDerivAt w (-(β t) * w t) t ∧
      HasDerivAt v (-(β t) * v t) t) :
    ∀ᶠ t in 𝓝 τ, star (w t) * v t = star (w τ) * v τ := by
  refine eventually_eq_of_hasDerivAt_zero ?_
  filter_upwards [h] with t ⟨hre, hw, hv⟩
  refine ((hasDerivAt_star hw).mul hv).congr_deriv ?_
  rw [star_mul, star_neg, Quaternion.star_eq_neg.2 hre, neg_neg, mul_assoc, neg_mul, mul_neg,
    add_neg_cancel]

/-- The parallel transport of the model along a loop is the product of the two powers up to sign,
and the real part of the holonomy is `± cos (π n / 2) cos (π m / 2)` for the periods `n`, `m`. -/
theorem exists_re_holonomyAround (hc : IsHopfLoop c) {n m : ℤ}
    (hn : potentialLift coordPair c (2 * π) = potentialLift coordPair c 0 + n)
    (hm : potentialLift coordPairSwap c (2 * π) = potentialLift coordPairSwap c 0 + m) :
    (holonomyAround hopfModel c).re = Real.cos (π / 2 * n) * Real.cos (π / 2 * m) ∨
      (holonomyAround hopfModel c).re = -(Real.cos (π / 2 * n) * Real.cos (π / 2 * m)) := by
  obtain ⟨hcont, M, hM⟩ := hc.alongCurve_bounded
  have hT1 := fun τ => (hc.coord_mem τ).1
  have hT2 := fun τ => (hc.coord_mem τ).2
  set P := potentialLift coordPair c with hP
  set Q := potentialLift coordPairSwap c with hQ
  set β := alongCurve hopfModel c with hβ
  have hγ : Continuous (Function.uncurry fun t (_ : Unit) => β t) :=
    hcont.comp continuous_fst
  let u : ℝ → ℍ[ℝ] := fun t => seriesTransport (fun t (_ : Unit) => β t) 1 t ()
  have hu0 : u 0 = 1 := seriesTransport_zero _ _
  have hud : ∀ t, HasDerivAt u (-(β t) * u t) t := fun t => by
    have h := hasDerivAt_seriesTransport hγ (y := ()) hM 1 t
    rwa [one_smul] at h
  have hhol : holonomyAround hopfModel c = u (2 * π) :=
    holonomyAround_eq_of_solution (fun t _ => hM t) hu0 hud
  let W : ℝ → ℍ[ℝ] := fun t => transportGuess (P t) (Q t)
  let v : ℝ → ℍ[ℝ] := fun t => u t * W 0
  have hvd : ∀ t, HasDerivAt v (-(β t) * v t) t := fun t => by
    have h := (hud t).mul_const (W 0)
    rwa [mul_assoc] at h
  let S : ℝ → Prop := fun t => star (W t) * v t = 1 ∨ star (W t) * v t = -1
  have hre : ∀ t, (β t).re = 0 := fun t => by
    rw [hβ, hc.alongCurve_hopfModel]
    simp [re_imUnit]
  have hS : IsLocallyConstant S := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun τ => ?_
    rcases offBand_or_offBand_swap (hT1 τ) with h | h
    · have he := eventually_potentialLift hc hT1 (T := coordPair) h
      let w : ℝ → ℍ[ℝ] := fun t => quarterTurn (imUnit 0) (Q t) * quarterTurn (imUnit 1) (P τ)
      have hconst := eventually_star_mul_eq (β := β) (w := w) (v := v) (τ := τ) <| by
        filter_upwards [he] with t ⟨h0, _, _⟩
        refine ⟨hre t, ?_, hvd t⟩
        refine ((hasDerivAt_quarterTurn 0 (hasDerivAt_potentialLift hc hT2 t)).mul_const
          (quarterTurn (imUnit 1) (P τ))).congr_deriv ?_
        rw [hβ, hc.alongCurve_hopfModel, h0]
        simp [w, hQ, mul_assoc]
      have hsign : ∀ᶠ t in 𝓝 τ, W t = w t ∨ W t = -(w t) := by
        filter_upwards [he] with t ⟨_, h1, h2⟩
        show transportGuess (P t) (Q t) = _ ∨ transportGuess (P t) (Q t) = _
        unfold transportGuess
        rw [show potentialLift coordPair c t = P τ from h1] at h2
        simp only [w, show P t = P τ from h1]
        split_ifs with hq
        · exact quarterTurn_int_comm h2 hq
        · exact Or.inl rfl
      filter_upwards [hsign, hconst] with t ht htc
      simp only [S, eq_iff_iff]
      rcases ht with e | e <;> rcases hsign.self_of_nhds with e' | e' <;>
        simp only [e, e', star_neg, neg_mul, htc, neg_eq_iff_eq_neg, neg_neg] <;> tauto
    · have he := eventually_potentialLift hc hT2 (T := coordPairSwap) h
      let w : ℝ → ℍ[ℝ] := fun t => quarterTurn (imUnit 1) (P t) * quarterTurn (imUnit 0) (Q τ)
      have hconst := eventually_star_mul_eq (β := β) (w := w) (v := v) (τ := τ) <| by
        filter_upwards [he] with t ⟨h0, _, _⟩
        refine ⟨hre t, ?_, hvd t⟩
        refine ((hasDerivAt_quarterTurn 1 (hasDerivAt_potentialLift hc hT1 t)).mul_const
          (quarterTurn (imUnit 0) (Q τ))).congr_deriv ?_
        rw [hβ, hc.alongCurve_hopfModel, h0]
        simp [w, hP, mul_assoc]
      have hsign : ∀ᶠ t in 𝓝 τ, W t = w t := by
        filter_upwards [he] with t ⟨_, h1, h2⟩
        show transportGuess (P t) (Q t) = _
        rw [transportGuess, if_pos (show Int.fract (Q t) = 0 from h2), show Q t = Q τ from h1]
      filter_upwards [hsign, hconst] with t ht htc
      simp only [S, ht, hsign.self_of_nhds, htc]
  have hS0 : S 0 := Or.inl (by
    show star (W 0) * (u 0 * W 0) = 1
    rw [hu0, one_mul, star_transportGuess_mul])
  have hS2 : S (2 * π) := (hS.apply_eq_of_preconnectedSpace 0 (2 * π)) ▸ hS0
  have hWW : ∀ t, W t * star (W t) = 1 := fun t =>
    mul_eq_one_symm (star_transportGuess_mul _ _)
  have hu : u (2 * π) = W (2 * π) * star (W 0) ∨ u (2 * π) = -(W (2 * π) * star (W 0)) := by
    have e : u (2 * π) = W (2 * π) * (star (W (2 * π)) * v (2 * π)) * star (W 0) := by
      rw [← mul_assoc, hWW, one_mul, mul_assoc, hWW, mul_one]
    rcases hS2 with h | h
    · exact Or.inl (by rw [e, h, mul_one])
    · exact Or.inr (by rw [e, h, mul_neg_one, neg_mul])
  have hkey : (W (2 * π) * star (W 0)).re = Real.cos (π / 2 * n) * Real.cos (π / 2 * m) := by
    show (transportGuess (P (2 * π)) (Q (2 * π)) * star (transportGuess (P 0) (Q 0))).re = _
    unfold transportGuess
    rw [hn, hm, Int.fract_add_intCast]
    split_ifs with h
    · rw [star_mul, star_quarterTurn, star_quarterTurn, mul_assoc,
        ← mul_assoc (quarterTurn (imUnit 0) _) _ (quarterTurn (imUnit 1) _), quarterTurn_mul,
        re_mul_comm, mul_assoc, quarterTurn_mul, re_mul_comm]
      simpa using re_quarterTurn_mul (n : ℝ) (m : ℝ)
    · rw [star_mul, star_quarterTurn, star_quarterTurn, mul_assoc,
        ← mul_assoc (quarterTurn (imUnit 1) _) _ (quarterTurn (imUnit 0) _), quarterTurn_mul,
        re_mul_comm, mul_assoc, quarterTurn_mul]
      simpa using re_quarterTurn_mul (n : ℝ) (m : ℝ)
  rw [hhol]
  rcases hu with e | e
  · exact Or.inl (by rw [e, hkey])
  · exact Or.inr (by rw [e, Quaternion.re_neg, hkey])

/-- The real part of the holonomy around a loop is `0`, `1` or `-1`. -/
theorem re_holonomyAround_mem (hc : IsHopfLoop c) :
    (holonomyAround hopfModel c).re ∈ ({0, 1, -1} : Set ℝ) := by
  obtain ⟨n, hn⟩ := exists_period_eq hc fun τ => (hc.coord_mem τ).1
  obtain ⟨m, hm⟩ := exists_period_eq hc fun τ => (hc.coord_mem τ).2
  have key : ∀ k : ℤ, Real.cos (π / 2 * k) ∈ ({0, 1, -1} : Set ℝ) := fun k => by
    have h := Real.sin_int_mul_pi k
    rw [show (k : ℝ) * π = 2 * (π / 2 * k) by ring, Real.sin_two_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · have h1 : Real.cos (π / 2 * k) ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (π / 2 * k)
        have h0 : Real.sin (π / 2 * k) = 0 := by linarith
        rw [h0] at this
        linarith
      exact Or.inr (sq_eq_one_iff.1 h1)
    · exact Or.inl h
  rcases exists_re_holonomyAround hc hn hm with e | e <;> rw [e] <;>
    rcases key n with h1 | h1 | h1 <;> rcases key m with h2 | h2 | h2 <;>
    norm_num [Set.mem_singleton_iff] at h1 h2 ⊢ <;> norm_num [h1, h2]

/-- If one of the periods is `1` or `-1` the holonomy has real part zero. -/
theorem re_holonomyAround_eq_zero (hc : IsHopfLoop c) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h : potentialLift coordPair c (2 * π) = potentialLift coordPair c 0 + σ ∨
      potentialLift coordPairSwap c (2 * π) = potentialLift coordPairSwap c 0 + σ) :
    (holonomyAround hopfModel c).re = 0 := by
  obtain ⟨n, hn⟩ := exists_period_eq hc fun τ => (hc.coord_mem τ).1
  obtain ⟨m, hm⟩ := exists_period_eq hc fun τ => (hc.coord_mem τ).2
  have hz : Real.cos (π / 2 * (σ : ℝ)) = 0 := by
    rcases hσ with rfl | rfl <;> simp
  rcases h with h | h
  · rcases exists_re_holonomyAround hc h hm with e | e <;> simp [e, hz]
  · rcases exists_re_holonomyAround hc hn h with e | e <;> simp [e, hz]

/-- The period of the lift is the winding number of the second coordinate, here for a coordinate
that stays nearer to `a exp (σ i τ)` than the distance `|a|` of that circle from `0`. -/
theorem potentialLift_period_of_winding (hc : IsHopfLoop c) (hT : ∀ τ, T (c τ) ∈ twoCone) {a : ℂ}
    {σ : ℤ} (h : ∀ τ : ℝ, ‖(T (c τ)).2 - a * Complex.exp (((σ * τ : ℝ) : ℂ) * Complex.I)‖ < ‖a‖) :
    potentialLift T c (2 * π) = potentialLift T c 0 + σ := by
  have ha : a ≠ 0 := fun e => by
    have := h 0
    rw [e, norm_zero] at this
    exact (norm_nonneg _).not_gt this
  set E : ℝ → ℂ := fun τ => a * Complex.exp (((σ * τ : ℝ) : ℂ) * Complex.I) with hE
  have hE0 : ∀ τ, E τ ≠ 0 := fun τ => mul_ne_zero ha (Complex.exp_ne_zero _)
  have hEn : ∀ τ, ‖E τ‖ = ‖a‖ := fun τ => by
    simp only [hE, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  set q : ℝ → ℂ := fun τ => (T (c τ)).2 / E τ with hq
  have hslit : ∀ τ, q τ ∈ Complex.slitPlane := fun τ => by
    refine Or.inl ?_
    have h1 : ‖q τ - 1‖ < 1 := by
      rw [hq, div_sub_one (hE0 τ), norm_div, hEn, div_lt_one (norm_pos_iff.2 ha)]
      exact h τ
    have h2 := (Complex.abs_re_le_norm (q τ - 1)).trans_lt h1
    rw [abs_lt, Complex.sub_re, Complex.one_re] at h2
    linarith
  have hTc : Continuous fun τ => T (c τ) := T.continuous.comp hc.contDiff.continuous
  have hqc : Continuous q := (continuous_snd.comp hTc).div
    (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))) hE0
  have hLc : Continuous (potentialLift T c) :=
    continuous_iff_continuousAt.2 fun τ => (hasDerivAt_potentialLift hc hT τ).continuousAt
  set Λ : ℝ → ℝ := fun τ => a.arg + σ * τ + (q τ).arg with hΛ
  set D : ℝ → ℝ := fun τ => Λ τ / (2 * π) - potentialLift T c τ -
    ((T (c τ)).2.arg / (2 * π) - potential (T (c τ))) with hD
  have hDc : Continuous D := ((((continuous_const.add (continuous_const.mul continuous_id)).add
    (Complex.continuousOn_arg.comp_continuous hqc hslit)).div_const _).sub hLc).sub
    (continuous_iff_continuousAt.2 fun τ =>
      ContinuousAt.comp (f := fun t => T (c t)) (continuousAt_arg_div_sub_potential (hT τ))
        hTc.continuousAt)
  have hDZ : ∀ τ, D τ ∈ Set.range (Int.cast : ℤ → ℝ) := fun τ => by
    obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.1 (fract_potentialLift_sub hc hT τ)
    have hang : ((Λ τ : ℝ) : Real.Angle) = ((T (c τ)).2.arg : Real.Angle) := by
      have e : (T (c τ)).2 = E τ * q τ := (mul_div_cancel₀ _ (hE0 τ)).symm
      rw [e, Complex.arg_mul_coe_angle (hE0 τ) (Complex.slitPlane_ne_zero (hslit τ)), hE,
        Complex.arg_mul_coe_angle ha (Complex.exp_ne_zero _), Complex.arg_exp, Complex.mul_I_im,
        Complex.ofReal_re, Real.Angle.coe_toIocMod, hΛ, Real.Angle.coe_add, Real.Angle.coe_add]
    obtain ⟨l, hl⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    refine ⟨l - k, ?_⟩
    push_cast
    simp only [hD]
    rw [hk]
    field_simp
    linarith
  have hconst : D (2 * π) = D 0 :=
    isPreconnected_univ.constant_of_mapsTo
      Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range hDc.continuousOn
      (fun τ _ => hDZ τ) trivial trivial
  have hqper : q (2 * π) = q 0 := by
    simp only [hq, hE, hc.periodic.eq]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨σ, by push_cast; ring⟩
  simp only [hD, hΛ, hqper, hc.periodic.eq] at hconst
  field_simp at hconst
  have hpi : (2 * π) ≠ 0 := by positivity
  refine mul_left_cancel₀ hpi ?_
  linarith

end SingularInstanton
