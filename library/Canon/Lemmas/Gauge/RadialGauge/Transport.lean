/-
The radial gauge of a connection form on a ball.
-/
import Canon.Lemmas.Analysis.LineTransport
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.Gauge.RadialGauge.Bootstrap
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The radial gauge on a ball

A smooth connection form `A` on a ball about the origin with values in a finite-dimensional
algebra has a transport `u` along the radii, smooth on the ball, with `u 0 = 1` and
`du x x = -(A x x) u x`; it is unitary when the values of `A` are skew-adjoint, and then
`u⋆ A u + u⋆ du` vanishes on the radial vector.  A form that vanishes on the radial vector is the
radial integral of its curvature.

## Main results

* `Gauge.RadialGauge.exists_transport`: the transport.
* `Gauge.RadialGauge.exists_unitary_radial`: the radial gauge.
* `Gauge.RadialGauge.eq_radialIntegral_of_radial`: the form from its curvature.
-/

open Set Metric Filter Topology Module
open scoped ContDiff

noncomputable section

universe u

namespace Gauge.RadialGauge

variable {E 𝔸 : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]

omit [FiniteDimensional ℝ E] in
/-- A multiple by a number of the unit interval of a point of a ball about the origin. -/
theorem smul_mem_ball {R t : ℝ} {x : E} (hx : x ∈ ball (0 : E) R) (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x ∈ ball (0 : E) R := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.1 hx)

/-- **Transport along the radii.**  It comes with its values on each radius as the solution of
the equation of transport there. -/
theorem exists_transport {R : ℝ} {A : E → E →L[ℝ] 𝔸} (hA : ContDiffOn ℝ ∞ A (ball 0 R)) :
    ∃ u : E → 𝔸, ContDiffOn ℝ ∞ u (ball 0 R) ∧
      (∀ x ∈ ball (0 : E) R, ∃ G : ℝ → 𝔸, G 0 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, u (s • x) = G s ∧
        HasDerivAt G (-(A (s • x) x) * G s) s) := by
  have hcomplete : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  set O : Set (E × 𝔸) := ball 0 R ×ˢ univ with hO
  have hOo : IsOpen O := isOpen_ball.prod isOpen_univ
  set L : E × 𝔸 → E →L[ℝ] E × 𝔸 := fun q => (ContinuousLinearMap.id ℝ E).prod
    (-(((ContinuousLinearMap.mul ℝ 𝔸).flip q.2).comp (A q.1))) with hL
  have hLs : ContDiffOn ℝ ∞ L O := contDiffOn_clm_apply.2 fun v => by
    have h1 : ContDiffOn ℝ ∞ (fun q : E × 𝔸 => A q.1 v) O :=
      (hA.comp contDiff_fst.contDiffOn fun q hq => hq.1).clm_apply contDiffOn_const
    exact contDiffOn_const.prodMk (h1.mul contDiff_snd.contDiffOn).neg
  have hcurve : ∀ x ∈ ball (0 : E) R, ∃ G : ℝ → 𝔸, G 0 = 1 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt G (-(A (s • x) x) * G s) s) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, LineTransport.IsCurve O L (s • x) fun t => (t • s • x, G (t * s)) := by
    intro x hx
    have hω : Continuous fun t : ℝ => -(A ((projIcc 0 1 zero_le_one t : ℝ) • x) x) :=
      ((hA.continuousOn.comp_continuous
        (((continuous_subtype_val.comp continuous_projIcc)).smul continuous_const)
        fun t => smul_mem_ball hx (projIcc 0 1 zero_le_one t).2).clm_apply continuous_const).neg
    obtain ⟨G, hG0, hG⟩ := LinearEquationLine.exists_solution hω
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt G (-(A (s • x) x) * G s) s := fun s hs => by
      simpa [projIcc_of_mem zero_le_one hs] using hG s
    refine ⟨G, hG0, hd, fun s hs t ht => ?_⟩
    have hts : t * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
    refine ⟨⟨by simpa [smul_smul] using smul_mem_ball hx hts, mem_univ _⟩, ?_⟩
    refine (((hasDerivAt_id t).smul_const (s • x)).prodMk
      ((hd _ hts).scomp t ((hasDerivAt_id t).mul_const s))).congr_deriv ?_
    simp [hL, smul_smul]
  refine ⟨fun x => (LineTransport.endPoint O L (0, 1) x).2, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨G, hG0, -, hc⟩ := hcurve x hx
    have h1 := hc 1 (right_mem_Icc.2 zero_le_one)
    simp only [one_smul, mul_one] at h1
    have h2 := LineTransport.contDiffAt_endPoint hOo hLs h1
    simp only [zero_smul, hG0] at h2
    exact ((h2.comp x (contDiffAt_const.prodMk contDiffAt_id)).snd).contDiffWithinAt
  · obtain ⟨G, hG0, hd, hc⟩ := hcurve x hx
    refine ⟨G, hG0, fun s hs => ⟨?_, hd s hs⟩⟩
    simp [LineTransport.endPoint_eq hOo hLs (hc s hs) (x := (0, 1)) (by simp [hG0])]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝔸] in
/-- The transport starts at the identity and is annihilated by the connection along the
radii. -/
theorem transport_spec {R : ℝ} {A : E → E →L[ℝ] 𝔸} {u : E → 𝔸}
    (hu : ContDiffOn ℝ ∞ u (ball 0 R))
    (hG : ∀ x ∈ ball (0 : E) R, ∃ G : ℝ → 𝔸, G 0 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, u (s • x) = G s ∧
      HasDerivAt G (-(A (s • x) x) * G s) s) {x : E} (hx : x ∈ ball (0 : E) R) :
    u 0 = 1 ∧ fderiv ℝ u x x = -(A x x) * u x := by
  obtain ⟨G, hG0, h⟩ := hG x hx
  have h0 := (h 0 (left_mem_Icc.2 zero_le_one)).1
  obtain ⟨h1, hd1⟩ := h 1 (right_mem_Icc.2 zero_le_one)
  simp only [zero_smul, one_smul] at h0 h1 hd1
  refine ⟨h0.trans hG0, ?_⟩
  have hux : HasFDerivAt u (fderiv ℝ u x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact ((hu.differentiableOn (by simp) x hx).differentiableAt
      (isOpen_ball.mem_nhds hx)).hasFDerivAt
  have hd : HasDerivWithinAt (fun s : ℝ => u (s • x)) (fderiv ℝ u x x) (Icc 0 1) 1 := by
    simpa [Function.comp_def] using
      (hux.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)).hasDerivWithinAt
        (s := Icc (0 : ℝ) 1)
  have hd' : HasDerivWithinAt (fun s : ℝ => u (s • x)) (-(A x x) * G 1) (Icc 0 1) 1 :=
    (hd1.hasDerivWithinAt).congr (fun s hs => (h s hs).1) (by rw [one_smul, h1])
  rw [(uniqueDiffOn_Icc (zero_lt_one' ℝ) 1 (right_mem_Icc.2 zero_le_one)).eq_deriv _ hd hd', h1]

variable [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

/-- **The radial gauge.**  A smooth skew-adjoint form on the ball has a smooth unitary `u` after
whose action it vanishes on the radial vector. -/
theorem exists_unitary_radial {R : ℝ} {A : E → E →L[ℝ] 𝔸} (hA : ContDiffOn ℝ ∞ A (ball 0 R))
    (hskew : ∀ x ∈ ball (0 : E) R, ∀ v, star (A x v) = -A x v) :
    ∃ u : E → 𝔸, ContDiffOn ℝ ∞ u (ball 0 R) ∧
      (∀ x ∈ ball (0 : E) R, u x ∈ unitary 𝔸) ∧
      ∀ x ∈ ball (0 : E) R, u 0 = 1 ∧ star (u x) * A x x * u x + star (u x) * fderiv ℝ u x x = 0 := by
  obtain ⟨u, hu, hG⟩ := exists_transport hA
  refine ⟨u, hu, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨G, hG0, h⟩ := hG x hx
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => star (G r) * G r) 0 (Icc 0 1) s := fun s hs => by
      refine (((h s hs).2.star).mul (h s hs).2).hasDerivWithinAt.congr_deriv ?_
      rw [star_mul, star_neg, hskew _ (smul_mem_ball hx hs)]
      noncomm_ring
    have hconst : star (G 1) * G 1 = star (G 0) * G 0 :=
      constant_of_derivWithin_zero (fun s hs => (hd s hs).differentiableWithinAt)
        (fun s hs => (hd s (Ico_subset_Icc_self hs)).derivWithin
          (uniqueDiffOn_Icc (zero_lt_one' ℝ) s (Ico_subset_Icc_self hs)))
        1 (right_mem_Icc.2 zero_le_one)
    obtain ⟨h1, -⟩ := h 1 (right_mem_Icc.2 zero_le_one)
    rw [one_smul] at h1
    rw [hG0, star_one, one_mul, ← h1] at hconst
    refine Unitary.mem_iff.2 ⟨hconst, ?_⟩
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective (f := LinearMap.mulLeft ℝ (u x))
      (fun p q hpq => by simpa [← mul_assoc, hconst] using congrArg (star (u x) * ·) hpq) 1
    simp only [LinearMap.mulLeft_apply] at hy
    have : star (u x) = y := by rw [← mul_one (star (u x)), ← hy, ← mul_assoc, hconst, one_mul]
    rwa [this]
  · obtain ⟨h0, hd⟩ := transport_spec hu hG hx
    refine ⟨h0, ?_⟩
    rw [hd]
    noncomm_ring

section Curvature

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {κ : Type*} [Fintype κ] (b : Basis κ ℝ E)

/-- **A form in a radial gauge is the radial integral of its curvature.**  The bracket in the
curvature may be any bilinear map. -/
theorem eq_radialIntegral_of_radial {R : ℝ} {a : κ → E → V} (γ : V →L[ℝ] V →L[ℝ] V)
    (ha : ∀ e, ContDiffOn ℝ ∞ (a e) (ball 0 R))
    (hrad : ∀ x ∈ ball (0 : E) R, ∑ p, coordL b p x • a p x = 0) {F : κ → κ → E → V}
    (hFc : ∀ p e, ContinuousOn (F p e) (ball 0 R))
    (hF : ∀ p e, ∀ x ∈ ball (0 : E) R,
      F p e x = fderiv ℝ (a e) x (b p) - fderiv ℝ (a p) x (b e) + γ (a p x) (a e x))
    (e : κ) {x : E} (hx : x ∈ ball (0 : E) R) :
    a e x = radialIntegral b (fun p => F p e) x := by
  classical
  have hda : ∀ p, ∀ y ∈ ball (0 : E) R, HasFDerivAt (a p) (fderiv ℝ (a p) y) y := fun p y hy =>
    (((ha p).differentiableOn (by simp) y hy).differentiableAt
      (isOpen_ball.mem_nhds hy)).hasFDerivAt
  have key : ∀ y ∈ ball (0 : E) R,
      fderiv ℝ (a e) y y + a e y = ∑ p, coordL b p y • F p e y := by
    intro y hy
    have h0 : HasFDerivAt (fun z => ∑ p, coordL b p z • a p z) (0 : E →L[ℝ] V) y :=
      (hasFDerivAt_const (0 : V) y).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds hy) hrad)
    have h1 := h0.unique (HasFDerivAt.fun_sum fun p _ =>
      ((coordL b p).hasFDerivAt (x := y)).smul (hda p y hy))
    have h2 : ∑ p, coordL b p y • fderiv ℝ (a p) y (b e) = -a e y := by
      have h := congrArg (fun T : E →L[ℝ] V => T (b e)) h1
      simp only [zero_apply, sum_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, Finset.sum_add_distrib] at h
      have hs : ∑ p, coordL b p (b e) • a p y = a e y := by
        simp [coordL, Finsupp.single_apply, ite_smul]
      rw [hs] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    have h3 : fderiv ℝ (a e) y y = ∑ p, coordL b p y • fderiv ℝ (a e) y (b p) := by
      conv_lhs => rw [show y = ∑ p, coordL b p y • b p from (b.sum_repr y).symm, map_sum]
      simp [coordL]
    have h4 : ∑ p, coordL b p y • γ (a p y) (a e y) = 0 := by
      have := congrArg (fun z => γ z (a e y)) (hrad y hy)
      simpa [map_sum] using this
    simp only [hF _ e y hy, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      h2, h4, ← h3]
    abel
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t • a e (t • x))
      (t • ∑ p, coordL b p x • F p e (t • x)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hy := smul_mem_ball hx ht
    refine ((hasDerivAt_id t).smul
      ((hda e _ hy).comp_hasDerivAt t ((hasDerivAt_id t).smul_const x))).congr_deriv ?_
    have := key _ hy
    simp only [map_smul, smul_assoc, ← Finset.smul_sum] at this
    simpa using this
  have hc : ContinuousOn (fun t : ℝ => t • ∑ p, coordL b p x • F p e (t • x)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_id.smul (continuousOn_finsetSum _ fun p _ => continuousOn_const.smul
      ((hFc p e).comp (continuousOn_id.smul continuousOn_const) fun t ht => smul_mem_ball hx ht))
  rw [radialIntegral, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

end Curvature

end Gauge.RadialGauge
