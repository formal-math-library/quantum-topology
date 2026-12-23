/-
Immersed discs spanned by a closed curve in Euclidean 3-space, and their intersection numbers.
-/
import Canon.Knot.PairLinkingNumber
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.FurtherNotions.LinkingNumber.DiscCoordinates
import Canon.Lemmas.FurtherNotions.LinkingNumber.Sweep

/-!
# The linking number is the intersection number of a spanning disc

The classical definition of the linking number of two disjoint oriented closed curves `A` and `B` in
`ℝ³` chooses an immersed oriented disc spanned by `A` that meets `B` transversally in finitely many
points, and counts these points with signs. The library defines `Knot.lk A B` by the integral of
Gauss. This file writes down the classical definition and proves that it gives `Knot.lk A B`,
whatever the disc.

## Main definitions

* `FurtherNotions.LinkingNumber.SpanningDisc A`: the immersed oriented discs with boundary `A`.
* `FurtherNotions.LinkingNumber.SpanningDisc.intersectionNumber D B`: the number of the points where
  the disc `D` meets the curve `B`, counted with signs.

## Main results

* `FurtherNotions.LinkingNumber.SpanningDisc.intersectionNumber_eq_lk`: the intersection number of a
  transverse spanning disc is `Knot.lk`.
* `FurtherNotions.LinkingNumber.SpanningDisc.intersectionNumber_eq`: it does not depend on the disc.
* `FurtherNotions.LinkingNumber.SpanningDisc.intersectionNumber_symm`: it does not change when the two
  curves are exchanged.
* `FurtherNotions.LinkingNumber.SpanningDisc.frameDet_pos_iff`: every positive frame of the disc and
  every tangent vector of the curve, in its direction, give the same sign of a crossing.
-/

open Complex Metric Set Knot
open scoped ContDiff

noncomputable section

namespace FurtherNotions.LinkingNumber

variable {A B : ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### Curves -/

/-- A closed curve can be moved along straight lines to another one without a change of its Gauss
linking integral with `B`, if each of its points is closer to its target than to `B`. -/
theorem linkingIntegral_eq_of_norm_sub_lt {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 2 γ) (hδ : ContDiff ℝ 2 δ) (hB : ContDiff ℝ 2 B)
    (hpγ : Function.Periodic γ (2 * Real.pi)) (hpδ : Function.Periodic δ (2 * Real.pi))
    (hpB : Function.Periodic B (2 * Real.pi)) (h : ∀ s t, ‖γ s - δ s‖ < ‖γ s - B t‖) :
    linkingIntegral γ B = linkingIntegral δ B := by
  have key := linkingIntegral_eq_of_disjoint_on_uIcc
    (g₁ := fun v s => (1 - v) • γ s + v • δ s) (g₂ := fun _ => B) (u := 0) (u' := 1)
    (((contDiff_const.sub contDiff_fst).smul (hγ.comp contDiff_snd)).add
      (contDiff_fst.smul (hδ.comp contDiff_snd)))
    (hB.comp contDiff_snd) (fun v s => by simp only [hpγ s, hpδ s]) (fun _ t => hpB t)
    (fun v hv s t hst => by
      rw [uIcc_of_le zero_le_one] at hv
      have e : γ s - B t = v • (γ s - δ s) := by
        rw [← hst]
        module
      have h1 := h s t
      rw [e, norm_smul, Real.norm_of_nonneg hv.1] at h1
      nlinarith [norm_nonneg (γ s - δ s), hv.2])
  simpa using key

/-- Two disjoint closed curves have a positive distance. -/
theorem exists_pos_le_norm_sub (hA : Continuous A) (hB : Continuous B)
    (hpA : Function.Periodic A (2 * Real.pi)) (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ s t, A s ≠ B t) : ∃ δ > 0, ∀ s t, δ ≤ ‖A s - B t‖ := by
  have hc : Continuous fun p : ℝ × ℝ => ‖A p.1 - B p.2‖ := by fun_prop
  obtain ⟨p, -, hp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (s := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))
    ⟨(0, 0), ⟨le_rfl, Real.two_pi_pos.le⟩, le_rfl, Real.two_pi_pos.le⟩ hc.continuousOn
  refine ⟨‖A p.1 - B p.2‖, norm_pos_iff.2 (sub_ne_zero.2 (hne _ _)), fun s t => ?_⟩
  obtain ⟨s', hs', hs⟩ := hpA.exists_mem_Ico₀ Real.two_pi_pos s
  obtain ⟨t', ht', ht⟩ := hpB.exists_mem_Ico₀ Real.two_pi_pos t
  rw [hs, ht]
  exact hp (a := (s', t')) ⟨Ico_subset_Icc_self hs', Ico_subset_Icc_self ht'⟩

/-- A finite set of angles misses some angle, up to periods. -/
theorem exists_forall_ne_add_int_mul (F : Set ℝ) (hF : F.Finite) :
    ∃ x₀ : ℝ, ∀ s ∈ F, ∀ m : ℤ, s ≠ x₀ + m * (2 * Real.pi) := by
  have hc : (⋃ m : ℤ, (fun s => s - m * (2 * Real.pi)) '' F).Countable :=
    countable_iUnion fun m => (hF.image _).countable
  obtain ⟨x₀, hx₀⟩ := (hc.dense_compl ℝ).nonempty
  refine ⟨x₀, fun s hs m h => hx₀ (mem_iUnion.2 ⟨m, s, hs, ?_⟩)⟩
  rw [h]
  ring

/-- The linking number of two disjoint continuously differentiable curves is symmetric. -/
theorem lk_symm (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B) (hne : ∀ s t, A s ≠ B t) :
    lk A B = lk B A := by
  rw [lk, lk, integral_det_eq_linkingIntegral, integral_det_eq_linkingIntegral,
    linkingIntegral_symm hA hB hne]

/-! ### Spanning discs -/

/-- An immersed oriented disc in `ℝ³` with boundary the oriented closed curve `A`: a smooth
immersion of the closed unit disc of the complex plane, with the usual orientation of the plane,
whose boundary circle, run through counterclockwise, is the curve `A` up to a change of parameter
that preserves the orientation. An outward vector at a boundary point, followed by the velocity of
`A`, is then a positive frame of the disc. -/
structure SpanningDisc (A : ℝ → EuclideanSpace ℝ (Fin 3)) where
  /-- The map of the disc; only its values on the closed unit disc matter. -/
  toFun : ℂ → EuclideanSpace ℝ (Fin 3)
  /-- The map is smooth up to the boundary. -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (closedBall 0 1)
  /-- The map is an immersion. -/
  injective_fderivWithin : ∀ z ∈ closedBall (0 : ℂ) 1,
    Function.Injective (fderivWithin ℝ toFun (closedBall 0 1) z)
  /-- The angle of the boundary point that is the point of `A` with a given parameter. -/
  angle : ℝ → ℝ
  /-- The change of parameter is smooth. -/
  contDiff_angle : ContDiff ℝ ∞ angle
  /-- The change of parameter preserves the orientation. -/
  deriv_angle_pos : ∀ s, 0 < deriv angle s
  /-- The boundary circle is run through once. -/
  angle_add_two_pi : ∀ s, angle (s + 2 * Real.pi) = angle s + 2 * Real.pi
  /-- The boundary is the curve `A`. -/
  apply_exp_angle : ∀ s, toFun (exp (angle s * I)) = A s

namespace SpanningDisc

instance : CoeFun (SpanningDisc A) fun _ => ℂ → EuclideanSpace ℝ (Fin 3) := ⟨toFun⟩

variable (D : SpanningDisc A)

/-- The differential of the disc, at the boundary too. -/
def differential (z : ℂ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fderivWithin ℝ D (closedBall 0 1) z

/-- The points where the disc meets the closed curve `B`: the pairs of a point of the disc and a
parameter of `B` in `[0, 2π)` that have the same image. -/
def crossings (B : ℝ → EuclideanSpace ℝ (Fin 3)) : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ p.2 ∈ Ico 0 (2 * Real.pi) ∧ D p.1 = B p.2}

/-- The determinant of a positive frame of the disc followed by the velocity of `B`. -/
def frameDet (B : ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℂ × ℝ) : ℝ :=
  tripleProduct (D.differential p.1 1) (D.differential p.1 I) (deriv B p.2)

/-- The disc meets `B` in finitely many points, and transversally at each of them. -/
def IsTransverse (B : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (D.crossings B).Finite ∧ ∀ p ∈ D.crossings B, D.frameDet B p ≠ 0

/-- The sign of a crossing: `1` if a positive frame of the disc followed by the velocity of `B` is
a positive frame of `ℝ³`, and `-1` otherwise. -/
def sign (B : ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℂ × ℝ) : ℤ :=
  if 0 < D.frameDet B p then 1 else -1

/-- The number of the points where the disc meets `B`, counted with signs. -/
def intersectionNumber (B : ℝ → EuclideanSpace ℝ (Fin 3)) : ℤ :=
  ∑ᶠ p ∈ D.crossings B, D.sign B p

variable {D}

/-- The triple product of two tangent vectors of the disc and a third vector. -/
theorem tripleProduct_differential (z v w : ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    tripleProduct (D.differential z v) (D.differential z w) x = (v.re * w.im - v.im * w.re) *
      tripleProduct (D.differential z 1) (D.differential z I) x := by
  have h : ∀ y : ℂ, D.differential z y = y.re • D.differential z 1 + y.im • D.differential z I := by
    intro y
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h v, h w]
  simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

/-- The sign of a crossing can be read off any positive frame `v`, `w` of the disc and any tangent
vector of `B` in the direction of `B`. -/
theorem frameDet_pos_iff {p : ℂ × ℝ} {v w : ℂ} (hvw : 0 < v.re * w.im - v.im * w.re) {r : ℝ}
    (hr : 0 < r) : 0 < D.frameDet B p ↔
      0 < tripleProduct (D.differential p.1 v) (D.differential p.1 w) (r • deriv B p.2) := by
  have h : ∀ x y z : EuclideanSpace ℝ (Fin 3),
      tripleProduct x y (r • z) = r * tripleProduct x y z := fun x y z => by
    simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [h, tripleProduct_differential, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hvw,
    frameDet]

variable (D)

include D in
/-- The boundary curve of a spanning disc is smooth. -/
theorem contDiff_boundary : ContDiff ℝ ∞ A := by
  have h := D.contDiffOn.comp_contDiff (f := fun s : ℝ => exp (D.angle s * I))
    ((ofRealCLM.contDiff.comp D.contDiff_angle).mul contDiff_const).cexp
    (fun s => by rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I])
  rwa [show D.toFun ∘ (fun s : ℝ => exp (D.angle s * I)) = A from funext D.apply_exp_angle] at h

include D in
/-- The boundary curve of a spanning disc is closed. -/
theorem periodic_boundary : Function.Periodic A (2 * Real.pi) := fun s => by
  rw [← D.apply_exp_angle, ← D.apply_exp_angle, D.angle_add_two_pi]
  congr 1
  rw [ofReal_add, add_mul, exp_add]
  push_cast
  rw [exp_two_pi_mul_I, mul_one]

/-- Every point of the unit circle lies over a point of the boundary curve. -/
theorem exists_angle_eq (x : ℝ) : ∃ s, D.angle s = x := by
  have hsurj : Function.Surjective D.angle := by
    have hadd : ∀ m : ℤ, D.angle (m * (2 * Real.pi)) = D.angle 0 + m * (2 * Real.pi) := by
      intro m
      have hp : Function.Periodic (fun s => D.angle s - s) (2 * Real.pi) := fun s => by
        simp only [D.angle_add_two_pi]
        ring
      have := hp.int_mul m 0
      simp only [zero_add, sub_zero] at this
      linarith
    intro y
    obtain ⟨m, hm⟩ := exists_int_gt ((y - D.angle 0) / (2 * Real.pi))
    obtain ⟨k, hk⟩ := exists_int_lt ((y - D.angle 0) / (2 * Real.pi))
    rw [div_lt_iff₀ Real.two_pi_pos] at hm
    rw [lt_div_iff₀ Real.two_pi_pos] at hk
    exact mem_range_of_exists_le_of_exists_ge D.contDiff_angle.continuous
      ⟨k * (2 * Real.pi), by rw [hadd]; linarith⟩ ⟨m * (2 * Real.pi), by rw [hadd]; linarith⟩
  exact hsurj x

/-- The boundary of a spanning disc of `A` does not meet a curve disjoint from `A`. -/
theorem ne_of_norm_eq_one (hne : ∀ s t, A s ≠ B t) {z : ℂ} (hz : ‖z‖ = 1) (t : ℝ) :
    D z ≠ B t := by
  obtain ⟨s, hs⟩ := D.exists_angle_eq z.arg
  have h := norm_mul_exp_arg_mul_I z
  rw [hz, ofReal_one, one_mul, ← hs] at h
  rw [← h]
  exact D.apply_exp_angle s ▸ hne s t

/-- The disc is differentiable at its interior points. -/
theorem hasFDerivAt {z : ℂ} (hz : ‖z‖ < 1) : HasFDerivAt D (D.differential z) z := by
  have h : closedBall (0 : ℂ) 1 ∈ nhds z :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)) ball_subset_closedBall
  exact ((D.contDiffOn.differentiableOn (by simp) z
    (mem_closedBall_zero_iff.2 hz.le)).hasFDerivWithinAt).hasFDerivAt h

/-! ### The intersection number -/

/-- The boundary of a spanning disc has the same Gauss linking integral with `B` as the circles of
the disc near the boundary. -/
theorem exists_forall_linkingIntegral_eq (hB : ContDiff ℝ ∞ B)
    (hpB : Function.Periodic B (2 * Real.pi)) (hne : ∀ s t, A s ≠ B t)
    (hfin : (D.crossings B).Finite) {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ u₁ : ℝ, ∀ u ≥ u₁, linkingIntegral (fun s => D (sweep c u s)) B = linkingIntegral A B := by
  have hA := D.contDiff_boundary
  have hpA := D.periodic_boundary
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_sub hA.continuous hB.continuous hpA hpB hne
  -- near the boundary the disc does not meet `B`
  obtain ⟨R, hR1, hR⟩ : ∃ R < 1, ∀ z : ℂ, ‖z‖ ≤ 1 → R < ‖z‖ → ∀ t, D z ≠ B t := by
    have hcr : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ t, D z = B t → ∃ p ∈ D.crossings B, p.1 = z := by
      intro z hz t ht
      obtain ⟨t', ht', h⟩ := hpB.exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨(z, t'), ⟨hz, ht', ht.trans h⟩, rfl⟩
    rcases (D.crossings B).eq_empty_or_nonempty with h0 | h0
    · refine ⟨0, zero_lt_one, fun z hz _ t ht => ?_⟩
      obtain ⟨p, hp, -⟩ := hcr z hz t ht
      rw [h0] at hp
      exact hp
    · obtain ⟨p, hp, hmax⟩ := hfin.exists_maximalFor (fun p => ‖p.1‖) _ h0
      refine ⟨‖p.1‖, lt_of_le_of_ne hp.1 fun h => D.ne_of_norm_eq_one hne h _ hp.2.2,
        fun z hz hlt t ht => ?_⟩
      obtain ⟨q, hq, rfl⟩ := hcr z hz t ht
      exact hlt.not_ge (hmax hq hlt.le)
  -- the disc is uniformly continuous
  have huc : UniformContinuousOn D (closedBall 0 1) :=
    (isCompact_closedBall 0 1).uniformContinuousOn_of_continuous D.contDiffOn.continuousOn
  obtain ⟨η, hη, hηD⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℝ, ∀ u ≥ u₁, 2 * (1 - Real.sigmoid u) < min η (1 - R) := by
    have h := (Real.tendsto_sigmoid_atTop.const_sub 1).const_mul 2
    rw [sub_self, mul_zero] at h
    exact Filter.eventually_atTop.1 (h.eventually_lt_const (lt_min hη (sub_pos.2 hR1)))
  refine ⟨u₁, fun u hu => ?_⟩
  have hclose : ∀ s : ℝ, ‖exp (s * I) - sweep c u s‖ ≤ 2 * (1 - Real.sigmoid u) := by
    intro s
    have e : exp (s * I) - sweep c u s = ((1 - Real.sigmoid u : ℝ) : ℂ) * (exp (s * I) - c) := by
      rw [sweep]
      push_cast
      ring
    rw [e, norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.2 (Real.sigmoid_lt_one u).le),
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.sigmoid_lt_one u).le)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_ofReal_mul_I]
    linarith
  have hfar : ∀ s : ℝ, R < ‖sweep c u s‖ := by
    intro s
    have h1 := norm_sub_norm_le (exp (s * I)) (exp (s * I) - sweep c u s)
    rw [norm_exp_ofReal_mul_I, sub_sub_cancel] at h1
    have h3 := hclose s
    have h4 := (hu₁ u hu).trans_le (min_le_right _ _)
    linarith
  have hball : ∀ u s : ℝ, sweep c u s ∈ closedBall (0 : ℂ) 1 := fun u s =>
    mem_closedBall_zero_iff.2 (norm_sweep_lt hc u s).le
  have hsm : ContDiff ℝ 2 fun s => D (sweep c u (D.angle s)) :=
    (D.contDiffOn.of_le h2).comp_contDiff
      (f := fun s : ℝ => sweep c u (D.angle s))
      ((contDiff_sweep c).comp (contDiff_const.prodMk (D.contDiff_angle.of_le h2)))
      fun s => hball _ _
  have hangle : ContDiff ℝ 2 fun p : ℝ × ℝ => (1 - p.1) * p.2 + p.1 * D.angle p.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((D.contDiff_angle.of_le h2).comp contDiff_snd))
  have hsm' : ContDiff ℝ 2 fun p : ℝ × ℝ => D (sweep c u ((1 - p.1) * p.2 + p.1 * D.angle p.2)) :=
    (D.contDiffOn.of_le h2).comp_contDiff
      (f := fun p : ℝ × ℝ => sweep c u ((1 - p.1) * p.2 + p.1 * D.angle p.2))
      ((contDiff_sweep c).comp (contDiff_const.prodMk hangle)) fun p => hball _ _
  -- change the parameter of the circle
  have step1 : linkingIntegral (fun s => D (sweep c u s)) B =
      linkingIntegral (fun s => D (sweep c u (D.angle s))) B := by
    have key := linkingIntegral_eq_of_disjoint_on_uIcc
      (g₁ := fun v s => D (sweep c u ((1 - v) * s + v * D.angle s))) (g₂ := fun _ => B)
      (u := 0) (u' := 1)
      hsm' ((hB.of_le h2).comp contDiff_snd)
      (fun v s => by
        rw [D.angle_add_two_pi, show (1 - v) * (s + 2 * Real.pi) +
          v * (D.angle s + 2 * Real.pi) = (1 - v) * s + v * D.angle s + 2 * Real.pi by ring,
          sweep_add_two_pi])
      (fun _ t => hpB t)
      (fun v _ s t => hR _ (norm_sweep_lt hc _ _).le (hfar _) t)
    simpa using key
  -- move the circle to the boundary
  rw [step1]
  symm
  refine linkingIntegral_eq_of_norm_sub_lt (hA.of_le h2) hsm (hB.of_le h2) hpA
    (fun s => by simp only [D.angle_add_two_pi, sweep_add_two_pi]) hpB fun s t => ?_
  refine lt_of_lt_of_le ?_ (hδle s t)
  rw [← D.apply_exp_angle, ← dist_eq_norm]
  refine hηD _ (by rw [mem_closedBall_zero_iff, norm_exp_ofReal_mul_I]) _ (hball _ _) ?_
  rw [dist_eq_norm]
  exact (hclose _).trans_lt ((hu₁ u hu).trans_le (min_le_left _ _))

/-- Small circles of a spanning disc about a point off `B` have Gauss linking integral `0` with
`B`. -/
theorem exists_forall_linkingIntegral_eq_zero (hB : ContDiff ℝ ∞ B)
    (hpB : Function.Periodic B (2 * Real.pi)) {c : ℂ} (hc : ‖c‖ < 1) (hcB : ∀ t, D c ≠ B t) :
    ∃ u₀ : ℝ, ∀ u ≤ u₀, linkingIntegral (fun s => D (sweep c u s)) B = 0 := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_norm_sub (A := fun _ => D c) continuous_const
    hB.continuous (fun _ => rfl) hpB fun _ => hcB
  obtain ⟨η, hη, hηD⟩ := Metric.continuousAt_iff.1 (D.hasFDerivAt hc).continuousAt δ hδ
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, ∀ u ≤ u₀, 2 * Real.sigmoid u < η := by
    have h := Real.tendsto_sigmoid_atBot.const_mul 2
    rw [mul_zero] at h
    exact Filter.eventually_atBot.1 (h.eventually_lt_const hη)
  refine ⟨u₀, fun u hu => ?_⟩
  have hball : ∀ u s : ℝ, sweep c u s ∈ closedBall (0 : ℂ) 1 := fun u s =>
    mem_closedBall_zero_iff.2 (norm_sweep_lt hc u s).le
  have hsm : ContDiff ℝ 2 fun s => D (sweep c u s) :=
    (D.contDiffOn.of_le h2).comp_contDiff (f := fun s : ℝ => sweep c u s)
      ((contDiff_sweep c).comp (contDiff_const.prodMk contDiff_id)) fun s => hball _ _
  have hconst : linkingIntegral (fun _ => D c) B = 0 :=
    GaussLinking.gaussLinking_const_left (2 * Real.pi) (fun t => coords3 (B t)) (coords3 (D c))
  rw [← hconst]
  symm
  refine linkingIntegral_eq_of_norm_sub_lt contDiff_const hsm (hB.of_le h2) (fun _ => rfl)
    (fun s => by simp only [sweep_add_two_pi]) hpB fun s t => ?_
  refine lt_of_lt_of_le ?_ (hδle s t)
  rw [← dist_eq_norm, dist_comm]
  refine hηD ?_
  rw [dist_eq_norm, sweep, add_sub_cancel_left, norm_mul, norm_real,
    Real.norm_of_nonneg (Real.sigmoid_pos u).le, mul_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.sigmoid_pos u).le) (hu₀ u hu)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp_ofReal_mul_I]
  linarith

/-- The velocities of the circles of the disc and of their motion, followed by that of `B`, form a
positive frame exactly when the crossing is positive. -/
theorem sign_tripleProduct_sweep {c : ℂ} (hc : ‖c‖ < 1) (u s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Real.sign (tripleProduct (deriv (fun s => D (sweep c u s)) s) x
      (deriv (fun v => D (sweep c v s)) u)) =
    Real.sign (tripleProduct (D.differential (sweep c u s) 1) (D.differential (sweep c u s) I) x) :=
  by
  have hz := norm_sweep_lt hc u s
  have h1 : deriv (fun s => D (sweep c u s)) s = D.differential (sweep c u s)
      ((Real.sigmoid u : ℂ) * (exp (s * I) * I)) :=
    ((D.hasFDerivAt hz).comp_hasDerivAt s (hasDerivAt_sweep_right c u s)).deriv
  have h2 : deriv (fun v => D (sweep c v s)) u = D.differential (sweep c u s)
      ((Real.sigmoid u * (1 - Real.sigmoid u) : ℝ) * (exp (s * I) - c)) :=
    ((D.hasFDerivAt hz).comp_hasDerivAt u (hasDerivAt_sweep_left c u s)).deriv
  have h3 : ∀ a b d : EuclideanSpace ℝ (Fin 3), tripleProduct a b d = tripleProduct d a b := by
    intro a b d
    simp only [tripleProduct, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h4 : ∀ a b : ℝ, 0 < a → Real.sign (a * b) = Real.sign b := by
    intro a b ha
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
    · rw [mul_zero]
    · rw [Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
  rw [h1, h2, h3, tripleProduct_differential, h4 _ _ (sweep_frame_pos hc u s)]

/-- **The linking number is the intersection number of a spanning disc.** For disjoint smooth closed
curves `A` and `B`, every immersed disc that is spanned by `A` and transverse to `B` meets `B` in
`lk(A, B)` points, counted with signs. -/
theorem intersectionNumber_eq_lk (hB : ContDiff ℝ ∞ B) (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ s t, A s ≠ B t) (hD : D.IsTransverse B) : D.intersectionNumber B = lk A B := by
  obtain ⟨hfin, hdet⟩ := hD
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hcr : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ t, D z = B t →
      (z, toIcoMod Real.two_pi_pos 0 t) ∈ D.crossings B := fun z hz t ht =>
    ⟨hz, toIcoMod_mem_Ico' _ _, by rw [ht, toIcoMod, hpB.sub_zsmul_eq]⟩
  -- a centre that does not lie on `B`
  obtain ⟨c, hc, hcB⟩ : ∃ c : ℂ, ‖c‖ < 1 ∧ ∀ t, D c ≠ B t := by
    have hinf : (ball (0 : ℂ) 1).Infinite :=
      infinite_of_mem_nhds 0 (ball_mem_nhds 0 zero_lt_one)
    obtain ⟨c, hc, hc'⟩ := (hinf.sdiff (hfin.image Prod.fst)).nonempty
    rw [mem_ball_zero_iff] at hc
    exact ⟨c, hc, fun t ht => hc' ⟨_, hcr c hc.le t ht, rfl⟩⟩
  -- the coordinates of the crossings
  have hlt : ∀ p ∈ D.crossings B, ‖p.1‖ < 1 := fun p hp =>
    lt_of_le_of_ne hp.1 fun h => D.ne_of_norm_eq_one hne h _ hp.2.2
  have hq : ∀ z : ℂ, ∃ q : ℝ × ℝ, ‖z‖ < 1 → z ≠ c → sweep c q.1 q.2 = z := by
    intro z
    by_cases h : ‖z‖ < 1 ∧ z ≠ c
    · obtain ⟨u, s, hus⟩ := exists_sweep_eq hc h.1 h.2
      exact ⟨(u, s), fun _ _ => hus⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose q hq using hq
  obtain ⟨x₀, hx₀⟩ := exists_forall_ne_add_int_mul _ (hfin.image fun p => (q p.1).2)
  obtain ⟨y₀, hy₀⟩ := exists_forall_ne_add_int_mul _ (hfin.image Prod.snd)
  have hIoo : ∀ x s : ℝ, (∀ m : ℤ, s ≠ x + m * (2 * Real.pi)) →
      toIcoMod Real.two_pi_pos x s ∈ Ioo x (x + 2 * Real.pi) := by
    intro x s h
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos x s
    refine ⟨lt_of_le_of_ne h1.1 fun h2 => h (toIcoDiv Real.two_pi_pos x s) ?_, h1.2⟩
    rw [toIcoMod, zsmul_eq_mul] at h2
    linarith
  let e : ℂ × ℝ → ℝ × ℝ × ℝ := fun p =>
    ((q p.1).1, toIcoMod Real.two_pi_pos x₀ (q p.1).2, toIcoMod Real.two_pi_pos y₀ p.2)
  have hsw : ∀ p ∈ D.crossings B, sweep c (e p).1 (e p).2.1 = p.1 := by
    intro p hp
    have hp' : p.1 ≠ c := fun h => hcB p.2 (h ▸ hp.2.2)
    have h1 : Function.Periodic (sweep c (q p.1).1) (2 * Real.pi) := sweep_add_two_pi c _
    show sweep c (q p.1).1 (toIcoMod Real.two_pi_pos x₀ (q p.1).2) = p.1
    rw [toIcoMod, h1.sub_zsmul_eq, hq _ (hlt p hp) hp']
  have hBe : ∀ p : ℂ × ℝ, B (e p).2.2 = B p.2 := fun p => hpB.sub_zsmul_eq _
  have hBe' : ∀ p : ℂ × ℝ, deriv B (e p).2.2 = deriv B p.2 := by
    have h1 : Function.Periodic (deriv B) (2 * Real.pi) := fun t => by
      rw [← deriv_comp_add_const, funext hpB]
    exact fun p => h1.sub_zsmul_eq _
  have hinj : InjOn e (D.crossings B) := by
    intro p hp p' hp' h
    refine Prod.ext ?_ ?_
    · rw [← hsw p hp, ← hsw p' hp', h]
    · have h1 : toIcoMod Real.two_pi_pos y₀ p.2 = toIcoMod Real.two_pi_pos y₀ p'.2 :=
        congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
      have h3 := congrArg (toIcoMod Real.two_pi_pos 0) h1
      rw [toIcoMod_toIcoMod, toIcoMod_toIcoMod] at h3
      rwa [(toIcoMod_eq_self _).2 (by rw [zero_add]; exact hp.2.1),
        (toIcoMod_eq_self _).2 (by rw [zero_add]; exact hp'.2.1)] at h3
  -- the sweep of the disc and its crossings with `B`
  set S := hfin.toFinset.image e with hS
  have hmem : ∀ p ∈ D.crossings B, e p ∈ S := fun p hp =>
    Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hp)
  have hofS : ∀ x ∈ S, ∃ p ∈ D.crossings B, e p = x := fun x hx => by
    obtain ⟨p, hp, h⟩ := Finset.mem_image.1 hx
    exact ⟨p, hfin.mem_toFinset.1 hp, h⟩
  have hball : ∀ u s : ℝ, sweep c u s ∈ closedBall (0 : ℂ) 1 := fun u s =>
    mem_closedBall_zero_iff.2 (norm_sweep_lt hc u s).le
  have hsign : ∀ p ∈ D.crossings B, Real.sign (tripleProduct
      (deriv (fun s => D (sweep c (e p).1 s)) (e p).2.1) (deriv B (e p).2.2)
      (deriv (fun v => D (sweep c v (e p).2.1)) (e p).1)) = (D.sign B p : ℝ) := by
    intro p hp
    rw [D.sign_tripleProduct_sweep hc, hsw p hp, hBe' p, sign]
    change Real.sign (D.frameDet B p) = _
    rcases lt_or_gt_of_ne (hdet p hp) with h | h
    · rw [Real.sign_of_neg h, if_neg h.not_gt]
      norm_num
    · rw [Real.sign_of_pos h, if_pos h]
      norm_num
  obtain ⟨u₁, hu₁⟩ := D.exists_forall_linkingIntegral_eq hB hpB hne hfin hc
  obtain ⟨u₀, hu₀⟩ := D.exists_forall_linkingIntegral_eq_zero hB hpB hc hcB
  obtain ⟨M, hM⟩ := (S.image Prod.fst).bddAbove
  obtain ⟨N, hN⟩ := (S.image Prod.fst).bddBelow
  have hMS : ∀ x ∈ S, x.1 ≤ M := fun x hx => hM (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
  have hNS : ∀ x ∈ S, N ≤ x.1 := fun x hx => hN (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
  set a := min u₀ (N - 1) with ha
  set b := max (max u₁ (M + 1)) a with hb
  have haS : ∀ x ∈ S, a < x.1 := fun x hx =>
    (min_le_right _ _).trans_lt (by linarith [hNS x hx])
  have hbS : ∀ x ∈ S, x.1 < b := fun x hx =>
    lt_of_lt_of_le (by linarith [hMS x hx]) ((le_max_right _ _).trans (le_max_left _ _))
  have hsm : ContDiff ℝ 2 fun p : ℝ × ℝ => D (sweep c p.1 p.2) :=
    (D.contDiffOn.of_le h2).comp_contDiff (f := fun p : ℝ × ℝ => sweep c p.1 p.2)
      (contDiff_sweep c) fun p => hball _ _
  have key := linkingIntegral_sub_eq_sum (g := fun u s => D (sweep c u s)) (x₀ := x₀) (y₀ := y₀)
    (a := a) (b := b) hsm (hB.of_le h2) (fun u s => by rw [sweep_add_two_pi]) hpB S
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hofS x hx
      exact ⟨hIoo _ _ (hx₀ _ (mem_image_of_mem _ hp)), hIoo _ _ (hy₀ _ (mem_image_of_mem _ hp))⟩)
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hofS x hx
      rw [hsw p hp, hBe p, hp.2.2])
    (fun u s t hst => by
      have hp := hcr _ (norm_sweep_lt hc u s).le t hst
      obtain ⟨h1, h3⟩ := eq_of_sweep_eq hc (hsw _ hp).symm
      refine ⟨_, hmem _ hp, h1.symm, h3,
        toIcoDiv Real.two_pi_pos 0 t +
          toIcoDiv Real.two_pi_pos y₀ (toIcoMod Real.two_pi_pos 0 t), ?_⟩
      have h4 := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 t
      have h5 := self_sub_toIcoDiv_zsmul Real.two_pi_pos y₀ (toIcoMod Real.two_pi_pos 0 t)
      rw [zsmul_eq_mul] at h4 h5
      push_cast
      show t = toIcoMod Real.two_pi_pos y₀ (toIcoMod Real.two_pi_pos 0 t) + _
      linarith)
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hofS x hx
      intro h0
      have h1 := hsign p hp
      rw [h0, Real.sign_zero, sign] at h1
      split_ifs at h1 <;> norm_num at h1)
    (le_max_right _ _) (fun x hx => (haS x hx).ne') (fun x hx => (hbS x hx).ne)
  rw [hu₁ b ((le_max_left _ _).trans (le_max_left _ _)), hu₀ a (min_le_left _ _), sub_zero,
    Finset.filter_true_of_mem fun x hx => ⟨haS x hx, hbS x hx⟩, hS,
    Finset.sum_image fun p hp p' hp' h => hinj (hfin.mem_toFinset.1 hp) (hfin.mem_toFinset.1 hp') h,
    Finset.sum_congr rfl fun p hp => hsign p (hfin.mem_toFinset.1 hp), ← Int.cast_sum] at key
  rw [intersectionNumber, finsum_mem_eq_finite_toFinset_sum _ hfin, lk,
    integral_det_eq_linkingIntegral, key, mul_div_cancel_left₀ _ (by positivity), round_intCast]

/-- The intersection number of a disc spanned by `A` with `B` does not depend on the disc. -/
theorem intersectionNumber_eq (hB : ContDiff ℝ ∞ B) (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ s t, A s ≠ B t) (hD : D.IsTransverse B) (D' : SpanningDisc A)
    (hD' : D'.IsTransverse B) : D.intersectionNumber B = D'.intersectionNumber B := by
  rw [D.intersectionNumber_eq_lk hB hpB hne hD, D'.intersectionNumber_eq_lk hB hpB hne hD']

/-- A disc spanned by `A` meets `B` as often, counted with signs, as a disc spanned by
`B` meets `A`. -/
theorem intersectionNumber_symm (hne : ∀ s t, A s ≠ B t) (hD : D.IsTransverse B)
    (D' : SpanningDisc B) (hD' : D'.IsTransverse A) :
    D.intersectionNumber B = D'.intersectionNumber A := by
  have hA := D.contDiff_boundary
  have hB := D'.contDiff_boundary
  rw [D.intersectionNumber_eq_lk hB D'.periodic_boundary hne hD,
    D'.intersectionNumber_eq_lk hA D.periodic_boundary (fun s t => (hne t s).symm) hD',
    lk_symm (hA.of_le ENat.LEInfty.out) (hB.of_le ENat.LEInfty.out) hne]

end SpanningDisc

end FurtherNotions.LinkingNumber
