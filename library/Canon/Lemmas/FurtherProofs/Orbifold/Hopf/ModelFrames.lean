/-
The bundles of the pullbacks of the flat connection of the Hopf link.
-/
import Canon.Lemmas.InstantonFloer.HopfModel.Pullback
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Factor
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.OfFrames
import Canon.Lemmas.FurtherProofs.SingularForms.ParallelSections
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere

/-!
# The bundles of pullbacks of the Hopf model

Two complex functions on the three-sphere pull the flat connection of the Hopf link back to a flat
connection.  The potentials of the connection are explicit, and they jump where continuous square
roots of the functions change their signs.  So the bundle of this connection is that of the two
functions.

## Main definition

* `FurtherProofs.Orbifold.hopfTurn p`: the frames, which jump.

## Main results

* `FurtherProofs.Orbifold.isParallelAt_hopfTurn`: with the signs of the square roots the frames
  are parallel.
* `FurtherProofs.Orbifold.IsSphere.exists_isHopfBy`,
  `FurtherProofs.Orbifold.IsSphere.exists_isHopfBy_onPart`: the bundle, and its part over an open
  set near which the connection is a pullback.
* `FurtherProofs.Orbifold.IsSphere.exists_isHopfBy_of_sq_mul`: other functions for this part.
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter SingularInstanton TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

/-- The principal square root. -/
private theorem exp_arg_sq {u : ℂ} (hu : u ≠ 0) :
    ‖u‖ * Complex.exp ((u ^ 2).arg / 2 * Complex.I) = (rootSign u : ℤ) * u := by
  obtain ⟨v, hv⟩ : ∃ v, v = (rootSign u : ℤ) * u := ⟨_, rfl⟩
  have h1 : v ^ 2 = u ^ 2 ∧ ‖v‖ = ‖u‖ ∧ v ≠ 0 := by
    rw [hv]
    obtain h | h := Int.units_eq_one_or (rootSign u) <;> simp [h, hu]
  have h2 : v.arg ∈ Ioc (-(π / 2)) (π / 2) := by
    have h3 : 0 < v.re ∨ v.re = 0 ∧ 0 ≤ v.im := by
      rw [hv, rootSign]
      split_ifs with h
      · simpa using h
      · rw [not_or, not_and_or] at h
        simp
        grind
    have h4 : 0 ≤ v.re := by grind
    have h5 := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h4)
    refine ⟨lt_of_le_of_ne h5.1 fun h6 => ?_, h5.2⟩
    have h7 := Complex.arg_eq_neg_pi_div_two_iff.1 h6.symm
    grind
  have h3 : (v ^ 2).arg = v.arg + v.arg := by
    rw [sq]
    exact (Complex.arg_mul_eq_add_arg_iff h1.2.2 h1.2.2).2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
  rw [← hv, ← h1.1, ← h1.2.1, h3]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
  push_cast
  ring_nf

/-- Near each point the differential of the potential has a primitive, which differs from the
potential by integers. -/
private theorem exists_lift {p : ℂ × ℂ} (hp : p ∈ twoCone) : ∃ P : ℂ × ℂ → ℝ,
    (OffBand p → P = 0) ∧ ContDiffAt ℝ ∞ P p ∧ HasFDerivAt P (potentialForm p) p ∧
      ∀ᶠ q in 𝓝 p, ∃ k : ℤ, P q = potential q + k := by
  by_cases h : OffBand p
  · refine ⟨0, fun _ => rfl, contDiffAt_const, (h.eventually hp).self_of_nhds.2 ▸
      hasFDerivAt_const 0 p, ?_⟩
    filter_upwards [h.eventually hp] with q hq
    obtain h1 | h1 := hq.1
    · exact ⟨0, by simp [h1]⟩
    · exact ⟨-1, by simp [h1]⟩
  · have h1 : 0 < p.2.re := not_le.1 fun h1 => h (.inl h1)
    have h2 := contDiffAt_potential hp h1
    refine ⟨potential, fun h2 => absurd h2 h, h2, ?_, .of_forall fun q => ⟨0, by simp⟩⟩
    rw [potentialForm, if_pos h1]
    exact (h2.differentiableAt (by simp)).hasFDerivAt

variable {M : Type*} [TopologicalSpace M] {f : M → ℂ × ℂ} {b : M → ℂ} {z : M}

/-- The sign of a continuous square root changes where the potential jumps. -/
private theorem exists_sign (hf : ContinuousAt f z) (hz : f z ∈ twoCone) (hb : ContinuousAt b z)
    (h : ∀ᶠ y in 𝓝 z, b y ^ 2 = (f y).2) {P : ℂ × ℂ → ℝ} (hP : ContinuousAt P (f z))
    (hk : ∃ k : ℤ, P (f z) = potential (f z) + k) :
    ∃ a : ℤˣ, ∀ᶠ y in 𝓝 z, ∀ k : ℤ, P (f y) = potential (f y) + k →
      (-1) ^ k * rootSign (b y) = a := by
  have hbz : b z ≠ 0 := fun h0 => hz.2.1 (by rw [← h.self_of_nhds, h0, zero_pow two_ne_zero])
  obtain ⟨E, hE⟩ : ∃ E : M → ℂ, E = fun y => ‖b y‖ * Complex.exp
      (((f y).2.arg / (2 * π) - potential (f y) + P (f y) : ℝ) * (π * Complex.I)) / b y := ⟨_, rfl⟩
  have hEc : ContinuousAt E z := by
    have h1 : ContinuousAt (fun y => (f y).2.arg / (2 * π) - potential (f y) + P (f y)) z :=
      ((continuousAt_arg_div_sub_potential hz).comp hf).add (hP.comp hf)
    rw [hE]
    refine ((Complex.continuous_ofReal.continuousAt.comp hb.norm).mul
      (Complex.continuous_exp.continuousAt.comp ?_)).div hb hbz
    exact (Complex.continuous_ofReal.continuousAt.comp h1).mul continuousAt_const
  have hval {y : M} (h1 : b y ^ 2 = (f y).2) (h2 : b y ≠ 0) {k : ℤ}
      (h3 : P (f y) = potential (f y) + k) : E y = (((-1) ^ k * rootSign (b y) : ℤˣ) : ℤ) := by
    have h4 := exp_arg_sq h2
    have h5 : Complex.exp (k * (π * Complex.I)) = (((-1) ^ k : ℤˣ) : ℤ) := by
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
      obtain h5 | h5 := k.even_or_odd <;> simp [h5.neg_one_zpow]
    have h6 : (((f y).2.arg / (2 * π) - potential (f y) + P (f y) : ℝ) : ℂ) * (π * Complex.I) =
        (b y ^ 2).arg / 2 * Complex.I + k * (π * Complex.I) := by
      rw [h1, h3]
      push_cast
      field_simp
      ring
    simp only [hE]
    rw [h6, Complex.exp_add, h5, ← mul_assoc, h4]
    push_cast
    field_simp
  obtain ⟨k, hk⟩ := hk
  refine ⟨(-1) ^ k * rootSign (b z), ?_⟩
  filter_upwards [h, hb.eventually_ne hbz, hEc.eventually (Metric.ball_mem_nhds _ one_pos)]
    with y h1 h2 h3 l hl
  rw [hval h1 h2 hl, hval h.self_of_nhds hbz hk, dist_eq_norm] at h3
  generalize (-1) ^ l * rootSign (b y) = c at h3 ⊢
  generalize (-1) ^ k * rootSign (b z) = d at h3 ⊢
  obtain rfl | rfl := Int.units_eq_one_or c <;> obtain rfl | rfl := Int.units_eq_one_or d <;>
    first | rfl | (norm_num at h3)

private theorem cos_sin_int (n : ℤ) : Real.cos (π / 2 * n) ^ 2 + Real.sin (π / 2 * n) ^ 2 = 1 ∧
    Real.cos (π / 2 * n) ^ 2 - Real.sin (π / 2 * n) ^ 2 = (((-1) ^ n : ℤˣ) : ℤ) ∧
      Real.sin (π / 2 * n) * Real.cos (π / 2 * n) = 0 := by
  refine ⟨Real.cos_sq_add_sin_sq _, ?_, ?_⟩
  · rw [← Real.cos_two_mul', show 2 * (π / 2 * n) = n * π by ring, Real.cos_int_mul_pi]
    obtain h5 | h5 := n.even_or_odd <;> simp [h5.neg_one_zpow]
  · have h4 := Real.sin_int_mul_pi n
    rw [show n * π = 2 * (π / 2 * n) by ring, Real.sin_two_mul] at h4
    linarith

/-- Integer powers of `-i` and of `-j` act by signs. -/
private theorem conj_quarterTurn (n : ℤ) (c : ℍ[ℝ]) :
    quarterTurn (imUnit 0) n * c * star (quarterTurn (imUnit 0) n) = signTurn ((-1) ^ n) 1 c ∧
      quarterTurn (imUnit 1) n * c * star (quarterTurn (imUnit 1) n) =
        signTurn 1 ((-1) ^ n) c := by
  obtain ⟨h1, h2, h3⟩ := cos_sin_int n
  rw [signTurn_apply, signTurn_apply, ← h2]
  constructor <;> ext <;> simp [quarterTurn, imUnit_coords, re_imUnit] <;> grind

private theorem norm_transportGuess (P Q : ℝ) : ‖transportGuess P Q‖ = 1 := by
  have h := congrArg norm (star_transportGuess_mul P Q)
  rw [norm_mul, norm_star, norm_one, ← sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The frame of the pullback. -/
def hopfTurn (p : ℂ × ℂ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  InstantonKnot.Official.conjugation (transportGuess (potential p) (potential p.swap))
    (norm_transportGuess _ _)

private theorem hopfTurn_apply (p : ℂ × ℂ) (c : ℍ[ℝ]) :
    hopfTurn p c = transportGuess (potential p) (potential p.swap) * c *
      star (transportGuess (potential p) (potential p.swap)) := rfl

private theorem hopfTurn_map_mul (p : ℂ × ℂ) (c d : ℍ[ℝ]) :
    hopfTurn p (c * d) = hopfTurn p c * hopfTurn p d := by
  simp only [hopfTurn_apply, mul_assoc]
  rw [← mul_assoc (star _) (transportGuess _ _), star_transportGuess_mul, one_mul]

/-- If the first exponent is an integer, the order of the powers does not matter. -/
private theorem conj_transportGuess {P Q : ℝ} (hP : Int.fract P = 0) (c : ℍ[ℝ]) :
    transportGuess P Q * c * star (transportGuess P Q) =
      quarterTurn (imUnit 0) Q * (quarterTurn (imUnit 1) P * c * star (quarterTurn (imUnit 1) P)) *
        star (quarterTurn (imUnit 0) Q) := by
  unfold transportGuess
  split_ifs with h
  · obtain h1 | h1 := quarterTurn_int_comm hP h <;> rw [h1] <;> simp [mul_assoc]
  · simp [mul_assoc]

private theorem hasFDerivAt_quarterTurn (a : Fin 3) {P : ℂ × ℂ → ℝ} {P' : ℂ × ℂ →L[ℝ] ℝ}
    {q : ℂ × ℂ} (h : HasFDerivAt P P' q) :
    HasFDerivAt (fun q => quarterTurn (imUnit a) (P q))
      (P'.smulRight (-((π / 2) • imUnit a) * quarterTurn (imUnit a) (P q))) q := by
  have h1 := hasDerivAt_quarterTurn a (hasDerivAt_id (P q))
  rw [mul_one] at h1
  exact (h1.hasFDerivAt.comp q h).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)

private theorem contDiff_quarterTurn (u : ℍ[ℝ]) : ContDiff ℝ ∞ (quarterTurn u) := by
  unfold quarterTurn
  fun_prop

/-- For continuous square roots the frames belong to a developing map. -/
private theorem exists_eq_hopfTurn {M : Type*} [TopologicalSpace M] {f r : M → ℂ × ℂ} {z : M}
    (hf : ContinuousAt f z) (hz : f z ∈ twoCone) (hr : ContinuousAt r z)
    (h : ∀ᶠ y in 𝓝 z, ((r y).1 ^ 2, (r y).2 ^ 2) = f y) :
    ∃ w : ℂ × ℂ → ℍ[ℝ], ContDiffAt ℝ ∞ w (f z) ∧ (∀ p, ‖w p‖ = 1) ∧
      (∀ v, fderiv ℝ w (f z) v = -((π / 2 * potentialForm (f z) v) • imUnit 1 +
        (π / 2 * potentialForm (f z).swap v.swap) • imUnit 0) * w (f z)) ∧
      ∃ a b : ℤˣ, ∀ᶠ y in 𝓝 z, ∀ c, hopfTurn (f y) (signTurn (rootSign (r y).1)
        (rootSign (r y).2) c) = w (f y) * signTurn a b c * star (w (f y)) := by
  have hz' := swap_mem_twoCone hz
  have hf' : ContinuousAt (fun y => (f y).swap) z := continuous_swap.continuousAt.comp hf
  obtain ⟨P, hP0, hP, hP', hk⟩ := exists_lift hz
  obtain ⟨Q, hQ0, hQ, hQ', hm⟩ := exists_lift hz'
  obtain ⟨b, hb⟩ := exists_sign hf hz hr.snd (h.mono fun y hy => congrArg Prod.snd hy)
    hP.continuousAt hk.self_of_nhds
  obtain ⟨a, ha⟩ := exists_sign hf' hz' hr.fst (h.mono fun y hy => congrArg Prod.fst hy)
    hQ.continuousAt hm.self_of_nhds
  have hn (a : Fin 3) (r : ℝ) : ‖quarterTurn (imUnit a) r‖ = 1 := by
    have h := congrArg norm (star_quarterTurn_mul a r)
    rw [norm_mul, norm_star, norm_one, ← sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hmul (u v c : ℍ[ℝ]) : u * v * c * star (u * v) = u * (v * c * star v) * star u := by
    simp [mul_assoc]
  have hT := (ha.and hb).and ((hf.eventually hk).and (hf'.eventually hm))
  obtain h0 | h0 := offBand_or_offBand_swap hz
  · -- the first power is an integer
    have hP1 := (h0.eventually hz).self_of_nhds.2
    have hs : HasFDerivAt (fun p : ℂ × ℂ => Q p.swap) ((potentialForm (f z).swap).comp
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ))) (f z) :=
      HasFDerivAt.comp (f := Prod.swap) (f z) hQ'
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
    refine ⟨fun p => quarterTurn (imUnit 0) (Q p.swap), (contDiff_quarterTurn _).contDiffAt.comp _
      (hQ.comp _ (contDiff_snd.prodMk contDiff_fst).contDiffAt), fun p => hn _ _, fun v => ?_, a, b,
      ?_⟩
    · rw [(hasFDerivAt_quarterTurn 0 hs).fderiv, hP1]
      simp [smul_smul, mul_comm]
      rfl
    · filter_upwards [hT] with y ⟨⟨h1, h2⟩, ⟨k, hk⟩, m, hm⟩ c
      rw [hP0 h0, Pi.zero_apply] at hk
      have h3 : potential (f y) = ((-k : ℤ) : ℝ) := by push_cast; linarith
      have h4 : potential (f y).swap = Q (f y).swap + ((-m : ℤ) : ℝ) := by push_cast; linarith
      rw [hopfTurn_apply, conj_transportGuess (h3 ▸ Int.fract_intCast _), h3, h4,
        ← quarterTurn_mul, hmul, (conj_quarterTurn _ _).2, (conj_quarterTurn _ _).1,
        signTurn_signTurn, signTurn_signTurn, ← h1 m hm, ← h2 k (by rw [hP0 h0]; exact hk)]
      simp
  · -- the second power is an integer
    have hQ1 := (OffBand.eventually hz' h0).self_of_nhds.2
    refine ⟨fun p => quarterTurn (imUnit 1) (P p), (contDiff_quarterTurn _).contDiffAt.comp _ hP,
      fun p => hn _ _, fun v => ?_, a, b, ?_⟩
    · rw [(hasFDerivAt_quarterTurn 1 hP').fderiv, hQ1]
      simp [smul_smul, mul_comm]
    · filter_upwards [hT] with y ⟨⟨h1, h2⟩, ⟨k, hk⟩, m, hm⟩ c
      rw [hQ0 h0, Pi.zero_apply] at hm
      have h3 : potential (f y).swap = ((-m : ℤ) : ℝ) := by push_cast; linarith
      have h4 : potential (f y) = P (f y) + ((-k : ℤ) : ℝ) := by push_cast; linarith
      rw [hopfTurn_apply, transportGuess, if_pos (h3 ▸ Int.fract_intCast _), h3, h4,
        ← quarterTurn_mul, hmul, hmul, (conj_quarterTurn _ _).1, (conj_quarterTurn _ _).2,
        signTurn_signTurn, signTurn_signTurn, ← h1 m (by rw [hQ0 h0]; exact hm), ← h2 k hk]
      simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A : Form}
  {F : InstantonKnot.QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N} {Ψ : ℍ[ℝ] → ℂ × ℂ}

/-- **The frames are parallel** where the connection is the pullback of the Hopf model. -/
theorem isParallelAt_hopfTurn (h : InstantonKnot.IsReading V G A R F p) (hΨ : ContDiff ℝ ∞ Ψ)
    (hy : p y ∈ V) (hA : ∀ a, A a (p y) = pullModel Ψ a (p y)) (hy' : Ψ (p y) ∈ twoCone)
    {r : N → ℂ × ℂ} (hr : ContinuousAt r y)
    (hrψ : ∀ᶠ z in 𝓝 y, ((r z).1 ^ 2, (r z).2 ^ 2) = Ψ (p z)) (c : ℍ[ℝ]) :
    F.IsParallelAt (fun z => hopfTurn (Ψ (p z))
      (signTurn (rootSign (r z).1) (rootSign (r z).2) c)) y := by
  obtain ⟨w, hw, hw1, hw', a, b, hab⟩ := exists_eq_hopfTurn (f := fun z => Ψ (p z))
    (hΨ.continuous.comp h.contMDiff.continuous).continuousAt hy' hr hrψ
  have hW : ContDiffAt ℝ ∞ (fun x => w (Ψ x)) (p y) := hw.comp (p y) hΨ.contDiffAt
  have hWd := (hW.differentiableAt (by simp)).hasFDerivAt
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  obtain ⟨h1, h2⟩ := h.deriv_comp_eq_zero_of_fderiv (ψ := fun x => w (Ψ x) * signTurn a b c *
    star (w (Ψ x))) hy ((hW.mul contDiffAt_const).mul
      ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contDiffAt.comp _ hW)) fun i => by
    have h3 : fderiv ℝ (fun x => w (Ψ x)) (p y) (p y * imUnit i) =
        -pullModel Ψ i (p y) * w (Ψ (p y)) := by
      have h4 := (hΨ.differentiable (by simp) (p y)).hasFDerivAt
      have h5 : HasFDerivAt (fun x => (Ψ x).swap) _ (p y) :=
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp _ h4
      refine (congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L (p y * imUnit i))
        ((hw.differentiableAt (by simp)).hasFDerivAt.comp (p y) h4).fderiv).trans ((hw' _).trans ?_)
      rw [pullModel, pullTwist, pullTwist, h5.fderiv]
      rfl
    have h4 := ((hWd.mul_const' (signTurn a b c)).mul' hWd.star).fderiv
    refine (congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L (p y * imUnit i)) h4).trans ?_
    simp [h3, hA, Quaternion.star_eq_neg.2 (re_pullModel (Ψ := Ψ) i (p y)), mul_assoc,
      sub_eq_add_neg]
  refine InstantonKnot.MetricBundle.IsParallelAt.congr_of_eventuallyEq ⟨h1, PiLp.ext h2⟩ ?_
  filter_upwards [hab] with z hz using hz c

section Orbifold

open OrbifoldSpace

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [ChartedSpace H X] [T2Space (Cover I X)]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {r : X → ℍ[ℝ]}

omit [ChartedSpace H X] in
/-- Where the connection is the pullback of the Hopf model, the frames extend to smooth ones. -/
private theorem IsSphere.exists_frame (h : IsSphere V G A R F r) (hΨ : ContDiff ℝ ∞ Ψ)
    {ρ : Cover I X → ℂ × ℂ} {y : Cover I X} (h1 : ∀ᶠ z in 𝓝 y, r (proj z) ∈ V →
      ContinuousAt ρ z ∧ ((ρ z).1 ^ 2, (ρ z).2 ^ 2) = Ψ (r (proj z)) ∧
        Ψ (r (proj z)) ∈ twoCone ∧ ∀ a, A a (r (proj z)) = pullModel Ψ a (r (proj z))) :
    ∃ P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ᶠ z in 𝓝 y, (∀ q, F.cover.IsSmoothAt (fun z => P z q) z) ∧
      (r (proj z) ∈ V → P z = (signTurn (rootSign (ρ z).1) (rootSign (ρ z).2)).trans
        (hopfTurn (Ψ (r (proj z))))) := by
  obtain ⟨P, hP⟩ := h.isThin.exists_parallelFrame (F := F.cover) (x := y)
    (P := fun z => (signTurn (rootSign (ρ z).1) (rootSign (ρ z).2)).trans
      (hopfTurn (Ψ (r (proj z))))) <| h1.eventually_nhds.mono fun z hz hzV =>
        have h2 := hz.self_of_nhds (not_not.1 hzV)
        isParallelAt_hopfTurn h.isReading hΨ (not_not.1 hzV) h2.2.2.2 h2.2.2.1 h2.1
          ((hz.and (h.isThin.isClosed.isOpen_compl.mem_nhds hzV)).mono fun w hw =>
            (hw.1 (not_not.1 hw.2)).2.1)
  exact ⟨P, hP.mono fun z hz => ⟨fun q => (hz.1 q).1, fun hzV => (hz.2 (not_not.2 hzV)).symm⟩⟩

/-- **The bundle of a pullback of the Hopf model** is that of the two functions. -/
theorem IsSphere.exists_isHopfBy (h : IsSphere V G (pullModel Ψ) R F r) (hΨ : ContDiff ℝ ∞ Ψ)
    (hV : ∀ x ∈ V, Ψ x ∈ twoCone) (hψ : IsHopfSpace I fun x => Ψ (r x)) :
    ∃ U, F.IsHopfBy (fun x => Ψ (r x)) U := by
  refine QuaternionBundle.exists_isHopfBy (D := r ⁻¹' V) (U₀ := fun x => hopfTurn (Ψ (r x))) ?_
    (fun y hy => hψ.mem_regular_iff.1 hy) (fun x _ => hopfTurn_map_mul _) fun x => ?_
  · have h1 := h.isThin.dense_compl
    rwa [compl_compl] at h1
  · obtain ⟨W, ρ, hxW, hρ, -⟩ := hψ.exists_isRoot (lift x)
    obtain ⟨P, hP⟩ := h.exists_frame hΨ (y := lift x) <| eventually_of_mem
      (hρ.isOpen.mem_nhds hxW) fun z hz hzV => ⟨hρ.contMDiffOn.continuousOn.continuousAt
        (hρ.isOpen.mem_nhds hz), hρ.sq_eq hz, hV _ hzV, fun _ => rfl⟩
    obtain ⟨W', hW', hWo, hxW'⟩ := eventually_nhds_iff.1 (hP.and (hρ.isOpen.mem_nhds hxW))
    exact ⟨W', ρ, P, hxW', ⟨hWo, hρ.contMDiffOn.mono fun z hz => (hW' z hz).2,
      fun {y} hy => hρ.sq_eq (hW' y hy).2⟩, fun p y hy => (hW' y hy).1.1 p,
        fun y hy => (hW' y hy).1.2⟩

/-- **Other functions.**  A bundle which is a pullback of the Hopf model over an open part is there
that of all functions `ψ` which differ from the given ones by squares.  Their roots `s` need only be
continuous where the connection lives. -/
theorem IsSphere.exists_isHopfBy_of_sq_mul (h : IsSphere V G A R F r) (O : Opens X)
    (hΨ : ContDiff ℝ ∞ Ψ) (hA : ∀ x ∈ O, r x ∈ V → ∀ a, A a (r x) = pullModel Ψ a (r x))
    (hV : ∀ x ∈ O, r x ∈ V → Ψ (r x) ∈ twoCone) {ψ s : O → ℂ × ℂ} (hψ : IsHopfSpace I ψ)
    (hs : ∀ x : O, r x ∈ V → ContinuousAt s x) (hsψ : ∀ x : O, r x ∈ V →
      ((s x).1 ^ 2 * (ψ x).1, (s x).2 ^ 2 * (ψ x).2) = Ψ (r x)) :
    ∃ U, (F.onPart O).IsHopfBy ψ U := by
  have hi : Topology.IsOpenEmbedding (Subtype.val : coverOver I O → Cover I X) :=
    (coverOver I O).isOpenEmbedding'
  choose c hc using exists_rootSign_eq_one
  refine QuaternionBundle.exists_isHopfBy (D := {x : O | r x ∈ V})
    (U₀ := fun x => (signTurn (rootSign ((s x).1 * c (ψ x).1))
      (rootSign ((s x).2 * c (ψ x).2))).trans (hopfTurn (Ψ (r x)))) ?_
    (fun y hy => hψ.mem_regular_iff.1 hy) (fun x _ p q => ?_) fun x => ?_
  · have h1 := h.isThin.dense_compl
    rw [compl_compl] at h1
    exact h1.preimage hi.isOpenMap
  · simp only [LinearIsometryEquiv.trans_apply, signTurn_map_mul, hopfTurn_map_mul]
  · obtain ⟨W, ρ, hxW, hρ, -⟩ := hψ.exists_isRoot (lift x)
    let σ (z : Cover I O) : ℂ × ℂ := ((s (proj z)).1 * (ρ z).1, (s (proj z)).2 * (ρ z).2)
    have hσ (z : Cover I O) : Function.extend Subtype.val σ 0 z.1 = σ z :=
      Subtype.val_injective.extend_apply σ 0 z
    have h1 : Subtype.val '' W ∈ 𝓝 (lift (I := I) x).1 :=
      hi.isOpenMap.image_mem_nhds (hρ.isOpen.mem_nhds hxW)
    obtain ⟨P, hP⟩ := h.exists_frame hΨ (ρ := Function.extend Subtype.val σ 0) <|
      eventually_of_mem h1 <| by
        rintro _ ⟨z, hz, rfl⟩ hzV
        refine ⟨hi.continuousAt_iff.1 ?_, ?_, hV _ z.2 hzV, hA _ z.2 hzV⟩
        · have h2 := hρ.contMDiffOn.continuousOn.continuousAt (hρ.isOpen.mem_nhds hz)
          have h3 : ContinuousAt (fun w : Cover I O => s (proj w)) z :=
            (hs (proj (I := I) z) hzV).comp continuous_proj.continuousAt
          exact ((h3.fst.mul h2.fst).prodMk (h3.snd.mul h2.snd)).congr
            (.of_forall fun w => (hσ w).symm)
        · rw [hσ]
          refine Eq.trans ?_ (hsψ (proj (I := I) z) hzV)
          rw [← hρ.sq_eq hz]
          simp only [σ, mul_pow]
    obtain ⟨W', hW', hWo, hxW'⟩ := eventually_nhds_iff.1
      ((continuous_subtype_val.continuousAt.eventually hP).and (hρ.isOpen.mem_nhds hxW))
    refine ⟨W', ρ, fun z => P z.1, hxW', ⟨hWo, hρ.contMDiffOn.mono fun z hz => (hW' z hz).2,
      fun {y} hy => hρ.sq_eq (hW' y hy).2⟩, fun p y hy => ?_, fun y hy hyD => ?_⟩
    · exact ((F.cover.isIdentification_pull (Manifold.isLocalDiffeomorph_subtype_val _)
        (e := (coverOver I O).openPartialHomeomorphSubtypeCoe ⟨y⟩) fun _ _ =>
          rfl).isSmoothAt_comp_iff trivial).2 ((hW' y hy).1.1 p)
    · refine ((hW' y hy).1.2 hyD).trans (LinearIsometryEquiv.ext fun p => ?_)
      have h2 := hρ.sq_eq (hW' y hy).2
      have h3 : (s (proj y)).1 ≠ 0 ∧ (s (proj y)).2 ≠ 0 := by
        have h3 := hV _ (proj y).2 hyD
        rw [← hsψ _ hyD] at h3
        exact ⟨fun h4 => h3.1 (by simp [h4]), fun h4 => h3.2.1 (by simp [h4])⟩
      have h4 : signTurn (rootSign (σ y).1) (rootSign (σ y).2) p =
          signTurn (rootSign ((s (proj y)).1 * c (ψ (proj y)).1))
            (rootSign ((s (proj y)).2 * c (ψ (proj y)).2))
              (signTurn (rootSign (ρ y).1) (rootSign (ρ y).2) p) := by
        rw [signTurn_signTurn, ← rootSign_mul_of_sq_eq h3.1 ((congrArg Prod.fst h2).trans
          (hc _).1.symm) (hc _).2, ← rootSign_mul_of_sq_eq h3.2 ((congrArg Prod.snd h2).trans
            (hc _).1.symm) (hc _).2]
      rw [hσ]
      exact congrArg (hopfTurn (Ψ (r (proj y.1)))) h4

/-- **A bundle which is a pullback of the Hopf model** over an open part is there that of the two
functions. -/
theorem IsSphere.exists_isHopfBy_onPart (h : IsSphere V G A R F r) (O : Opens X)
    (hΨ : ContDiff ℝ ∞ Ψ) (hA : ∀ x ∈ O, r x ∈ V → ∀ a, A a (r x) = pullModel Ψ a (r x))
    (hV : ∀ x ∈ O, r x ∈ V → Ψ (r x) ∈ twoCone) (hψ : IsHopfSpace I fun x : O => Ψ (r x)) :
    ∃ U, (F.onPart O).IsHopfBy (fun x => Ψ (r x)) U :=
  h.exists_isHopfBy_of_sq_mul O hΨ hA hV hψ (s := fun _ => 1) (fun _ _ => continuousAt_const)
    fun _ _ => by simp

end Orbifold

end FurtherProofs.Orbifold
