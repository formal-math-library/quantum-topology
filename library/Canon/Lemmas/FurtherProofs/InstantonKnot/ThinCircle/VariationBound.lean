/-
The curvature of a flat connection moved along a form with an anti-self-dual derivative.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FlatShell
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.HarmonicForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellBound

/-!
# The curvature of `A + h a` around a thin circle

Let `A` be a connection form that is flat on a shell around a thin circle, and let `a` be a one-form
whose covariant derivative `d_A a` is anti-self-dual there. The curvature of `A + h a` is `h d_A a`
up to terms of order `h ^ 2`. Since `d_A a` obeys the mean value inequality, the curvature at a
point of the shell is bounded by the energy of the shell and a term of order `h ^ 4`.

## Main definitions

* `FurtherProofs.InstantonKnot.FlatTube.oneForm`: a one-form in the coordinates of a tube.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.exists_curvatureSq_form_add_le`: the curvature at the
  centre of a ball;
* `FurtherProofs.InstantonKnot.FlatTube.exists_isShellBound_add`: the bound on shells.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace selfDual curvatureSq)
open FurtherProofs.PropertyP.Local (formCurvature)

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ}

/-- A one-form in the coordinates of a tube. -/
def oneForm (U : FlatTube T ℓ c σ ρ) (F : QuaternionBundle T) (a : M → FormSpace)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ] :=
  U.form F a x - U.form F 0 x

variable (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T} {A a : M → FormSpace}
  {x : EuclideanSpace ℝ (Fin 4)}

/-- The components of a one-form in the coordinates of a tube. -/
theorem oneForm_single (hx : tubePoint x ∈ tubeDomain σ ρ) (i : Fin 4) :
    U.oneForm F a x (EuclideanSpace.single i 1) =
      c • F.forms.read U.gauge a (U.map (tubePoint x)) i := by
  have h1 : F.forms.read U.gauge (0 : M → FormSpace) (U.map (tubePoint x)) i = 0 := by
    simp [MetricBundle.read]
  rw [oneForm, sub_apply, U.form_single hx, U.form_single hx, ← smul_sub,
    QuaternionBundle.localForm_eq, QuaternionBundle.localForm_eq, h1, zero_add,
    add_sub_cancel_right]

omit [FiniteDimensional ℝ E] in
/-- The form of a sum. -/
theorem form_add_smul (h : ℝ) : U.form F (A + h • a) = U.form F A + h • U.oneForm F a := by
  funext x
  have h1 (B : M → FormSpace) (i : Fin 4) : U.form F B x (EuclideanSpace.single i 1) =
      c • ∑ j, T.turn U.gauge (U.map (tubePoint x)) i j • (F.potential U.gauge j
        (U.map (tubePoint x)) + F.turn U.gauge (U.map (tubePoint x)) (B (U.map (tubePoint x)) j)) :=
    (_root_.sum_apply _ _ _).trans (by simp [PiLp.single_apply])
  refine clm_ext_single fun i => ?_
  simp only [oneForm, Pi.add_apply, add_apply, Pi.smul_apply, smul_apply, sub_apply, h1,
    PiLp.add_apply, PiLp.smul_apply, map_add, map_smul, smul_add, Finset.sum_add_distrib,
    Pi.zero_apply, PiLp.zero_apply, map_zero, add_zero,
    Finset.smul_sum, add_sub_cancel_left, smul_comm h]
  abel

/-- The form of a one-form is smooth. -/
theorem contDiffAt_oneForm (ha : F.IsConnection a) (hx : tubePoint x ∈ tubeDomain σ ρ) :
    ContDiffAt ℝ ∞ (U.oneForm F a) x :=
  have h := (isOpen_preimage_tubeDomain σ ρ).mem_nhds hx
  ((U.isConnectionOn_form ha).contDiffOn.contDiffAt h).sub
    ((U.isConnectionOn_form QuaternionBundle.isConnection_zero).contDiffOn.contDiffAt h)

variable [BoundarylessManifold I M]

/-- **The covariant derivative in the coordinates of a tube.** -/
theorem covDerivForm_oneForm (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hx : tubePoint x ∈ tubeDomain σ ρ) (i j : Fin 4) :
    covDerivForm (U.form F A) (U.oneForm F a) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = c ^ 2 • PropertyP.rotated (T.turn U.gauge (U.map (tubePoint x)))
        (fun p q => F.turn U.gauge (U.map (tubePoint x))
          (F.covExtDeriv A a p q (U.map (tubePoint x)))) i j := by
  have h := (isOpen_preimage_tubeDomain σ ρ).mem_nhds hx
  have hA' := (U.isConnectionOn_form hA).contDiffOn.contDiffAt h
  have h1 := formCurvature_add_eq (hA'.differentiableAt (by simp))
    ((U.contDiffAt_oneForm ha hx).differentiableAt (by simp)) (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)
  have h2 := U.form_add_smul (F := F) (A := A) (a := a) 1
  have h0 : (1 : ℝ) • U.oneForm F a = U.oneForm F a := funext fun x => one_smul ℝ (U.oneForm F a x)
  rw [one_smul, h0] at h2
  rw [← h2, U.formCurvature_form (hA.add ha) hx, U.formCurvature_form hA hx,
    ← QuaternionBundle.sum_turn_curvature ((hA.add ha).1.isDiffAt _),
    ← QuaternionBundle.sum_turn_curvature (hA.1.isDiffAt _), U.oneForm_single hx,
    U.oneForm_single hx] at h1
  have h3 (p q) : F.curvature (A + a) p q (U.map (tubePoint x)) = _ :=
    QuaternionBundle.curvature_add (hA.1.isDiffAt _) (ha.1.isDiffAt _) p q
  simp only [h3, map_add, smul_add, Finset.sum_add_distrib] at h1
  have h4 : ∑ p, ∑ q, (T.turn U.gauge (U.map (tubePoint x)) i p *
      T.turn U.gauge (U.map (tubePoint x)) j q) • F.turn U.gauge (U.map (tubePoint x))
        ⁅a (U.map (tubePoint x)) p, a (U.map (tubePoint x)) q⁆ =
      ⁅F.forms.read U.gauge a (U.map (tubePoint x)) i, F.forms.read U.gauge a
        (U.map (tubePoint x)) j⁆ := QuaternionBundle.sum_turn_lie F U.gauge _ _ _ i j
  have h5 (u v : ℍ[ℝ]) : ⁅c • u, c • v⁆ = c ^ 2 • ⁅u, v⁆ := by
    simp only [Ring.lie_def, smul_mul_smul_comm, smul_sub, sq]
  rw [h4, h5] at h1
  exact (add_left_cancel (add_right_cancel h1)).symm

/-- The covariant derivative is anti-self-dual in the coordinates of a tube if it is so. -/
theorem selfDual_covDerivForm_oneForm (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hx : tubePoint x ∈ tubeDomain σ ρ)
    (h : ∀ i, selfDual (fun p q => F.covExtDeriv A a p q (U.map (tubePoint x))) i = 0) (i : Fin 3) :
    selfDual (fun p q => covDerivForm (U.form F A) (U.oneForm F a) x (EuclideanSpace.single p 1)
      (EuclideanSpace.single q 1)) i = 0 := by
  have hs (p q) : F.covExtDeriv A a p q (U.map (tubePoint x)) =
      -F.covExtDeriv A a q p (U.map (tubePoint x)) := by
    have h1 (p q) := QuaternionBundle.curvature_add (hA.1.isDiffAt (U.map (tubePoint x)))
      (ha.1.isDiffAt _) p q
    have h2 := h1 p q
    rw [F.curvature_swap, F.curvature_swap A, h1, Ring.lie_def, ← neg_sub (_ * _), ← Ring.lie_def,
      neg_add, neg_add, neg_neg] at h2
    exact (add_left_cancel (add_right_cancel h2)).symm
  have h1 := PropertyP.selfDual_rotated (T.turn_mem U.gauge (U.map (tubePoint x)))
    (F := fun p q => F.turn U.gauge (U.map (tubePoint x))
      (F.covExtDeriv A a p q (U.map (tubePoint x)))) (fun p q => by rw [hs, map_neg])
    (fun i => by rw [selfDual, ← map_add]; exact (congrArg _ (h i)).trans (map_zero _)) i
  simp only [U.covDerivForm_oneForm hA ha hx]
  rw [selfDual] at h1 ⊢
  rw [← smul_add, h1, smul_zero]

omit [BoundarylessManifold I M] in
/-- The bracket of a one-form with itself in the coordinates of a tube. -/
theorem sum_norm_lie_oneForm_le (hx : tubePoint x ∈ tubeDomain σ ρ) :
    ∑ i, ∑ j, ‖⁅U.oneForm F a x (EuclideanSpace.single i 1),
      U.oneForm F a x (EuclideanSpace.single j 1)⁆‖ ^ 2 ≤
        4 * (c ^ 2 * ‖a (U.map (tubePoint x))‖ ^ 2) ^ 2 := by
  set b := F.forms.read U.gauge a (U.map (tubePoint x))
  have hb : ‖b‖ = ‖a (U.map (tubePoint x))‖ := (F.forms.turn U.gauge _).norm_map _
  have h1 (u v : ℍ[ℝ]) : ‖⁅c • u, c • v⁆‖ ^ 2 ≤ 4 * ((c ^ 2 * ‖u‖ ^ 2) * (c ^ 2 * ‖v‖ ^ 2)) := by
    have h2 : ‖⁅c • u, c • v⁆‖ ≤ 2 * (‖c • u‖ * ‖c • v‖) := by
      rw [Ring.lie_def]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul]
      ring
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, ← sq_abs c]
    ring
  rw [← hb, PiLp.norm_sq_eq_of_L2, sq (c ^ 2 * _), Finset.mul_sum, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [U.oneForm_single hx, U.oneForm_single hx]
  exact h1 _ _

/-- **The curvature of `A + h a`** where `A` is flat: up to terms of second order it is the
covariant derivative of `a`. -/
theorem curvatureSq_form_add_le (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hx : tubePoint x ∈ tubeDomain σ ρ) (hF : ∀ i j, F.curvature A i j (U.map (tubePoint x)) = 0)
    (h : ℝ) : curvatureSq (U.form F (A + h • a)) x ≤
        2 * h ^ 2 * covDerivSq (U.form F A) (U.oneForm F a) x +
          8 * h ^ 4 * (c ^ 2 * ‖a (U.map (tubePoint x))‖ ^ 2) ^ 2 ∧
      h ^ 2 * covDerivSq (U.form F A) (U.oneForm F a) x ≤
        2 * curvatureSq (U.form F (A + h • a)) x +
          8 * h ^ 4 * (c ^ 2 * ‖a (U.map (tubePoint x))‖ ^ 2) ^ 2 := by
  have hn := (isOpen_preimage_tubeDomain σ ρ).mem_nhds hx
  have hA' := ((U.isConnectionOn_form hA).contDiffOn.contDiffAt hn).differentiableAt (by simp)
  have ha' := (U.contDiffAt_oneForm ha hx).differentiableAt (by simp)
  have h1 (i j : Fin 4) : formCurvature (U.form F (A + h • a)) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) =
      h • covDerivForm (U.form F A) (U.oneForm F a) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + h ^ 2 • ⁅U.oneForm F a x (EuclideanSpace.single i 1),
          U.oneForm F a x (EuclideanSpace.single j 1)⁆ := by
    rw [U.form_add_smul, formCurvature_add_eq hA' (ha'.const_smul h), U.formCurvature_form hA hx,
      ← QuaternionBundle.sum_turn_curvature (hA.1.isDiffAt _), covDerivForm, covDerivForm,
      fderiv_const_smul ha']
    simp only [hF, map_zero, smul_zero, Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_apply,
      Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_smul, sq, smul_sub, smul_add]
  have h2 := U.sum_norm_lie_oneForm_le (F := F) (a := a) hx
  have h3 (u v : ℍ[ℝ]) : ‖h • u + h ^ 2 • v‖ ^ 2 ≤ 2 * h ^ 2 * ‖u‖ ^ 2 + 2 * h ^ 4 * ‖v‖ ^ 2 ∧
      h ^ 2 * ‖u‖ ^ 2 ≤ 2 * ‖h • u + h ^ 2 • v‖ ^ 2 + 2 * h ^ 4 * ‖v‖ ^ 2 := by
    have h4 (p q : ℍ[ℝ]) : ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2 := by
      have := parallelogram_law_with_norm ℝ p q
      nlinarith [mul_self_nonneg ‖p - q‖]
    have hu : ‖h • u‖ ^ 2 = h ^ 2 * ‖u‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hv : ‖h ^ 2 • v‖ ^ 2 = h ^ 4 * ‖v‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h5 := h4 (h • u) (h ^ 2 • v)
    have h6 := h4 (h • u + h ^ 2 • v) (-(h ^ 2 • v))
    rw [add_neg_cancel_right, norm_neg] at h6
    rw [hu, hv] at h5 h6
    constructor <;> linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * h ^ 4)
  simp only [Finset.mul_sum] at h4
  simp only [curvatureSq, covDerivSq, h1, Finset.mul_sum]
  constructor
  · refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h3 _ _).1).trans ?_
    simp only [Finset.sum_add_distrib]
    linarith
  · refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h3 _ ⁅U.oneForm F a x
      (EuclideanSpace.single i 1), U.oneForm F a x (EuclideanSpace.single j 1)⁆).2).trans ?_
    simp only [Finset.sum_add_distrib]
    linarith

variable (I M) in
/-- **The curvature of `A + h a`** at the centre of a ball on which `A` is flat and the covariant
derivative of `a` is anti-self-dual. -/
theorem exists_curvatureSq_form_add_le : ∃ C : ℝ, 0 < C ∧ ∀ {T : MetricFrame I M 4} {ℓ c σ ρ : ℝ}
    (U : FlatTube T ℓ c σ ρ) {F : QuaternionBundle T} {A a : M → FormSpace}
    {x : EuclideanSpace ℝ (Fin 4)} {R N h : ℝ}, 0 < R → F.IsConnection A → F.IsConnection a →
    (∀ z ∈ closedBall x R, tubePoint z ∈ tubeDomain σ ρ ∧
      (∀ i j, F.curvature A i j (U.map (tubePoint z)) = 0) ∧
      (∀ i, selfDual (fun i j => F.covExtDeriv A a i j (U.map (tubePoint z))) i = 0) ∧
      8 * h ^ 4 * (c ^ 2 * ‖a (U.map (tubePoint z))‖ ^ 2) ^ 2 ≤ N) →
    R ^ 4 * curvatureSq (U.form F (A + h • a)) x ≤
      C * ((∫ z in ball x R, curvatureSq (U.form F (A + h • a)) z) + R ^ 4 * N) := by
  obtain ⟨C, hC, hle⟩ := exists_covDerivSq_le
  set V := volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨4 * C + 2 * C * V + 1, by positivity, ?_⟩
  intro T ℓ c σ ρ U F A a x R N h hR hA ha hz
  have hs : closedBall x R ⊆ tubePoint ⁻¹' tubeDomain σ ρ := fun z h => (hz z h).1
  have hn : ContDiffOn ℝ ∞ (U.form F A) (closedBall x R) :=
    (U.isConnectionOn_form hA).contDiffOn.mono hs
  have hn' : ContDiffOn ℝ ∞ (U.oneForm F a) (closedBall x R) := fun z h =>
    (U.contDiffAt_oneForm ha (hs h)).contDiffWithinAt
  have hflat (z) (h : z ∈ ball x R) (v w) : formCurvature (U.form F A) z v w = 0 := by
    have h1 := hz z (ball_subset_closedBall h)
    refine formCurvature_eq_zero ?_ v w
    rw [U.curvatureSq_form hA h1.1, mul_right_comm, F.two_mul_energyDensity]
    simp [h1.2.1]
  have h1 := hle hR hn (fun z h v => (U.isConnectionOn_form hA).re z v (hs h)) hn' hflat
    fun z h i => U.selfDual_covDerivForm_oneForm hA ha (hs (ball_subset_closedBall h))
      (hz z (ball_subset_closedBall h)).2.2.1 i
  have h2 (z) (hzB : z ∈ closedBall x R) :=
    U.curvatureSq_form_add_le hA ha (hs hzB) (hz z hzB).2.1 h
  have hi := PropertyP.integrableOn_curvatureSq (A := U.form F (A + h • a)) hR
    ((U.isConnectionOn_form (hA.add (ha.const_smul h))).contDiffOn.mono hs)
  have h3 : h ^ 2 * ∫ z in ball x R, covDerivSq (U.form F A) (U.oneForm F a) z ≤
      2 * (∫ z in ball x R, curvatureSq (U.form F (A + h • a)) z) + R ^ 4 * V * N := by
    have h4 : volume.real (ball x R) = R ^ 4 * V := by
      rw [measureReal_def, Measure.addHaar_ball volume x hR.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
      rfl
    rw [← integral_const_mul, ← integral_const_mul, ← h4, ← smul_eq_mul (volume.real _),
      ← setIntegral_const,
      ← integral_add (hi.const_mul 2) (integrableOn_const measure_ball_lt_top.ne)]
    refine setIntegral_mono_on ((integrableOn_covDerivSq hR hn hn' hflat).const_mul _)
      ((hi.const_mul 2).add (integrableOn_const measure_ball_lt_top.ne)) measurableSet_ball
      fun z hzB => (h2 z (ball_subset_closedBall hzB)).2.trans ?_
    linarith [(hz z (ball_subset_closedBall hzB)).2.2.2]
  have h4 := (h2 x (mem_closedBall_self hR.le)).1
  have h5 := (hz x (mem_closedBall_self hR.le)).2.2.2
  have hN : 0 ≤ N := le_trans (by positivity) h5
  have hW : 0 ≤ ∫ z in ball x R, curvatureSq (U.form F (A + h • a)) z :=
    integral_nonneg (PropertyP.curvatureSq_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_right h5 _))
    (by positivity : 0 ≤ R ^ 4)
  have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * h ^ 2)
  have h8 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * C)
  have h9 : 0 ≤ (2 * C * V + 1) * ∫ z in ball x R, curvatureSq (U.form F (A + h • a)) z := by
    positivity
  have h10 : 0 ≤ 4 * C * (R ^ 4 * N) := by positivity
  linarith

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M]

variable (I M) in
/-- **Shells for `A + h a`**, where `A` is flat and the covariant derivative of `a` is
anti-self-dual on a tube. -/
theorem exists_isShellBound_add : ∃ K : ℝ, ∀ {T : MetricFrame I M 4} {ℓ c ρ r₀ r D h : ℝ}
    (U : FlatTube T ℓ c (-1) ρ) (F : QuaternionBundle T) {A a : M → FormSpace},
    0 < c → 0 < r → r₀ < ρ → r₀ ≤ ℓ → F.IsConnection A → F.IsConnection a →
    (∀ x ∈ U.core r₀, x ∉ U.core r → ∀ i j, F.curvature A i j x = 0) →
    (∀ x ∈ U.core r₀, x ∉ U.core r → ∀ i, selfDual (fun i j => F.covExtDeriv A a i j x) i = 0) →
    (∀ x ∈ U.core r₀, x ∉ U.core r → (c * r₀) ^ 2 * ‖a x‖ ^ 2 ≤ D) →
    ∀ s, 2 * r ≤ s → 32 * s ≤ r₀ → ∀ e,
      ∫ x in U.core (32 * s) \ U.core (s / 2), F.energyDensity (A + h • a) x ∂T.volume ≤ e →
      ∃ φ : ℝ → ℝ, U.IsShellBound F (A + h • a) s φ ∧
        (∀ x, φ x ^ 2 ≤ K * (e + ℓ / r * D ^ 2 * h ^ 4)) ∧
        s⁻¹ * ∫ x in (0 : ℝ)..ℓ, φ x ^ 2 ≤ K * (e + ℓ / r * D ^ 2 * h ^ 4) := by
  obtain ⟨C, hC, hle⟩ := exists_curvatureSq_form_add_le I M
  refine ⟨32 * C, ?_⟩
  intro T ℓ c ρ r₀ r D h U F A a hc hr hr₀ hℓ hA ha hF hsd hD s hs hs₀ e he
  have hs0 : 0 < s := by linarith
  have hB : F.IsConnection (A + h • a) := hA.add (ha.const_smul h)
  have hE := QuaternionBundle.continuous_energyDensity hB
  obtain ⟨g, hg, hp, hg0, hge, hgi⟩ := U.exists_integral_slices (r := s / 2) (R := 32 * s)
    (by linarith) hc (by linarith) (by linarith) hE (F.energyDensity_nonneg _)
  have hcore (v : ℝ × EuclideanSpace ℝ (Fin 3)) {q : ℝ} (hv : ‖v.2‖ < ρ) (hq : q < ρ) :
      U.map v ∈ U.core q ↔ ‖v.2‖ ≤ q :=
    U.map_mem_core_iff neg_one_lt_zero hq ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv⟩
  -- the energy of the shell
  have hg' : ∫ t in (0 : ℝ)..ℓ, g t ≤ e := by
    have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
    rw [hge]
    refine (setIntegral_mono_set (hE.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn (ae_of_all _ (F.energyDensity_nonneg _))
        (LE.le.eventuallyLE ?_)).trans he
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_image_of_mem _ hv.2.le, fun h1 => not_le_of_gt hv.1
      ((hcore v (by linarith [hv.2]) (by linarith)).1 h1)⟩
  set W : ℝ → ℝ := fun t => ∫ u in (t - s / 2)..(t + s / 2), g u
  have hW : Continuous W := continuous_integral_window hg _
  have hW0 (t) : 0 ≤ W t := intervalIntegral.integral_nonneg (by linarith) fun u _ => hg0 u
  have hWe (t) : W t ≤ e := (integral_window_le hg hp hg0 (by positivity) (by linarith) t).trans hg'
  have hℓr : 1 ≤ ℓ / r := (one_le_div hr).2 (by linarith)
  have hD0 : 0 ≤ D ^ 2 * h ^ 4 := by positivity
  have hsq (t) : √(32 * C * (W t + D ^ 2 * h ^ 4)) ^ 2 = 32 * C * (W t + D ^ 2 * h ^ 4) :=
    Real.sq_sqrt (mul_nonneg (by positivity) (add_nonneg (hW0 t) hD0))
  refine ⟨fun t => √(32 * C * (W t + D ^ 2 * h ^ 4)), ⟨((hW.add_const _).const_mul _).sqrt,
    fun {v} hv hv' i j => Real.le_sqrt_of_sq_le ?_⟩, fun t => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, tubePoint x = v := tubeEquiv.surjective v
    have hS (z) (hz : z ∈ closedBall x (s / 2)) : tubePoint z ∈ tubeDomain (s / 2) (32 * s) := by
      have h1 := (le_max_right _ _).trans ((dist_tubePoint_le z x).trans hz)
      have h2 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.trans_le h1))
      exact ⟨by linarith, by linarith⟩
    have hS' (z) (hz : z ∈ closedBall x (s / 2)) : tubePoint z ∈ tubeDomain (-1) ρ :=
      ⟨neg_one_lt_zero.trans_le (norm_nonneg _), (hS z hz).2.trans (by linarith)⟩
    have hr₀0 : 0 < r₀ := by linarith
    have h1 := hle U (F := F) (A := A) (a := a) (x := x) (R := s / 2)
      (N := 8 * h ^ 4 * (D / r₀ ^ 2) ^ 2) (h := h) (by positivity) hA ha fun z hz => by
        have h2 : U.map (tubePoint z) ∈ U.core r₀ :=
          mem_image_of_mem _ ((hS z hz).2.le.trans hs₀)
        have h3 : U.map (tubePoint z) ∉ U.core r := fun h3 =>
          not_le_of_gt (hS z hz).1 (((hcore _ (hS' z hz).2 (by linarith)).1 h3).trans (by linarith))
        refine ⟨hS' z hz, hF _ h2 h3, hsd _ h2 h3, ?_⟩
        have h4 := hD _ h2 h3
        have h5 : c ^ 2 * ‖a (U.map (tubePoint z))‖ ^ 2 ≤ D / r₀ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        gcongr
    have h2 : ∫ z in ball x (s / 2), PropertyP.curvatureSq (U.form F (A + h • a)) z ≤
        2 * W (tubePoint x).1 := by
      obtain ⟨hi, h2⟩ := hgi ((tubePoint x).1 - s / 2) ((tubePoint x).1 + s / 2) (by linarith)
      have hm : MeasurableEmbedding tubePoint := tubeEquiv.toHomeomorph.measurableEmbedding
      simp only [W]
      rw [← h2, ← measurePreserving_tubePoint.setIntegral_preimage_emb hm, ← integral_const_mul]
      refine (setIntegral_congr_fun measurableSet_ball fun z hz => ?_).trans_le
        (setIntegral_mono_set
          (((measurePreserving_tubePoint.integrableOn_comp_preimage hm).2 hi).const_mul 2)
          (.of_forall fun z => ?_) (LE.le.eventuallyLE fun z hz => ?_))
      · rw [U.curvatureSq_form hB (hS' z (ball_subset_closedBall hz)), mul_assoc]
      · exact mul_nonneg zero_le_two (mul_nonneg (by positivity) (F.energyDensity_nonneg _ _))
      · have h1 := abs_lt.1 ((le_max_left _ _).trans_lt ((dist_tubePoint_le z x).trans_lt hz))
        exact ⟨⟨by linarith, by linarith⟩, hS z (ball_subset_closedBall hz)⟩
    have h3 : ‖F.curvature (A + h • a) i j (U.map (tubePoint x))‖ ^ 2 ≤
        2 * F.energyDensity (A + h • a) (U.map (tubePoint x)) := by
      rw [F.two_mul_energyDensity]
      exact (Finset.single_le_sum (f := fun j => ‖F.curvature (A + h • a) i j _‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ‖F.curvature (A + h • a) i j _‖ ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
    rw [U.curvatureSq_form hB (hS' x (mem_closedBall_self (by positivity)))] at h1
    have h4 : (s / 2) ^ 4 * (8 * h ^ 4 * (D / r₀ ^ 2) ^ 2) ≤ 2 * (D ^ 2 * h ^ 4) := by
      have h5 : (s / r₀) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hr₀0).2 (by linarith))
      have h6 : (s / 2) ^ 4 * (8 * h ^ 4 * (D / r₀ ^ 2) ^ 2) =
          1 / 2 * ((s / r₀) ^ 4 * (D ^ 2 * h ^ 4)) := by
        field_simp
        ring
      rw [h6]
      nlinarith
    calc _ = (c * s) ^ 4 * ‖F.curvature (A + h • a) i j (U.map (tubePoint x))‖ ^ 2 := by ring
      _ ≤ (c * s) ^ 4 * (2 * F.energyDensity (A + h • a) (U.map (tubePoint x))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 16 * ((s / 2) ^ 4 * (2 * c ^ 4 *
          F.energyDensity (A + h • a) (U.map (tubePoint x)))) := by ring
      _ ≤ 16 * (C * (2 * W (tubePoint x).1 + 2 * (D ^ 2 * h ^ 4))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h4) hC.le))
          (by norm_num)
      _ = _ := by ring
  · rw [hsq]
    refine mul_le_mul_of_nonneg_left (add_le_add (hWe t) ?_) (by positivity)
    rw [mul_assoc]
    exact le_mul_of_one_le_left hD0 hℓr
  · simp only [hsq]
    have hi (a b : ℝ) : IntervalIntegrable W volume a b := hW.intervalIntegrable a b
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi _ _) (by simp),
      integral_integral_window hg hp, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h1 : s⁻¹ * (32 * C * (2 * (s / 2) * (∫ t in (0)..ℓ, g t) + ℓ * (D ^ 2 * h ^ 4))) =
        32 * C * ((∫ t in (0)..ℓ, g t) + ℓ / s * (D ^ 2 * h ^ 4)) := by
      field_simp
    rw [h1, mul_assoc (ℓ / r)]
    refine mul_le_mul_of_nonneg_left (add_le_add hg' (mul_le_mul_of_nonneg_right ?_ hD0))
      (by positivity)
    exact div_le_div_of_nonneg_left (by linarith) hr (by linarith)

end FurtherProofs.InstantonKnot.FlatTube
