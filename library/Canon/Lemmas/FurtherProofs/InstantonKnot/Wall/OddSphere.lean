/-
The curvature of a connection on a sphere over which the bundle is odd.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TwoDiscs
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# Spheres over which the bundle is odd

A sphere in a manifold is given by two discs which agree on the circle.  A bundle of quaternion
algebras is odd over it if the change of gauge along the circle is the conjugation with a path of
unit quaternions that changes its sign.  Then the curvature of every connection is large on the
sphere.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.pi_le_integral_norm_curvature`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Metric Real
open Complex (exp)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {k l : T.Index}

omit [FiniteDimensional ℝ E] in
/-- Turned coefficients on a turned family. -/
private theorem sum_turn_smul_sum_turn {V : Type*} [AddCommGroup V] [Module ℝ V] (k : T.Index)
    (x : M) (c : Fin n → ℝ) (g : Fin n → V) :
    ∑ i, (∑ j, T.turn k x i j * c j) • ∑ m, T.turn k x i m • g m = ∑ m, c m • g m := by
  have h1 (j : Fin n) : ∑ i, T.turn k x i j • ∑ m, T.turn k x i m • g m = g j := by
    have h := sum_smul_sum_smul (T.turn k x).transpose (T.turn k x) g j
    rw [T.transpose_mul_turn] at h
    exact h.trans (by simp [Matrix.one_apply])
  conv_rhs => enter [2, j]; rw [← h1 j, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]

/-- The coefficients of a vector in the frame of a gauge. -/
private theorem coeff_gaugeFrame (x : T.piece k) (c : Fin n → ℝ) (i : Fin n) :
    (T.isLocalFrameOn_gaugeFrame k).coeff i x
      (∑ j, c j • T.frame j (x : M) : TangentSpace I (x : M)) = ∑ j, T.turn k x i j * c j := by
  have h : (∑ j, c j • T.frame j (x : M) : TangentSpace I (x : M)) =
      (∑ m, (∑ j, T.turn k x m j * c j) • T.gaugeFrame k m x : TangentSpace I x) :=
    (sum_turn_smul_sum_turn k x c fun l => (T.frame l (x : M) : E)).symm
  exact (congrArg ((T.isLocalFrameOn_gaugeFrame k).coeff i x) h).trans
    ((T.isLocalFrameOn_gaugeFrame k).coeff_sum_smul (mem_univ x) _ i)

/-- The connection on a disc in the domain of a gauge, as a connection on the plane. -/
private theorem exists_planeForm [BoundarylessManifold I M] (hA : F.IsConnection A) {φ : ℂ → M}
    (hφ : ContMDiff 𝓘(ℝ, ℂ) I ∞ φ) {u : ℂ → ℂ → Fin n → ℝ}
    (hu : ∀ z w, mfderiv 𝓘(ℝ, ℂ) I φ z w = ∑ i, u z w i • T.frame i (φ z))
    (hk : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ T.source k) :
    ∃ a : ℂ → ℂ →L[ℝ] ℍ[ℝ], ContDiff ℝ ∞ a ∧ (∀ z v, (a z v).re = 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, a z w =
        ∑ i, u z w i • (F.potential k i (φ z) + F.turn k (φ z) (A (φ z) i))) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖planeCurvature a z‖ =
        ‖∑ i, ∑ j, (u z 1 i * u z Complex.I j) • F.curvature A i j (φ z)‖ := by
  classical
  set he := T.isLocalFrameOn_gaugeFrame k
  set W : Set ℂ := φ ⁻¹' T.source k with hWdef
  have hW : IsOpen W := (T.isOpen_source k).preimage hφ.continuous
  let y₀ : T.piece k := ⟨φ 0, hk 0 (by simp)⟩
  let p : ℂ → T.piece k := fun z => if h : φ z ∈ T.piece k then ⟨φ z, h⟩ else y₀
  have hp : ∀ z ∈ W, (p z : M) = φ z := fun z hz => by
    have h : φ z ∈ T.piece k := hz
    simp only [p, dif_pos h]
  have hpφ : ∀ z ∈ W, Subtype.val ∘ p =ᶠ[𝓝 z] φ := fun z hz => by
    filter_upwards [hW.mem_nhds hz] with y hy using hp y hy
  have hpW : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ p z := fun z hz =>
    (ContMDiffAt.subtypeVal_comp_iff (T.piece k) p z).1 ((hφ z).congr_of_eventuallyEq (hpφ z hz))
  -- the derivative in the frame of the gauge
  have hc : ∀ z ∈ W, ∀ (w : ℂ) i, he.coeff i (p z) (mfderiv 𝓘(ℝ, ℂ) I p z w) =
      ∑ j, T.turn k (φ z) i j * u z w j := fun z hz w i => by
    have h1 := mfderiv_comp_apply z ((contMDiff_subtype_val (U := T.piece k) (I := I) (n := ∞)
      (p z)).mdifferentiableAt (by simp)) ((hpW z hz).mdifferentiableAt (by simp)) w
    rw [mfderiv_opens_subtype_val] at h1
    have h2 : (mfderiv 𝓘(ℝ, ℂ) I (Subtype.val ∘ p) z w : E) = mfderiv 𝓘(ℝ, ℂ) I φ z w :=
      congrArg (fun L : ℂ →L[ℝ] E => L w) (hpφ z hz).mfderiv_eq
    have h3 : ∀ y : M, y = φ z → (∑ j, u z w j • (T.frame j y : E)) =
        ∑ j, u z w j • (T.frame j (φ z) : E) := by
      rintro _ rfl
      rfl
    have h4 : (mfderiv 𝓘(ℝ, ℂ) I p z w : E) = ∑ j, u z w j • (T.frame j (p z : M) : E) :=
      h1.symm.trans (h2.trans ((hu z w).trans (h3 _ (hp z hz)).symm))
    rw [← hp z hz]
    exact (congrArg (he.coeff i (p z)) h4).trans (coeff_gaugeFrame (p z) (u z w) i)
  have hB := isConnection_iff.1 hA k
  have hpo : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ p W := fun z hz => (hpW z hz).contMDiffWithinAt
  set b : ℂ → ℂ →L[ℝ] ℍ[ℝ] := PropertyP.formPullback he p (F.localForm k A) with hb
  have hbs : ContDiffOn ℝ ∞ b W := PropertyP.contDiffOn_formPullback hW hpo fun i x => (hB i).1 x
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between (isCompact_closedBall (0 : ℂ) 1) hW hk
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℂ)
    isClosed_closedBall hKL
  have hχb : ∀ z ∈ closedBall (0 : ℂ) 1, (fun y => χ y • b y) =ᶠ[𝓝 z] b := fun z hz => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 z hz] with y hy
    rw [hy, one_smul]
  refine ⟨fun z => χ z • b z, contDiff_iff_contDiffAt.2 fun z => ?_, fun z v => ?_,
    fun z hz w => ?_, fun z hz => ?_⟩
  · by_cases hz : z ∈ W
    · exact χ.contMDiff.contDiff.contDiffAt.smul (hbs.contDiffAt (hW.mem_nhds hz))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hz (hLW h)] with y hy
      rw [hχ0 y hy, zero_smul]
  · have h : (b z v).re = 0 := PropertyP.re_formPullback (fun i x => (hB i).2.1 x) v
    simp [h]
  · have h1 := congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L w) (hχb z hz).eq_of_nhds
    refine h1.trans ?_
    show b z w = _
    rw [hb, PropertyP.formPullback_apply]
    refine (Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·) (hc z (hk z hz) w i) ?_).trans
      (sum_turn_smul_sum_turn k (φ z) (u z w) fun i => F.potential k i (φ z) +
        F.turn k (φ z) (A (φ z) i))
    rw [localForm, hp z (hk z hz)]
  · have h1 : planeCurvature (fun y => χ y • b y) z = planeCurvature b z := by
      simp only [planeCurvature, (hχb z hz).fderiv_eq, (hχb z hz).eq_of_nhds]
    have h2 (i j : Fin n) : PropertyP.curvature he (F.localForm k A) i j (p z) =
        ∑ q, T.turn k (φ z) i q • ∑ r, T.turn k (φ z) j r • F.turn k (φ z)
          (F.curvature A q r (φ z)) := by
      rw [← sum_turn_curvature (hA.1.isDiffAt _), hp z (hk z hz)]
      simp only [Finset.smul_sum, smul_smul]
    rw [h1, planeCurvature_eq, hb, PropertyP.curvature_formPullback hW hpo (fun i x => (hB i).1 x)
      (hk z hz)]
    refine (congrArg norm ?_).trans ((F.turn k (φ z)).norm_map _)
    simp only [map_sum, map_smul]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg₂ (· • ·)
      (congrArg₂ (· * ·) (hc z (hk z hz) 1 i) (hc z (hk z hz) Complex.I j)) (h2 i j)).trans ?_
    have h3 (i : Fin n) : ∑ j, ((∑ m, T.turn k (φ z) i m * u z 1 m) *
        ∑ m, T.turn k (φ z) j m * u z Complex.I m) • ∑ q, T.turn k (φ z) i q •
          ∑ r, T.turn k (φ z) j r • F.turn k (φ z) (F.curvature A q r (φ z)) =
        (∑ m, T.turn k (φ z) i m * u z 1 m) • ∑ q, T.turn k (φ z) i q •
          ∑ r, u z Complex.I r • F.turn k (φ z) (F.curvature A q r (φ z)) := by
      simp only [mul_smul, ← Finset.smul_sum, ← sum_turn_smul_sum_turn k (φ z) (u z Complex.I)]
      refine congrArg _ ((Finset.sum_congr rfl fun j _ => Finset.smul_sum).trans
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => ?_)))
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    simp only [h3]
    refine (sum_turn_smul_sum_turn k (φ z) (u z 1) _).trans ?_
    simp only [Finset.smul_sum, smul_smul]

/-- A vector has one family of coefficients. -/
private theorem sum_smul_congr {V : Type*} [AddCommGroup V] [Module ℝ V] {x : M}
    (hk : x ∈ T.source k) {c d : Fin n → ℝ}
    (h : (∑ j, c j • T.frame j x : TangentSpace I x) = ∑ j, d j • T.frame j x) (g : Fin n → V) :
    ∑ j, c j • g j = ∑ j, d j • g j := by
  rw [← sum_turn_smul_sum_turn k x c, ← sum_turn_smul_sum_turn k x d]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  exact (coeff_gaugeFrame ⟨x, hk⟩ c i).symm.trans ((congrArg
    ((T.isLocalFrameOn_gaugeFrame k).coeff i ⟨x, hk⟩) h).trans (coeff_gaugeFrame ⟨x, hk⟩ d i))

private theorem sub_eq_zero_of_conj {R : Type*} [Ring R] {a b d d' P Q p : R} (hba : b * a = 1)
    (h : d' * a + b * d = 0) (h' : a * (P * p - p * P) * b =
      d * p * b + a * p * d' + (Q * (a * p * b) - a * p * b * Q)) :
    (b * d + b * Q * a - P) * p - p * (b * d + b * Q * a - P) = 0 := by
  have h1 : P * p - p * P = b * (a * (P * p - p * P) * b) * a := by
    rw [← mul_assoc, ← mul_assoc, hba, one_mul, mul_assoc, hba, mul_one]
  have h2 : b * (d * p * b + a * p * d' + (Q * (a * p * b) - a * p * b * Q)) * a =
      b * d * p * (b * a) + b * a * p * (d' * a) + b * Q * a * p * (b * a) -
        b * a * p * (b * Q * a) := by noncomm_ring
  rw [h', h2, hba, eq_neg_of_add_eq_zero_left h, mul_one, mul_one, one_mul] at h1
  have h3 : (b * d + b * Q * a - P) * p - p * (b * d + b * Q * a - P) =
      b * d * p + p * -(b * d) + b * Q * a * p - p * (b * Q * a) - (P * p - p * P) := by
    noncomm_ring
  rw [h3, h1, sub_self]

omit [FiniteDimensional ℝ E] in
/-- The potentials in two gauges along a circle over which the change of gauge is the conjugation
with a path of unit quaternions. -/
private theorem mul_sum_potential {φ : ℂ → M} (hφ : ContMDiff 𝓘(ℝ, ℂ) I ∞ φ)
    {u : ℂ → ℂ → Fin n → ℝ}
    (hu : ∀ z w, mfderiv 𝓘(ℝ, ℂ) I φ z w = ∑ i, u z w i • T.frame i (φ z)) {q : ℝ → ℍ[ℝ]}
    (hq : ContDiff ℝ ∞ q) (hq1 : ∀ t, ‖q t‖ = 1)
    (hturn : ∀ (t : ℝ) (p : ℍ[ℝ]), q t * F.turn k (φ (exp (t * Complex.I))) p =
      F.turn l (φ (exp (t * Complex.I))) p * q t) {t : ℝ}
    (hk : φ (exp (t * Complex.I)) ∈ T.source k) (hl : φ (exp (t * Complex.I)) ∈ T.source l) :
    q t * ∑ i, u (exp (t * Complex.I)) (Complex.I * exp (t * Complex.I)) i •
        F.potential k i (φ (exp (t * Complex.I))) =
      (∑ i, u (exp (t * Complex.I)) (Complex.I * exp (t * Complex.I)) i •
        F.potential l i (φ (exp (t * Complex.I)))) * q t + deriv q t := by
  set z : ℂ := exp (t * Complex.I) with hz
  set c := u z (Complex.I * z) with hc
  set P := ∑ i, c i • F.potential k i (φ z) with hP
  set Q := ∑ i, c i • F.potential l i (φ z) with hQ
  have hqq : ∀ s, star (q s) * q s = 1 := fun s => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq1, mul_one]
    rfl
  have hqq' : ∀ s, q s * star (q s) = 1 := fun s => by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq1, mul_one]
    rfl
  have hqd : HasDerivAt q (deriv q t) t := (hq.differentiable (by simp) t).hasDerivAt
  have hqs : HasDerivAt (fun s => star (q s)) (star (deriv q t)) t :=
    PropertyP.conjugation.hasFDerivAt.comp_hasDerivAt t hqd
  -- the change of gauge
  have h1 : ∀ (s : ℝ) (p : ℍ[ℝ]), F.turn l (φ (exp (s * Complex.I)))
      ((F.turn k (φ (exp (s * Complex.I)))).symm p) = q s * p * star (q s) := fun s p => by
    have h := hturn s ((F.turn k (φ (exp (s * Complex.I)))).symm p)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    rw [h, mul_assoc, hqq', mul_one]
  have h2 : star (deriv q t) * q t + star (q t) * deriv q t = 0 := by
    have h : HasDerivAt (fun s => star (q s) * q s) _ t := hqs.mul hqd
    simp only [hqq] at h
    exact h.unique (hasDerivAt_const t _)
  have h3 : ∀ p, q t * ⁅P, p⁆ * star (q t) = deriv q t * p * star (q t) +
      q t * p * star (deriv q t) + ⁅Q, q t * p * star (q t)⁆ := fun p => by
    set f : M → ℍ[ℝ] := fun y => F.turn l y ((F.turn k y).symm p) with hf
    have hfd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f (φ z) :=
      ((F.contMDiffOn_turn l k p).contMDiffAt (((T.isOpen_source l).inter
        (T.isOpen_source k)).mem_nhds ⟨hl, hk⟩)).mdifferentiableAt (by simp)
    have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) I φ z := (hφ z).mdifferentiableAt (by simp)
    have h5 : fderiv ℝ (f ∘ φ) z (Complex.I * z) = ∑ i, c i • frameDeriv T.frame i f (φ z) := by
      have h := mfderiv_comp_apply z hfd hφd (Complex.I * z)
      rw [mfderiv_eq_fderiv] at h
      refine h.trans ((congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f (φ z)) (hu z (Complex.I * z))).trans ?_)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    have h6 : HasDerivAt (fun s : ℝ => exp (s * Complex.I)) (Complex.I * z) t := by
      have h := (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp
      simpa [mul_comm, hz] using h
    have h7 : HasDerivAt (fun s : ℝ => q s * p * star (q s))
        (∑ i, c i • frameDeriv T.frame i f (φ z)) t := by
      rw [← h5]
      have h := (mdifferentiableAt_iff_differentiableAt.1
        (hfd.comp z hφd)).hasFDerivAt.comp_hasDerivAt t h6
      exact h.congr_of_eventuallyEq (.of_forall fun s => (h1 s p).symm)
    have h8 := h7.unique ((hqd.mul_const p).mul hqs)
    rw [← h8]
    have h9 (i : Fin n) : q t * ⁅F.potential k i (φ z), p⁆ * star (q t) =
        frameDeriv T.frame i f (φ z) + ⁅F.potential l i (φ z), q t * p * star (q t)⁆ := by
      have h := F.turn_form l k i (φ z) p hl hk
      rwa [h1, h1, form_apply, form_apply] at h
    have h10 : q t * ⁅P, p⁆ * star (q t) =
        ∑ i, c i • (q t * ⁅F.potential k i (φ z), p⁆ * star (q t)) := by
      simp only [hP, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        ← Finset.sum_sub_distrib, ← smul_sub]
    have h11 : ⁅Q, q t * p * star (q t)⁆ =
        ∑ i, c i • ⁅F.potential l i (φ z), q t * p * star (q t)⁆ := by
      simp only [hQ, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        ← Finset.sum_sub_distrib, ← smul_sub]
    simp only [h10, h11, h9, smul_add, Finset.sum_add_distrib]
  have hre : ∀ l : T.Index, star (∑ i, c i • F.potential l i (φ z)) =
      -∑ i, c i • F.potential l i (φ z) := fun l => by
    rw [Quaternion.star_eq_neg]
    exact Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb]) rfl
      fun i _ => by simp
  have h4 : star (q t) * deriv q t + star (q t) * Q * q t - P = 0 := by
    refine eq_zero_of_forall_lie (Quaternion.star_eq_neg.1 ?_) fun p => ?_
    · rw [star_sub, star_add, star_mul, star_mul, star_mul, star_star, hre, hre,
        eq_neg_of_add_eq_zero_left h2]
      noncomm_ring
    · rw [Ring.lie_def]
      exact sub_eq_zero_of_conj (hqq t) h2 (h3 p)
  have h5 := congrArg (q t * ·) h4
  simp only [mul_sub, mul_add, ← mul_assoc, hqq', one_mul, mul_zero] at h5
  rw [add_comm]
  exact (sub_eq_zero.1 h5).symm

/-- **The curvature on an odd sphere.**  The derivatives of the discs have the components `u` and
`v` in the frame. -/
theorem pi_le_integral_norm_curvature [BoundarylessManifold I M] (hA : F.IsConnection A)
    {φ ψ : ℂ → M} (hφ : ContMDiff 𝓘(ℝ, ℂ) I ∞ φ) (hψ : ContMDiff 𝓘(ℝ, ℂ) I ∞ ψ)
    {u v : ℂ → ℂ → Fin n → ℝ}
    (hu : ∀ z w, mfderiv 𝓘(ℝ, ℂ) I φ z w = ∑ i, u z w i • T.frame i (φ z))
    (hv : ∀ z w, mfderiv 𝓘(ℝ, ℂ) I ψ z w = ∑ i, v z w i • T.frame i (ψ z))
    (hk : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ T.source k)
    (hl : ∀ z ∈ closedBall (0 : ℂ) 1, ψ z ∈ T.source l) (h : ∀ z : ℂ, ‖z‖ = 1 → φ z = ψ z)
    {q : ℝ → ℍ[ℝ]} (hq : ContDiff ℝ ∞ q) (hq1 : ∀ t, ‖q t‖ = 1) (hq2 : ∀ t, q (t + 2 * π) = -q t)
    (hturn : ∀ (t : ℝ) (p : ℍ[ℝ]), q t * F.turn k (φ (exp (t * Complex.I))) p =
      F.turn l (φ (exp (t * Complex.I))) p * q t) :
    π ≤ (∫ z in closedBall 0 1, ‖∑ i, ∑ j, (u z 1 i * u z Complex.I j) •
        F.curvature A i j (φ z)‖) +
      ∫ z in closedBall 0 1, ‖∑ i, ∑ j, (v z 1 i * v z Complex.I j) • F.curvature A i j (ψ z)‖ := by
  obtain ⟨a, ha, ha0, hau, hac⟩ := exists_planeForm hA hφ hu hk
  obtain ⟨b, hb, hb0, hbv, hbc⟩ := exists_planeForm hA hψ hv hl
  rw [← setIntegral_congr_fun measurableSet_closedBall hac,
    ← setIntegral_congr_fun measurableSet_closedBall hbc]
  refine pi_le_integral_norm_planeCurvature ha hb ha0 hb0 hq hq1 hq2 fun t => ?_
  set z : ℂ := exp (t * Complex.I) with hz
  have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hzB : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz1.le
  -- the discs have one derivative along the circle
  have h1 : (∑ i, v z (Complex.I * z) i • (T.frame i (ψ z) : E)) =
      ∑ i, u z (Complex.I * z) i • (T.frame i (ψ z) : E) := by
    have hγ : HasDerivAt (fun s : ℝ => exp (s * Complex.I)) (Complex.I * z) t := by
      have h := (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp
      simpa [mul_comm, hz] using h
    have h2 {χ : ℂ → M} (hχ : ContMDiff 𝓘(ℝ, ℂ) I ∞ χ) :
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => χ (exp (s * Complex.I))) t (1 : ℝ) : E) =
          mfderiv 𝓘(ℝ, ℂ) I χ z (Complex.I * z) := by
      have h := mfderiv_comp_apply t ((hχ z).mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, ℂ) I χ ((fun s : ℝ => exp (s * Complex.I)) t))
        (mdifferentiableAt_iff_differentiableAt.2 hγ.differentiableAt) (1 : ℝ)
      rw [mfderiv_eq_fderiv] at h
      exact h.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) I χ z) hγ.deriv)
    have h3 : (fun s : ℝ => φ (exp (s * Complex.I))) = fun s : ℝ => ψ (exp (s * Complex.I)) :=
      funext fun s => h _ (Complex.norm_exp_ofReal_mul_I s)
    have h4 : ∀ y : M, y = φ z → (∑ j, u z (Complex.I * z) j • (T.frame j y : E)) =
        ∑ j, u z (Complex.I * z) j • (T.frame j (φ z) : E) := by
      rintro _ rfl
      rfl
    refine (hv z _).symm.trans ((h2 hψ).symm.trans ?_)
    rw [← h3]
    exact (h2 hφ).trans ((hu z _).trans (h4 _ (h z hz1).symm).symm)
  have h2 := mul_sum_potential (F := F) hφ hu hq hq1 hturn (hk z hzB)
    ((h z hz1).symm ▸ hl z hzB : φ z ∈ T.source l)
  rw [hau z hzB, hbv z hzB, sum_smul_congr (hl z hzB) h1 fun i => F.potential l i (ψ z) +
    F.turn l (ψ z) (A (ψ z) i), ← h z hz1]
  have h3 : q t * ∑ i, u z (Complex.I * z) i • F.turn k (φ z) (A (φ z) i) =
      (∑ i, u z (Complex.I * z) i • F.turn l (φ z) (A (φ z) i)) * q t := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, hturn, smul_mul_assoc]
  simp only [smul_add, Finset.sum_add_distrib, mul_add, add_mul]
  rw [h2, h3, add_right_comm]

end FurtherProofs.InstantonKnot.QuaternionBundle
