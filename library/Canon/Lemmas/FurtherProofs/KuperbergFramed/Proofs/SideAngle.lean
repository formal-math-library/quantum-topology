/-
Lemmas only: the angle of the phases of two framings on one side of a Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BaseAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CircleTurns
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseElement
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SingularAngle

/-!
# The angle of the phases on one side

Two framings with loose fans on one side of a Heegaard surface differ by a field of unit
quaternions. Its phases at the unit normals of the surface vanish at the base points of the circles
of the side only, apart from the balls in which the fans start, and have an angle elsewhere.

## Main results

* `FurtherProofs.KuperbergFramed.normSq_phase_unitNormal`: where the phases vanish;
* `FurtherProofs.KuperbergFramed.exists_sideAngle`: their angle.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling BorderedFloer.Gluing
open scoped Manifold ContDiff Topology Quaternion ComplexConjugate Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {h : M → ℝ} {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {f : M → ℍ[ℝ]} {t : Fin g → M → ℝ}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The length of the phase of a change of the framing. -/
theorem normSq_phase_unitNormal (hσ : σ = 1 ∨ σ = -1) {p : M} {q : ℍ[ℝ]}
    (hq : Quaternion.normSq q = 1) (hG : ∀ v, G p v = F p (rotor q v)) (hN : gradVec F h p ≠ 0) :
    Complex.normSq (phase q (-σ • unitNormal F h p)) =
      (1 - σ * unitNormal F h p 0) * (1 - σ * unitNormal G h p 0) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hn := norm_sq_three (unitNormal F h p)
  rw [norm_unitNormal hN, one_pow] at hn
  have h1 : inner ℝ (unitNormal F h p) (rotor q (EuclideanSpace.single 0 1)) =
      unitNormal G h p 0 := by
    rw [real_inner_comm, inner_rotor_left hq, ← unitNormal_of_rotor hq hG,
      EuclideanSpace.inner_single_left]
    simp
  rw [normSq_phase, hq, real_inner_smul_left, h1]
  · simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination hσ2 - σ * σ * hn

/-- Small angles which are not zero do not give the base point of the circle. -/
theorem circleExp_ne_one {τ : ℝ} (h0 : τ ≠ 0) (h1 : |τ| < 2 * π) : Circle.exp τ ≠ 1 := fun h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have hπ := Real.two_pi_pos
  rw [hm, abs_mul, abs_of_pos hπ, mul_lt_iff_lt_one_left hπ] at h1
  have h2 : |m| < 1 := by exact_mod_cast h1
  rw [Int.abs_lt_one_iff] at h2
  exact h0 (by rw [hm, h2]; simp)

/-- Near zero angles which are not zero do not give the base point. -/
theorem eventually_circleExp_ne_one : ∀ᶠ τ in 𝓝[≠] (0 : ℝ), Circle.exp τ ≠ 1 := by
  have h := continuous_abs.continuousAt.eventually_lt_const
    (show |(0 : ℝ)| < 2 * π by simpa using Real.pi_pos)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with τ h1 h2
    using circleExp_ne_one h1 h2

/-- The angle between two vectors turns one of them to the other. -/
theorem exists_mul_exp_eq {u v : ℂ} {a : ℝ} (h : IsAngle (u * conj v).re (u * conj v).im a) :
    (∃ r : ℝ, 0 < r ∧ v * Complex.exp ((2 * π * a : ℝ) * Complex.I) = r * u) ∧
      ∃ r : ℝ, 0 < r ∧ u * Complex.exp ((2 * π * -a : ℝ) * Complex.I) = r * v := by
  have h0 := mul_ne_zero_iff.1 (ne_zero_of_isAngle h)
  have hv : v ≠ 0 := fun h1 => h0.2 (by rw [h1, map_zero])
  obtain ⟨r, hr, h1⟩ := isAngle_iff.1 h
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hvv := Complex.mul_conj v
  have huu := Complex.mul_conj u
  have h2 : Complex.exp ((2 * π * -a : ℝ) * Complex.I) =
      conj (Complex.exp ((2 * π * a : ℝ) * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  constructor
  · refine ⟨Complex.normSq v / r, div_pos (Complex.normSq_pos.2 hv) hr, ?_⟩
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hrc, ← hvv]
    linear_combination -v * h1
  · refine ⟨Complex.normSq u / r, div_pos (Complex.normSq_pos.2 h0.1) hr, ?_⟩
    have h3 := congrArg conj h1
    rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal] at h3
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hrc, ← huu, h2]
    linear_combination -u * h3

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The differential of a function at a regular point, in a frame. -/
theorem gradVec_ne_zero {p : M} (hp : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) : gradVec F h p ≠ 0 :=
  fun h0 => hp (by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [mfderiv_eq_sum_frameGradient F h p v]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← gradVec_apply, h0]
    exact mul_zero ((F p).symm v i))

omit [T2Space M] in
/-- The balls in which the fans start meet the surface in a connected set. -/
theorem isPreconnected_startSet_inter (hχ : IsSurfaceChart o h χ) :
    IsPreconnected (startSet χ ∩ {p | h p = 0}) := by
  have h1 : startSet χ ∩ {p | h p = 0} =
      χ '' (startBall 1 ∩ {v | v 2 = 0} ∪ startBall (-1) ∩ {v | v 2 = 0}) := by
    rw [← union_inter_distrib_right, startSet]
    ext p
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hp⟩
      exact ⟨v, ⟨hv, (apply_eq_zero_iff_of_isSurfaceChart hχ v).1 hp⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hp⟩, rfl⟩
      exact ⟨⟨v, hv, rfl⟩, (apply_eq_zero_iff_of_isSurfaceChart hχ v).2 hp⟩
  have h2 : Convex ℝ {v : VecThree | v 2 = 0} :=
    convex_hyperplane (f := fun v : VecThree => v 2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have h3 : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → (0 : VecThree) ∈ startBall σ ∩ {v | v 2 = 0} := fun hσ => by
    refine ⟨?_, rfl⟩
    rw [startBall, Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Real.sqrt_le_left (by norm_num)]
    rcases hσ with rfl | rfl
    · simp [Real.dist_eq]
    · simp [Real.dist_eq]
      norm_num
  rw [h1]
  exact IsPreconnected.image (IsPreconnected.union (0 : VecThree) (h3 (.inl rfl)) (h3 (.inr rfl))
    ((convex_closedBall _ _).inter h2).isPreconnected
    ((convex_closedBall _ _).inter h2).isPreconnected) χ hχ.1.continuous.continuousOn

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The phase along a set is continuous. -/
theorem continuousOn_phase {S : Set M} {N : M → VecThree} (hf : Continuous f)
    (hN : ContinuousOn N S) : ContinuousOn (fun p => phase (f p) (N p)) S :=
  continuous_phase.comp_continuousOn (f := fun p => (f p, N p)) (hf.continuousOn.prodMk hN)

/-- **The angles of the phases on a side.** The phases of two framings with loose fans, which turn
along the circles of the side, have an angle that is continuous off the zeros, up to integers which
belong to the circles, and that winds around the base points as the field in the disc does. -/
theorem exists_sideAngle [CompactSpace M] (hF : HasLooseFan o h σ γ χ F)
    (hG : HasLooseFan o h σ γ χ G) (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ)
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hγ : ∀ j, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (γ j)) (hγ0 : ∀ j z, h (γ j z) = 0) {U : Set M}
    {e : EuclideanSpace ℝ (Fin 3) → M}
    {d : Fin g × Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hcut : IsBallCut U {p | h p = 0} (fun i => range (γ i)) e d)
    (hf : Continuous f) (hf1 : ∀ p, Quaternion.normSq (f p) = 1) (hfχ : ∀ p ∈ startSet χ, f p = 1)
    (hGF : ∀ p v, G p v = F p (rotor (f p) v)) (hFt : ∀ j, ∃ n Ω ψ, HasTurns F h (γ j) σ n Ω ψ)
    (hGt : ∀ j, ∃ n Ω ψ, HasTurns G h (γ j) σ n Ω ψ) (ht : ∀ j, IsJump {p | h p = 0} (γ j) (t j))
    (htχ : ∀ j, ∀ p ∈ startSet χ, t j p = 0) :
    ∃ (s : Fin g → ℤ) (θ : M → ℝ), ContinuousOn θ {p | h p = 0 ∧ unitNormal F h p 0 ≠ σ} ∧
      (∀ p, h p = 0 → unitNormal F h p 0 ≠ σ → IsAngle
        (phase (f p) (-σ • unitNormal F h p)).re (phase (f p) (-σ • unitNormal F h p)).im
        (θ p + ∑ j, s j * t j p)) ∧
      (∀ p ∈ startSet χ, h p = 0 → θ p = 0) ∧
      ∀ j, ∃ (D : M → ℝ) (L : ℝ),
        Tendsto (fun p => θ p + σ * D p) (𝓝[{p | h p = 0} \ {γ j 1}] (γ j 1)) (𝓝 L) ∧
        (∀ᶠ p in 𝓝[{p | h p = 0} \ {γ j 1}] (γ j 1), IsAngle
          (phase (f p) (unitNormal F h p) * conj (phase (f p) (-unitNormal F h p))).re
          (phase (f p) (unitNormal F h p) * conj (phase (f p) (-unitNormal F h p))).im (D p)) ∧
        ∀ᶠ τ in 𝓝[≠] (0 : ℝ), |D (γ j (Circle.exp τ))| < 1 / 2 := by
  obtain ⟨hFo, δ, hδ, hFp⟩ := hF.exists_isSidePinned
  obtain ⟨hGo, δ', hδ', hGp⟩ := hG.exists_isSidePinned
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hN : ∀ p, h p = 0 → gradVec F h p ≠ 0 := fun p hp => gradVec_ne_zero (hreg p hp)
  have hNc := continuousOn_unitNormal hFo hh hN
  have hWc (c : ℝ) : ContinuousOn (fun p => phase (f p) (c • unitNormal F h p)) {p | h p = 0} :=
    continuousOn_phase hf (hNc.const_smul c)
  have hW0 : ∀ p, h p = 0 → (phase (f p) (-σ • unitNormal F h p) = 0 ↔ unitNormal F h p 0 = σ) :=
    fun p hp => by
      have h1 : ∀ x : ℝ, 1 - σ * x = 0 ↔ x = σ := fun x =>
        ⟨fun h2 => by linear_combination -σ * h2 - x * hσ2, fun h2 => by rw [h2, hσ2, sub_self]⟩
      rw [← Complex.normSq_eq_zero, normSq_phase_unitNormal hσ (hf1 p) (hGF p) (hN p hp),
        mul_eq_zero, h1, h1]
      exact or_iff_left_of_imp (hGp.unitNormal_eq hFp hGo hFo hσ hχ hh hp)
  choose V hV D hDc hDa hDt using fun j => exists_baseAngle hF hG hσ hh hreg hχ.1.continuous
    (j := j) (fun v hv => hoff v hv j 1) (hγ j) (hγ0 j) hf1 hGF
  have hb (j) : unitNormal F h (γ j 1) 0 = σ := (unitNormal_eq_iff hσ).2 (hFp.zero j)
  have hb' (j) : phase (f (γ j 1)) (σ • unitNormal F h (γ j 1)) ≠ 0 := fun h0 => by
    have h1 := normSq_phase_unitNormal (σ := -σ) (by rcases hσ with rfl | rfl <;> simp)
      (hf1 (γ j 1)) (hGF _) (hN _ (hγ0 j 1))
    rw [neg_neg, h0, hb j, (unitNormal_eq_iff hσ).2 (hGp.zero j), Complex.normSq_zero] at h1
    nlinarith
  have hDW (j) : ∃ V ∈ 𝓝 (γ j 1),
      ContinuousOn (fun p => σ * D j p) (({p | h p = 0} ∩ V) \ {γ j 1}) ∧
      ∀ p ∈ ({p | h p = 0} ∩ V) \ {γ j 1}, ∃ r : ℝ, 0 < r ∧
        phase (f p) (-σ • unitNormal F h p) *
            Complex.exp ((2 * π * (σ * D j p) : ℝ) * Complex.I) =
          r * phase (f p) (σ • unitNormal F h p) := by
    refine ⟨V j, hV j, continuousOn_const.mul (hDc j), fun p hp => ?_⟩
    have h1 := exists_mul_exp_eq (hDa j p hp.1.2 hp.1.1 hp.2)
    rcases hσ with rfl | rfl
    · simpa only [neg_smul, one_smul, one_mul] using h1.1
    · simpa only [neg_smul, one_smul, neg_neg, neg_mul, one_mul] using h1.2
  have hK : IsClosed (startSet χ) := (((isCompact_closedBall _ _).union
    (isCompact_closedBall _ _)).image hχ.1.continuous).isClosed
  have hKγ (j) : γ j 1 ∉ startSet χ := by
    rintro ⟨v, hv, h1⟩
    exact hoff v (hv.elim (norm_le_one_of_mem_startBall (.inl rfl))
      (norm_le_one_of_mem_startBall (.inr rfl))) j 1 h1
  have hKW : ∀ p ∈ startSet χ ∩ {p | h p = 0}, phase (f p) (-σ • unitNormal F h p) =
      ‖phase (f p) (-σ • unitNormal F h p)‖ := fun p hp => by
    have h1 := norm_sq_three (-σ • unitNormal F h p)
    rw [norm_smul, norm_unitNormal (hN p hp.2), norm_neg, mul_one, Real.norm_eq_abs, sq_abs, sq,
      hσ2] at h1
    have h2 : 0 ≤ 1 + (-σ • unitNormal F h p) 0 := by
      nlinarith [sq_nonneg ((-σ • unitNormal F h p) 1), sq_nonneg ((-σ • unitNormal F h p) 2)]
    rw [hfχ p hp.1, phase_one, Complex.norm_real, Real.norm_of_nonneg h2]
  have hzero : ∀ p, h p = 0 → phase (f p) (-σ • unitNormal F h p) = 0 →
      p ∈ range (fun j => γ j 1) ∨ startSet χ ∈ 𝓝[{p | h p = 0}] p := fun p hp h1 =>
    (hFp.mem_or_mem_nhds hFo hσ hχ hh hp ((hW0 p hp).1 h1)).imp_right mem_nhdsWithin_of_mem_nhds
  have hlog (j) : ∃ (η : ℝ → ℝ) (A : ℝ), ContinuousOn η (Ioo 0 (2 * π)) ∧
      (∀ τ ∈ Ioo 0 (2 * π), IsAngle
        (phase (f (γ j (Circle.exp τ))) (-σ • unitNormal F h (γ j (Circle.exp τ)))).re
        (phase (f (γ j (Circle.exp τ))) (-σ • unitNormal F h (γ j (Circle.exp τ)))).im (η τ)) ∧
      Tendsto (fun τ => η τ + σ * D j (γ j (Circle.exp τ))) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun τ => η τ + σ * D j (γ j (Circle.exp τ))) (𝓝[<] (2 * π)) (𝓝 A) := by
    obtain ⟨n, Ω, ψ, hΩ⟩ := hFt j
    obtain ⟨n', Ω', ψ', hΩ'⟩ := hGt j
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => γ j (Circle.exp s) :=
      (hγ j).contMDiff.comp contMDiff_circleExp
    refine hΩ.exists_angle hΩ' hσ hFo hh hN hf hf1 hGF hc (hγ0 j) ?_
    have h1 : Tendsto (fun τ => γ j (Circle.exp τ)) (𝓝[≠] 0) (𝓝 (γ j 1)) := by
      have h2 := (hc.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [Circle.exp_zero] at h2
    filter_upwards [hDt j, h1.eventually (hV j), eventually_circleExp_ne_one] with τ h2 h3 h4
      using ⟨h2, hDa j _ h3 (hγ0 j _) fun h6 => h4 ((hγ j).isEmbedding.injective h6)⟩
  obtain ⟨s, θ, hθ, hθa, hθ0, hθD⟩ := exists_angle_of_zeros hcut
    (fun j => (hγ j).isEmbedding.continuous) (fun j => (hγ j).isEmbedding.injective) (hWc (-σ))
    (hWc σ) (fun j => ⟨(hW0 _ (hγ0 j 1)).2 (hb j), hb' j⟩) hDW hK (isPreconnected_startSet_inter hχ)
    hKγ hKW hzero hlog ht htχ
  refine ⟨s, θ, ?_, fun p hp h1 => hθa p hp fun h2 => h1 ((hW0 p hp).1 h2),
    fun p hp hp0 => hθ0 p ⟨hp, hp0⟩, fun j => ?_⟩
  · convert hθ using 1
    ext p
    exact and_congr_right fun hp => (hW0 p hp).not.symm
  · obtain ⟨L, hL⟩ := hθD j
    refine ⟨D j, L, hL, ?_, hDt j⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hV j)] with p h1 h2
      using hDa j p h2 h1.1 h1.2

end FurtherProofs.KuperbergFramed
