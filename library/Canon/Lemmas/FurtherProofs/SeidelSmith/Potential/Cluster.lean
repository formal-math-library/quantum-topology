import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Family
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Gluing

/-!
# Potentials near a degeneration

The members of a family of complex submanifolds degenerate as a parameter `η` tends to zero.  A
strictly plurisubharmonic function near the part of the limit where a holomorphic map vanishes gives
potentials on all members with small `η`.

## Main results

* `SeidelSmith.exists_isPotentialFamily`.
* `SeidelSmith.exists_isPotentialFamily_near`: the form for moving sets that tend to the limit.
-/

open Filter Function Set Topology
open scoped ContDiff

namespace SeidelSmith

open Transport

variable {P B E W V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Levi form along the second factor by the second derivative. -/
theorem levi_slice {φ : P × E → ℝ} {x : P × E} (h : ContDiffAt ℝ 2 φ x) (v : E) :
    levi (fun y => φ (x.1, y)) x.2 v = fderiv ℝ (fderiv ℝ φ) x (0, v) (0, v) +
      fderiv ℝ (fderiv ℝ φ) x (0, Complex.I • v) (0, Complex.I • v) := by
  have e : fderiv ℝ (fun y => φ (x.1, y)) =ᶠ[𝓝 x.2]
      fun y => (fderiv ℝ φ (x.1, y)).comp (.inr ℝ P E) := by
    filter_upwards [(Continuous.prodMk_right x.1).continuousAt.eventually
      (h.eventually (by simp))] with y hy
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right x.1 y)).fderiv
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h3 := ((ContinuousLinearMap.compL ℝ E (P × E) ℝ).flip (.inr ℝ P E)).hasFDerivAt.comp x.2
    (h2.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2))
  rw [levi, e.fderiv_eq]
  exact congrArg₂ (· + ·) (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L v v) h3.fderiv)
    (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L (Complex.I • v) (Complex.I • v)) h3.fderiv)

theorem levi_smul {Φ : E → ℝ} {y v : E} (c : ℝ) : levi Φ y (c • v) = c ^ 2 * levi Φ y v := by
  simp only [levi, smul_comm Complex.I c v, map_smul, smul_apply, smul_eq_mul]
  ring

variable [FiniteDimensional ℂ E]

/-- Where a function is strictly plurisubharmonic, it is so near by. -/
theorem isOpen_levi_pos {U : Set (P × E)} (hU : IsOpen U) {φ : P × E → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) :
    IsOpen {x ∈ U | ∀ v ≠ 0, 0 < levi (fun y => φ (x.1, y)) x.2 v} := by
  let D : P × E → P × E →L[ℝ] P × E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ φ)
  have hφ' : ∀ x ∈ U, ContDiffAt ℝ ∞ φ x := fun x hx => hφ.contDiffAt (hU.mem_nhds hx)
  have hD : ∀ x ∈ U, ContinuousAt D x := fun x hx =>
    (((hφ' x hx).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt
  have key : ∀ x ∈ U, ∀ v, levi (fun y => φ (x.1, y)) x.2 v = D x (0, v) (0, v) +
      D x (0, Complex.I • v) (0, Complex.I • v) := fun x hx v =>
    levi_slice ((hφ' x hx).of_le (by exact WithTop.coe_le_coe.2 le_top)) v
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hpos⟩ => ?_
  have h1 : ∀ᶠ z in 𝓝 x, ∀ v ∈ Metric.sphere (0 : E) 1, 0 < D z (0, v) (0, v) +
      D z (0, Complex.I • v) (0, Complex.I • v) := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : ContinuousAt (fun p : (P × E) × E => D p.1 (0, p.2) (0, p.2) +
        D p.1 (0, Complex.I • p.2) (0, Complex.I • p.2)) (x, v) := by
      have h2 : ContinuousAt (fun p : (P × E) × E => D p.1) (x, v) :=
        ContinuousAt.comp (hD x hx) continuousAt_fst
      exact ((h2.clm_apply (by fun_prop)).clm_apply (by fun_prop)).add
        ((h2.clm_apply (by fun_prop)).clm_apply (by fun_prop))
    exact hc.eventually_const_lt ((hpos v (by rintro rfl; simp at hv)).trans_eq (key x hx v))
  filter_upwards [hU.mem_nhds hx, h1] with z hz hz'
  refine ⟨hz, fun v hv => ?_⟩
  have h2 := norm_pos_iff.2 hv
  have h3 := hz' (‖v‖⁻¹ • v) (by simp [norm_smul, h2.ne'])
  rw [← key z hz, levi_smul] at h3
  exact pos_of_mul_pos_right h3 (by positivity)

/-- **Potentials near a degeneration.**  Let `φ` be strictly plurisubharmonic near the points of the
ball of radius `R` at which the holomorphic map `f` vanishes on the members over `η = 0`.  For small
`η` there are potentials on the members which are `φ` near the points of a smaller ball where `f` is
small. -/
theorem exists_isPotentialFamily [FiniteDimensional ℝ P] {G : B × E → W} (hG : Continuous G)
    {b : P × ℝ → B} (hb : Continuous b) {S : Set P} (hS : IsCompact S) {f : (P × ℝ) × E → V}
    (hf : ContDiff ℝ ∞ f) (hfd : ∀ q, Differentiable ℂ fun y => f (q, y)) {A : ℝ}
    (hA : ∀ p ∈ S, ∀ η ∈ Icc (0 : ℝ) 1, ∀ y, ‖f ((p, η), y)‖ ≤ A * (1 + ‖y‖)) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) {U : Set ((P × ℝ) × E)} (hU : IsOpen U) {φ : (P × ℝ) × E → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U)
    (hD : ∀ p ∈ S, ∀ y ∈ level G (b (p, 0)), f ((p, 0), y) = 0 → ‖y‖ ≤ R →
      ((p, 0), y) ∈ U ∧ ∀ v ≠ 0, 0 < levi (fun z => φ ((p, 0), z)) y v) :
    ∃ μ > 0, ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ N₀ > 0, ∀ N ≥ N₀, ∃ Φ : P → E → ℝ,
      IsPotentialFamily G (fun p => b (p, η)) S N Φ ∧
        ∃ c : ℝ, ∀ p ∈ S, ∀ y ∈ level G (b (p, η)), ‖y‖ ^ 2 + μ * ‖f ((p, η), y)‖ ^ 2 ≤ r ^ 2 →
          uncurry Φ =ᶠ[𝓝 (p, y)] fun x => φ ((x.1, η), x.2) + c := by
  have := FiniteDimensional.proper ℂ E
  have hU' := isOpen_levi_pos hU hφ
  have hZ := ((((hS.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).prod
    (isCompact_closedBall (0 : E) R)).inter_right (isClosed_eq
      (f := fun x : (P × ℝ) × E => G (b x.1, x.2)) (g := fun _ => 0)
      (by fun_prop) continuous_const)).diff hU')
  obtain ⟨ε, hε, hεZ⟩ := hZ.exists_forall_le' (f := fun x => |x.1.2| + ‖f x‖) (a := 0)
    (by have := hf.continuous; fun_prop) fun x ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => by
      by_contra h
      have h6 : x.1.2 = 0 := abs_nonpos_iff.1 (by linarith [norm_nonneg (f x)])
      have h7 : ‖f x‖ ≤ 0 := by linarith [abs_nonneg x.1.2]
      have h8 : x.1 = (x.1.1, 0) := Prod.ext rfl h6
      have h9 := hD x.1.1 h1 x.2 (by rw [← h8]; exact h4)
        (by rw [← h8]; exact norm_le_zero_iff.1 h7) (mem_closedBall_zero_iff.1 h3)
      rw [← h8] at h9
      exact h5 h9
  let μ : ℝ := 4 * (R ^ 2 + 1) / ε ^ 2
  have hμ : 0 < μ := by positivity
  refine ⟨μ, hμ, min 1 (ε / 2), by positivity, fun η hη => ?_⟩
  have hη1 : η < 1 := hη.2.trans_le (min_le_left _ _)
  have hηε : η < ε / 2 := hη.2.trans_le (min_le_right _ _)
  let F : Set (P × E) := {x | x.1 ∈ S ∧ x.2 ∈ level G (b (x.1, η))}
  let T : P × E → Set E := fun x => {v | slope G (b (x.1, η), x.2) v = 0}
  let ψ : P × E → ℝ := fun x => ‖x.2‖ ^ 2 + μ * ‖f ((x.1, η), x.2)‖ ^ 2
  have hψ : ContDiff ℝ ∞ ψ := ((contDiff_norm_sq ℂ).comp contDiff_snd).add
    (contDiff_const.mul ((contDiff_norm_sq ℂ).comp (hf.comp (by fun_prop))))
  have hψF : IsPotential F T ψ := fun x _ v _ hv => by
    have := norm_pos_iff.2 hv
    have h1 : ContDiff ℝ 2 fun y => f ((x.1, η), y) :=
      contDiff_infty.1 (hf.comp (contDiff_prodMk_right (x.1, η))) 2
    have h2 : ContDiff ℝ 2 fun y => ‖f ((x.1, η), y)‖ ^ 2 := (contDiff_norm_sq ℂ).comp h1
    rw [levi_add (contDiff_norm_sq ℂ) (contDiff_const.mul h2), levi_const_mul h2,
      levi_comp (contDiff_norm_sq ℂ) h1 (hfd _), levi_norm_sq, levi_norm_sq]
    positivity
  have hF : ∀ x ∈ F, ψ x ≤ R ^ 2 → ‖x.2‖ ≤ R := fun x _ h => by
    have : ‖x.2‖ ^ 2 ≤ R ^ 2 := by
      have : 0 ≤ μ * ‖f ((x.1, η), x.2)‖ ^ 2 := by positivity
      simp only [ψ] at h
      linarith
    exact abs_le_of_sq_le_sq' this (by linarith) |>.2
  have hFU : ∀ x ∈ F, ψ x ≤ R ^ 2 → ((x.1, η), x.2) ∈
      {x ∈ U | ∀ v ≠ 0, 0 < levi (fun y => φ (x.1, y)) x.2 v} := fun x hx h => by
    by_contra hn
    have h1 := hεZ ((x.1, η), x.2)
      ⟨⟨⟨⟨hx.1, hη.1.le, hη1.le⟩, mem_closedBall_zero_iff.2 (hF x hx h)⟩, hx.2⟩, hn⟩
    have h2 : ε / 2 ≤ ‖f ((x.1, η), x.2)‖ := by
      rw [abs_of_pos hη.1] at h1
      linarith
    have h3 : R ^ 2 + 1 ≤ μ * ‖f ((x.1, η), x.2)‖ ^ 2 :=
      calc R ^ 2 + 1 = μ * (ε / 2) ^ 2 := by simp only [μ]; field_simp; norm_num
        _ ≤ μ * ‖f ((x.1, η), x.2)‖ ^ 2 := by gcongr
    have h4 : 0 ≤ ‖x.2‖ ^ 2 := by positivity
    simp only [ψ] at h
    linarith
  have hc : IsCompact {x ∈ F | ψ x ≤ R ^ 2} :=
    (hS.prod (isCompact_closedBall (0 : E) R)).of_isClosed_subset
      (((hS.isClosed.preimage continuous_fst).inter (isClosed_eq
        (f := fun x : P × E => G (b (x.1, η), x.2)) (g := fun _ => 0) (by fun_prop)
        continuous_const)).inter (isClosed_le hψ.continuous continuous_const))
      fun x hx => ⟨hx.1.1, mem_closedBall_zero_iff.2 (hF x hx.1 hx.2)⟩
  obtain ⟨N₀, hN₀, H⟩ := exists_isPotential hψ hψF (a := r ^ 2) (b := R ^ 2)
    (by gcongr) hc (U := {x | ((x.1, η), x.2) ∈
      {x ∈ U | ∀ v ≠ 0, 0 < levi (fun y => φ (x.1, y)) x.2 v}}) (hU'.preimage (by fun_prop))
    (fun x hx => hFU x hx.1 hx.2) (Ψ := fun x => φ ((x.1, η), x.2))
    (hφ.comp (ContDiff.contDiffOn (by fun_prop)) fun x hx => hx.1)
    (fun x hx v _ hv => (hFU x hx.1 hx.2).2 v hv) (A := 1 + 2 * μ * A ^ 2) fun x hx => by
      have h1 : ‖f ((x.1, η), x.2)‖ ^ 2 ≤ (A * (1 + ‖x.2‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hA x.1 hx.1 η ⟨hη.1.le, hη1.le⟩ x.2) 2
      have h2 : (A * (1 + ‖x.2‖)) ^ 2 ≤ 2 * A ^ 2 * (1 + ‖x.2‖ ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (1 - ‖x.2‖))]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hμ.le
      simp only [ψ]
      linarith
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  obtain ⟨Φ, h1, h2, h3, R', c, h4⟩ := H N hN
  refine ⟨fun p y => Φ (p, y) - -c, ⟨h1.sub contDiff_const, fun p hp y hy v hv hv0 => ?_,
    hN₀.trans_le hN, R' + 1, fun p hp y hy hR => ?_⟩, c, fun p hp y hy h => ?_⟩
  · rw [levi_sub_const]
    exact h2 (p, y) ⟨hp, hy⟩ v hv hv0
  · rw [(h4 (p, y) ⟨hp, hy⟩ (by linarith)).eq_of_nhds]
    ring
  · filter_upwards [h3 (p, y) ⟨hp, hy⟩ h] with x hx
    rw [uncurry, hx, sub_neg_eq_add]

/-- **Potentials near moving sets that shrink to the limit.**  If compact sets in the members tend
to the zeros of `f` in the limit, then for small `η` there are potentials on the members which are
`φ` near these sets. -/
theorem exists_isPotentialFamily_near [FiniteDimensional ℝ P] {G : B × E → W} (hG : Continuous G)
    {b : P × ℝ → B} (hb : Continuous b) {S : Set P} (hS : IsCompact S) {f : (P × ℝ) × E → V}
    (hf : ContDiff ℝ ∞ f) (hfd : ∀ q, Differentiable ℂ fun y => f (q, y)) {A : ℝ}
    (hA : ∀ p ∈ S, ∀ η ∈ Icc (0 : ℝ) 1, ∀ y, ‖f ((p, η), y)‖ ≤ A * (1 + ‖y‖)) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) {U : Set ((P × ℝ) × E)} (hU : IsOpen U) {φ : (P × ℝ) × E → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U)
    (hD : ∀ p ∈ S, ∀ y ∈ level G (b (p, 0)), f ((p, 0), y) = 0 → ‖y‖ ≤ R →
      ((p, 0), y) ∈ U ∧ ∀ v ≠ 0, 0 < levi (fun z => φ ((p, 0), z)) y v)
    {X : Type*} [TopologicalSpace X] {L : Set X} (hL : IsCompact L) {F : (P × ℝ) × X → E}
    (hF : Continuous F) (hF0 : ∀ p ∈ S, ∀ x ∈ L, f ((p, 0), F ((p, 0), x)) = 0 ∧
      ‖F ((p, 0), x)‖ < r)
    (hFm : ∀ p ∈ S, ∀ η ∈ Ioc (0 : ℝ) 1, ∀ x ∈ L, F ((p, η), x) ∈ level G (b (p, η))) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ N₀ > 0, ∀ N ≥ N₀, ∃ Φ : P → E → ℝ,
      IsPotentialFamily G (fun p => b (p, η)) S N Φ ∧ ∃ c : ℝ,
        ∀ p ∈ S, ∀ x ∈ L, uncurry Φ =ᶠ[𝓝 (p, F ((p, η), x))] fun x => φ ((x.1, η), x.2) + c := by
  obtain ⟨μ, hμ, η₀, hη₀, H⟩ := exists_isPotentialFamily hG hb hS hf hfd hA hr hrR hU hφ hD
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ z ∈ S ×ˢ L, ‖F ((z.1, η), z.2)‖ ^ 2 +
      μ * ‖f ((z.1, η), F ((z.1, η), z.2))‖ ^ 2 < r ^ 2 := by
    refine (hS.prod hL).eventually_forall_of_forall_eventually fun z hz => ?_
    have hc : Continuous fun q : ℝ × P × X => ‖F ((q.2.1, q.1), q.2.2)‖ ^ 2 +
        μ * ‖f ((q.2.1, q.1), F ((q.2.1, q.1), q.2.2))‖ ^ 2 := by
      have := hf.continuous
      fun_prop
    refine hc.continuousAt.eventually_lt_const ?_
    obtain ⟨h2, h3⟩ := hF0 z.1 hz.1 z.2 hz.2
    simp only [h2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero]
    gcongr
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min (min η₀ δ) 1, by positivity, fun η hη => ?_⟩
  have h2 := lt_min_iff.1 hη.2
  have h3 := lt_min_iff.1 h2.1
  obtain ⟨N₀, hN₀, H'⟩ := H η ⟨hη.1, h3.1⟩
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  obtain ⟨Φ, h4, c, h5⟩ := H' N hN
  refine ⟨Φ, h4, c, fun p hp x hx => h5 p hp _ (hFm p hp η ⟨hη.1, h2.2.le⟩ x hx) ?_⟩
  exact (hδ' (by simpa [abs_of_pos hη.1] using h3.2) (p, x) ⟨hp, hx⟩).le

end SeidelSmith
