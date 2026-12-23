/-
The local form of functions carried to a Stein domain by the charts of an atlas with potentials.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Atlas
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Cauchy
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PeakSums
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Spread
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# The gauge at a point

Near a point, a function carried to a Stein domain by a chart is the product of the peak function at
the point with the sum of a holomorphic function and a small remainder, both bounded at the scale of
the peak functions.

## Main definitions

* `FurtherProofs.ContactClass.PotentialAtlas.convexPart`: the strictly convex summand of `ρ`.
* `FurtherProofs.ContactClass.Stein.HasGauge`: the local form.

## Main results

* `FurtherProofs.ContactClass.Stein.exists_hasGauge_spread`: functions carried by a chart have it.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- A bound at a scale is a local property. -/
theorem isScaledBound_of_forall_exists {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k B : ℝ} {U : Set E} {f : E → F}
    (h : ∀ y ∈ U, ∃ O, IsOpen O ∧ y ∈ O ∧ IsScaledBound k B O f) : IsScaledBound k B U f := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨O, hO, hyO, hB⟩ := h y hy
  · exact (hB.contDiffOn.contDiffAt (hO.mem_nhds hyO)).contDiffWithinAt
  · exact hB.bound y hyO

/-- The derivatives of the cut-off function of one variable are bounded. -/
theorem exists_norm_iteratedFDeriv_smoothTransition_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, ∀ i ≤ 2,
    ‖iteratedFDeriv ℝ i (fun s : ℝ => ((Real.smoothTransition (1 - s) : ℝ) : ℂ) - 1) s‖ ≤ C := by
  set f : ℝ → ℂ := fun s => ((Real.smoothTransition (1 - s) : ℝ) : ℂ) - 1 with hf
  have hsm : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).sub contDiff_const
  have h : ∀ i : ℕ, ∃ M, ∀ x ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ i f x‖ ≤ M := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn
      (hsm.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose M hM using h
  refine ⟨max 1 (max (M 0) (max (M 1) (M 2))), le_max_left _ _, fun s i hi => ?_⟩
  have hconst : ∀ c : ℂ, ‖c‖ ≤ 1 → f =ᶠ[𝓝 s] (fun _ => c) → ‖iteratedFDeriv ℝ i f s‖ ≤ 1 := by
    intro c hc he
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
    rcases i with _ | i
    · simpa [norm_iteratedFDeriv_zero] using hc
    · simp [iteratedFDeriv_const_of_ne]
  rcases lt_or_ge s 0 with hs | hs
  · refine (hconst 0 (by simp) ?_).trans (le_max_left _ _)
    filter_upwards [Iio_mem_nhds hs] with t ht
    have ht' : t < 0 := ht
    simp [hf, Real.smoothTransition.one_of_one_le (show 1 ≤ 1 - t from le_sub_iff_add_le.2
        (add_le_of_le_of_nonpos (by norm_num) ht'.le))]
  · rcases lt_or_ge 1 s with hs' | hs'
    · refine (hconst (-1) (by simp) ?_).trans (le_max_left _ _)
      filter_upwards [Ioi_mem_nhds hs'] with t ht
      have ht' : 1 < t := ht
      simp [hf, Real.smoothTransition.zero_of_nonpos (show 1 - t ≤ 0 from sub_nonpos.2 ht'.le)]
    · refine (hM i s ⟨hs, hs'⟩).trans ?_
      interval_cases i <;> simp

/-- The cut-off of a pair of bounded functions. -/
theorem exists_isScaledBound_cutoff_sub_one : ∃ C : ℝ, 1 ≤ C ∧ ∀ {k T : ℝ}, 1 ≤ T →
    ∀ {U : Set (ℂ × ℂ)}, IsOpen U → ∀ {ψ : ℂ × ℂ → ℂ × ℂ},
      IsScaledBound k 3 U (fun z => (ψ z).1) → IsScaledBound k 3 U (fun z => (ψ z).2) →
        IsScaledBound k (C * T ^ 2) U fun z => (cutoff T (ψ z) : ℂ) - 1 := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedFDeriv_smoothTransition_le
  refine ⟨2 * C * 148 ^ 2, by nlinarith, fun {k T} hT {U} hU {ψ} h1 h2 => ?_⟩
  have hsq : ∀ {f : ℂ × ℂ → ℂ}, IsScaledBound k 3 U f →
      IsScaledBound k 72 U fun z => Complex.normSq (f z) := fun {f} hf => by
    have hre := (hf.clm_comp hU Complex.reCLM).mono (B' := 3) (by simp [Complex.reCLM_norm])
    have him := (hf.clm_comp hU Complex.imCLM).mono (B' := 3) (by simp [Complex.imCLM_norm])
    exact ((hre.mul hU hre).add hU (him.mul hU him)).mono (by norm_num)
  have h3 : IsScaledBound k (148 * T) U fun z => T * (sqNorm (ψ z) - 4) := by
    have h4 := (((hsq h1).add hU (hsq h2)).add hU
      (IsScaledBound.const (k := k) (U := U) (-4 : ℝ))).const_smul hU T
    refine (h4.congr hU fun z _ => ?_).mono ?_
    · simp [sqNorm, sub_eq_add_neg]
    · rw [abs_of_nonneg (zero_le_one.trans hT)]
      norm_num
      linarith
  have hsm : ContDiff ℝ ∞ fun s : ℝ => ((Real.smoothTransition (1 - s) : ℝ) : ℂ) - 1 :=
    (Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).sub contDiff_const
  refine (h3.comp hU hsm fun z _ i hi => hb _ i hi).mono ?_
  rw [max_eq_right (hT.trans (le_mul_of_one_le_left (zero_le_one.trans hT) (by norm_num)))]
  exact le_of_eq (by ring)

/-- The square of the Euclidean norm is Lipschitz on bounded sets. -/
theorem abs_sqNorm_sub_le {b b' : ℂ × ℂ} (hb : ‖b‖ ≤ 3) (hb' : ‖b'‖ ≤ 3) :
    |sqNorm b - sqNorm b'| ≤ 12 * ‖b - b'‖ := by
  have key : ∀ z w : ℂ, ‖z‖ ≤ 3 → ‖w‖ ≤ 3 → ∀ d, ‖z - w‖ ≤ d →
      |Complex.normSq z - Complex.normSq w| ≤ 6 * d := fun z w hz hw d hd => by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sq_sub_sq, abs_mul, abs_of_nonneg
      (by positivity)]
    exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le z w).trans hd) (abs_nonneg _)
      (by norm_num)
  have h1 := key _ _ ((norm_fst_le b).trans hb) ((norm_fst_le b').trans hb') _
    (norm_fst_le (b - b'))
  have h2 := key _ _ ((norm_snd_le b).trans hb) ((norm_snd_le b').trans hb') _
    (norm_snd_le (b - b'))
  rw [sqNorm, sqNorm, add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith)

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}

/-- The strictly convex summand of `ρ` in a chart. -/
def _root_.FurtherProofs.ContactClass.PotentialAtlas.convexPart (A : PotentialAtlas ρ c)
    (i : Fin A.card) (b : ℂ × ℂ) : ℝ :=
  ρ ((A.chart i).symm b) - 2 * (A.pot i b).re

/-- Near the point with the coordinates `b` in the chart `i` the function `F` is the product of the
peak function at `b` with the sum of a holomorphic function of size `M` and a remainder of size `ε`,
at the scale `1 / R`. -/
def HasGauge (A : PotentialAtlas ρ c) (R M ε : ℝ) (i : Fin A.card) (b : ℂ × ℂ) (F : V → ℂ) : Prop :=
  ∃ g e : ℂ × ℂ → ℂ, DifferentiableOn ℂ g (ball b (1 / R)) ∧
    IsScaledBound (R ^ 2) M (ball b (1 / R)) g ∧ IsScaledBound (R ^ 2) ε (ball b (1 / R)) e ∧
      ∀ z ∈ ball b (1 / R), F ((A.chart i).symm z) =
        peak (R ^ 2) (A.convexPart i) (A.pot i) b z * (g z + e z)

variable {A : PotentialAtlas ρ c}

/-- The convex summand is smooth. -/
theorem contDiffAt_convexPart (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (i : Fin A.card)
    {b : ℂ × ℂ} (hb : b ∈ closedBall 0 4) : ContDiffAt ℝ ∞ (A.convexPart i) b := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (ρ ∘ (A.chart i).symm) b :=
    hρ.contMDiffAt.comp b ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real
      (A.mem_maximalAtlas i))).contMDiffAt
        ((A.chart i).open_target.mem_nhds (A.subset_target i hb)))
  have h2 : ContDiffAt ℝ ∞ (A.pot i) b := ((StableMappingClass.Moduli.contDiffOn_of_differentiableOn
    isOpen_univ (A.differentiable_pot i).differentiableOn).contDiffAt univ_mem).restrict_scalars ℝ
  exact h1.contDiffAt.sub (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp b h2))

/-- The change of charts is holomorphic. -/
theorem differentiableOn_transition (i j : Fin A.card) {U : Set (ℂ × ℂ)}
    (hU : U ⊆ (A.chart i).target) (hU' : ∀ b ∈ U, (A.chart i).symm b ∈ (A.chart j).source) :
    DifferentiableOn ℂ (fun b => A.chart j ((A.chart i).symm b)) U := fun b hb => by
  have h1 := ((contMDiffOn_symm_of_mem_maximalAtlas (A.mem_maximalAtlas i)).contMDiffAt
    ((A.chart i).open_target.mem_nhds (hU hb))).mdifferentiableAt (by simp)
  have h2 := ((contMDiffOn_of_mem_maximalAtlas (A.mem_maximalAtlas j)).contMDiffAt
    ((A.chart j).open_source.mem_nhds (hU' b hb))).mdifferentiableAt (by simp)
  exact (mdifferentiableAt_iff_differentiableAt.1 (h2.comp b h1)).differentiableWithinAt

section Smooth

variable (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
include hρ

/-- The remainder of the convex summand is comparable with the square of the distance. -/
theorem remainder_convexPart_mem_Icc (i : Fin A.card) {a b : ℂ × ℂ} (ha : a ∈ closedBall 0 4)
    (hb : b ∈ closedBall 0 4) : remainder (A.convexPart i) a b ∈
      Icc (A.bound⁻¹ / 2 * ‖b - a‖ ^ 2) (A.bound / 2 * ‖b - a‖ ^ 2) :=
  remainder_mem_Icc (convex_closedBall _ _)
    (fun _ hz => (contDiffAt_convexPart hρ i hz).of_le ENat.LEInfty.out)
    (A.le_hessian i) (A.norm_hessian_le i) ha hb

/-- The peak function at a point is large near the point. -/
theorem le_norm_peak (i : Fin A.card) {R : ℝ} (hR : 0 < R) {a b : ℂ × ℂ} (ha : a ∈ closedBall 0 4)
    (hb : b ∈ closedBall 0 4) (hab : ‖b - a‖ ≤ 4 / R) :
    Real.exp (R ^ 2 / 2 * ρ ((A.chart i).symm b)) * Real.exp (-(4 * A.bound)) ≤
      ‖peak (R ^ 2) (A.convexPart i) (A.pot i) a b‖ := by
  have h1 := (remainder_convexPart_mem_Icc hρ i ha hb).2
  have hB : 0 < A.bound := by linarith [A.one_le_bound]
  have h2 : ‖b - a‖ ^ 2 ≤ (4 / R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
  have h3 : R ^ 2 / 2 * remainder (A.convexPart i) a b ≤ 4 * A.bound := by
    calc _ ≤ R ^ 2 / 2 * (A.bound / 2 * (4 / R) ^ 2) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by field_simp; norm_num
  rw [norm_peak, ← Real.exp_add, Real.exp_le_exp]
  have h4 : 2 * (A.pot i b).re + A.convexPart i b = ρ ((A.chart i).symm b) := by
    rw [PotentialAtlas.convexPart]; ring
  rw [h4]
  linarith

/-- **A function carried by another chart.**  The gauge at a point of a function carried by a chart,
from bounds near the point. -/
theorem exists_hasGauge_spread : ∃ C : ℝ, 1 ≤ C ∧ ∀ {R T M ε : ℝ}, C ≤ R → 4 ≤ T → 0 ≤ M → 0 ≤ ε →
    ∀ (i j : Fin A.card) {x : V}, x ∈ (A.chart i).source → ‖A.chart i x‖ ≤ 1 →
    ∀ {S : ℂ × ℂ → ℂ}, Differentiable ℂ S →
    (∀ z ∈ ball (A.chart i x) (4 / R), (A.chart i).symm z ∈ (A.chart j).source →
      ‖A.chart j ((A.chart i).symm z)‖ ≤ 3 →
      ‖S (A.chart j ((A.chart i).symm z))‖ ≤ M * Real.exp (R ^ 2 / 2 * ρ ((A.chart i).symm z)) ∧
      (3 ≤ sqNorm (A.chart j ((A.chart i).symm z)) → ‖S (A.chart j ((A.chart i).symm z))‖ ≤
        ε * Real.exp (R ^ 2 / 2 * ρ ((A.chart i).symm z)))) →
    HasGauge A R (C * M) (C * T ^ 2 * ε) i (A.chart i x) (spread (A.chart j) T S) := by
  obtain ⟨C₀, hC₀, hcut⟩ := exists_isScaledBound_cutoff_sub_one
  have hB := A.one_le_bound
  have hB0 : 0 < A.bound := by linarith
  set E := Real.exp (4 * A.bound) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  refine ⟨1000 * A.bound + 4 * C₀ * E, by nlinarith, ?_⟩
  intro R T M ε hR hT hM hε i j x hxi hx1 S hS hbd
  have hCE : 1 ≤ C₀ * E := one_le_mul_of_one_le_of_one_le hC₀ hE1
  have hEC : E ≤ 1000 * A.bound + 4 * C₀ * E := by nlinarith
  have hR0 : 0 < R := by nlinarith
  have hR1 : 1000 * A.bound ≤ R := by nlinarith
  have hBR : A.bound * (4 / R) ≤ 1 / 250 := by
    rw [mul_div_assoc', div_le_div_iff₀ hR0 (by norm_num)]
    linarith
  have h4R : 4 / R ≤ A.bound⁻¹ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hR0 hB0]
    linarith
  have h4R1 : 4 / R ≤ 1 := by
    rw [div_le_one hR0]
    linarith
  set b₀ := A.chart i x with hb₀
  set ψ : ℂ × ℂ → ℂ × ℂ := fun z => A.chart j ((A.chart i).symm z) with hψ
  by_cases hcase : x ∈ (A.chart j).source ∧ sqNorm (A.chart j x) ≤ 9 / 2
  · obtain ⟨hxj, hxj'⟩ := hcase
    have hxj3 : ‖A.chart j x‖ ≤ 3 := (norm_lt_of_sqNorm_le (by linarith)).le
    have htr := A.transition i j x hxi hxj (by linarith) hxj3
    have hxj2 : ‖A.chart j x‖ ≤ 11 / 5 := by
      nlinarith [sq_norm_le_sqNorm (A.chart j x), norm_nonneg (A.chart j x)]
    set O := ball b₀ (4 / R) with hO
    have hO4 : O ⊆ closedBall 0 4 := fun z hz => by
      have h := norm_le_norm_add_norm_sub' z b₀
      have hz' : ‖z - b₀‖ < 4 / R := mem_ball_iff_norm.1 hz
      exact mem_closedBall_zero_iff.2 (by linarith)
    have hOj : ∀ z ∈ O, (A.chart i).symm z ∈ (A.chart j).source ∧ ‖ψ z - A.chart j x‖ ≤ 1 / 250 :=
      fun z hz => by
        have hz' : ‖z - b₀‖ ≤ 4 / R := (mem_ball_iff_norm.1 hz).le
        obtain ⟨h1, h2, -⟩ := htr z (mem_closedBall_iff_norm.2 (hz'.trans h4R))
        exact ⟨h1, h2.trans ((mul_le_mul_of_nonneg_left hz' hB0.le).trans hBR)⟩
    have hO3 : ∀ z ∈ O, ‖ψ z‖ ≤ 3 := fun z hz => by
      have h := norm_le_norm_add_norm_sub' (ψ z) (A.chart j x)
      linarith [(hOj z hz).2]
    have hψd : DifferentiableOn ℂ ψ O :=
      differentiableOn_transition i j (hO4.trans (A.subset_target i)) fun z hz => (hOj z hz).1
    set g : ℂ × ℂ → ℂ := fun z => S (ψ z) *
      (peak (R ^ 2) (A.convexPart i) (A.pot i) b₀ z)⁻¹ with hg
    have hne : ∀ z, peak (R ^ 2) (A.convexPart i) (A.pot i) b₀ z ≠ 0 := fun z =>
      Complex.exp_ne_zero _
    have hgd : DifferentiableOn ℂ g O := (hS.comp_differentiableOn hψd).mul
      ((differentiable_peak (A.differentiable_pot i) _).differentiableOn.inv fun z _ => hne z)
    have hgle : ∀ z ∈ O, ∀ m, ‖S (ψ z)‖ ≤ m * Real.exp (R ^ 2 / 2 * ρ ((A.chart i).symm z)) →
        ‖g z‖ ≤ m * E := fun z hz m hm => by
      have hz' : ‖z - b₀‖ ≤ 4 / R := (mem_ball_iff_norm.1 hz).le
      have h1 := le_norm_peak hρ i hR0 (a := b₀) (b := z)
        (mem_closedBall_zero_iff.2 (by linarith)) (hO4 hz) hz'
      have hm0 : 0 ≤ m := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hm) (Real.exp_pos _)
      rw [hg, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 (hne z))]
      refine hm.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hm0
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hscale : (2 / (2 / R)) ^ 2 = R ^ 2 := by field_simp
    have hsub : ∀ y ∈ ball b₀ (1 / R), ball y (3 / R) ⊆ O := fun y hy =>
      ball_subset_ball' (by
        have := (mem_ball.1 hy).le
        calc 3 / R + dist y b₀ ≤ 3 / R + 1 / R := by gcongr
          _ = 4 / R := by ring)
    have hsub' : ∀ {y : ℂ × ℂ}, ∀ z ∈ ball y (1 / R), closedBall z (2 / R) ⊆ ball y (3 / R) :=
      fun {y} z hz => closedBall_subset_ball' (by
        have := mem_ball.1 hz
        calc 2 / R + dist z y < 2 / R + 1 / R := by gcongr
          _ = 3 / R := by ring)
    have hcauchy : ∀ {f : ℂ × ℂ → ℂ} {m : ℝ} {y : ℂ × ℂ}, DifferentiableOn ℂ f O →
        ball y (3 / R) ⊆ O → (∀ z ∈ ball y (3 / R), ‖f z‖ ≤ m) →
        IsScaledBound (R ^ 2) m (ball y (1 / R)) f := fun hf hy hm => by
      have := isScaledBound_of_differentiableOn isOpen_ball (hf.mono hy) (r := 2 / R)
        (by positivity) hsub' hm
      rwa [hscale] at this
    have h3O : ball b₀ (3 / R) ⊆ O := ball_subset_ball (by gcongr; norm_num)
    have h1O : ball b₀ (1 / R) ⊆ O := ball_subset_ball (by gcongr; norm_num)
    have hgM : IsScaledBound (R ^ 2) (M * E) (ball b₀ (1 / R)) g :=
      hcauchy hgd h3O fun z hz =>
        hgle z (h3O hz) M (hbd z (h3O hz) (hOj z (h3O hz)).1 (hO3 z (h3O hz))).1
    refine ⟨g, fun z => ((cutoff T (ψ z) : ℂ) - 1) * g z, hgd.mono h1O,
      hgM.mono ?_, isScaledBound_of_forall_exists fun y hy => ?_, fun z hz => ?_⟩
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hEC hM
    · have hyO := h1O hy
      rcases lt_or_ge (sqNorm (ψ y)) 4 with hlt | hge
      · have hopen : IsOpen (O ∩ ψ ⁻¹' {b | sqNorm b < 4}) :=
          hψd.continuousOn.isOpen_inter_preimage isOpen_ball
            (isOpen_lt contDiff_sqNorm.continuous continuous_const)
        refine ⟨_, hopen, ⟨hyO, hlt⟩,
          ((IsScaledBound.const (0 : ℂ)).congr hopen fun z hz => ?_).mono ?_⟩
        · have hz' : sqNorm (ψ z) < 4 := hz.2
          simp [cutoff_of_le (by linarith : 0 ≤ T) hz'.le]
        · rw [norm_zero]
          positivity
      · have h3 : ∀ z ∈ ball y (3 / R), 3 ≤ sqNorm (ψ z) := fun z hz => by
          have hzO := hsub y hy hz
          have h1 := abs_sqNorm_sub_le (hO3 y hyO) (hO3 z hzO)
          have h2 : ‖ψ y - ψ z‖ ≤ 1 / 250 + 1 / 250 := by
            rw [← sub_sub_sub_cancel_right _ _ (A.chart j x)]
            exact (norm_sub_le _ _).trans (add_le_add (hOj y hyO).2 (hOj z hzO).2)
          linarith [le_abs_self (sqNorm (ψ y) - sqNorm (ψ z))]
        have hgε : IsScaledBound (R ^ 2) (ε * E) (ball y (1 / R)) g :=
          hcauchy hgd (hsub y hy) fun z hz => hgle z (hsub y hy hz) ε
            ((hbd z (hsub y hy hz) (hOj z (hsub y hy hz)).1 (hO3 z (hsub y hy hz))).2 (h3 z hz))
        have hc := hcut (k := R ^ 2) (by linarith : 1 ≤ T) (U := ball y (1 / R)) isOpen_ball
          (ψ := ψ)
          (hcauchy hψd.fst (hsub y hy) fun z hz => (norm_fst_le _).trans (hO3 z (hsub y hy hz)))
          (hcauchy hψd.snd (hsub y hy) fun z hz => (norm_snd_le _).trans (hO3 z (hsub y hy hz)))
        refine ⟨ball y (1 / R), isOpen_ball, mem_ball_self (by positivity),
          (hc.mul isOpen_ball hgε).mono ?_⟩
        calc 4 * (C₀ * T ^ 2) * (ε * E) = 4 * C₀ * E * (T ^ 2 * ε) := by ring
          _ ≤ (1000 * A.bound + 4 * C₀ * E) * (T ^ 2 * ε) := by gcongr; linarith
          _ = _ := by ring
    · rw [spread_of_mem (hOj z (h1O hz)).1]
      have := hne z
      simp only [hg]
      field_simp
      ring
  · -- the function vanishes near the point
    refine ⟨0, 0, differentiableOn_const 0,
      (IsScaledBound.const (0 : ℂ)).mono (by simp; positivity),
      (IsScaledBound.const (0 : ℂ)).mono (by simp; positivity), fun z hz => ?_⟩
    have hz' : ‖z - b₀‖ < 1 / R := mem_ball_iff_norm.1 hz
    have h1R : 1 / R ≤ 4 / R := by gcongr; norm_num
    have hz2 : ‖z‖ ≤ 2 := by
      have h := norm_le_norm_add_norm_sub' z b₀
      linarith
    have hzt : z ∈ (A.chart i).target := A.subset_target i (mem_closedBall_zero_iff.2 (by linarith))
    simp only [Pi.zero_apply, add_zero, mul_zero]
    by_cases hyj : (A.chart i).symm z ∈ (A.chart j).source
    · rw [spread_of_mem hyj]
      by_contra hne
      have hlt : sqNorm (A.chart j ((A.chart i).symm z)) < 4 + 1 / T := by
        by_contra! hge
        exact hne (by simp [cutoff_of_ge (by linarith : 0 < T) hge])
      have hT' : 1 / T ≤ 1 / 4 := by gcongr
      have h3 := (norm_lt_of_sqNorm_le (b := A.chart j ((A.chart i).symm z)) (by linarith)).le
      obtain ⟨h4, h5, -⟩ := A.transition i j _ ((A.chart i).map_target hzt) hyj
        (by rw [(A.chart i).right_inv hzt]; linarith) h3 b₀ (by
          rw [(A.chart i).right_inv hzt, mem_closedBall_iff_norm, norm_sub_rev]
          linarith)
      rw [(A.chart i).right_inv hzt, hb₀, (A.chart i).left_inv hxi] at h5
      rw [hb₀, (A.chart i).left_inv hxi] at h4
      have h6 : ‖A.chart j x - A.chart j ((A.chart i).symm z)‖ ≤ 1 / 250 := by
        refine h5.trans (le_trans ?_ hBR)
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (by linarith) hB0.le
      have h7 : ‖A.chart j ((A.chart i).symm z)‖ ≤ 11 / 5 := by
        nlinarith [sq_norm_le_sqNorm (A.chart j ((A.chart i).symm z)),
          norm_nonneg (A.chart j ((A.chart i).symm z))]
      have h8 := norm_le_norm_add_norm_sub' (A.chart j x) (A.chart j ((A.chart i).symm z))
      have h9 := (le_abs_self _).trans (abs_sqNorm_sub_le (by linarith) h3)
      exact hcase ⟨h4, by linarith⟩
    · exact spread_of_notMem hyj

end Smooth

end FurtherProofs.ContactClass.Stein
