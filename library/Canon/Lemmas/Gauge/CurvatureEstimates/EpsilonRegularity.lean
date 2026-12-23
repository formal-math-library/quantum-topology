/-
Small energy bounds the curvature: epsilon-regularity by rescaling.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Bernstein
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Epsilon-regularity

In dimension four the energy `∫ |F|²` does not change under rescaling, and the rescaled connection
forms of a family solving the system again form such a family.  Rescaling at the maximum of
`(R - |x - x₀|)² |F|` and the interior bound on the first derivative show that small energy on a
ball bounds the curvature inside.

## Main results

* `Gauge.CurvatureEstimates.IsSystem.rescale`: the rescaled family solves the system.
* `Gauge.CurvatureEstimates.IsSystem.exists_energy_threshold`: epsilon-regularity.
-/

open scoped ContDiff RealInnerProductSpace
open Set Metric MeasureTheory

noncomputable section

namespace Gauge.CurvatureEstimates

variable {n : ℕ} {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The affine map that takes the unit ball to the ball of centre `x₁` and radius `σ`. -/
def zoom (x₁ : Space n) (σ : ℝ) (y : Space n) : Space n :=
  x₁ + σ • y

/-- The rescaled connection form. -/
def rescaledForm (a : Fin n → Space n → V) (x₁ : Space n) (σ : ℝ) (i : Fin n) (y : Space n) : V :=
  σ • a i (zoom x₁ σ y)

/-- The zoom takes the unit ball into the ball. -/
theorem zoom_mem_ball {x₁ : Space n} {σ : ℝ} (hσ : 0 < σ) {y : Space n} (hy : y ∈ ball 0 1) :
    zoom x₁ σ y ∈ ball x₁ σ := by
  rw [mem_ball_zero_iff] at hy
  rw [mem_ball, dist_eq_norm, zoom, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hσ]
  exact mul_lt_of_lt_one_right hσ hy

/-- The zoom is smooth. -/
theorem contDiff_zoom (x₁ : Space n) (σ : ℝ) : ContDiff ℝ ∞ (zoom x₁ σ) :=
  contDiff_const.add (contDiff_id.const_smul σ)

/-- The chain rule for the zoom. -/
theorem pd_comp_zoom {f : Space n → W} {x₁ : Space n} {σ : ℝ} {y : Space n}
    (hf : DifferentiableAt ℝ f (zoom x₁ σ y)) (r : ℝ) (i : Fin n) :
    pd i (fun z => r • f (zoom x₁ σ z)) y = (r * σ) • pd i f (zoom x₁ σ y) := by
  have h : HasFDerivAt (zoom x₁ σ) (σ • ContinuousLinearMap.id ℝ (Space n)) y :=
    ((hasFDerivAt_id y).const_smul σ).const_add x₁
  have h2 : HasFDerivAt (fun z => r • f (zoom x₁ σ z)) _ y :=
    (hf.hasFDerivAt.comp y h).const_smul r
  rw [pd, h2.fderiv]
  simp [pd, smul_smul]

/-- The iterated partial derivatives depend only on the function near the point. -/
theorem pdList_congr {U : Set (Space n)} (hU : IsOpen U) :
    ∀ (l : List (Fin n)) {f g : Space n → ℝ}, EqOn f g U → EqOn (pdList l f) (pdList l g) U
  | [], _, _, h => h
  | i :: l, _, _, h => pdList_congr hU l fun _ hx => pd_congr hU h hx i

/-- The iterated partial derivatives of a zoomed function. -/
theorem pdList_comp_zoom {U : Set (Space n)} (hU : IsOpen U) {x₁ : Space n} {σ : ℝ}
    (hsub : ∀ y ∈ ball (0 : Space n) 1, zoom x₁ σ y ∈ U) :
    ∀ (l : List (Fin n)) {f : Space n → ℝ}, ContDiffOn ℝ ∞ f U → ∀ (r : ℝ),
      ∀ y ∈ ball (0 : Space n) 1,
        pdList l (fun z => r * f (zoom x₁ σ z)) y = r * σ ^ l.length * pdList l f (zoom x₁ σ y)
  | [], f, _, r, y, _ => by simp [pdList]
  | i :: l, f, hf, r, y, hy => by
    have h : EqOn (pd i fun z => r * f (zoom x₁ σ z))
        (fun z => r * σ * pd i f (zoom x₁ σ z)) (ball 0 1) := fun z hz =>
      pd_comp_zoom (differentiableAt_of_contDiffOn hU hf (hsub z hz)) r i
    rw [pdList, pdList_congr isOpen_ball l h hy,
      pdList_comp_zoom hU hsub l (contDiffOn_pd hU hf i) (r * σ) y hy, List.length_cons, pow_succ]
    simp only [pdList]
    ring

variable {β : InvariantBracket V} {U : Set (Space n)} {G : ι → Fin n → Fin n → Space n → ℝ}
  {b : ι → Fin n → Fin n → Fin n → Space n → ℝ} {a : ι → Fin n → Space n → V} {μ : ℝ}

/-- The curvature of a rescaled form. -/
theorem curv_rescaledForm (hU : IsOpen U) {a : Fin n → Space n → V}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {x₁ : Space n} {σ : ℝ} {y : Space n}
    (hy : zoom x₁ σ y ∈ U) (i j : Fin n) :
    curv β (rescaledForm a x₁ σ) i j y = σ ^ 2 • curv β a i j (zoom x₁ σ y) := by
  unfold rescaledForm
  simp only [curv, pd_comp_zoom (differentiableAt_of_contDiffOn hU (ha _) hy), map_smul,
    smul_apply, smul_add, smul_sub, smul_smul, pow_two]

/-- The squared norm of the curvature of a rescaled form. -/
theorem covNormSq_rescaledForm (hU : IsOpen U) {a : Fin n → Space n → V}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {x₁ : Space n} {σ : ℝ} {y : Space n}
    (hy : zoom x₁ σ y ∈ U) :
    covNormSq β (rescaledForm a x₁ σ) 0 y = σ ^ 4 * covNormSq β a 0 (zoom x₁ σ y) := by
  simp only [covNormSq, covTensor, curv_rescaledForm hU ha hy, norm_smul, Finset.mul_sum,
    Real.norm_eq_abs, abs_pow, sq_abs, mul_pow, ← pow_mul]

/-- The covariant derivative of the curvature of a rescaled form. -/
theorem covD_curv_rescaledForm (hU : IsOpen U) {a : Fin n → Space n → V}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {x₁ : Space n} {σ : ℝ}
    (hsub : ∀ y ∈ ball (0 : Space n) 1, zoom x₁ σ y ∈ U) {y : Space n} (hy : y ∈ ball 0 1)
    (l i j : Fin n) :
    covD β (rescaledForm a x₁ σ) l (curv β (rescaledForm a x₁ σ) i j) y =
      σ ^ 3 • covD β a l (curv β a i j) (zoom x₁ σ y) := by
  have h : EqOn (curv β (rescaledForm a x₁ σ) i j)
      (fun z => σ ^ 2 • curv β a i j (zoom x₁ σ z)) (ball 0 1) :=
    fun z hz => curv_rescaledForm hU ha (hsub z hz) i j
  rw [covD_congr isOpen_ball h hy]
  simp only [covD, rescaledForm, pd_comp_zoom
    (differentiableAt_of_contDiffOn hU (contDiffOn_curv hU ha i j) (hsub y hy)), map_smul,
    smul_apply, smul_add, smul_smul]
  ring_nf

namespace IsSystem

variable (hs : IsSystem β U G b a μ)

/-- The index of a rescaling: a member of the family and a small ball in the domain. -/
abbrev Zoom (ι : Type*) (U : Set (Space n)) :=
  {p : ι × Space n × ℝ // 0 < p.2.2 ∧ p.2.2 ≤ 1 ∧ ball p.2.1 p.2.2 ⊆ U}

include hs in
/-- The rescaled family solves the system on the unit ball. -/
theorem rescale :
    IsSystem β (ball 0 1) (fun (p : Zoom ι U) i l y => G p.1.1 i l (zoom p.1.2.1 p.1.2.2 y))
      (fun p k i l y => p.1.2.2 * b p.1.1 k i l (zoom p.1.2.1 p.1.2.2 y))
      (fun p => rescaledForm (a p.1.1) p.1.2.1 p.1.2.2) μ := by
  have hmem : ∀ (p : Zoom ι U), ∀ y ∈ ball (0 : Space n) 1,
      zoom p.1.2.1 p.1.2.2 y ∈ U := fun p y hy => p.2.2.2 (zoom_mem_ball p.2.1 hy)
  have hsmooth : ∀ (p : Zoom ι U) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Space n → E}, ContDiffOn ℝ ∞ f U →
      ContDiffOn ℝ ∞ (fun y => f (zoom p.1.2.1 p.1.2.2 y)) (ball 0 1) :=
    fun p _ _ _ _ hf => hf.comp (contDiff_zoom _ _).contDiffOn (hmem p)
  have hunif : ∀ (r : Zoom ι U → ℝ) {f : ι → Space n → ℝ}, (∀ p, |r p| ≤ 1) → UnifSmooth U f →
      UnifSmooth (ball 0 1) fun (p : Zoom ι U) y =>
        r p * f p.1.1 (zoom p.1.2.1 p.1.2.2 y) := by
    intro r f hr hf
    refine ⟨fun p => contDiffOn_const.mul (hsmooth p (hf.1 _)), fun l => ?_⟩
    obtain ⟨C, hC⟩ := hf.2 l
    refine ⟨C, fun p y hy => ?_⟩
    rw [pdList_comp_zoom hs.isOpen (hmem p) l (hf.1 _) _ y hy, abs_mul, abs_mul, abs_pow,
      abs_of_pos p.2.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hC _ _ (hmem p y hy))
    exact mul_le_one₀ (hr p) (by positivity [p.2.1.le]) (pow_le_one₀ p.2.1.le p.2.2.1)
  refine ⟨isOpen_ball, fun p i => ?_, fun i l => ?_, fun k i l => ?_,
    fun p i l y hy => hs.symm _ i l _ (hmem p y hy), hs.pos,
    fun p y hy => hs.elliptic _ _ (hmem p y hy), fun p k y hy => ?_⟩
  · exact ((hs.smooth p.1.1 i).comp (contDiff_zoom _ _).contDiffOn (hmem p)).const_smul p.1.2.2
  · simpa using hunif (fun _ => 1) (fun _ => abs_one.le) (hs.unifG i l)
  · exact hunif (fun p => p.1.2.2) (fun p => (abs_of_pos p.2.1).trans_le p.2.2.1)
      (hs.unifb k i l)
  · simp only [covD_curv_rescaledForm hs.isOpen (hs.smooth _) (hmem p) hy,
      curv_rescaledForm hs.isOpen (hs.smooth _) (hmem p y hy), smul_comm _ (p.1.2.2 ^ 3)]
    simp only [← Finset.smul_sum]
    rw [hs.divEq _ k _ (hmem p y hy)]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring_nf

end IsSystem

/-- A bound on the partial derivatives bounds the differential. -/
theorem norm_fderiv_le_of_pd {f : Space n → ℝ} {x : Space n} {B : ℝ}
    (h : ∀ i, |pd i f x| ≤ B) (hB : 0 ≤ B) : ‖fderiv ℝ f x‖ ≤ n * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = ∑ i, v i • basisVec i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp
  calc ‖fderiv ℝ f x v‖ = ‖∑ i, v i * pd i f x‖ := by
        conv_lhs => rw [hv]
        simp [pd]
    _ ≤ ∑ i : Fin n, ‖v‖ * B := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _))
    _ = n * B * ‖v‖ := by simp; ring

section Four

variable {β : InvariantBracket V} {U : Set (Space 4)} {G : ι → Fin 4 → Fin 4 → Space 4 → ℝ}
  {b : ι → Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ} {a : ι → Fin 4 → Space 4 → V} {μ : ℝ}
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- In dimension four the energy does not change under rescaling. -/
theorem setIntegral_covNormSq_rescaledForm (hU : IsOpen U) {a : Fin 4 → Space 4 → V}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {x₁ : Space 4} {σ : ℝ} (hσ : 0 < σ)
    (hsub : ball x₁ σ ⊆ U) :
    ∫ y in ball 0 1, covNormSq β (rescaledForm a x₁ σ) 0 y =
      ∫ x in ball x₁ σ, covNormSq β a 0 x := by
  rw [setIntegral_congr_fun measurableSet_ball fun y hy =>
    covNormSq_rescaledForm hU ha (hsub (zoom_mem_ball hσ hy)), integral_const_mul]
  have h1 := Measure.setIntegral_comp_smul_of_pos (E := Space 4) volume
    (fun x => covNormSq β a 0 (x₁ + x)) (ball (0 : Space 4) 1) hσ
  simp only [smul_unitBall_of_pos hσ, finrank_euclideanSpace_fin] at h1
  rw [show (fun y => covNormSq β a 0 (zoom x₁ σ y)) = fun y => covNormSq β a 0 (x₁ + σ • y) from
    rfl, h1, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hσ.ne'), one_mul]
  have h2 := (measurePreserving_add_left (volume : Measure (Space 4)) x₁).setIntegral_preimage_emb
    (Homeomorph.addLeft x₁).measurableEmbedding (covNormSq β a 0) (ball x₁ σ)
  rwa [preimage_add_left_ball, neg_add_cancel] at h2

/-- **Epsilon-regularity.**  For every `δ > 0` energy below a threshold on a ball of radius
`R ≤ 1` gives `(R - |x - x₀|)² |F| ≤ δ` in it, uniformly in the family. -/
theorem IsSystem.exists_energy_threshold (hs : IsSystem β U G b a μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ c x₀ R, 0 < R → R ≤ 1 → closedBall x₀ R ⊆ U →
      (∫ x in ball x₀ R, covNormSq β (a c) 0 x) ≤ ε →
      ∀ x ∈ closedBall x₀ R, (R - dist x x₀) ^ 2 * √(covNormSq β (a c) 0 x) ≤ δ := by
  obtain ⟨C, hC0, hC⟩ := hs.rescale.exists_covNormSq_succ_le 0 (δ ^ 2)
  set B : ℝ := 2 * Fintype.card (Fin (0 + 2) → Fin 4) * (√(C / (1 / 2) ^ 2) * δ) with hB
  have hB0 : 0 ≤ B := by positivity
  set ρ : ℝ := min (1 / 4) (δ ^ 2 / 32 / (4 * B + 1))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  set v : ℝ := (volume (ball (0 : Space 4) ρ)).toReal
  have hv : 0 < v := ENNReal.toReal_pos (measure_ball_pos volume _ hρ).ne'
    measure_ball_lt_top.ne
  refine ⟨δ ^ 2 / 32 * v / 2, by positivity, fun c x₀ R hR hR1 hsub hE x hx => ?_⟩
  by_contra hlt
  have hU := hs.isOpen
  have hS : ContinuousOn (covNormSq β (a c) 0) (closedBall x₀ R) :=
    ((contDiffOn_covNormSq hU (hs.smooth c) 0).mono hsub).continuousOn
  set f : Space 4 → ℝ := fun y => (R - dist y x₀) ^ 2 * √(covNormSq β (a c) 0 y) with hf
  have hfc : ContinuousOn f (closedBall x₀ R) :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow 2).continuousOn.mul
      hS.sqrt
  obtain ⟨x₁, hx₁, hmax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn ⟨x, hx⟩ hfc
  have hm : δ < f x₁ := (not_le.1 hlt).trans_le (hmax hx)
  set d := R - dist x₁ x₀ with hd
  set u := √(covNormSq β (a c) 0 x₁) with hu
  have hd0 : 0 ≤ d := sub_nonneg.2 (mem_closedBall.1 hx₁)
  have hu0 : 0 < u := by
    have hu' : 0 ≤ u := Real.sqrt_nonneg _
    rcases hu'.eq_or_lt with h | h
    · exact absurd hm (not_lt.2 (by rw [show f x₁ = d ^ 2 * u from rfl, ← h, mul_zero]; exact hδ.le))
    · exact h
  have hdu : δ < d ^ 2 * u := hm
  have hdpos : 0 < d := by
    rcases hd0.eq_or_lt with h | h
    · rw [← h] at hdu; simp at hdu; linarith
    · exact h
  set σ := √(δ / (4 * u)) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 (by positivity)
  have hσ2 : σ ^ 2 = δ / (4 * u) := Real.sq_sqrt (by positivity)
  have hσd : σ < d / 2 := by
    rw [hσdef, Real.sqrt_lt' (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith
  have hσ1 : σ ≤ 1 := by linarith [dist_nonneg (x := x₁) (y := x₀)]
  have hball : ball x₁ σ ⊆ ball x₀ R :=
    ball_subset_ball' (by linarith [dist_nonneg (x := x₁) (y := x₀)])
  have hballU : ball x₁ σ ⊆ U := hball.trans (ball_subset_closedBall.trans hsub)
  set p : IsSystem.Zoom ι U := ⟨(c, x₁, σ), hσ, hσ1, hballU⟩
  set a' : Fin 4 → Space 4 → V := rescaledForm (a c) x₁ σ with ha'
  set S := covNormSq β a' 0
  have hS'c : ContDiffOn ℝ ∞ S (ball 0 1) :=
    contDiffOn_covNormSq isOpen_ball (hs.rescale.smooth p) 0
  -- the rescaled curvature is bounded by `δ` and equals `δ / 4` at the origin
  have hval : ∀ y ∈ ball (0 : Space 4) 1, S y = σ ^ 4 * covNormSq β (a c) 0 (zoom x₁ σ y) :=
    fun y hy => covNormSq_rescaledForm hU (hs.smooth c) (hballU (zoom_mem_ball hσ hy))
  have hle : ∀ y ∈ ball (0 : Space 4) 1, S y ≤ δ ^ 2 := by
    intro y hy
    have hz := zoom_mem_ball (x₁ := x₁) hσ hy
    have hzR : zoom x₁ σ y ∈ closedBall x₀ R := ball_subset_closedBall (hball hz)
    set w := √(covNormSq β (a c) 0 (zoom x₁ σ y))
    have hw : (R - dist (zoom x₁ σ y) x₀) ^ 2 * w ≤ d ^ 2 * u := hmax hzR
    have hge : d / 2 ≤ R - dist (zoom x₁ σ y) x₀ := by
      linarith [dist_triangle (zoom x₁ σ y) x₁ x₀, mem_ball.1 hz]
    have hw' : (d / 2) ^ 2 * w ≤ d ^ 2 * u :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hge 2)
        (Real.sqrt_nonneg _)).trans hw
    have hw4 : w ≤ 4 * u := le_of_mul_le_mul_left (by linarith) (pow_pos hdpos 2)
    have hδ' : σ ^ 2 * (4 * u) = δ := by rw [hσ2]; field_simp
    rw [hval y hy, ← Real.sq_sqrt (covNormSq_nonneg (β := β) (a := a c) 0 (zoom x₁ σ y)),
      show σ ^ 4 * w ^ 2 = (σ ^ 2 * w) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hw4 (sq_nonneg σ)).trans hδ'.le) 2
  have h0 : S 0 = δ ^ 2 / 16 := by
    have hz : zoom x₁ σ (0 : Space 4) = x₁ := by simp [zoom]
    rw [hval 0 (mem_ball_self one_pos), hz,
      ← Real.sq_sqrt (covNormSq_nonneg (β := β) (a := a c) 0 x₁), ← hu,
      show σ ^ 4 * u ^ 2 = (σ ^ 2 * u) ^ 2 by ring, hσ2]
    field_simp
    norm_num
  -- so it stays large on a ball of definite radius
  have hsub' : closedBall (0 : Space 4) (1 / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  have hS1 : ∀ y ∈ closedBall (0 : Space 4) (1 / 4), covNormSq β a' 1 y ≤ C / (1 / 2) ^ 2 := by
    intro y hy
    refine hC p 0 (1 / 2) (by norm_num) (by norm_num) hsub' (fun j hj z hz => ?_) y
      (closedBall_subset_closedBall (by norm_num) hy)
    rw [Nat.le_zero.1 hj]
    exact hle z (hsub' hz)
  have hlip : ∀ y ∈ closedBall (0 : Space 4) (1 / 4), ‖fderiv ℝ S y‖ ≤ 4 * B := by
    intro y hy
    have hy1 : y ∈ ball (0 : Space 4) 1 := closedBall_subset_ball (by norm_num) hy
    refine le_of_le_of_eq (norm_fderiv_le_of_pd (fun i => ?_) hB0) (by norm_num)
    refine (abs_pd_covNormSq_le isOpen_ball (hs.rescale.smooth p) 0 hy1 i).trans ?_
    rw [hB]
    gcongr
    · exact hS1 y hy
    · exact Real.sqrt_le_iff.2 ⟨hδ.le, hle y hy1⟩
  have hlow : ∀ y ∈ ball (0 : Space 4) ρ, δ ^ 2 / 32 ≤ S y := by
    intro y hy
    have hyρ : ‖y‖ ≤ ρ := (mem_ball_zero_iff.1 hy).le
    have hy4 : y ∈ closedBall (0 : Space 4) (1 / 4) :=
      mem_closedBall_zero_iff.2 (hyρ.trans (min_le_left _ _))
    have hd' : ∀ z ∈ closedBall (0 : Space 4) (1 / 4), DifferentiableAt ℝ S z := fun z hz =>
      differentiableAt_of_contDiffOn isOpen_ball hS'c (closedBall_subset_ball (by norm_num) hz)
    have h := (convex_closedBall (0 : Space 4) (1 / 4)).norm_image_sub_le_of_norm_fderiv_le
      hd' hlip (mem_closedBall_self (by norm_num)) hy4
    rw [sub_zero, Real.norm_eq_abs, abs_le, h0] at h
    have : 4 * B * ‖y‖ ≤ δ ^ 2 / 32 := by
      calc 4 * B * ‖y‖ ≤ (4 * B + 1) * (δ ^ 2 / 32 / (4 * B + 1)) := by
            refine mul_le_mul (by linarith) (hyρ.trans (min_le_right _ _)) (norm_nonneg _)
              (by positivity)
        _ = δ ^ 2 / 32 := by field_simp
    linarith [h.1]
  -- which costs energy
  have hint : IntegrableOn S (ball 0 1) := by
    have hc : IntegrableOn (covNormSq β (a c) 0) (ball x₁ σ) :=
      (hS.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
        (hball.trans ball_subset_closedBall)
    refine IntegrableOn.of_bound measure_ball_lt_top
      (hS'c.continuousOn.aestronglyMeasurable measurableSet_ball) (δ ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (covNormSq_nonneg _ _)]
    exact hle y hy
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h1 : δ ^ 2 / 32 * v ≤ ∫ y in ball 0 1, S y :=
    calc δ ^ 2 / 32 * v = ∫ _ in ball (0 : Space 4) ρ, δ ^ 2 / 32 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ y in ball 0 ρ, S y := setIntegral_mono_on
          (integrableOn_const measure_ball_lt_top.ne) (hint.mono_set (ball_subset_ball hρ1))
          measurableSet_ball hlow
      _ ≤ _ := setIntegral_mono_set hint
          (Filter.Eventually.of_forall fun y => covNormSq_nonneg _ _)
          (ball_subset_ball hρ1).eventuallyLE
  rw [setIntegral_covNormSq_rescaledForm hU (hs.smooth c) hσ hballU] at h1
  have h2 : ∫ z in ball x₁ σ, covNormSq β (a c) 0 z ≤ ∫ z in ball x₀ R, covNormSq β (a c) 0 z :=
    setIntegral_mono_set ((hS.integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      ball_subset_closedBall)
      (Filter.Eventually.of_forall fun y => covNormSq_nonneg _ _) hball.eventuallyLE
  linarith [show 0 < δ ^ 2 / 32 * v by positivity]

end Four

end Gauge.CurvatureEstimates
