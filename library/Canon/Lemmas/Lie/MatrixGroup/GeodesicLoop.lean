/-
Every loop in a compact group of matrices is homotopic to a one-parameter loop.
-/
import Canon.Lemmas.Lie.MatrixGroup.SmallSteps
import Canon.Lemmas.Lie.MatrixGroup.ExpDerivative
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Shortening loops

Let `G` be a compact connected group of matrices with an inner product `q` on its Lie algebra
that is invariant under the brackets.  Among the polygons of a given class with a given number
of vertices one has least energy; at it the directions of the two steps at every vertex are equal,
so it is a one-parameter loop `t ↦ exp (t X)`.

## Main results

* `Gauge.SmallSteps.Chart.exists_exp_homotopic`: every loop is homotopic to such a loop.
-/

open NormedSpace Filter Topology Set
open scoped unitInterval
open scoped Matrix.Norms.L2Operator

namespace Gauge.SmallSteps.Chart

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)} (c : Chart G)
  (q : Matrix n n ℂ →L[ℝ] Matrix n n ℂ →L[ℝ] ℝ)
  (hsymm : ∀ X Y, q X Y = q Y X)
  (hinvq : ∀ X ∈ c.lie, ∀ Y ∈ c.lie, ∀ Z ∈ c.lie,
    q (X * Y - Y * X) Z = -q Y (X * Z - Z * X))

include c in
/-- Conjugation by a one-parameter group preserves the Lie algebra. -/
theorem conj_mem_lie {A W : Matrix n n ℂ} (hA : A ∈ c.lie) (hW : W ∈ c.lie) (u : ℝ) :
    exp ((-u) • A) * W * exp (u • A) ∈ c.lie := by
  rw [c.mem_lie] at hA hW ⊢
  refine JonesRep.lieSet_conj_mem (fun _ ha _ hb => mul_mem ha hb) (hA (-u)) (hA u) ?_ ?_ hW
  · rw [neg_smul, exp_neg_mul_exp]
  · rw [neg_smul, exp_mul_exp_neg]

include hinvq in
/-- The component along `A` is constant under conjugation by the group of `A`. -/
theorem apply_conj_eq {A W : Matrix n n ℂ} (hA : A ∈ c.lie) (hW : W ∈ c.lie) (u : ℝ) :
    q A (exp ((-u) • A) * W * exp (u • A)) = q A W := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  set w : ℝ → Matrix n n ℂ := fun u => exp ((-u) • A) * W * exp (u • A) with hw
  have hd : ∀ u, HasDerivAt (fun u => q A (w u)) 0 u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => exp ((-u) • A)) (-A * exp (u • -A)) u := by
      simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const' (-A) u
    have hwd : HasDerivAt w (w u * A - A * w u) u := by
      refine ((h1.mul_const W).mul (hasDerivAt_exp_smul_const A u)).congr_deriv ?_
      simp only [hw, smul_neg, neg_smul]
      noncomm_ring
    refine ((q A).hasFDerivAt.comp_hasDerivAt u hwd).congr_deriv ?_
    have h2 : q (A * A - A * A) (w u) = -q A (A * w u - w u * A) :=
      hinvq A hA A hA _ (c.conj_mem_lie hA hW u)
    rw [sub_self, map_zero, zero_apply, zero_eq_neg] at h2
    rw [← neg_sub, map_neg, h2, neg_zero]
  have h := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) u 0
  simpa [hw] using h

include hsymm hinvq in
/-- If `exp ∘ h` has the derivative `exp A * Z` where `h = A`, the derivative of `q (h, h)` is
`2 q (A, Z)`. -/
theorem hasDerivAt_apply_self {A Z : Matrix n n ℂ} {h : ℝ → Matrix n n ℂ} {W : Matrix n n ℂ}
    (hA : A ∈ c.lie) (hmem : ∀ ε, h ε ∈ c.lie) (h0 : h 0 = A) (hW : HasDerivAt h W 0)
    (hexp : HasDerivAt (fun ε => exp (h ε)) (exp A * Z) 0) :
    HasDerivAt (fun ε => q (h ε) (h ε)) (2 * q A Z) 0 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have hWl : W ∈ c.lie := c.lie.closed_of_finiteDimensional.mem_of_tendsto hW.tendsto_slope_zero
    (Eventually.of_forall fun ε => c.lie.smul_mem _ (c.lie.sub_mem (hmem _) (hmem _)))
  have hZ : (∫ u in (0 : ℝ)..1, exp ((-u) • A) * W * exp (u • A)) = Z := by
    have h1 := (hasDerivAt_exp_comp hW).unique hexp
    rw [h0] at h1
    have h2 := congrArg (exp (-A) * ·) h1
    simpa only [← mul_assoc, exp_neg_mul_exp, one_mul] using h2
  have hint : q A Z = q A W := by
    rw [← hZ, ← (q A).intervalIntegral_comp_comm (Continuous.intervalIntegrable (by fun_prop) 0 1),
      intervalIntegral.integral_congr fun u _ => c.apply_conj_eq q hinvq hA hWl u]
    simp
  have h2 : HasDerivAt (fun ε => q (h ε) (h ε)) (q (h 0) W + q W (h 0)) 0 :=
    q.hasDerivAt_of_bilinear (fun _ => hW) (fun _ => hW)
  refine h2.congr_deriv ?_
  rw [h0, hint, hsymm W A]
  ring

variable (hc : IsCompact (G : Set (Matrix n n ℂ)))
  (hpos : ∀ X ∈ c.lie, X ≠ 0 → 0 < q X X)

/-- The energy of a polygon with `M` steps. -/
noncomputable def energy (v : ℕ → G) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, q (c.dir (v k) (v (k + 1))) (c.dir (v k) (v (k + 1)))

include hpos in
/-- The inner product bounds the norm on the Lie algebra. -/
theorem exists_norm_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ X ∈ c.lie, C * ‖X‖ ^ 2 ≤ q X X := by
  let S := Metric.sphere (0 : Matrix n n ℂ) 1 ∩ (c.lie : Set (Matrix n n ℂ))
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun X hX => ?_⟩
    rcases eq_or_ne X 0 with rfl | h0
    · simp
    · refine absurd hS (nonempty_iff_ne_empty.1 ⟨‖X‖⁻¹ • X, ?_, c.lie.smul_mem _ hX⟩)
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  obtain ⟨X₀, ⟨hX₀, hX₀l⟩, hmin⟩ := ((isCompact_sphere (0 : Matrix n n ℂ) 1).inter_right
    c.lie.closed_of_finiteDimensional).exists_isMinOn hS
    (show Continuous fun X => q X X by fun_prop).continuousOn
  refine ⟨q X₀ X₀, hpos X₀ hX₀l fun h => by simp [h] at hX₀, fun X hX => ?_⟩
  rcases eq_or_ne X 0 with rfl | h0
  · simp
  have hn := norm_pos_iff.2 h0
  have h1 : q X₀ X₀ ≤ q (‖X‖⁻¹ • X) (‖X‖⁻¹ • X) :=
    hmin ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne'], c.lie.smul_mem _ hX⟩
  simp only [map_smul, smul_apply, smul_eq_mul] at h1
  rw [← mul_assoc, ← mul_inv, ← sq, le_inv_mul_iff₀ (by positivity)] at h1
  linarith

variable [PathConnectedSpace G]

/-- A loop is homotopic to polygons of arbitrarily small energy. -/
theorem exists_loop_homotopic_energy_le (γ : Path (1 : G) 1) {E₀ : ℝ} (hE₀ : 0 < E₀) :
    ∃ (M : ℕ) (v : ℕ → G), 0 < M ∧ v 0 = 1 ∧ v M = 1 ∧ (∀ k < M, c.Step (v k) (v (k + 1))) ∧
      c.energy q v M ≤ E₀ ∧ (c.loop v M).Homotopic γ := by
  classical
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let f : I × I → Matrix n n ℂ := fun p => (γ p.1 : Matrix n n ℂ).adjugate * (γ p.2 : Matrix n n ℂ)
  have hf : Continuous f :=
    ((continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).matrix_adjugate).mul
      (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
  have hl : ContinuousAt c.log 1 := (c.differentiableAt 1 (mem_of_mem_nhds c.V_mem_nhds)).continuousAt
  have hlog1 : c.log 1 = 0 := by
    simpa using c.log_exp 0 (zero_mem _) (by simp [c.δ_pos.le])
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ g in 𝓝 (1 : Matrix n n ℂ), g ∈ c.V from c.V_mem_nhds).and
      (hl.tendsto.eventually (show ∀ᶠ a in 𝓝 (c.log 1), ‖a‖ ≤ c.δ from by
        filter_upwards [Metric.closedBall_mem_nhds (c.log 1) c.δ_pos] with a ha
        rwa [hlog1, mem_closedBall_zero_iff] at ha)))
  obtain ⟨η, hη, hu⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hf) r hr
  have hnear : ∀ s t : I, dist s t < η →
      f (s, t) ∈ c.V ∧ c.Step (γ s) (γ t) := fun s t hst => by
    have h1 : f (s, s) = 1 := c.adjugate_mul _
    have h2 := hrball (y := f (s, t)) (by
      rw [← h1]
      exact hu (by simpa [Prod.dist_eq, dist_comm] using hst))
    refine ⟨h2.1, c.log (f (s, t)), c.log_mem _, ?_, ?_⟩
    · exact h2.2
    · rw [c.exp_log _ h2.1 (mul_mem (c.adjugate_mem _ (γ s).2) (γ t).2), ← mul_assoc,
        c.mul_adjugate, one_mul]
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  let N₀ := N + 1
  have hN0 : (0 : ℝ) < N₀ := by positivity
  let τ : ℕ → I := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / N₀)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτN : τ N₀ = 1 := by simp [τ, hN0.ne']
  have hτ : ∀ k, ∀ s ∈ uIcc (τ k) (τ (k + 1)), dist (τ k) s < η := fun k s hs => by
    refine lt_of_le_of_lt ?_ hN
    have h1 : dist (τ k) (τ (k + 1)) ≤ 1 / ((N : ℝ) + 1) := by
      refine ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans (le_of_eq ?_)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, Nat.cast_add, Nat.cast_one, N₀]
      rw [← sub_div, sub_add_cancel_left, neg_div, abs_neg, abs_of_nonneg (by positivity)]
    refine le_trans ?_ h1
    have hle : τ k ≤ τ (k + 1) := monotone_projIcc _ (by gcongr; simp)
    rw [uIcc_of_le hle] at hs
    obtain ⟨h2, h3⟩ := hs
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.2 (Subtype.coe_le_coe.2 h2)),
      abs_of_nonpos (sub_nonpos.2 (Subtype.coe_le_coe.2 hle))]
    linarith [Subtype.coe_le_coe.2 h3]
  let a : ℕ → G := fun k => γ (τ k)
  have hastep : ∀ k, c.Step (a k) (a (k + 1)) := fun k =>
    (hnear _ _ (hτ k _ right_mem_uIcc)).2
  have ha : (c.loop a N₀).Homotopic γ :=
    c.loop_sample γ τ a (fun _ => rfl) N₀ hτ0 hτN (fun k _ => hastep k)
      fun k _ s hs => (hnear _ _ (hτ k s hs)).1
  -- the subdivision
  obtain ⟨m, hm⟩ := exists_nat_ge (N₀ * ‖q‖ * c.δ ^ 2 / E₀)
  let m' := m + 1
  let Y : ℕ → Matrix n n ℂ := fun k => c.dir (a k) (a (k + 1))
  let b : ℕ → G := fun j => c.segPoint (a (j / m')) (a (j / m' + 1)) (((j % m' : ℕ) : ℝ) / m')
  have hm0 : 0 < m' := Nat.succ_pos m
  have hfrac : ∀ j, ((j % m' : ℕ) : ℝ) / m' ∈ Icc (0 : ℝ) 1 := fun j => by
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    exact_mod_cast (Nat.mod_lt j hm0).le
  have hsmall : ∀ k (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ‖t • Y k‖ ≤ c.δ := fun k t ht =>
    c.norm_smul_dir_le (hastep k) ⟨t, ht⟩
  have hab : ∀ j, c.Step (a (j / m')) (b j) := fun j =>
    ⟨_, c.lie.smul_mem _ (c.log_mem _), hsmall _ _ (hfrac j), rfl⟩
  have hnext : ∀ j, (b (j + 1) : Matrix n n ℂ) =
      (a (j / m') : Matrix n n ℂ) * exp ((((j % m' + 1 : ℕ) : ℝ) / m') • Y (j / m')) := fun j => by
    rcases Nat.lt_or_ge (j % m' + 1) m' with hlt | hge
    · have h1 : (j + 1) / m' = j / m' ∧ (j + 1) % m' = j % m' + 1 := by
        refine (Nat.div_mod_unique hm0).2 ⟨?_, hlt⟩
        have := Nat.mod_add_div j m'
        omega
      show (a ((j + 1) / m') : Matrix n n ℂ) * exp (_ • c.dir _ _) = _
      rw [h1.1, h1.2]
    · have h0 : j % m' + 1 = m' := le_antisymm (Nat.mod_lt j hm0) hge
      have h1 : (j + 1) / m' = j / m' + 1 ∧ (j + 1) % m' = 0 := by
        refine (Nat.div_mod_unique hm0).2 ⟨?_, hm0⟩
        have := Nat.mod_add_div j m'
        rw [Nat.mul_add, mul_one]
        omega
      show (a ((j + 1) / m') : Matrix n n ℂ) * exp (_ • c.dir _ _) = _
      rw [h1.1, h1.2, h0, Nat.cast_zero, zero_div, zero_smul, exp_zero, mul_one,
        div_self (by positivity), one_smul, c.mul_exp_dir (hastep _)]
  have hfrac' : ∀ j, ((j % m' + 1 : ℕ) : ℝ) / m' ∈ Icc (0 : ℝ) 1 := fun j => by
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    exact_mod_cast Nat.mod_lt j hm0
  have habn : ∀ j, c.Step (a (j / m')) (b (j + 1)) := fun j =>
    ⟨_, c.lie.smul_mem _ (c.log_mem _), hsmall _ _ (hfrac' j), (hnext j).symm⟩
  have hbb : ∀ j, (b j : Matrix n n ℂ) * exp ((1 / (m' : ℝ)) • Y (j / m')) = b (j + 1) := fun j => by
    rw [hnext, show (b j : Matrix n n ℂ) = (a (j / m') : Matrix n n ℂ) *
      exp ((((j % m' : ℕ) : ℝ) / m') • Y (j / m')) from rfl, mul_assoc, ← exp_add_of_commute
      (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
    congr 3
    push_cast
    ring
  have hbstep : ∀ j, c.Step (b j) (b (j + 1)) := fun j => ⟨_, c.lie.smul_mem _ (c.log_mem _),
    hsmall _ _ ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hm0)⟩, hbb j⟩
  have ha0 : a 0 = 1 := by simp [a, hτ0]
  have haN : a N₀ = 1 := by simp [a, hτN]
  have hb0 : b 0 = 1 := Subtype.ext (by simp [b, segPoint, ha0])
  have hbN : b (N₀ * m') = 1 := Subtype.ext (by
    simp [b, segPoint, Nat.mul_div_cancel _ hm0, haN])
  have key : ∀ j, (c.poly b j).Homotopic ((c.poly a (j / m')).trans (c.seg (a (j / m')) (b j))) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.zero_div]
      refine (c.seg_trans_seg ?_ ?_ ?_).symm
      · rw [ha0]; exact c.step_self 1
      · rw [ha0, hb0]; exact c.step_self 1
      · rw [hb0]; exact c.step_self 1
    | succ j ih =>
      have h1 : (c.poly b (j + 1)).Homotopic
          ((c.poly a (j / m')).trans (c.seg (a (j / m')) (b (j + 1)))) := by
        simp only [poly]
        exact (ih.hcomp (Path.Homotopic.refl _)).trans ((Path.Homotopic.trans_assoc _ _ _).trans
          ((Path.Homotopic.refl _).hcomp (c.seg_trans_seg (hab j) (hbstep j) (habn j))))
      refine h1.trans ?_
      have h2 : (j + 1) / m' = j / m' ∨ (j + 1) / m' = j / m' + 1 := by
        rw [Nat.succ_div]
        split_ifs <;> simp
      have hstep' := hab (j + 1)
      rcases h2 with h2 | h2 <;> rw [h2] at hstep' ⊢
      simp only [poly]
      exact ((Path.Homotopic.refl _).hcomp
        (c.seg_trans_seg (hastep _) hstep' (habn j)).symm).trans
        (Path.Homotopic.trans_assoc _ _ _).symm
  refine ⟨N₀ * m', b, Nat.mul_pos (Nat.succ_pos N) hm0, hb0, hbN, fun j _ => hbstep j, ?_, ?_⟩
  · have hY : ∀ j, c.dir (b j) (b (j + 1)) = (1 / (m' : ℝ)) • Y (j / m') := fun j =>
      c.dir_eq (c.lie.smul_mem _ (c.log_mem _))
        (hsmall _ _ ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hm0)⟩) (hbb j)
    have hterm : ∀ j, q (c.dir (b j) (b (j + 1))) (c.dir (b j) (b (j + 1))) ≤
        ‖q‖ * c.δ ^ 2 / (m' : ℝ) ^ 2 := fun j => by
      rw [hY]
      refine (Real.le_norm_self _).trans ((q.le_opNorm₂ _ _).trans ?_)
      have h1 : ‖(1 / (m' : ℝ)) • Y (j / m')‖ ≤ c.δ / m' := by
        rw [norm_smul, norm_div, norm_one, Real.norm_natCast, one_div_mul_eq_div]
        gcongr
        exact c.norm_dir_le (hastep _)
      calc _ ≤ ‖q‖ * (c.δ / m') * (c.δ / m') := by
            have := c.δ_pos
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hterm j).trans ?_
    rw [Finset.card_range, nsmul_eq_mul, div_le_iff₀ hE₀] at *
    push_cast
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h2 : (m : ℝ) ≤ m' := by exact_mod_cast Nat.le_succ m
    have h3 : (1 : ℝ) ≤ m' := by exact_mod_cast hm0
    nlinarith [mul_nonneg (mul_nonneg hN0.le (norm_nonneg q)) (sq_nonneg c.δ),
      mul_nonneg hE₀.le (mul_nonneg (zero_le_one.trans h3) (sub_nonneg.2 h2))]
  · refine Path.Homotopic.trans ?_ ha
    refine ((key (N₀ * m')).hcomp (Path.Homotopic.refl _)).trans ?_
    refine (Path.Homotopic.trans_assoc _ _ _).trans ?_
    rw [Nat.mul_div_cancel _ hm0]
    exact (Path.Homotopic.refl _).hcomp (c.seg_trans_seg (by rw [haN, hbN]; exact c.step_self 1)
      (by rw [hbN]; exact c.step_self 1) (by rw [haN]; exact c.step_self 1))

include hsymm hinvq hc hpos in
/-- **Shortening.**  Every loop at `1` is homotopic to a one-parameter loop `t ↦ exp (t X)`. -/
theorem exists_exp_homotopic (γ : Path (1 : G) 1) :
    ∃ X, X ∈ c.lie ∧ exp X = 1 ∧ ∃ δ : Path (1 : G) 1,
      (∀ t, (δ t : Matrix n n ℂ) = exp ((t : ℝ) • X)) ∧ γ.Homotopic δ := by
  classical
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨C, hC, hCle⟩ := c.exists_norm_sq_le q hpos
  set E₀ := C * (c.δ / 2) ^ 2 with hE₀def
  have hE₀ : 0 < E₀ := mul_pos hC (pow_pos (half_pos c.δ_pos) 2)
  obtain ⟨M, v₀, hM, hv00, hv0M, hv0s, hv0E, hv0γ⟩ :=
    c.exists_loop_homotopic_energy_le q γ hE₀
  have : CompactSpace G := isCompact_iff_compactSpace.1 hc
  let ext' : (Fin (M + 1) → G) → ℕ → G := fun f k => f ⟨min k M, by omega⟩
  have hext : ∀ k, Continuous fun f => ext' f k := fun k => continuous_apply _
  let pair : ℕ → (Fin (M + 1) → G) → Matrix n n ℂ := fun k f =>
    (ext' f k : Matrix n n ℂ).adjugate * (ext' f (k + 1) : Matrix n n ℂ)
  have hpair : ∀ k, Continuous (pair k) := fun k =>
    ((continuous_subtype_val.comp (hext k)).matrix_adjugate).mul
      (continuous_subtype_val.comp (hext (k + 1)))
  let D : Set (Fin (M + 1) → G) :=
    {f | ext' f 0 = 1 ∧ ext' f M = 1 ∧ ∀ k < M, c.Step (ext' f k) (ext' f (k + 1))}
  have hDcl : IsClosed D := by
    have hB : IsClosed (exp '' (Metric.closedBall 0 c.δ ∩ (c.lie : Set (Matrix n n ℂ)))) :=
      (((isCompact_closedBall _ _).inter_right c.lie.closed_of_finiteDimensional).image
        exp_continuous).isClosed
    refine (isClosed_eq (hext 0) continuous_const).inter
      ((isClosed_eq (hext M) continuous_const).inter ?_)
    show IsClosed {f | ∀ k < M, c.Step (ext' f k) (ext' f (k + 1))}
    simp only [step_iff, ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => hB.preimage (hpair k)
  have hEc : ContinuousOn (fun f => c.energy q (ext' f) M) D := by
    refine continuousOn_finsetSum _ fun k hk f hf => ?_
    have hd : ContinuousAt (fun f => c.dir (ext' f k) (ext' f (k + 1))) f := by
      obtain ⟨X, ⟨hX, hXl⟩, hXe⟩ := c.step_iff.1 (hf.2.2 k (Finset.mem_range.1 hk))
      have hV : pair k f ∈ c.V := by
        rw [show pair k f = exp X from hXe.symm]
        simpa using c.mul_mem_V X 0 (mem_closedBall_zero_iff.1 hX) (by simp [c.δ_pos.le])
      exact ContinuousAt.comp (f := pair k) (c.differentiableAt _ hV).continuousAt
        (hpair k).continuousAt
    exact ((show Continuous fun X => q X X by fun_prop).continuousAt.comp hd).continuousWithinAt
  let K : Set (Fin (M + 1) → G) :=
    {f | f ∈ D ∧ c.energy q (ext' f) M ≤ E₀ ∧ (c.loop (ext' f) M).Homotopic γ}
  have hedge : ∀ f ∈ D, c.Step 1 (ext' f 0) ∧ c.Step (ext' f M) 1 := fun f hf =>
    ⟨by rw [hf.1]; exact c.step_self 1, by rw [hf.2.1]; exact c.step_self 1⟩
  have hmove : ∀ f ∈ D, ∀ g ∈ D, (∀ k ≤ M, c.Step (ext' f k) (ext' g k)) →
      (c.loop (ext' f) M).Homotopic (c.loop (ext' g) M) := fun f hf g hg h =>
    c.loop_move (hedge f hf).1 (hedge g hg).1 hf.2.2 hg.2.2 (hedge f hf).2 (hedge g hg).2 h
  have hKcl : IsClosed K := by
    refine isClosed_of_closure_subset fun f hf => ?_
    have hfD : f ∈ D := hDcl.closure_subset_iff.2 (fun g hg => hg.1) hf
    have hfE : c.energy q (ext' f) M ≤ E₀ :=
      ((hDcl.isClosed_le hEc continuousOn_const).closure_subset_iff.2
        (fun g hg => ⟨hg.1, hg.2.1⟩) hf).2
    refine ⟨hfD, hfE, ?_⟩
    have hlog1 : c.log 1 = 0 := by
      simpa using c.log_exp 0 (zero_mem _) (by simp [c.δ_pos.le])
    have hl : ContinuousAt c.log 1 :=
      (c.differentiableAt 1 (mem_of_mem_nhds c.V_mem_nhds)).continuousAt
    have hsmall : {a | a ∈ c.V ∧ ‖c.log a‖ ≤ c.δ} ∈ 𝓝 (1 : Matrix n n ℂ) := by
      have h' : ∀ᶠ a in 𝓝 (1 : Matrix n n ℂ), ‖c.log a‖ ≤ c.δ :=
        hl.tendsto.eventually (show ∀ᶠ a in 𝓝 (c.log 1), ‖a‖ ≤ c.δ from by
          filter_upwards [Metric.closedBall_mem_nhds (c.log 1) c.δ_pos] with a ha
          rwa [hlog1, mem_closedBall_zero_iff] at ha)
      filter_upwards [c.V_mem_nhds, h'] with a ha ha'
      exact ⟨ha, ha'⟩
    have hev : ∀ᶠ g in 𝓝 f, ∀ k ∈ Finset.range (M + 1), c.Step (ext' g k) (ext' f k) := by
      rw [eventually_all_finset]
      intro k _
      have hcg : Continuous fun g => (ext' g k : Matrix n n ℂ).adjugate * (ext' f k : Matrix n n ℂ) :=
        ((continuous_subtype_val.comp (hext k)).matrix_adjugate).mul continuous_const
      filter_upwards [(hcg.tendsto' f 1 (c.adjugate_mul _)) hsmall] with g hg
      refine ⟨_, c.log_mem _, hg.2, ?_⟩
      rw [c.exp_log _ hg.1 (mul_mem (c.adjugate_mem _ (ext' g k).2) (ext' f k).2), ← mul_assoc,
        c.mul_adjugate, one_mul]
    obtain ⟨g, hg, hgK⟩ := mem_closure_iff_nhds.1 hf _ hev
    exact (hmove g hgK.1 f hfD fun k hk => hg k (Finset.mem_range.2 (by omega))).symm.trans hgK.2.2
  -- the initial polygon
  have hv0 : ∀ k ≤ M, ext' (fun i => v₀ i) k = v₀ k := fun k hk => by
    simp [ext', min_eq_left hk]
  have hv0D : (fun i : Fin (M + 1) => v₀ i) ∈ D := by
    refine ⟨(hv0 0 (Nat.zero_le M)).trans hv00, (hv0 M le_rfl).trans hv0M, fun k hk => ?_⟩
    rw [hv0 k hk.le, hv0 (k + 1) hk]
    exact hv0s k hk
  have hv0K : (fun i : Fin (M + 1) => v₀ i) ∈ K := by
    refine ⟨hv0D, le_of_eq_of_le (Finset.sum_congr rfl fun k hk => ?_) hv0E, ?_⟩
    · rw [hv0 k (Finset.mem_range.1 hk).le, hv0 (k + 1) (Finset.mem_range.1 hk)]
    · refine Path.Homotopic.trans ?_ hv0γ
      refine c.loop_move (hedge _ hv0D).1 (by rw [hv00]; exact c.step_self 1) hv0D.2.2 hv0s
        (hedge _ hv0D).2 (by rw [hv0M]; exact c.step_self 1) fun k hk => ?_
      rw [hv0 k hk]
      exact c.step_self _
  -- the polygon of least energy
  obtain ⟨f, ⟨hfD, hfE, hfγ⟩, hmin⟩ := (hKcl.isCompact).exists_isMinOn ⟨_, hv0K⟩
    (hEc.mono fun g hg => hg.1)
  have hnorm : ∀ k < M, ‖c.dir (ext' f k) (ext' f (k + 1))‖ ≤ c.δ / 2 := fun k hk => by
    have h1 : q (c.dir (ext' f k) (ext' f (k + 1))) (c.dir (ext' f k) (ext' f (k + 1))) ≤ E₀ := by
      refine le_trans (Finset.single_le_sum (f := fun j => q (c.dir (ext' f j) (ext' f (j + 1)))
        (c.dir (ext' f j) (ext' f (j + 1)))) (fun j _ => ?_) (Finset.mem_range.2 hk)) hfE
      exact (mul_nonneg hC.le (sq_nonneg _)).trans (hCle _ (c.log_mem _))
    have h2 := (hCle _ (c.log_mem _)).trans h1
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (half_pos c.δ_pos).le two_ne_zero |>.1
      (le_of_mul_le_mul_left h2 hC)
  have hlin : ∀ k, 0 < k → k < M →
      c.dir (ext' f (k - 1)) (ext' f k) = c.dir (ext' f k) (ext' f (k + 1)) := by
    intro k hk0 hkM
    set x := ext' f (k - 1) with hxdef
    set y := ext' f k with hydef
    set z := ext' f (k + 1) with hzdef
    set A := c.dir x y with hA
    set B := c.dir y z with hB
    have hk1 : k - 1 + 1 = k := by omega
    have hxy : c.Step x y := by
      have := hfD.2.2 (k - 1) (by omega)
      rwa [hk1] at this
    have hyz : c.Step y z := hfD.2.2 k hkM
    have hAn : ‖A‖ ≤ c.δ / 2 := by
      have := hnorm (k - 1) (by omega)
      rwa [hk1] at this
    have hBn : ‖B‖ ≤ c.δ / 2 := hnorm k hkM
    suffices key : ∀ Z ∈ c.lie, q A Z = q B Z by
      by_contra hne
      have h1 := hpos (A - B) (c.lie.sub_mem (c.log_mem _) (c.log_mem _)) (sub_ne_zero.2 hne)
      have h2 : q (A - B) (A - B) = 0 := by
        rw [map_sub q, sub_apply,
          key (A - B) (c.lie.sub_mem (c.log_mem _) (c.log_mem _)), sub_self]
      exact h1.ne' h2
    intro Z hZ
    -- the variation of the vertex
    let y' : ℝ → G := fun ε =>
      ⟨(y : Matrix n n ℂ) * exp (ε • Z), mul_mem y.2 (c.exp_mem (c.lie.smul_mem ε hZ))⟩
    have hy' : Continuous fun ε => (y' ε : Matrix n n ℂ) :=
      continuous_const.mul (continuous_exp_smul Z)
    let h₁ : ℝ → Matrix n n ℂ := fun ε => c.dir x (y' ε)
    let h₂ : ℝ → Matrix n n ℂ := fun ε => c.dir (y' ε) z
    have hy0 : y' 0 = y := Subtype.ext (by simp [y'])
    have hd1 : HasDerivAt (fun ε => (x : Matrix n n ℂ).adjugate * (y' ε : Matrix n n ℂ))
        (exp A * Z) 0 := by
      have h := (hasDerivAt_exp_smul_const Z (0 : ℝ)).const_mul
        ((x : Matrix n n ℂ).adjugate * (y : Matrix n n ℂ))
      rw [zero_smul, exp_zero, one_mul] at h
      rw [← c.mul_exp_dir hxy, ← mul_assoc, c.adjugate_mul, one_mul] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)
      simp only [y']
      rw [← c.mul_exp_dir hxy, ← mul_assoc, ← mul_assoc, c.adjugate_mul, one_mul]
    have hyadj : ∀ ε, (y' ε : Matrix n n ℂ).adjugate * (z : Matrix n n ℂ) =
        exp ((-ε) • Z) * exp B := fun ε => by
      have h1 : (y' ε : Matrix n n ℂ).adjugate =
          exp ((-ε) • Z) * (y : Matrix n n ℂ).adjugate := by
        refine left_inv_eq_right_inv (c.adjugate_mul _) ?_
        simp only [y']
        rw [mul_assoc, ← mul_assoc (exp (ε • Z)), neg_smul, exp_mul_exp_neg, one_mul,
          c.mul_adjugate]
      rw [h1, mul_assoc, ← c.mul_exp_dir hyz, ← mul_assoc (y : Matrix n n ℂ).adjugate,
        c.adjugate_mul, one_mul]
    have hd2 : HasDerivAt (fun ε => (y' ε : Matrix n n ℂ).adjugate * (z : Matrix n n ℂ))
        (exp B * -(exp (-B) * Z * exp B)) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => exp ((-ε) • Z)) (-Z) 0 := by
        simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-Z) (0 : ℝ)
      refine ((h1.mul_const (exp B)).congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall hyadj)
      rw [mul_neg, ← mul_assoc, ← mul_assoc, exp_mul_exp_neg, one_mul, neg_mul]
    have hev1 : ∀ᶠ ε in 𝓝 (0 : ℝ), c.Step x (y' ε) ∧ DifferentiableAt ℝ h₁ ε ∧
        exp (h₁ ε) = (x : Matrix n n ℂ).adjugate * (y' ε : Matrix n n ℂ) ∧ c.Step y (y' ε) := by
      have hlim : Tendsto (fun ε : ℝ => ‖ε • Z‖) (𝓝 0) (𝓝 0) :=
        (continuous_id.smul continuous_const).norm.tendsto' 0 0 (by simp)
      have hlim2 : Tendsto (fun ε => ‖h₁ ε‖) (𝓝 0) (𝓝 ‖A‖) := by
        have hV : (x : Matrix n n ℂ).adjugate * (y' 0 : Matrix n n ℂ) ∈ c.V := by
          rw [hy0, ← c.mul_exp_dir hxy, ← mul_assoc, c.adjugate_mul, one_mul]
          simpa using c.mul_mem_V A 0 (c.norm_dir_le hxy) (by simp [c.δ_pos.le])
        have := ContinuousAt.comp (f := fun ε => (x : Matrix n n ℂ).adjugate *
          (y' ε : Matrix n n ℂ)) (c.differentiableAt _ hV).continuousAt hd1.continuousAt
        have h2 := this.norm
        simp only [ContinuousAt, Function.comp_apply, hy0] at h2
        exact h2
      filter_upwards [hlim.eventually (gt_mem_nhds c.δ_pos),
        hlim2.eventually (gt_mem_nhds (hAn.trans_lt (half_lt_self c.δ_pos)))] with ε hε hε2
      have hV : (x : Matrix n n ℂ).adjugate * (y' ε : Matrix n n ℂ) ∈ c.V := by
        simp only [y']
        rw [← c.mul_exp_dir hxy, ← mul_assoc, ← mul_assoc, c.adjugate_mul, one_mul]
        exact c.mul_mem_V A _ (c.norm_dir_le hxy) hε.le
      have hexp := c.exp_log _ hV (mul_mem (c.adjugate_mem _ x.2) (y' ε).2)
      refine ⟨⟨_, c.log_mem _, hε2.le, ?_⟩, ?_, hexp, _, c.lie.smul_mem ε hZ, hε.le, rfl⟩
      · rw [hexp, ← mul_assoc, c.mul_adjugate, one_mul]
      · exact (c.differentiableAt _ hV).fun_comp'
          (f := fun s : ℝ => (x : Matrix n n ℂ).adjugate * ((y : Matrix n n ℂ) * exp (s • Z))) ε
          (((hasDerivAt_exp_smul_const Z ε).differentiableAt.const_mul _).const_mul _)
    have hev2 : ∀ᶠ ε in 𝓝 (0 : ℝ), c.Step (y' ε) z ∧ DifferentiableAt ℝ h₂ ε ∧
        exp (h₂ ε) = (y' ε : Matrix n n ℂ).adjugate * (z : Matrix n n ℂ) := by
      have hlim : Tendsto (fun ε : ℝ => ‖(-ε) • Z‖) (𝓝 0) (𝓝 0) :=
        (continuous_neg.smul continuous_const).norm.tendsto' 0 0 (by simp)
      have hlim2 : Tendsto (fun ε => ‖h₂ ε‖) (𝓝 0) (𝓝 ‖B‖) := by
        have hV : (y' 0 : Matrix n n ℂ).adjugate * (z : Matrix n n ℂ) ∈ c.V := by
          rw [hy0, ← c.mul_exp_dir hyz, ← mul_assoc, c.adjugate_mul, one_mul]
          simpa using c.mul_mem_V B 0 (c.norm_dir_le hyz) (by simp [c.δ_pos.le])
        have := ContinuousAt.comp (f := fun ε => (y' ε : Matrix n n ℂ).adjugate *
          (z : Matrix n n ℂ)) (c.differentiableAt _ hV).continuousAt hd2.continuousAt
        have h2 := this.norm
        simp only [ContinuousAt, Function.comp_apply, hy0] at h2
        exact h2
      filter_upwards [hlim.eventually (gt_mem_nhds c.δ_pos),
        hlim2.eventually (gt_mem_nhds (hBn.trans_lt (half_lt_self c.δ_pos)))] with ε hε hε2
      have hV : (y' ε : Matrix n n ℂ).adjugate * (z : Matrix n n ℂ) ∈ c.V := by
        rw [hyadj]
        exact c.mul_mem_V _ B hε.le (c.norm_dir_le hyz)
      have hexp := c.exp_log _ hV (mul_mem (c.adjugate_mem _ (y' ε).2) z.2)
      refine ⟨⟨_, c.log_mem _, hε2.le, ?_⟩, ?_, hexp⟩
      · rw [hexp, ← mul_assoc, c.mul_adjugate, one_mul]
      · have hdiff : DifferentiableAt ℝ (fun ε : ℝ => exp ((-ε) • Z) * exp B) ε := by
          have := ((hasDerivAt_exp_smul_const (-Z) ε).differentiableAt).mul_const (exp B)
          simpa [neg_smul, smul_neg] using this
        have h := (c.differentiableAt _ hV)
        rw [hyadj] at h
        refine (h.fun_comp' ε hdiff).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        show c.log _ = c.log _
        rw [hyadj]
    -- the energy along the variation
    let g : ℝ → Fin (M + 1) → G := fun ε => Function.update f ⟨k, by omega⟩ (y' ε)
    have hgk : ∀ ε j, j ≤ M → ext' (g ε) j = if j = k then y' ε else ext' f j := fun ε j hj => by
      by_cases h : j = k <;> simp [ext', g, h, min_eq_left hj, Function.update_apply, min_eq_left hkM.le]
    have hEeq : ∀ ε, c.energy q (ext' (g ε)) M = q (h₁ ε) (h₁ ε) + q (h₂ ε) (h₂ ε) +
        ∑ j ∈ (Finset.range M).filter (fun j => ¬(j = k - 1 ∨ j = k)),
          q (c.dir (ext' f j) (ext' f (j + 1))) (c.dir (ext' f j) (ext' f (j + 1))) := fun ε => by
      have h2 : (Finset.range M).filter (fun j => j = k - 1 ∨ j = k) = {k - 1, k} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [energy, ← Finset.sum_filter_add_sum_filter_not _ (fun j => j = k - 1 ∨ j = k), h2,
        Finset.sum_pair (by omega)]
      congr 1
      · rw [hgk ε (k - 1) (by omega), hgk ε (k - 1 + 1) (by omega), hgk ε k hkM.le,
          hgk ε (k + 1) hkM, hk1, if_pos rfl, if_neg (by omega), if_neg (by omega)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_range, not_or] at hj
        rw [hgk ε j hj.1.le, hgk ε (j + 1) hj.1, if_neg hj.2.2, if_neg (by omega)]
    have hext0 : ∀ j ≤ M, ext' (g 0) j = ext' f j := fun j hj => by
      rw [hgk 0 j hj]
      split_ifs with h
      · rw [hy0, hydef, h]
      · rfl
    have hmin' : IsLocalMin (fun ε => c.energy q (ext' (g ε)) M) 0 := by
      filter_upwards [hev1, hev2] with ε h1 h2
      have hgD : g ε ∈ D := by
        refine ⟨?_, ?_, fun j hj => ?_⟩
        · rw [hgk ε 0 (Nat.zero_le M), if_neg (by omega)]
          exact hfD.1
        · rw [hgk ε M le_rfl, if_neg (by omega)]
          exact hfD.2.1
        · rw [hgk ε j hj.le, hgk ε (j + 1) hj]
          rcases eq_or_ne j k with rfl | hjk
          · rw [if_pos rfl, if_neg (by omega)]
            exact h2.1
          · rcases eq_or_ne (j + 1) k with hjk' | hjk'
            · rw [if_neg hjk, if_pos hjk', show j = k - 1 by omega]
              exact h1.1
            · rw [if_neg hjk, if_neg hjk']
              exact hfD.2.2 j hj
      have hf0 : c.energy q (ext' (g 0)) M = c.energy q (ext' f) M :=
        Finset.sum_congr rfl fun j hj => by
          rw [hext0 j (Finset.mem_range.1 hj).le, hext0 (j + 1) (Finset.mem_range.1 hj)]
      show c.energy q (ext' (g 0)) M ≤ c.energy q (ext' (g ε)) M
      rw [hf0]
      rcases le_or_gt (c.energy q (ext' (g ε)) M) E₀ with h | h
      · refine hmin ⟨hgD, h, (hmove f hfD _ hgD fun j hj => ?_).symm.trans hfγ⟩
        rw [hgk ε j hj]
        split_ifs with hjk
        · subst hjk
          exact h1.2.2.2
        · exact c.step_self _
      · exact hfE.trans h.le
    have hh1 : HasDerivAt (fun ε => q (h₁ ε) (h₁ ε)) (2 * q A Z) 0 := by
      have h := hev1.self_of_nhds
      refine c.hasDerivAt_apply_self q hsymm hinvq (c.log_mem _) (fun ε => c.log_mem _)
        (show c.dir x (y' 0) = A by rw [hy0]) h.2.1.hasDerivAt ?_
      exact hd1.congr_of_eventuallyEq (hev1.mono fun ε hε => hε.2.2.1)
    have hh2 : HasDerivAt (fun ε => q (h₂ ε) (h₂ ε)) (2 * q B (-(exp (-B) * Z * exp B))) 0 := by
      have h := hev2.self_of_nhds
      refine c.hasDerivAt_apply_self q hsymm hinvq (c.log_mem _) (fun ε => c.log_mem _)
        (show c.dir (y' 0) z = B by rw [hy0]) h.2.1.hasDerivAt ?_
      exact hd2.congr_of_eventuallyEq (hev2.mono fun ε hε => hε.2.2)
    have h0 := hmin'.hasDerivAt_eq_zero (((hh1.add hh2).add_const _).congr_of_eventuallyEq
      (Eventually.of_forall hEeq))
    have h3 := c.apply_conj_eq q hinvq (c.log_mem ((y : Matrix n n ℂ).adjugate * z)) hZ 1
    rw [one_smul, neg_smul, one_smul] at h3
    rw [map_neg, show q B (exp (-B) * Z * exp B) = q B Z from h3] at h0
    linarith
  -- the steps are all equal
  set A := c.dir (ext' f 0) (ext' f 1) with hAdef
  have hall : ∀ k < M, c.dir (ext' f k) (ext' f (k + 1)) = A := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      exact (hlin (k + 1) (Nat.succ_pos k) hk).symm
  have hAl : A ∈ c.lie := c.log_mem _
  have hAn : ‖A‖ ≤ c.δ := (hnorm 0 hM).trans (half_le_self c.δ_pos.le)
  have hvert : ∀ k ≤ M, (ext' f k : Matrix n n ℂ) = exp ((k : ℝ) • A) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hfD.1, Nat.cast_zero, zero_smul, exp_zero]
      rfl
    | succ k ih =>
      intro hk
      rw [← c.mul_exp_dir (hfD.2.2 k hk), hall k hk, ih (by omega), ← exp_add_of_commute
        ((Commute.refl A).smul_left _), Nat.cast_succ, add_smul, one_smul]
  have hX1 : exp ((M : ℝ) • A) = 1 := by
    rw [← hvert M le_rfl, hfD.2.1]
    rfl
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let δp : Path (1 : G) 1 :=
    { toFun := fun t => ⟨exp ((t : ℝ) • (M : ℝ) • A),
        c.exp_mem (c.lie.smul_mem _ (c.lie.smul_mem _ hAl))⟩
      continuous_toFun := ((continuous_exp_smul _).comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simpa using hX1) }
  refine ⟨(M : ℝ) • A, c.lie.smul_mem _ hAl, hX1, δp, fun t => rfl, hfγ.symm.trans ?_⟩
  let τ : ℕ → I := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / M)
  have hτv : ∀ k ≤ M, ext' f k = δp (τ k) := fun k hk => by
    refine Subtype.ext ?_
    show _ = exp ((τ k : ℝ) • (M : ℝ) • A)
    have hmem : (k : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hM').2 (by exact_mod_cast hk)⟩
    rw [show (τ k : ℝ) = k / M by simp [τ, projIcc_of_mem zero_le_one hmem], smul_smul,
      div_mul_cancel₀ _ hM'.ne', hvert k hk]
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hτM : τ M = 1 := by simp [τ, hM'.ne']
  have hstep : ∀ k < M, c.Step (δp (τ k)) (δp (τ (k + 1))) := fun k hk => by
    rw [← hτv k hk.le, ← hτv (k + 1) hk]
    exact hfD.2.2 k hk
  refine (c.loop_move (hedge f hfD).1 ?_ hfD.2.2 hstep (hedge f hfD).2 ?_ fun k hk => ?_).trans
    (c.loop_sample δp τ _ (fun k => rfl) M hτ0 hτM hstep fun k hk s hs => ?_)
  · rw [hτ0, δp.source]; exact c.step_self 1
  · rw [hτM, δp.target]; exact c.step_self 1
  · rw [← hτv k hk]; exact c.step_self _
  · rw [← hτv k hk.le, hvert k hk.le]
    show (exp ((k : ℝ) • A)).adjugate * exp ((s : ℝ) • (M : ℝ) • A) ∈ c.V
    have hmemk : ∀ j ≤ M, (τ j : ℝ) = (j : ℝ) / M := fun j hj => by
      have hmem : (j : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM').2 (by exact_mod_cast hj)⟩
      simp [τ, projIcc_of_mem zero_le_one hmem]
    have hle : (τ k : ℝ) ≤ τ (k + 1) := by
      rw [hmemk k hk.le, hmemk (k + 1) hk]
      gcongr
      simp
    rw [uIcc_of_le (show τ k ≤ τ (k + 1) from hle)] at hs
    have hs1 : (k : ℝ) / M ≤ s := hmemk k hk.le ▸ Subtype.coe_le_coe.2 hs.1
    have hs2 : (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / M := hmemk (k + 1) hk ▸ Subtype.coe_le_coe.2 hs.2
    rw [div_le_iff₀ hM'] at hs1
    rw [le_div_iff₀ hM', Nat.cast_succ] at hs2
    have hadj : (exp ((k : ℝ) • A)).adjugate = exp ((-(k : ℝ)) • A) := by
      refine left_inv_eq_right_inv ?_ (by rw [neg_smul, exp_mul_exp_neg])
      rw [Matrix.adjugate_mul, c.det_eq_one _ (c.exp_mem (c.lie.smul_mem _ hAl)), one_smul]
    rw [hadj, smul_smul, ← exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _),
      ← add_smul]
    have hn : ‖(-(k : ℝ) + (s : ℝ) * M) • A‖ ≤ c.δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg A) (by linarith)).trans hAn
    simpa using c.mul_mem_V _ 0 hn (by simp [c.δ_pos.le])

end Gauge.SmallSteps.Chart
