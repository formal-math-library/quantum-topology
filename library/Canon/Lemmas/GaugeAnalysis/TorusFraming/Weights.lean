/-
Exponential weights and multiples by functions of the time on a cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.CylinderLaplace

/-!
# Functions tame at the two ends of a cylinder

A function on `ℝ × P` is tame when, with all derivatives, it decays exponentially towards `+∞` and
grows less than every exponential towards `-∞`.  It is tame exactly when its multiples by
`exp (η t)` decay for small `η > 0`.

## Main definitions

* `GaugeAnalysis.TorusFraming.timeMul`, `GaugeAnalysis.TorusFraming.expTilt`.
* `GaugeAnalysis.TorusFraming.IsTame`.

## Main results

* `GaugeAnalysis.TorusFraming.IsTame.expTilt`, `GaugeAnalysis.TorusFraming.isTame_of_expTilt`.
* `GaugeAnalysis.TorusFraming.IsTame.timeMul`: multiples with bounded derivatives stay tame.
-/

open Set
open scoped ContDiff
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.TorusFraming

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f g : ℝ × P → ℝ} {φ : ℝ → ℝ}
  {δ η : ℝ}

/-- The multiple by a function of the time. -/
def timeMul (φ : ℝ → ℝ) (f : ℝ × P → ℝ) : ℝ × P → ℝ := fun p => φ p.1 * f p

/-- The exponential weight. -/
def expTilt (η t : ℝ) : ℝ := Real.exp (η * t)

/-- The weight is smooth. -/
theorem contDiff_expTilt (η : ℝ) : ContDiff ℝ ∞ (expTilt η) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-- The derivative of the weight. -/
theorem hasDerivAt_expTilt (η t : ℝ) : HasDerivAt (expTilt η) (η * expTilt η t) t :=
  (((hasDerivAt_id t).const_mul η).exp).congr_deriv (by simp [expTilt]; ring)

/-- The derivatives of the weight. -/
theorem iteratedDeriv_expTilt (η : ℝ) (k : ℕ) :
    iteratedDeriv k (expTilt η) = fun t => η ^ k * expTilt η t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [((hasDerivAt_expTilt η t).const_mul (η ^ k)).deriv, pow_succ]
    ring

/-- Opposite weights cancel. -/
theorem expTilt_mul_expTilt (η η' t : ℝ) : expTilt η t * expTilt η' t = expTilt (η + η') t := by
  rw [expTilt, expTilt, expTilt, ← Real.exp_add, add_mul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Weights compose. -/
theorem timeMul_expTilt_expTilt (η η' : ℝ) (f : ℝ × P → ℝ) :
    timeMul (expTilt η) (timeMul (expTilt η') f) = timeMul (expTilt (η + η')) f :=
  funext fun p => by simp only [timeMul, ← mul_assoc, expTilt_mul_expTilt]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The weight zero changes nothing. -/
theorem timeMul_expTilt_zero (f : ℝ × P → ℝ) : timeMul (expTilt 0) f = f :=
  funext fun p => by simp [timeMul, expTilt]

/-- Multiples are smooth. -/
theorem contDiff_timeMul (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (timeMul φ f) :=
  (hφ.comp contDiff_fst).mul hf

/-- Bounds of a multiple on the times in `S`. -/
theorem exists_bound_timeMul (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) {S : Set ℝ} {α β : ℝ → ℝ}
    (hβ : ∀ t, 0 ≤ β t) (hα : ∀ t, 0 ≤ α t)
    (ha : ∀ j, ∃ C, ∀ t ∈ S, |iteratedDeriv j φ t| ≤ C * α t)
    (hb : ∀ j, ∃ C, ∀ p : ℝ × P, p.1 ∈ S → ‖iteratedFDeriv ℝ j f p‖ ≤ C * β p.1) (k : ℕ) :
    ∃ C, ∀ p : ℝ × P, p.1 ∈ S → ‖iteratedFDeriv ℝ k (timeMul φ f) p‖ ≤ C * (α p.1 * β p.1) := by
  choose A hA using ha
  choose B hB using hb
  refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (|A i| * |B (k - i)|), fun p hp => ?_⟩
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) (hφ.comp contDiff_fst) hf p
    (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simpa using norm_fst_le q
  have h1 : ‖iteratedFDeriv ℝ i (fun q : ℝ × P => φ q.1) p‖ ≤ |A i| * α p.1 := by
    rw [show (fun q : ℝ × P => φ q.1) = φ ∘ ContinuousLinearMap.fst ℝ ℝ P from rfl,
      (ContinuousLinearMap.fst ℝ ℝ P).iteratedFDeriv_comp_right (n := ∞) hφ p
        (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hfst)).trans ?_
    exact (hA i p.1 hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hα _))
  have h2 : ‖iteratedFDeriv ℝ (k - i) f p‖ ≤ |B (k - i)| * β p.1 :=
    (hB _ p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hβ _))
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (φ ∘ Prod.fst) p‖ * ‖iteratedFDeriv ℝ (k - i) f p‖
      ≤ (k.choose i : ℝ) * (|A i| * α p.1) * (|B (k - i)| * β p.1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
          (by have := hα p.1; positivity)
    _ = _ := by ring

/-- A weight lowers the rate of decay by its absolute value. -/
theorem isDecaying_timeMul_expTilt (hf : IsDecaying δ f) (η : ℝ) :
    IsDecaying (δ - |η|) (timeMul (expTilt η) f) := by
  refine ⟨contDiff_timeMul (contDiff_expTilt η) hf.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_timeMul (contDiff_expTilt η) hf.1 (S := univ)
    (α := fun t => Real.exp (η * t)) (β := fun t => Real.exp (-δ * |t|))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun j => ⟨|η| ^ j, fun t _ => by simp [iteratedDeriv_expTilt, expTilt, abs_mul]⟩)
    (fun j => (hf.2 j).imp fun C hC p _ => hC p) k
  refine ⟨|C|, fun p => (hC p (mem_univ _)).trans ?_⟩
  rw [← Real.exp_add]
  refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
  have : η * p.1 ≤ |η| * |p.1| := by rw [← abs_mul]; exact le_abs_self _
  linarith

/-- With all derivatives `f` decays exponentially towards `+∞` and grows less than every
exponential towards `-∞`. -/
def IsTame (f : ℝ × P → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
    (∃ δ > 0, ∀ k, ∃ C, ∀ p : ℝ × P, p.1 ∈ Ici 0 →
      ‖iteratedFDeriv ℝ k f p‖ ≤ C * Real.exp (-δ * |p.1|)) ∧
    ∀ η > 0, ∀ k, ∃ C, ∀ p : ℝ × P, p.1 ∈ Iic 0 →
      ‖iteratedFDeriv ℝ k f p‖ ≤ C * Real.exp (η * |p.1|)

/-- A tame function seen through a small weight decays at both ends. -/
theorem IsTame.expTilt (hf : IsTame f) :
    ∃ η₀ > 0, ∀ η ∈ Ioc 0 η₀, IsDecaying (η / 2) (timeMul (expTilt η) f) := by
  obtain ⟨hs, ⟨δ, hδ, hdec⟩, hgr⟩ := hf
  refine ⟨δ / 2, half_pos hδ, fun η hη => ⟨contDiff_timeMul (contDiff_expTilt η) hs, fun k => ?_⟩⟩
  have ha : ∀ j, ∃ C, ∀ t : ℝ, |iteratedDeriv j (TorusFraming.expTilt η) t| ≤
      C * Real.exp (η * t) :=
    fun j => ⟨η ^ j, fun t => by
      simp [iteratedDeriv_expTilt, TorusFraming.expTilt, abs_mul, abs_of_pos hη.1]⟩
  obtain ⟨C, hC⟩ := exists_bound_timeMul (contDiff_expTilt η) hs (S := Ici 0)
    (α := fun t => Real.exp (η * t)) (β := fun t => Real.exp (-δ * |t|))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun j => (ha j).imp fun C hC t _ => hC t) hdec k
  obtain ⟨D, hD⟩ := exists_bound_timeMul (contDiff_expTilt η) hs (S := Iic 0)
    (α := fun t => Real.exp (η * t)) (β := fun t => Real.exp (η / 2 * |t|))
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun j => (ha j).imp fun C hC t _ => hC t) (hgr _ (half_pos hη.1)) k
  refine ⟨|C| + |D|, fun p => ?_⟩
  rcases le_total 0 p.1 with hp | hp
  · refine (hC p hp).trans ?_
    rw [← Real.exp_add]
    refine mul_le_mul (by linarith [le_abs_self C, abs_nonneg D]) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by positivity)
    rw [abs_of_nonneg hp]
    nlinarith [hη.2]
  · refine (hD p hp).trans ?_
    rw [← Real.exp_add]
    refine mul_le_mul (by linarith [le_abs_self D, abs_nonneg C]) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (by positivity)
    rw [abs_of_nonpos hp]
    linarith

/-- A function which decays through arbitrarily small weights is tame. -/
theorem isTame_of_expTilt
    (h : ∀ ε > 0, ∃ η ∈ Ioc 0 ε, IsDecaying 0 (timeMul (expTilt η) f)) : IsTame f := by
  have key : ∀ η, IsDecaying 0 (timeMul (expTilt η) f) → ∀ k, ∃ C, ∀ p : ℝ × P, p.1 ∈ univ →
      ‖iteratedFDeriv ℝ k f p‖ ≤ C * (Real.exp (-η * p.1) * 1) := by
    intro η hg k
    have e : timeMul (expTilt (-η)) (timeMul (expTilt η) f) = f := by
      rw [timeMul_expTilt_expTilt, neg_add_cancel, timeMul_expTilt_zero]
    conv in iteratedFDeriv ℝ k f _ => rw [← e]
    exact exists_bound_timeMul (contDiff_expTilt (-η)) hg.1
      (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le)
      (fun j => ⟨|η| ^ j, fun t _ => by simp [iteratedDeriv_expTilt, expTilt, abs_mul]⟩)
      (fun j => (hg.2 j).imp fun C hC p _ => by simpa using hC p) k
  obtain ⟨η₁, hη₁, hg₁⟩ := h 1 one_pos
  refine ⟨?_, ⟨η₁, hη₁.1, fun k => ?_⟩, fun ε hε k => ?_⟩
  · have e : f = timeMul (expTilt (-η₁)) (timeMul (expTilt η₁) f) := by
      rw [timeMul_expTilt_expTilt, neg_add_cancel, timeMul_expTilt_zero]
    rw [e]
    exact contDiff_timeMul (contDiff_expTilt _) hg₁.1
  · obtain ⟨C, hC⟩ := key η₁ hg₁ k
    refine ⟨C, fun p hp => (hC p (mem_univ _)).trans_eq ?_⟩
    rw [mul_one, abs_of_nonneg (mem_Ici.1 hp)]
  · obtain ⟨η, hη, hg⟩ := h ε hε
    obtain ⟨C, hC⟩ := key η hg k
    refine ⟨|C|, fun p hp => (hC p (mem_univ _)).trans ?_⟩
    rw [mul_one]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    rw [abs_of_nonpos (mem_Iic.1 hp)]
    nlinarith [hη.2, mem_Iic.1 hp]

/-- Multiples by functions with bounded derivatives stay tame. -/
theorem IsTame.timeMul (hf : IsTame f) (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ j, ∃ C, ∀ t, |iteratedDeriv j φ t| ≤ C) : IsTame (timeMul φ f) := by
  obtain ⟨hs, ⟨δ, hδ, hdec⟩, hgr⟩ := hf
  have ha : ∀ (S : Set ℝ) j, ∃ C, ∀ t ∈ S, |iteratedDeriv j φ t| ≤ C * 1 := fun S j =>
    (hb j).imp fun C hC t _ => by rw [mul_one]; exact hC t
  refine ⟨contDiff_timeMul hφ hs, ⟨δ, hδ, fun k => ?_⟩, fun η hη k => ?_⟩
  · obtain ⟨C, hC⟩ := exists_bound_timeMul hφ hs (S := Ici 0) (α := fun _ => 1)
      (β := fun t => Real.exp (-δ * |t|)) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (ha _) hdec k
    exact ⟨C, fun p hp => (hC p hp).trans_eq (by rw [one_mul])⟩
  · obtain ⟨C, hC⟩ := exists_bound_timeMul hφ hs (S := Iic 0) (α := fun _ => 1)
      (β := fun t => Real.exp (η * |t|)) (fun _ => (Real.exp_pos _).le) (fun _ => zero_le_one)
      (ha _) (hgr η hη) k
    exact ⟨C, fun p hp => (hC p hp).trans_eq (by rw [one_mul])⟩

/-- Sums of tame functions are tame. -/
theorem IsTame.add (hf : IsTame f) (hg : IsTame g) : IsTame fun p => f p + g p := by
  obtain ⟨hs, ⟨δ, hδ, hdec⟩, hgr⟩ := hf
  obtain ⟨hs', ⟨δ', hδ', hdec'⟩, hgr'⟩ := hg
  have hle : ∀ k (p : ℝ × P), ‖iteratedFDeriv ℝ k (fun q => f q + g q) p‖ ≤
      ‖iteratedFDeriv ℝ k f p‖ + ‖iteratedFDeriv ℝ k g p‖ := fun k p => by
    rw [show (fun q => f q + g q) = f + g from rfl, iteratedFDeriv_add_apply
      (hs.contDiffAt.of_le (by exact_mod_cast le_top))
      (hs'.contDiffAt.of_le (by exact_mod_cast le_top))]
    exact norm_add_le _ _
  refine ⟨hs.add hs', ⟨min δ δ', lt_min hδ hδ', fun k => ?_⟩, fun η hη k => ?_⟩
  · obtain ⟨C, hC⟩ := hdec k
    obtain ⟨D, hD⟩ := hdec' k
    have hmono : ∀ {K r} (_ : min δ δ' ≤ r) (t : ℝ),
        K * Real.exp (-r * |t|) ≤ |K| * Real.exp (-min δ δ' * |t|) := fun {K r} hr t =>
      mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
        (Real.exp_pos _).le (abs_nonneg K)
    refine ⟨|C| + |D|, fun p hp => (hle k p).trans ?_⟩
    rw [add_mul]
    exact add_le_add ((hC p hp).trans (hmono (min_le_left _ _) _))
      ((hD p hp).trans (hmono (min_le_right _ _) _))
  · obtain ⟨C, hC⟩ := hgr η hη k
    obtain ⟨D, hD⟩ := hgr' η hη k
    exact ⟨C + D, fun p hp => (hle k p).trans (by linarith [hC p hp, hD p hp])⟩

/-- Negatives of tame functions are tame. -/
theorem IsTame.neg (hf : IsTame f) : IsTame fun p => -f p := by
  have e : (fun p => -f p) = TorusFraming.timeMul (fun _ => -1) f :=
    funext fun p => (neg_one_mul _).symm
  rw [e]
  refine hf.timeMul contDiff_const fun j => ⟨1, fun t => ?_⟩
  cases j <;> simp [iteratedDeriv_const]

end GaugeAnalysis.TorusFraming

end
