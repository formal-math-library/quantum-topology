/-
The first order operator of a cylinder over the three-torus on tame periodic quadruples.
-/
import Canon.Lemmas.GaugeAnalysis.TorusFraming.TiltedLaplace
import Canon.Lemmas.GaugeAnalysis.TorusFraming.Weights
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.CylinderOperator

/-!
# The operator on tame quadruples

On periodic quadruples that decay exponentially towards `+∞` and grow less than every exponential
towards `-∞` the operator `cylinderOp` is bijective: through the weight `exp (η t)` its composite
with its transpose is the tilted Laplacian, and the solutions for all small weights agree.

## Main definitions

* `GaugeAnalysis.TorusFraming.IsTamePeriodic`.

## Main results

* `GaugeAnalysis.TorusFraming.exists_cylinderOp_eq`: the operator is onto.
* `GaugeAnalysis.TorusFraming.eq_zero_of_cylinderOp_eq_zero`: it is injective.
-/

open Set
open scoped ContDiff
open GaugeAnalysis.WebIndexValue

noncomputable section

namespace GaugeAnalysis.TorusFraming

variable {φ : ℝ → ℝ} {f : SpaceTime → ℝ} {F : Fin 4 → SpaceTime → ℝ} {δ η : ℝ}

/-- The time derivative of a multiple. -/
theorem timeDiff_timeMul (hφ : Differentiable ℝ φ) (hf : ContDiff ℝ ∞ f) (p : SpaceTime) :
    timeDiff (timeMul φ f) p = deriv φ p.1 * f p + φ p.1 * timeDiff f p := by
  have h := ((hφ p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst).fun_mul
    (hf.differentiable (by simp) p).hasFDerivAt
  simp only [Function.comp_def] at h
  simp only [timeDiff, dirDeriv, show timeMul φ f = fun q => φ q.1 * f q from rfl]
  rw [h.fderiv]
  simp [WebIndexValue.axis]
  ring

/-- The space derivative of a multiple. -/
theorem spaceDiff_timeMul (hφ : Differentiable ℝ φ) (hf : ContDiff ℝ ∞ f) (i : Fin 3)
    (p : SpaceTime) : spaceDiff i (timeMul φ f) p = φ p.1 * spaceDiff i f p := by
  have h := ((hφ p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst).fun_mul
    (hf.differentiable (by simp) p).hasFDerivAt
  simp only [Function.comp_def] at h
  simp only [spaceDiff, dirDeriv, show timeMul φ f = fun q => φ q.1 * f q from rfl]
  rw [h.fderiv]
  simp [WebIndexValue.axis]

/-- The operator of a multiple. -/
theorem cylinderOp_timeMul (hφ : Differentiable ℝ φ) (hF : ∀ k, ContDiff ℝ ∞ (F k)) (k : Fin 4)
    (p : SpaceTime) : cylinderOp (fun j => timeMul φ (F j)) k p =
      φ p.1 * cylinderOp F k p + deriv φ p.1 * F k p := by
  refine Fin.cases ?_ (fun μ => ?_) k <;>
    simp [cylinderOp, timeDiff_timeMul hφ (hF _), spaceDiff_timeMul hφ (hF _),
      Fin.sum_univ_three] <;> ring

/-- The transpose of a multiple. -/
theorem cylinderAdj_timeMul (hφ : Differentiable ℝ φ) (hF : ∀ k, ContDiff ℝ ∞ (F k)) (k : Fin 4)
    (p : SpaceTime) : cylinderAdj (fun j => timeMul φ (F j)) k p =
      φ p.1 * cylinderAdj F k p + deriv φ p.1 * F k p := by
  refine Fin.cases ?_ (fun μ => ?_) k <;>
    simp [cylinderAdj, timeDiff_timeMul hφ (hF _), spaceDiff_timeMul hφ (hF _),
      Fin.sum_univ_three] <;> ring

/-- The Laplacian of an exponential multiple. -/
theorem cylinderLaplace_timeMul_expTilt (c : ℝ) (hf : ContDiff ℝ ∞ f) (p : SpaceTime) :
    cylinderLaplace (timeMul (expTilt c) f) p =
      expTilt c p.1 * (cylinderLaplace f p + 2 * c * timeDiff f p + c ^ 2 * f p) := by
  have hd : Differentiable ℝ (expTilt c) := fun t => (hasDerivAt_expTilt c t).differentiableAt
  have ht : timeDiff (timeMul (expTilt c) f) =
      timeMul (expTilt c) fun q => c * f q + timeDiff f q := funext fun q => by
    rw [timeDiff_timeMul hd hf, (hasDerivAt_expTilt c q.1).deriv]
    simp [timeMul]
    ring
  have hs : ∀ i, spaceDiff i (timeMul (expTilt c) f) = timeMul (expTilt c) (spaceDiff i f) :=
    fun i => funext fun q => spaceDiff_timeMul hd hf i q
  have hg : ContDiff ℝ ∞ fun q => c * f q + timeDiff f q :=
    (contDiff_const.mul hf).add (contDiff_dirDeriv hf _)
  have e : timeDiff (timeDiff (timeMul (expTilt c) f)) p =
      expTilt c p.1 * (timeDiff (timeDiff f) p + 2 * c * timeDiff f p + c ^ 2 * f p) := by
    rw [ht, timeDiff_timeMul hd hg, (hasDerivAt_expTilt c p.1).deriv,
      show timeDiff (fun q => c * f q + timeDiff f q) p =
        timeDiff (fun q => c * f q) p + timeDiff (timeDiff f) p from
          dirDeriv_add (contDiff_const.mul hf) (contDiff_dirDeriv hf _) _ _,
      show timeDiff (fun q => c * f q) p = c * timeDiff f p from dirDeriv_const_mul hf _ _ _]
    ring
  have e2 : ∀ i, spaceDiff i (spaceDiff i (timeMul (expTilt c) f)) p =
      expTilt c p.1 * spaceDiff i (spaceDiff i f) p := fun i => by
    rw [hs]
    exact spaceDiff_timeMul hd (contDiff_dirDeriv hf _) i p
  show ∑ a, dirDeriv (WebIndexValue.axis a) (dirDeriv (WebIndexValue.axis a) _) p = _
  rw [Fintype.sum_option]
  refine (congrArg₂ (· + ·) e (Finset.sum_congr rfl fun i _ => e2 i)).trans ?_
  rw [cylinderLaplace, Fintype.sum_option, ← Finset.mul_sum]
  simp only [timeDiff, spaceDiff]
  ring

/-- Periodicity of multiples. -/
theorem isSlicePeriodic_timeMul (φ : ℝ → ℝ) (hf : IsSlicePeriodic f) :
    IsSlicePeriodic (timeMul φ f) := fun t x n => congrArg (φ t * ·) (hf t x n)

/-- The transpose keeps decay and periodicity. -/
theorem cylinderAdj_spec {w : Fin 4 → SpaceTime → ℝ}
    (hw : ∀ k, IsDecaying δ (w k) ∧ IsSlicePeriodic (w k)) (k : Fin 4) :
    IsDecaying δ (cylinderAdj w k) ∧ IsSlicePeriodic (cylinderAdj w k) := by
  have hd : ∀ v j, IsDecaying δ (dirDeriv v (w j)) := fun v j => (hw j).1.dirDeriv v
  have hp : ∀ v j t x (n : Fin 3 → ℤ),
      dirDeriv v (w j) (t, x + fun i => (n i : ℝ)) = dirDeriv v (w j) (t, x) :=
    fun v j t x n => (hw j).2.dirDeriv v t x n
  refine Fin.cases ⟨?_, fun t x n => ?_⟩ (fun μ => ⟨?_, fun t x n => ?_⟩) k
  · simp only [cylinderAdj, Fin.cons_zero, Fin.sum_univ_three]
    exact (hd _ _).sub (((hd _ _).add (hd _ _)).add (hd _ _))
  · simp [cylinderAdj, timeDiff, spaceDiff, hp]
  · simp only [cylinderAdj, Fin.cons_succ]
    exact ((hd _ _).add (hd _ _)).add ((hd _ _).sub (hd _ _))
  · simp [cylinderAdj, timeDiff, spaceDiff, hp]

/-- Smoothness seen through a weight. -/
theorem contDiff_of_timeMul_expTilt (h : ContDiff ℝ ∞ (timeMul (expTilt η) f)) :
    ContDiff ℝ ∞ f := by
  have e : timeMul (expTilt (-η)) (timeMul (expTilt η) f) = f := by
    rw [timeMul_expTilt_expTilt, neg_add_cancel, timeMul_expTilt_zero]
  exact e ▸ contDiff_timeMul (contDiff_expTilt _) h

/-- The operator is onto through one weight. -/
theorem exists_cylinderOp_eq_tilted (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hδη : δ ≤ |η| / 2) {g : Fin 4 → SpaceTime → ℝ}
    (hg : ∀ k, IsDecaying δ (timeMul (expTilt η) (g k)) ∧ IsSlicePeriodic (g k)) :
    ∃ F : Fin 4 → SpaceTime → ℝ,
      (∀ k, IsDecaying δ (timeMul (expTilt η) (F k)) ∧ IsSlicePeriodic (F k)) ∧
        ∀ k p, cylinderOp F k p = g k p := by
  choose w hw hwp he using fun k =>
    exists_tiltedLaplace_eq hη0 hη hδ hδη (hg k).1 (isSlicePeriodic_timeMul _ (hg k).2)
  have hd : ∀ c, Differentiable ℝ (expTilt c) := fun c t =>
    (hasDerivAt_expTilt c t).differentiableAt
  let W : Fin 4 → SpaceTime → ℝ := fun k => timeMul (expTilt (-η)) (w k)
  have hW : ∀ k, ContDiff ℝ ∞ (W k) := fun k => contDiff_timeMul (contDiff_expTilt _) (hw k).1
  have hspec := cylinderAdj_spec (w := w) fun k => ⟨hw k, hwp k⟩
  have e : ∀ k, timeMul (expTilt η) (cylinderAdj W k) =
      fun p => cylinderAdj w k p - η * w k p := fun k => funext fun p => by
    rw [timeMul, cylinderAdj_timeMul (hd _) (fun j => (hw j).1),
      (hasDerivAt_expTilt (-η) p.1).deriv]
    have h1 : expTilt η p.1 * expTilt (-η) p.1 = 1 := by
      rw [expTilt_mul_expTilt, add_neg_cancel, expTilt, zero_mul, Real.exp_zero]
    linear_combination (cylinderAdj w k p - η * w k p) * h1
  refine ⟨cylinderAdj W, fun k => ⟨?_, fun t x n => ?_⟩, fun k p => ?_⟩
  · rw [e k]
    exact (hspec k).1.sub ((hw k).clm_comp (η • ContinuousLinearMap.id ℝ ℝ) : _)
  · simp only [W, cylinderAdj_timeMul (hd _) (fun j => (hw j).1)]
    rw [show cylinderAdj w k (t, x + fun i => (n i : ℝ)) = _ from (hspec k).2 t x n,
      show w k (t, x + fun i => (n i : ℝ)) = _ from hwp k t x n]
  · rw [cylinderOp_cylinderAdj hW, cylinderLaplace_timeMul_expTilt _ (hw k).1]
    have h := he k p
    rw [show dirDeriv ((1 : ℝ), (0 : Fin 3 → ℝ)) (w k) p = timeDiff (w k) p from rfl] at h
    rw [show cylinderLaplace (w k) p + 2 * -η * timeDiff (w k) p + (-η) ^ 2 * w k p =
        timeMul (expTilt η) (g k) p by rw [← h]; ring, timeMul, ← mul_assoc, expTilt_mul_expTilt,
      neg_add_cancel, expTilt, zero_mul, Real.exp_zero, one_mul]

/-- The operator is injective through one weight. -/
theorem eq_zero_of_cylinderOp_eq_zero_tilted (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) (hδ : 0 ≤ δ)
    (hF : ∀ k, IsDecaying δ (timeMul (expTilt η) (F k)) ∧ IsSlicePeriodic (F k))
    (h : ∀ k p, cylinderOp F k p = 0) : F = 0 := by
  have hs : ∀ k, ContDiff ℝ ∞ (F k) := fun k => contDiff_of_timeMul_expTilt (hF k).1.1
  funext k
  have hz : cylinderLaplace (F k) = 0 := funext fun p => by
    rw [← cylinderAdj_cylinderOp hs k p, funext fun j => funext fun q => h j q]
    refine Fin.cases ?_ (fun μ => ?_) k <;> simp [cylinderAdj, timeDiff, spaceDiff, dirDeriv]
  have hu := eq_zero_of_tiltedLaplace_eq_zero hη0 hη hδ (hF k).1
    (isSlicePeriodic_timeMul _ (hF k).2) fun p => ?_
  · funext p
    have h1 := congrFun hu p
    rw [timeMul, Pi.zero_apply, mul_eq_zero] at h1
    exact h1.resolve_left (Real.exp_pos _).ne'
  · rw [cylinderLaplace_timeMul_expTilt _ (hs k), hz,
      show dirDeriv ((1 : ℝ), (0 : Fin 3 → ℝ)) (timeMul (expTilt η) (F k)) p =
        timeDiff (timeMul (expTilt η) (F k)) p from rfl,
      timeDiff_timeMul (fun t => (hasDerivAt_expTilt η t).differentiableAt) (hs k),
      (hasDerivAt_expTilt η p.1).deriv, Pi.zero_apply, timeMul]
    ring

/-- The quadruple is tame and periodic. -/
def IsTamePeriodic (F : Fin 4 → SpaceTime → ℝ) : Prop :=
  ∀ k, IsTame (F k) ∧ IsSlicePeriodic (F k)

/-- All small weights of a tame quadruple. -/
theorem IsTamePeriodic.exists_weights (hF : IsTamePeriodic F) :
    ∃ η₀ > 0, η₀ ≤ 1 / 2 ∧ ∀ η ∈ Ioc 0 η₀, ∀ k,
      IsDecaying (η / 2) (timeMul (expTilt η) (F k)) ∧ IsSlicePeriodic (F k) := by
  choose e he hd using fun k => (hF k).1.expTilt
  let η₀ := min (1 / 2) (min (min (e 0) (e 1)) (min (e 2) (e 3)))
  have hle : ∀ k, η₀ ≤ e k := fun k => by
    refine (min_le_right _ _).trans ?_
    fin_cases k <;> simp
  exact ⟨η₀, lt_min (by norm_num) (lt_min (lt_min (he 0) (he 1)) (lt_min (he 2) (he 3))),
    min_le_left _ _, fun η hη k => ⟨hd k η ⟨hη.1, hη.2.trans (hle k)⟩, (hF k).2⟩⟩

/-- **The operator is onto the tame periodic quadruples.** -/
theorem exists_cylinderOp_eq {g : Fin 4 → SpaceTime → ℝ} (hg : IsTamePeriodic g) :
    ∃ F, IsTamePeriodic F ∧ ∀ k p, cylinderOp F k p = g k p := by
  obtain ⟨η₀, h0, h2, hw⟩ := hg.exists_weights
  let a : ℕ → ℝ := fun n => η₀ / 2 ^ n
  have ha : ∀ n, 0 < a n ∧ a n ≤ η₀ := fun n =>
    ⟨by positivity, div_le_self h0.le (one_le_pow₀ one_le_two)⟩
  choose G hG hGe using fun n => exists_cylinderOp_eq_tilted (ha n).1.ne'
    (by rw [abs_of_pos (ha n).1]; exact (ha n).2.trans h2) (half_pos (ha n).1).le
    (by rw [abs_of_pos (ha n).1]) (hw (a n) ⟨(ha n).1, (ha n).2⟩)
  have hs : ∀ n k, ContDiff ℝ ∞ (G n k) := fun n k => contDiff_of_timeMul_expTilt (hG n k).1.1
  have hstep : ∀ n, G (n + 1) = G n := fun n => by
    have e : a (n + 1) = a n / 2 := by simp only [a, pow_succ]; ring
    let b := 3 / 4 * a n
    have hb : ∀ m, |b - a m| ≤ a m / 2 → ∀ k, IsDecaying 0 (timeMul (expTilt b) (G m k)) :=
      fun m hm k => by
      have h := isDecaying_timeMul_expTilt (hG m k).1 (b - a m)
      rw [timeMul_expTilt_expTilt, sub_add_cancel] at h
      exact h.mono (by linarith)
    have h1 := hb (n + 1) (by rw [e, abs_of_nonneg (by simp only [b]; linarith [(ha n).1])]
                              simp only [b]; linarith)
    have h3 := hb n (by rw [abs_of_nonpos (by simp only [b]; linarith [(ha n).1])]
                        simp only [b]; linarith [(ha n).1])
    have hz := eq_zero_of_cylinderOp_eq_zero_tilted (η := b) (δ := 0) (F := G (n + 1) - G n)
      (by simp only [b]; linarith [(ha n).1])
      (by rw [abs_of_nonneg (by simp only [b]; linarith [(ha n).1])]
          simp only [b]; linarith [(ha n).1, (ha n).2]) le_rfl
      (fun k => ⟨?_, fun t x m => ?_⟩) fun k p => ?_
    · exact sub_eq_zero.1 hz
    · have e' : timeMul (expTilt b) ((G (n + 1) - G n) k) =
          fun p => timeMul (expTilt b) (G (n + 1) k) p - timeMul (expTilt b) (G n k) p :=
        funext fun p => by simp [timeMul]; ring
      rw [e']
      exact (h1 k).sub (h3 k)
    · simp only [Pi.sub_apply, (hG (n + 1) k).2 t x m, (hG n k).2 t x m]
    · have e' : cylinderOp (G (n + 1) - G n) k p =
          cylinderOp (G (n + 1)) k p - cylinderOp (G n) k p := by
        have hd : ∀ v j, dirDeriv v (G (n + 1) j - G n j) p =
            dirDeriv v (G (n + 1) j) p - dirDeriv v (G n j) p := fun v j =>
          dirDeriv_sub (hs _ j) (hs _ j) v p
        refine Fin.cases ?_ (fun μ => ?_) k <;>
          simp [cylinderOp, timeDiff, spaceDiff, hd, Fin.sum_univ_three] <;> ring
      rw [e', hGe, hGe, sub_self]
  have hall : ∀ n, G n = G 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep, ih]
  refine ⟨G 0, fun k => ⟨isTame_of_expTilt fun ε hε => ?_, (hG 0 k).2⟩, hGe 0⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (η₀ / ε) one_lt_two
  refine ⟨a n, ⟨(ha n).1, ?_⟩, ((hall n ▸ (hG n k).1 :
    IsDecaying (a n / 2) (timeMul (expTilt (a n)) (G 0 k)))).mono (half_pos (ha n).1).le⟩
  simp only [a]
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn
  linarith

/-- **Only zero among them is sent to zero.** -/
theorem eq_zero_of_cylinderOp_eq_zero (hF : IsTamePeriodic F)
    (h : ∀ k p, cylinderOp F k p = 0) : F = 0 := by
  obtain ⟨η₀, h0, h2, hw⟩ := hF.exists_weights
  exact eq_zero_of_cylinderOp_eq_zero_tilted h0.ne' (by rw [abs_of_pos h0]; exact h2)
    (half_pos h0).le (hw η₀ ⟨h0, le_rfl⟩) h

end GaugeAnalysis.TorusFraming

end
