/-
The defining functions, an outward field and a barrier of a hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Coordinates
import Canon.Lemmas.Kirby.DottedCircleChart
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Index
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The hollow ball as a domain with corners

The hollow ball of discs of radius `ε` about the centres `c i` is cut out by the functions
`|p| ^ 2 - 1` and `ε ^ 2 - |w - c i| ^ 2`.  A smooth field increases each of them where it
vanishes.  Minus the sum of the logarithms of their negatives, less a linear function, is a
barrier: at every point its second derivative is positive on a space of dimension three, and for
a suitable linear function all its critical points are non-degenerate.

## Main definitions

* `HandleCalculus.HollowModel.hollowFun`: the defining functions;
* `HandleCalculus.HollowModel.barrier`: the barrier.

## Main results

* `HandleCalculus.HollowModel.exists_outField`: the outward field;
* `HandleCalculus.HollowModel.exists_regular_barrier`: a barrier with non-degenerate critical
  points;
* `HandleCalculus.HollowModel.index_le_one`: their index is at most one.
-/

noncomputable section

open Set Filter Module
open scoped ContDiff Topology RealInnerProductSpace
open Kirby (secondCoord hollowBall IsDotConfiguration)

namespace HandleCalculus.HollowModel

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The second complex coordinate as a linear map. -/
def wMap : E4 →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).prod
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3))

@[simp] theorem wMap_apply (p : E4) : wMap p = secondCoord p := by
  apply Complex.ext <;> simp [wMap, secondCoord]

variable {k : ℕ} {c : Fin k → ℂ} {ε : ℝ} {p u v : E4}

/-- The functions that cut out the hollow ball: one for the sphere, one for each disc. -/
def hollowFun (c : Fin k → ℂ) (ε : ℝ) : Option (Fin k) → E4 → ℝ
  | none, p => ‖p‖ ^ 2 - 1
  | some i, p => ε ^ 2 - ‖secondCoord p - c i‖ ^ 2

theorem mem_hollowBall_iff (hε : 0 < ε) :
    p ∈ hollowBall (range c) ε ↔ ∀ a, hollowFun c ε a p ≤ 0 := by
  simp only [hollowBall, mem_ofPred_eq, forall_mem_range, Option.forall, hollowFun, sub_nonpos,
    sq_le_one_iff₀ (norm_nonneg p), sq_le_sq₀ hε.le (norm_nonneg _)]

theorem contDiff_hollowFun (a : Option (Fin k)) : ContDiff ℝ ∞ (hollowFun c ε a) := by
  cases a with
  | none => exact (contDiff_norm_sq ℝ).sub contDiff_const
  | some i =>
    exact contDiff_const.sub
      ((Kirby.DottedCircle.contDiff_secondCoord.sub contDiff_const).norm_sq ℝ)

theorem hasFDerivAt_hollowFun_none :
    HasFDerivAt (hollowFun c ε none) (2 • innerSL ℝ p) p :=
  (hasStrictFDerivAt_norm_sq p).hasFDerivAt.sub_const 1

theorem hasFDerivAt_hollowFun_some (i : Fin k) :
    HasFDerivAt (hollowFun c ε (some i))
      (-(2 • (innerSL ℝ (secondCoord p - c i)).comp wMap)) p := by
  have h0 : HasFDerivAt (fun q => secondCoord q - c i) wMap p := by
    simpa only [← wMap_apply] using wMap.hasFDerivAt.sub_const (c i)
  exact h0.norm_sq.const_sub (ε ^ 2)

theorem fderiv_hollowFun_none :
    fderiv ℝ (hollowFun c ε none) p v = 2 * ⟪p, v⟫ := by
  rw [hasFDerivAt_hollowFun_none.fderiv]
  simp [two_mul, two_smul]

theorem fderiv_hollowFun_some (i : Fin k) :
    fderiv ℝ (hollowFun c ε (some i)) p v = -(2 * ⟪secondCoord p - c i, secondCoord v⟫) := by
  rw [(hasFDerivAt_hollowFun_some i).fderiv]
  simp [two_mul, two_smul]
  ring

/-- Room round the discs of a configuration. -/
theorem exists_margin (hc : IsDotConfiguration (range c) ε) (hinj : Function.Injective c) :
    ∃ δ > ε ^ 2, (∀ i, ‖c i‖ + √δ < 1) ∧ ∀ i j, i ≠ j → 2 * √δ < ‖c i - c j‖ := by
  have h0 : √(ε ^ 2) = ε := Real.sqrt_sq hc.2.1.le
  have h1 : ∀ i, ∀ᶠ δ in 𝓝 (ε ^ 2), ‖c i‖ + √δ < 1 := fun i =>
    (continuous_const.add Real.continuous_sqrt).continuousAt.eventually_lt continuousAt_const
      (show ‖c i‖ + √(ε ^ 2) < 1 by rw [h0]; exact hc.2.2.1 _ (mem_range_self i))
  have h2 : ∀ ij : Fin k × Fin k, ∀ᶠ δ in 𝓝 (ε ^ 2), ij.1 ≠ ij.2 →
      2 * √δ < ‖c ij.1 - c ij.2‖ := fun ij => by
    by_cases hij : ij.1 = ij.2
    · exact Eventually.of_forall fun δ h => absurd hij h
    · have hlt : 2 * √(ε ^ 2) < ‖c ij.1 - c ij.2‖ := by
        rw [h0]; exact hc.2.2.2 _ (mem_range_self _) _ (mem_range_self _) (hinj.ne hij)
      exact ((continuous_const.mul Real.continuous_sqrt).continuousAt.eventually_lt
        continuousAt_const hlt).mono fun δ h _ => h
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ⟩ :=
    (((eventually_all.2 h1).and (eventually_all.2 h2)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (ε ^ 2)))).exists
  exact ⟨δ, hδ, hδ1, fun i j hij => hδ2 (i, j) hij⟩

/-- A smooth field along which each defining function increases where it vanishes. -/
theorem exists_outField (hc : IsDotConfiguration (range c) ε) (hinj : Function.Injective c) :
    ∃ v : E4 → E4, ContDiff ℝ ∞ v ∧
      ∀ p ∈ hollowBall (range c) ε, ∀ a, hollowFun c ε a p = 0 →
        0 < fderiv ℝ (hollowFun c ε a) p (v p) := by
  classical
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_margin hc hinj
  have hδ0 : 0 < δ := (sq_nonneg ε).trans_lt hδ
  have hw : 0 < δ - ε ^ 2 := sub_pos.2 hδ
  set b : Fin k → E4 → ℝ := fun i p =>
    Real.smoothTransition ((δ - ‖secondCoord p - c i‖ ^ 2) / (δ - ε ^ 2)) with hb
  have hbs : ∀ i, ContDiff ℝ ∞ (b i) := fun i =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub
      ((Kirby.DottedCircle.contDiff_secondCoord.sub contDiff_const).norm_sq ℝ)).div_const _)
  have hb0 : ∀ i p, δ ≤ ‖secondCoord p - c i‖ ^ 2 → b i p = 0 := fun i p h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)
  set vw : E4 → ℂ := fun p =>
    secondCoord p - ∑ i, b i p • (secondCoord p + (secondCoord p - c i)) with hvw
  have hvws : ContDiff ℝ ∞ vw := Kirby.DottedCircle.contDiff_secondCoord.sub
    (ContDiff.sum fun i _ => (hbs i).smul (Kirby.DottedCircle.contDiff_secondCoord.add
      (Kirby.DottedCircle.contDiff_secondCoord.sub contDiff_const)))
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, ‖c i‖ + √δ ≤ r := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨0, le_rfl, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => ‖c i‖ + √δ
      exact ⟨_, by positivity, hδ1 i₀, hi₀⟩
  have hm : 0 < 1 - r ^ 2 := by nlinarith
  set N : ℝ := 1 + (1 + 3 * k) / (1 - r ^ 2) with hN
  have hN1 : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  refine ⟨fun p => Kirby.Straightening.join (N • Kirby.firstCoord p) (vw p),
    Kirby.Straightening.contDiff_join.comp
      ((Kirby.Straightening.contDiff_firstCoord.const_smul N).prodMk hvws), ?_⟩
  intro p hp a ha
  have hp' := (mem_hollowBall_iff hc.2.1).1 hp
  have hbone : ∀ i, ‖secondCoord p - c i‖ ^ 2 ≤ δ → ∀ j, j ≠ i → b j p = 0 := by
    intro i hi j hj
    refine hb0 j p ?_
    have h2 := norm_sub_le_norm_sub_add_norm_sub (c j) (secondCoord p) (c i)
    rw [norm_sub_rev (c j) (secondCoord p)] at h2
    exact (Real.sqrt_le_left (norm_nonneg _)).1
      (by linarith [hδ2 j i hj, Real.le_sqrt_of_sq_le hi])
  cases a with
  | some i =>
    have hq : ‖secondCoord p - c i‖ ^ 2 = ε ^ 2 := by
      simp only [hollowFun] at ha; linarith
    have hbi : b i p = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [hq, div_self hw.ne']
    have hv : vw p = -(secondCoord p - c i) := by
      simp only [hvw]
      rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [hbone i (hq.trans_le hδ.le) j hj, zero_smul]) (by simp), hbi, one_smul]
      ring
    rw [fderiv_hollowFun_some, Kirby.Straightening.secondCoord_join, hv, inner_neg_right,
      real_inner_self_eq_norm_sq, hq]
    linarith [pow_pos hc.2.1 2]
  | none =>
    have h1 : ‖p‖ ^ 2 = 1 := by simp only [hollowFun] at ha; linarith
    have hj : ⟪p, Kirby.Straightening.join (N • Kirby.firstCoord p) (vw p)⟫ =
        N * ‖Kirby.firstCoord p‖ ^ 2 + ⟪secondCoord p, vw p⟫ := by
      rw [PiLp.inner_apply, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply,
        Complex.inner]
      simp [Kirby.Straightening.join, Kirby.firstCoord, secondCoord]
      ring
    rw [fderiv_hollowFun_none, hj]
    refine mul_pos two_pos ?_
    have hzw := Kirby.Straightening.norm_sq_eq p
    by_cases hnear : ∃ i, ‖secondCoord p - c i‖ ^ 2 ≤ δ
    · obtain ⟨i, hi⟩ := hnear
      have hwr : ‖secondCoord p‖ ≤ r := by
        linarith [hr i, norm_le_norm_add_norm_sub' (secondCoord p) (c i),
          Real.le_sqrt_of_sq_le hi]
      have hz : 1 - r ^ 2 ≤ ‖Kirby.firstCoord p‖ ^ 2 := by
        nlinarith [norm_nonneg (secondCoord p)]
      have hwle : ‖secondCoord p‖ ≤ 1 := hwr.trans hr1.le
      have hvb : ‖vw p‖ ≤ 1 + 3 * k := by
        refine (norm_sub_le _ _).trans (add_le_add hwle ((norm_sum_le _ _).trans ?_))
        refine (Finset.sum_le_card_nsmul _ _ 3 fun j _ => ?_).trans (by simp [mul_comm])
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
        refine (norm_add_le _ _).trans ?_
        linarith [norm_sub_le (secondCoord p) (c j), hδ1 j, Real.sqrt_nonneg δ, hwle]
      have hi2 : -(1 + 3 * k : ℝ) ≤ ⟪secondCoord p, vw p⟫ := by
        have := abs_real_inner_le_norm (secondCoord p) (vw p)
        have h3 : ‖secondCoord p‖ * ‖vw p‖ ≤ 1 + 3 * k :=
          (mul_le_mul hwle hvb (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith [neg_abs_le ⟪secondCoord p, vw p⟫]
      have hmul : (1 - r ^ 2) * N ≤ N * ‖Kirby.firstCoord p‖ ^ 2 := by
        nlinarith
      have hNm : (1 - r ^ 2) * N = (1 - r ^ 2) + (1 + 3 * k) := by
        rw [hN]; field_simp
      linarith
    · have hv : vw p = secondCoord p := by
        simp only [hvw]
        rw [Finset.sum_eq_zero fun i _ => by
          rw [hb0 i p (not_le.1 fun h => hnear ⟨i, h⟩).le, zero_smul], sub_zero]
      rw [hv, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖Kirby.firstCoord p‖]

/-! ### The barrier -/

/-- The open hollow ball. -/
def openHollow (c : Fin k → ℂ) (ε : ℝ) : Set E4 := {p | ∀ a, hollowFun c ε a p < 0}

theorem isOpen_openHollow : IsOpen (openHollow c ε) := by
  simp only [openHollow, ofPred_forall]
  exact isOpen_iInter_of_finite fun a =>
    isOpen_lt (contDiff_hollowFun a).continuous continuous_const

/-- Minus the sum of the logarithms of the negated defining functions, less a linear function. -/
def barrier (c : Fin k → ℂ) (ε : ℝ) (ℓ : E4 →L[ℝ] ℝ) (p : E4) : ℝ :=
  (∑ a, -Real.log (-hollowFun c ε a p)) - ℓ p

variable {ℓ : E4 →L[ℝ] ℝ}

theorem contDiffOn_barrier : ContDiffOn ℝ ∞ (barrier c ε ℓ) (openHollow c ε) :=
  (ContDiffOn.sum fun a _ =>
    (((contDiff_hollowFun a).neg.contDiffOn (s := openHollow c ε)).log
      fun _ hp => (neg_pos.2 (hp a)).ne').neg).sub
    ℓ.contDiff.contDiffOn

/-- The differential of the barrier. -/
theorem hasFDerivAt_barrier (hp : p ∈ openHollow c ε) :
    HasFDerivAt (barrier c ε ℓ)
      ((∑ a, (-hollowFun c ε a p)⁻¹ • fderiv ℝ (hollowFun c ε a) p) - ℓ) p := by
  refine (HasFDerivAt.fun_sum fun a _ => ?_).sub ℓ.hasFDerivAt
  have h := ((((contDiff_hollowFun (c := c) (ε := ε) a).differentiable (by simp)) p).hasFDerivAt
    ).neg.log (neg_pos.2 (hp a)).ne'
  refine h.neg.congr_fderiv ?_
  simp [smul_neg]

theorem fderiv_barrier_apply (hp : p ∈ openHollow c ε) :
    fderiv ℝ (barrier c ε ℓ) p v =
      (∑ a, fderiv ℝ (hollowFun c ε a) p v / -hollowFun c ε a p) - ℓ v := by
  rw [(hasFDerivAt_barrier hp).fderiv]
  simp [div_eq_inv_mul]

theorem fderiv_fderiv_hollowFun_none :
    fderiv ℝ (fderiv ℝ (hollowFun c ε none)) p u v = 2 * ⟪u, v⟫ := by
  have h : fderiv ℝ (hollowFun c ε none) =
      fun q : E4 => ((2 : ℕ) • innerSL ℝ : E4 →L[ℝ] E4 →L[ℝ] ℝ) q :=
    funext fun q => hasFDerivAt_hollowFun_none.fderiv
  rw [h, ((2 : ℕ) • innerSL ℝ : E4 →L[ℝ] E4 →L[ℝ] ℝ).hasFDerivAt.fderiv]
  simp [two_mul, two_smul]
  rfl

theorem fderiv_fderiv_hollowFun_some (i : Fin k) :
    fderiv ℝ (fderiv ℝ (hollowFun c ε (some i))) p u v =
      -(2 * ⟪secondCoord u, secondCoord v⟫) := by
  let L : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
    -((2 : ℕ) • (((ContinuousLinearMap.compL ℝ E4 ℂ ℝ).flip wMap).comp
      ((innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).comp wMap)))
  have h : fderiv ℝ (hollowFun c ε (some i)) =
      fun q : E4 => L q + (2 : ℕ) • (innerSL ℝ (c i)).comp wMap := by
    funext q
    rw [(hasFDerivAt_hollowFun_some i).fderiv]
    ext x
    simp [L, two_smul]
    ring
  rw [h, (L.hasFDerivAt.add_const _).fderiv]
  simp [L, two_mul, two_smul]

/-- The second derivative of the barrier. -/
theorem fderiv_fderiv_barrier (hp : p ∈ openHollow c ε) :
    fderiv ℝ (fderiv ℝ (barrier c ε ℓ)) p u v = ∑ a,
      (fderiv ℝ (fderiv ℝ (hollowFun c ε a)) p u v / -hollowFun c ε a p +
        fderiv ℝ (hollowFun c ε a) p u * fderiv ℝ (hollowFun c ε a) p v /
          hollowFun c ε a p ^ 2) := by
  have he : fderiv ℝ (barrier c ε ℓ) =ᶠ[𝓝 p]
      fun q => (∑ a, (-hollowFun c ε a q)⁻¹ • fderiv ℝ (hollowFun c ε a) q) - ℓ := by
    filter_upwards [isOpen_openHollow.mem_nhds hp] with q hq using (hasFDerivAt_barrier hq).fderiv
  rw [he.fderiv_eq]
  have hd : ∀ a, DifferentiableAt ℝ (fderiv ℝ (hollowFun c ε a)) p := fun a =>
    (((contDiff_hollowFun a).fderiv_right (m := ∞) le_rfl).differentiable (by simp)) p
  have hs : HasFDerivAt
      (fun q => (∑ a, (-hollowFun c ε a q)⁻¹ • fderiv ℝ (hollowFun c ε a) q) - ℓ) _ p :=
    (HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_smul
      ((hasFDerivAt_inv (neg_pos.2 (hp a)).ne').comp p
        (((contDiff_hollowFun a).differentiable (by simp)) p).hasFDerivAt.neg)
      (hd a).hasFDerivAt).sub_const ℓ
  rw [hs.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [div_eq_inv_mul]
  ring

/-- The second derivative is positive on a space of dimension three. -/
theorem exists_pos_subspace (hp : p ∈ openHollow c ε) :
    ∃ P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4, ∀ x, x ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (barrier c ε ℓ)) p (P x) (P x) := by
  set B : Option (Fin k) → E4 → ℝ := fun a x =>
    fderiv ℝ (fderiv ℝ (hollowFun c ε a)) p x x / -hollowFun c ε a p +
      fderiv ℝ (hollowFun c ε a) p x * fderiv ℝ (hollowFun c ε a) p x /
        hollowFun c ε a p ^ 2 with hB
  set G : ℂ → ℝ := fun w =>
    ∑ i, ((2 * ⟪secondCoord p - c i, w⟫) ^ 2 / hollowFun c ε (some i) p ^ 2 -
      2 * ‖w‖ ^ 2 / -hollowFun c ε (some i) p) with hG
  have hsome : ∀ x, ∑ i, B (some i) x = G (secondCoord x) := fun x => by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hB, fderiv_fderiv_hollowFun_some, fderiv_hollowFun_some, real_inner_self_eq_norm_sq]
    ring
  have htr : 0 ≤ G 1 + G Complex.I := by
    rw [hG, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have h0 := hp (some i)
    have e : (2 * ⟪secondCoord p - c i, (1 : ℂ)⟫) ^ 2 +
        (2 * ⟪secondCoord p - c i, Complex.I⟫) ^ 2 = 4 * ‖secondCoord p - c i‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.inner, Complex.inner]
      simp
      ring
    have hb : hollowFun c ε (some i) p = ε ^ 2 - ‖secondCoord p - c i‖ ^ 2 := rfl
    have key : 0 ≤ 4 * ‖secondCoord p - c i‖ ^ 2 / hollowFun c ε (some i) p ^ 2 -
        4 / -hollowFun c ε (some i) p := by
      rw [sub_nonneg, div_le_div_iff₀ (neg_pos.2 h0) (pow_pos (neg_pos.2 h0) 2 |>.trans_eq
        (neg_sq _)), hb]
      nlinarith [sq_nonneg ε, h0, hb]
    simp only [norm_one, Complex.norm_I, one_pow, mul_one]
    rw [sub_add_sub_comm, ← add_div, e, ← add_div, show (2 : ℝ) + 2 = 4 by norm_num]
    exact key
  obtain ⟨w₀, hw₀, hG₀⟩ : ∃ w₀ : ℂ, w₀ ≠ 0 ∧ 0 ≤ G w₀ := by
    rcases le_or_gt 0 (G 1) with h | h
    · exact ⟨1, one_ne_zero, h⟩
    · exact ⟨Complex.I, Complex.I_ne_zero, by linarith⟩
  let P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4 :=
    { toFun := fun x => Kirby.Straightening.join ⟨x 0, x 1⟩ (x 2 • w₀)
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [Kirby.Straightening.join, add_mul]
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [Kirby.Straightening.join, mul_assoc] }
  refine ⟨P, fun x hx => ?_⟩
  rw [fderiv_fderiv_barrier hp, Fintype.sum_option]
  have hw : secondCoord (P x) = x 2 • w₀ := Kirby.Straightening.secondCoord_join _ _
  have hsum : ∑ i, B (some i) (P x) = x 2 ^ 2 * G w₀ := by
    rw [hsome, hw, hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow |x 2|, sq_abs]
    ring
  have hPx : P x ≠ 0 := fun h0 => hx <| by
    have h2 : x 2 • w₀ = 0 := by rw [← hw, h0]; apply Complex.ext <;> simp [secondCoord]
    have e : ∀ i : Fin 4, P x i = 0 := fun i => by rw [h0]; rfl
    ext i
    fin_cases i
    · simpa [P, Kirby.Straightening.join] using e 0
    · simpa [P, Kirby.Straightening.join] using e 1
    · exact (smul_eq_zero.1 h2).resolve_right hw₀
  refine add_pos_of_pos_of_nonneg ?_ ?_
  · rw [fderiv_fderiv_hollowFun_none, real_inner_self_eq_norm_sq]
    exact add_pos_of_pos_of_nonneg (div_pos (by positivity) (neg_pos.2 (hp none)))
      (div_nonneg (mul_self_nonneg _) (sq_nonneg _))
  · exact hsum ▸ mul_nonneg (sq_nonneg _) hG₀

/-- A form of dimension four which is positive on a space of dimension three has index at most
one. -/
theorem index_le_one {i : ℕ} {A : E4 ≃L[ℝ] E4} {B : E4 →L[ℝ] E4 →L[ℝ] ℝ}
    (hA : ∀ y, Canon.morseForm i (A y) = (1 / 2 : ℝ) * B y y)
    {P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4} (hP : ∀ x, x ≠ 0 → 0 < B (P x) (P x)) : i ≤ 1 := by
  by_contra hi
  let R : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => !₂[A (P x) 2, A (P x) 3]
      map_add' := fun x y => by ext l; fin_cases l <;> simp
      map_smul' := fun r x => by ext l; fin_cases l <;> simp }
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := R) (by simp))
  have h2 : A (P x) 2 = 0 ∧ A (P x) 3 = 0 := by
    have e : R x = 0 := hx
    exact ⟨by simpa [R] using congrArg (fun y => y 0) e,
      by simpa [R] using congrArg (fun y => y 1) e⟩
  have hneg : Canon.morseForm i (A (P x)) ≤ 0 := by
    rw [Canon.morseForm, Fin.sum_univ_four, h2.1, h2.2, Canon.morseSign, Canon.morseSign,
      if_pos (show ((0 : Fin 4) : ℕ) < i by simp; omega),
      if_pos (show ((1 : Fin 4) : ℕ) < i by simp; omega)]
    nlinarith [sq_nonneg (A (P x) 0), sq_nonneg (A (P x) 1)]
  linarith [hA (P x), hP x hx0]

/-- Some barrier has only non-degenerate critical points. -/
theorem exists_regular_barrier (c : Fin k → ℂ) (ε : ℝ) : ∃ ℓ : E4 →L[ℝ] ℝ,
    ∀ p ∈ openHollow c ε, fderiv ℝ (barrier c ε ℓ) p = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ (barrier c ε ℓ)) p) := by
  let e : E4 ≃L[ℝ] (E4 →L[ℝ] ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [← (LinearMap.toContinuousLinearMap : (E4 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] E4 →L[ℝ] ℝ).finrank_eq,
      Module.finrank_linearMap_self])
  set G : E4 → E4 := fun p => e.symm (fderiv ℝ (barrier c ε 0) p) with hG
  set s : Set E4 := {p ∈ openHollow c ε | (fderiv ℝ G p).det = 0}
  have hd : ∀ p ∈ openHollow c ε, DifferentiableAt ℝ (fderiv ℝ (barrier c ε 0)) p := fun p hp =>
    (((contDiffOn_barrier.contDiffAt (isOpen_openHollow.mem_nhds hp)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp))
  have hnull : MeasureTheory.volume (G '' s) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (fun p hp => ((e.symm.differentiableAt.comp p (hd p hp.1)).hasFDerivAt).hasFDerivWithinAt)
      fun p hp => hp.2
  obtain ⟨a, ha⟩ : ∃ a, a ∉ G '' s := by
    by_contra hcon
    push Not at hcon
    rw [eq_univ_of_forall hcon, MeasureTheory.Measure.measure_univ_eq_zero] at hnull
    exact NeZero.ne MeasureTheory.volume hnull
  refine ⟨e a, fun p hp hcrit => ?_⟩
  have hb : ∀ q ∈ openHollow c ε,
      fderiv ℝ (barrier c ε (e a)) q = fderiv ℝ (barrier c ε 0) q - e a := fun q hq => by
    rw [(hasFDerivAt_barrier hq).fderiv, (hasFDerivAt_barrier hq).fderiv, sub_zero]
  have hGp : G p = a := by
    show e.symm (fderiv ℝ (barrier c ε 0) p) = a
    rw [show fderiv ℝ (barrier c ε 0) p = e a from sub_eq_zero.1 ((hb p hp).symm.trans hcrit)]
    exact e.symm_apply_apply a
  have hdet : (fderiv ℝ G p).det ≠ 0 := fun h0 => ha ⟨p, ⟨hp, h0⟩, hGp⟩
  have e2 : fderiv ℝ (fderiv ℝ (barrier c ε (e a))) p = fderiv ℝ (fderiv ℝ (barrier c ε 0)) p := by
    have hev : fderiv ℝ (barrier c ε (e a)) =ᶠ[𝓝 p] fun q => fderiv ℝ (barrier c ε 0) q - e a :=
      eventually_of_mem (isOpen_openHollow.mem_nhds hp) hb
    rw [hev.fderiv_eq]
    exact fderiv_sub_const _
  have hinj : Function.Injective (fderiv ℝ G p) :=
    (LinearMap.equivOfDetNeZero _ hdet).injective
  rw [hG, fderiv_fun_comp p e.symm.differentiableAt (hd p hp), e.symm.fderiv] at hinj
  rw [e2]
  exact fun x y hxy => hinj (congrArg e.symm hxy)

end HandleCalculus.HollowModel

end
