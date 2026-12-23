/-
Homotopies of complex lines over a surface which keep the zeros.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CurveLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairLine
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Homotopies of lines which keep the zeros

Two fields of complex lines over a surface, dual to the same finite set `F` of points and with the
same signs there, are joined by a field of lines over the product of the surface and the real line
which is dual to the product of `F` and the real line.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.HasSameSign f g s`: the derivatives of two maps to the
  plane have the same sign.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isLineOf_prod`: the lines over the product.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold Function Asymptotics

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-! ### Real linear maps of the plane -/

/-- Two orientations of the plane which agree. -/
theorem exists_eq_mul_add_mul_conj {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L L' : V →L[ℝ] ℂ} (hL : Bijective L) {v v' : V}
    (h : 0 < (conj (L v) * L v').im * (conj (L' v) * L' v').im) :
    ∃ a b : ℂ, ‖b‖ < ‖a‖ ∧ ∀ u, L' u = a * L u + b * conj (L u) := by
  obtain ⟨e, he⟩ : ∃ e : V ≃ₗ[ℝ] ℂ, ∀ u, e u = L u :=
    ⟨.ofBijective (L : V →ₗ[ℝ] ℂ) hL, fun u => rfl⟩
  set m := L' (e.symm 1)
  set n := L' (e.symm Complex.I)
  have key (u : V) : L' u =
      (m - Complex.I * n) / 2 * L u + (m + Complex.I * n) / 2 * conj (L u) := by
    have h1 : u = (L u).re • e.symm 1 + (L u).im • e.symm Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add, LinearEquiv.eq_symm_apply, he]
      simp [Complex.real_smul]
    have h2 : L' u = (L u).re * m + (L u).im * n := by
      conv_lhs => rw [h1]
      simp only [map_add, map_smul, Complex.real_smul, m, n]
    rw [h2, ← Complex.re_add_im (L u)]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im]
    ring_nf
    simp only [Complex.I_sq]
    ring
  refine ⟨_, _, ?_, key⟩
  generalize (m - Complex.I * n) / 2 = a at key ⊢
  generalize (m + Complex.I * n) / 2 = b at key ⊢
  have h3 : (conj (L' v) * L' v').im =
      (Complex.normSq a - Complex.normSq b) * (conj (L v) * L v').im := by
    rw [key, key]
    simp only [map_add, map_mul, Complex.conj_conj, Complex.add_im, Complex.mul_im, Complex.add_re,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [h3, mul_left_comm] at h
  have h4 : 0 < Complex.normSq a - Complex.normSq b := lt_of_not_ge fun h' =>
    h.not_ge (mul_nonpos_of_nonpos_of_nonneg h' (mul_self_nonneg _))
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sub_pos] at h4
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a) h4

/-! ### Functions near a point -/

section Asymptotic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f g : M → E'} {x : M}

/-- A differentiable function in the preferred chart. -/
theorem isLittleO_sub_of_hasMFDerivAt {f' : E →L[ℝ] E'} (hf : HasMFDerivAt I 𝓘(ℝ, E') f x f') :
    (fun y => f y - f x - f' (extChartAt I x y - extChartAt I x x)) =o[𝓝 x]
      fun y => extChartAt I x y - extChartAt I x x := by
  have ht : Tendsto (extChartAt I x) (𝓝 x) (𝓝[range I] extChartAt I x x) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt x, .of_forall fun y => mem_range_self _⟩
  refine (hf.2.isLittleO.comp_tendsto ht).congr' ?_ .rfl
  filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
  simp only [comp_apply, writtenInExtChartAt, (extChartAt I x).left_inv hy, extChartAt_to_inv,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id]

/-- A function whose derivative is zero is small against one with an injective derivative. -/
theorem isLittleO_of_injective [FiniteDimensional ℝ E] {g' : E →L[ℝ] E'}
    (hf : HasMFDerivAt I 𝓘(ℝ, E') f x (0 : E →L[ℝ] E')) (hf0 : f x = 0)
    (hg : HasMFDerivAt I 𝓘(ℝ, E') g x g') (hg0 : g x = 0) (hg' : Injective g') : f =o[𝓝 x] g := by
  have h1 := isLittleO_sub_of_hasMFDerivAt hf
  have h2 := isLittleO_sub_of_hasMFDerivAt hg
  obtain ⟨C, -, hC⟩ := (g' : E →ₗ[ℝ] E').exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hg')
  have h3 : (fun y => extChartAt I x y - extChartAt I x x) =O[𝓝 x] fun y =>
      g' (extChartAt I x y - extChartAt I x x) :=
    .of_bound C (.of_forall fun y => hC.le_mul_norm (map_zero g') _)
  simp only [hf0, hg0, sub_zero, zero_apply] at h1 h2
  have h4 : IsEquivalent (𝓝 x) g fun y => g' (extChartAt I x y - extChartAt I x x) :=
    h2.trans_isBigO h3
  exact h1.trans_isBigO (h3.trans h4.isBigO_symm)

end Asymptotic

/-! ### Next to a zero -/

/-- The real linear map `z ↦ a z + b conj z`. -/
def mulConj (a b : ℂ) : ℂ →L[ℝ] ℂ := a • .id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem mulConj_apply (a b z : ℂ) : mulConj a b z = a * z + b * conj z := by simp [mulConj]

theorem le_norm_mulConj (a b z : ℂ) : (‖a‖ - ‖b‖) * ‖z‖ ≤ ‖mulConj a b z‖ := by
  have h := norm_sub_norm_le (a * z) (-(b * conj z))
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_conj] at h
  rw [mulConj_apply, sub_mul]
  exact h

theorem surjective_mulConj {a b : ℂ} (h : ‖b‖ < ‖a‖) : Surjective (mulConj a b) := by
  refine LinearMap.surjective_of_injective (f := (mulConj a b : ℂ →ₗ[ℝ] ℂ))
    ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
  have h1 := le_norm_mulConj a b z
  rw [show mulConj a b z = 0 from hz, norm_zero] at h1
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 (sub_pos.2 h))

/-- A path from `z` to `w`, for numbers `w` near `a z + b conj z`. -/
def slopePath (a b : ℂ) (y : (ℂ × ℂ) × ℝ) : ℂ :=
  mulConj (Complex.exp (y.2 * Complex.log a))
    (Complex.exp (y.2 * Complex.log a) * (y.2 * (b / a))) y.1.1 + y.2 * (y.1.2 - mulConj a b y.1.1)

theorem contDiff_slopePath (a b : ℂ) : ContDiff ℝ ∞ (slopePath a b) := by
  have h0 : ContDiff ℝ ∞ fun y : (ℂ × ℂ) × ℝ => (y.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun y : (ℂ × ℂ) × ℝ => y.1.1 := contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun y : (ℂ × ℂ) × ℝ => y.1.2 := contDiff_snd.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun y : (ℂ × ℂ) × ℝ => conj y.1.1 := Complex.conjCLE.contDiff.comp h1
  have h4 := (h0.mul (contDiff_const (c := Complex.log a))).cexp
  unfold slopePath
  simp only [mulConj_apply]
  exact ((h4.mul h1).add ((h4.mul (h0.mul contDiff_const)).mul h3)).add
    (h0.mul (h2.sub ((contDiff_const.mul h1).add (contDiff_const.mul h3))))

theorem slopePath_zero (a b : ℂ) (z : ℂ × ℂ) : slopePath a b (z, 0) = z.1 := by
  simp [slopePath, mulConj_apply]

variable {a b : ℂ} (h : ‖b‖ < ‖a‖)
include h

theorem slopePath_one (z : ℂ × ℂ) : slopePath a b (z, 1) = z.2 := by
  have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt h)
  have h4 : a * (b / a) = b := mul_div_cancel₀ b ha
  simp [slopePath, Complex.exp_log ha, h4]

/-- The coefficients of the path. -/
private theorem norm_coefficient {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Complex.exp (t * Complex.log a) * (t * (b / a))‖ ≤
      ‖Complex.exp (t * Complex.log a)‖ * ‖b / a‖ ∧ ‖b / a‖ < 1 := by
  refine ⟨?_, ?_⟩
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) (norm_nonneg _)
  · rwa [norm_div, div_lt_one ((norm_nonneg b).trans_lt h)]

theorem norm_coefficient_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Complex.exp (t * Complex.log a) * (t * (b / a))‖ < ‖Complex.exp (t * Complex.log a)‖ :=
  (norm_coefficient h ht).1.trans_lt
    (mul_lt_of_lt_one_right (norm_pos_iff.2 (Complex.exp_ne_zero _)) (norm_coefficient h ht).2)

/-- The path avoids zero. -/
theorem exists_eq_zero_of_slopePath : ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z w : ℂ,
    ‖w - mulConj a b z‖ ≤ ε * ‖z‖ → slopePath a b ((z, w), t) = 0 → z = 0 := by
  set κ := Real.exp (-|(Complex.log a).re|)
  have hβ := (norm_coefficient h (left_mem_Icc.2 zero_le_one)).2
  have hε : 0 < κ * (1 - ‖b / a‖) := mul_pos (Real.exp_pos _) (sub_pos.2 hβ)
  refine ⟨_, half_pos hε, fun t ht z w hw h0 => ?_⟩
  have hκ : κ ≤ ‖Complex.exp (t * Complex.log a)‖ := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
    refine Real.exp_le_exp.2 ((neg_le_neg ?_).trans (neg_abs_le _))
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have h3 : ‖(t * (w - mulConj a b z) : ℂ)‖ ≤ κ * (1 - ‖b / a‖) / 2 * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
  have h4 : κ * (1 - ‖b / a‖) * ‖z‖ ≤ ‖mulConj (Complex.exp (t * Complex.log a))
      (Complex.exp (t * Complex.log a) * (t * (b / a))) z‖ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (le_norm_mulConj _ _ _)
    have := mul_le_mul_of_nonneg_right hκ (sub_nonneg.2 hβ.le)
    linarith [(norm_coefficient h ht).1]
  rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at h4
  have h5 := h4.trans h3
  by_contra hz
  linarith [mul_pos hε (norm_pos_iff.2 hz)]

omit h

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {F : Set S} {p q : S → Matrix (Fin 2) (Fin 2) ℂ}

/-- The derivatives at the point `s` of two maps from a surface to the plane have the same sign. -/
def HasSameSign (f g : S → ℂ) (s : S) : Prop :=
  ∃ (L L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (v v' : EuclideanSpace ℝ (Fin 2)),
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) f s L ∧ HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) g s L' ∧
      0 < (conj (L v) * L v').im * (conj (L' v) * L' v').im

/-- The quotients of the components of lines are smooth where they are defined. -/
theorem _root_.FurtherProofs.InstantonKnot.IsLineField.contMDiffAt_div (hp : IsLineField (𝓡 2) p)
    {a b c d : Fin 2} {x : S} (hx : p x c d ≠ 0) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => p x a b / p x c d) x := by
  have h : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => y.1 / y.2) (p x a b, p x c d) := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_fst.mul (contDiffAt_snd.inv hx)
  exact h.contMDiffAt.comp x ((hp.contMDiff a b x).prodMk_space (hp.contMDiff c d x))

/-- The derivative of the inverse slope of dual lines. -/
theorem _root_.FurtherProofs.InstantonKnot.IsLineOf.hasMFDerivAt_div (hp : IsLineOf (𝓡 2) F p)
    {s : S} (hs : s ∈ F) {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ}
    (hL : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => p x 0 1) s L) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => p x 0 1 / p x 1 1) s L := by
  obtain ⟨h0, h1⟩ := hp.apply_eq hs
  obtain ⟨K, hK⟩ : ∃ K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (p x 1 1)⁻¹) s K :=
    ⟨_, (((contDiffAt_inv ℝ (by simp [h1])).contMDiffAt.comp s
      (hp.contMDiff 1 1 s)).mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt⟩
  have h2 : (p s 0 1 • K + (p s 1 1)⁻¹ • L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) = L := by
    ext1 v
    simp [h0, h1]
  exact (hL.mul hK).congr_mfderiv h2

/-- Next to a common zero two dual lines with the same sign are joined by dual lines. -/
theorem exists_path (hp : IsLineOf (𝓡 2) F p) (hq : IsLineOf (𝓡 2) F q) {s : S} (hs : s ∈ F)
    (h : HasSameSign (fun x => p x 0 1) (fun x => q x 0 1) s) :
    ∃ z : S → ℝ → ℂ, (∀ᶠ x in 𝓝 s, p x 1 1 ≠ 0 ∧ q x 1 1 ≠ 0 ∧
        (∀ t, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (fun y : S × ℝ => z y.1 y.2) (x, t)) ∧
        z x 0 = p x 0 1 / p x 1 1 ∧ z x 1 = q x 0 1 / q x 1 1 ∧
          ∀ t ∈ Icc (0 : ℝ) 1, z x t = 0 ↔ x ∈ F) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => z x t) s) := by
  obtain ⟨L, L', v, v', hL, hL', h⟩ := h
  have hb : Bijective L := by
    have h1 := hp.surjective_mfderiv s hs
    rw [hL.mfderiv] at h1
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)) (by simp)).2 h1, h1⟩
  obtain ⟨a, b, hab, he⟩ := exists_eq_mul_add_mul_conj hb h
  have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt hab)
  set ζ : S → ℂ := fun x => p x 0 1 / p x 1 1 with hζd
  set ξ : S → ℂ := fun x => q x 0 1 / q x 1 1
  have hζ := hp.hasMFDerivAt_div hs hL
  have hξ := hq.hasMFDerivAt_div hs hL'
  obtain ⟨h0, h1⟩ := hp.apply_eq hs
  obtain ⟨h0', h1'⟩ := hq.apply_eq hs
  have hζ0 : ζ s = 0 := by simp [ζ, h0]
  have hc (a b : ℂ) : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => mulConj a b (ζ x)) s
      ((mulConj a b).comp L) := (mulConj a b).hasFDerivAt.hasMFDerivAt.comp s hζ
  have hr : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => ξ x - mulConj a b (ζ x)) s
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
    refine (hξ.sub (hc a b)).congr_mfderiv ?_
    change (L' - (mulConj a b).comp L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) = 0
    ext1 u
    rw [sub_apply, he, ContinuousLinearMap.comp_apply, mulConj_apply, sub_self]
    rfl
  have ho : (fun x => ξ x - mulConj a b (ζ x)) =o[𝓝 s] ζ :=
    isLittleO_of_injective hr (by simp [ξ, hζ0, h0']) hζ hζ0 hb.1
  obtain ⟨ε, hε, hz⟩ := exists_eq_zero_of_slopePath hab
  refine ⟨fun x t => slopePath a b ((ζ x, ξ x), t), ?_, fun t ht => ?_⟩
  · filter_upwards [ho.def hε, (hp.contMDiff 1 1).continuous.continuousAt.eventually_ne
      (h1.trans_ne one_ne_zero), (hq.contMDiff 1 1).continuous.continuousAt.eventually_ne
      (h1'.trans_ne one_ne_zero)] with x hx hx1 hx2
    refine ⟨hx1, hx2, fun t => ?_, slopePath_zero a b _, slopePath_one hab _, fun t ht => ?_⟩
    · have h3 : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℂ × ℂ) × ℝ) ∞
          (fun y : S × ℝ => ((ζ y.1, ξ y.1), y.2)) (x, t) :=
        (((hp.toIsLineField.contMDiffAt_div hx1).prodMk_space
          (hq.toIsLineField.contMDiffAt_div hx2)).comp
          (x, t) contMDiffAt_fst).prodMk_space contMDiffAt_snd
      exact (contDiff_slopePath a b).contMDiff.contMDiffAt.comp (x, t) h3
    · have h3 : x ∈ F ↔ ζ x = 0 := by
        rw [hp.mem_iff_apply_one hx1, hζd, div_eq_zero_iff, or_iff_left hx1]
      rw [h3]
      refine ⟨hz t ht _ _ hx, fun h4 => ?_⟩
      rw [h4, norm_zero, mul_zero, map_zero, sub_zero] at hx
      simp [slopePath, h4, norm_le_zero_iff.1 hx]
  · have h3 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => slopePath a b ((ζ x, ξ x), t)) s
        ((mulConj (Complex.exp (t * Complex.log a))
          (Complex.exp (t * Complex.log a) * (t * (b / a)))).comp L) := by
      have h4 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (t : ℂ) * (ξ x - mulConj a b (ζ x))) s
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
        ((ContinuousLinearMap.mul ℝ ℂ t).hasFDerivAt.hasMFDerivAt.comp s hr).congr_mfderiv
          (ContinuousLinearMap.comp_zero _)
      have h5 := (hc (Complex.exp (t * Complex.log a))
        (Complex.exp (t * Complex.log a) * (t * (b / a)))).add h4
      have h6 : ((mulConj (Complex.exp (t * Complex.log a))
          (Complex.exp (t * Complex.log a) * (t * (b / a)))).comp L + 0 :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) = (mulConj (Complex.exp (t * Complex.log a))
          (Complex.exp (t * Complex.log a) * (t * (b / a)))).comp L := add_zero _
      exact h5.congr_mfderiv h6
    rw [h3.mfderiv]
    exact (surjective_mulConj (norm_coefficient_lt hab ht)).comp hb.2

/-! ### The homotopy -/

/-- **Dual lines with the same zeros and signs** on a surface are joined by dual lines. -/
theorem exists_isLineOf_prod [T2Space S] [IsManifold (𝓡 2) ∞ S] (hF : F.Finite)
    (hp : IsLineOf (𝓡 2) F p) (hq : IsLineOf (𝓡 2) F q)
    (h : ∀ s ∈ F, HasSameSign (fun x => p x 0 1) (fun x => q x 0 1) s) :
    ∃ G : S × ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsLineOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F ×ˢ univ) G ∧ (∀ s, ∀ x ≤ 0, G (s, x) = p s) ∧
        ∀ s, ∀ x ≥ 1, G (s, x) = q s := by
  choose! z hz hz' using fun s hs => exists_path hp hq hs (h s hs)
  obtain ⟨U, hU, hU'⟩ := hF.t2_separation
  have h1 (s : S) (hs : s ∈ F) : ∃ χ : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 s] 1 ∧
      ∀ x ∈ tsupport χ, x ∈ U s ∧ p x 1 1 ≠ 0 ∧ q x 1 1 ≠ 0 ∧
        (∀ t, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (fun y : S × ℝ => z s y.1 y.2) (x, t)) ∧
        z s x 0 = p x 0 1 / p x 1 1 ∧ z s x 1 = q x 0 1 / q x 1 1 ∧
          ∀ t ∈ Icc (0 : ℝ) 1, z s x t = 0 ↔ x ∈ F := by
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) s).mem_iff.1
      (inter_mem ((hU s).2.mem_nhds (hU s).1) (hz s hs))
    exact ⟨f, f.contMDiff, f.eventuallyEq_one, fun x hx => hf hx⟩
  choose! χ hχ hχ1 hχz using h1
  have hτ (x : ℝ) : Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  classical
  let f (x : S) (t : ℝ) : ℂ := ∑ s ∈ hF.toFinset, χ s x • (z s x t)⁻¹ +
    (1 - ∑ s ∈ hF.toFinset, χ s x) • ((1 - t) • (p x 1 0 / p x 0 0) + t • (q x 1 0 / q x 0 0))
  have hf (x : S) (hx : x ∉ F) (y : ℝ) : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun y : S × ℝ => f y.1 (Real.smoothTransition y.2)) (x, y) := by
    have h2 : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun y : S × ℝ => Real.smoothTransition y.2) (x, y) :=
      Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp (x, y) contMDiffAt_snd
    have h3 {p : S → Matrix (Fin 2) (Fin 2) ℂ} (hp : IsLineOf (𝓡 2) F p) :
        ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
          (fun y : S × ℝ => p y.1 1 0 / p y.1 0 0) (x, y) :=
      (hp.toIsLineField.contMDiffAt_div (mt (hp.eq_zero_iff x).1 hx)).comp (x, y) contMDiffAt_fst
    have h4 (s : S) (hs : s ∈ F) : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun y : S × ℝ => χ s y.1) (x, y) := (hχ s hs x).comp (x, y) contMDiffAt_fst
    refine (ContMDiffAt.sum fun s hs => ?_).add ((contMDiffAt_const.sub (ContMDiffAt.sum fun s hs =>
      h4 s (hF.mem_toFinset.1 hs))).smul (((contMDiffAt_const.sub h2).smul (h3 hp)).add
        (h2.smul (h3 hq))))
    have hs' := hF.mem_toFinset.1 hs
    by_cases hxs : x ∈ tsupport (χ s)
    · obtain ⟨-, -, -, h5, -, -, h6⟩ := hχz s hs' x hxs
      have h7 := mt (h6 _ (hτ y)).1 hx
      exact (h4 s hs').smul ((contDiffAt_inv ℝ h7).contMDiffAt.comp (x, y)
        ((h5 _).comp (x, y) (contMDiffAt_fst.prodMk h2)))
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually
        ((isClosed_tsupport (χ s)).isOpen_compl.mem_nhds hxs)] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hf0 (s : S) (hs : s ∈ F) : ∀ᶠ x in 𝓝 s, ∀ t, f x t = (z s x t)⁻¹ := by
    filter_upwards [hχ1 s hs, (hU s).2.mem_nhds (hU s).1] with x hx hxU t
    have h2 (s' : S) (hs' : s' ∈ hF.toFinset) (hne : s' ≠ s) : χ s' x = 0 := by
      have hs' := hF.mem_toFinset.1 hs'
      exact image_eq_zero_of_notMem_tsupport fun h =>
        disjoint_left.1 (hU' hs' hs hne) (hχz s' hs' x h).1 hxU
    simp only [f]
    rw [Finset.sum_eq_single_of_mem s (hF.mem_toFinset.2 hs) fun s' hs' hne => by
      rw [h2 s' hs' hne, zero_smul], Finset.sum_eq_single_of_mem s (hF.mem_toFinset.2 hs) h2, hx]
    simp
  have hend {p' : S → Matrix (Fin 2) (Fin 2) ℂ} (hp' : IsLineOf (𝓡 2) F p') {t : ℝ}
      (ht : ∀ s ∈ F, ∀ x ∈ tsupport (χ s), p' x 1 1 ≠ 0 ∧ z s x t = p' x 0 1 / p' x 1 1)
      (x : S) (hA : (1 - t) • (p x 1 0 / p x 0 0) + t • (q x 1 0 / q x 0 0) = p' x 1 0 / p' x 0 0) :
      (if x ∈ F then pairLine (0, 1) else pairLine (1, f x t)) = p' x := by
    obtain ⟨u, hu⟩ := hp'.exists_projectsOnto x
    split_ifs with hx
    · obtain ⟨h2, h3⟩ := hp'.apply_eq hx
      rw [eq_pairLine_coordinate hu (by simp [h3]), h2, zero_div]
    · have h2 (s : S) (hs : s ∈ hF.toFinset) :
          χ s x • (z s x t)⁻¹ = χ s x • (p' x 1 0 / p' x 0 0) := by
        by_cases hxs : x ∈ tsupport (χ s)
        · obtain ⟨h3, h4⟩ := ht s (hF.mem_toFinset.1 hs) x hxs
          rw [h4, inv_div_eq hu h3]
        · rw [image_eq_zero_of_notMem_tsupport hxs, zero_smul, zero_smul]
      have h3 : f x t = p' x 1 0 / p' x 0 0 := by
        simp only [f]
        rw [Finset.sum_congr rfl h2, hA, ← Finset.sum_smul, ← add_smul, add_sub_cancel, one_smul]
      rw [h3, ← eq_pairLine_slope hu (mt (hp'.eq_zero_iff x).1 hx)]
  refine ⟨fun y => if y.1 ∈ F then pairLine (0, 1) else
    pairLine (1, f y.1 (Real.smoothTransition y.2)), isLineOf_of_eventuallyEq (fun y hy => ?_)
      fun y hy => ?_, fun s x hx => ?_, fun s x hx => ?_⟩
  · have hy' : y.1 ∉ F := fun h => hy ⟨h, trivial⟩
    refine ⟨_, hf y.1 hy' y.2, ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually (hF.isClosed.isOpen_compl.mem_nhds hy')]
      with x hx
    exact if_neg hx
  · obtain ⟨-, -, h2, -, -, h3⟩ := (hz y.1 hy.1).self_of_nhds
    have h4 : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
        (fun y' : S × ℝ => z y.1 y'.1 (Real.smoothTransition y'.2)) y :=
      (h2 (Real.smoothTransition y.2)).comp y (contMDiffAt_fst.prodMk
        (Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp y contMDiffAt_snd))
    refine ⟨_, h4, (h3 _ (hτ y.2)).2 hy.1, ?_, ?_⟩
    · intro w
      obtain ⟨v, hv⟩ := hz' y.1 hy.1 _ (hτ y.2) w
      refine ⟨(v, (0 : ℝ)), (mfderiv_prod_eq_add_apply (h4.mdifferentiableAt (by simp))).trans ?_⟩
      exact (congrArg _ (map_zero _)).trans ((add_zero _).trans hv)
    · filter_upwards [continuous_fst.continuousAt.eventually (hz y.1 hy.1),
        continuous_fst.continuousAt.eventually (hf0 y.1 hy.1)] with x hx hx'
      have h5 := hx.2.2.2.2.2 _ (hτ x.2)
      split_ifs with h6
      · rw [h5.2 h6]
      · rw [hx', ← pairLine_smul (mt h5.1 h6)]
        simp [mt h5.1 h6]
  · have h2 := Real.smoothTransition.zero_of_nonpos hx
    simp only [h2]
    exact hend hp (fun s hs x hx => ⟨(hχz s hs x hx).2.1, (hχz s hs x hx).2.2.2.2.1⟩) s (by simp)
  · have h2 := Real.smoothTransition.one_of_one_le hx
    simp only [h2]
    exact hend hq (fun s hs x hx => ⟨(hχz s hs x hx).2.2.1, (hχz s hs x hx).2.2.2.2.2.1⟩) s
      (by simp)

end FurtherProofs.InstantonKnot.Official

end
