/-
Two strands joined by a tube, and their deformations.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.FurtherNotions.AnnularCobordism.GeneratorRelations

/-!
# Two strands with a tube

Among the cylinders over concentric circles the two of radii `a + 1` and `a + 2` may be replaced by
the zero set of one function with four parameters.  For different parameters it consists of the two
cylinders, of the two cylinders joined by a tube, or of an annulus that ends them and one that
begins them again.  As long as the function stays regular the surfaces are isotopic.

## Main definitions

* `FurtherNotions.AnnularCobordism.tubeFn`: the function.
* `FurtherNotions.AnnularCobordism.tube`: the surface.

## Main results

* `FurtherNotions.exists_isSupportedFamily_of_regularOn`: moving the zero sets of a regular family on an
  open set.
* `FurtherNotions.AnnularCobordism.cls_tube_eq`: the surfaces of a regular family have the same class.
-/

open Set TopologicalSpace Function Manifold Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Moving the zero sets of a regular family on an open set. -/
theorem exists_isSupportedFamily_of_regularOn {G : ℝ → E → ℝ} {O C : Set E} (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ (fun p : ℝ × E => G p.1 p.2) (univ ×ˢ O)) (hC : IsCompact C) (hCO : C ⊆ O)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, G t x = 0 → x ∈ C ∨ ∀ s, G s x = 0)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, G t x = 0 → fderiv ℝ (G t) x ≠ 0) :
    ∃ Θ, IsSupportedFamily O Θ ∧ ∀ x ∈ O, G 1 (Θ 1 x) = 0 ↔ G 0 x = 0 := by
  obtain ⟨χ, hχ, -, hχO, -, V, hV, hCV, hχ1⟩ := DiracSystem.exists_cutoff hC hO hCO
  have h0 : ∀ x, χ x ≠ 0 → x ∈ O := fun x hx => hχO (subset_tsupport _ hx)
  have hfix' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, χ x • G t x = 0 → x ∈ C ∨ ∀ s, χ x • G s x = 0 := by
    intro t ht x hx
    by_cases hx' : χ x = 0
    · exact Or.inr fun s => by rw [hx', zero_smul]
    · exact (hfix t ht x (h0 x hx') ((smul_eq_zero.1 hx).resolve_left hx')).imp_right
        fun h s => by rw [h s, smul_zero]
  have hreg' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, χ x • G t x = 0 →
      fderiv ℝ (fun x => χ x • G t x) x ≠ 0 := by
    intro t ht x hx hx0
    have h1 : (fun x => χ x • G t x) =ᶠ[𝓝 x] G t := by
      filter_upwards [hV.mem_nhds (hCV hx)] with y hy
      rw [hχ1 y hy, one_smul]
    rw [h1.fderiv_eq]
    exact hreg t ht x hx (by simpa only [hχ1 x (hCV hx), one_smul] using hx0)
  obtain ⟨Θ, hΘ, h⟩ := exists_isSupportedFamily_of_regular (G := fun t x => χ x • G t x)
    (DiracSystem.contDiff_smul_of_contDiffOn (isOpen_univ.prod hO)
      (χ := fun p : ℝ × E => χ p.2) (hχ.comp contDiff_snd)
      ((tsupport_comp_subset_preimage χ continuous_snd).trans fun p hp =>
        mk_mem_prod (mem_univ p.1) (hχO hp)) hG)
    (hO.inter hV) hC (subset_inter hCO hCV) hfix' hreg'
  refine ⟨Θ, hΘ.mono inter_subset_left, fun x hx => ?_⟩
  by_cases hxV : x ∈ O ∩ V
  · have := h x
    simpa only [hχ1 _ hxV.2, hχ1 _ (hΘ.mapsTo 1 hxV).2, one_smul] using this
  · rw [hΘ.eq_of_notMem 1 hxV]
    have key : ∀ s ∈ Icc (0 : ℝ) 1, G s x = 0 → ∀ t, G t x = 0 := fun s hs h =>
      (hfix s hs x hx h).resolve_left fun h => hxV ⟨hx, hCV h⟩
    exact ⟨fun h => key 1 (by simp) h 0, fun h => key 0 (by simp) h 1⟩

end FurtherNotions

namespace FurtherNotions.AnnularCobordism

/-- A hill of height `1 / 4` over the interval from `-1 / 7` to `1 / 7`. -/
def hill (x : ℝ) : ℝ := (1 - Real.smoothTransition (49 * x ^ 2)) / 4

/-- A plateau of height `1` over the interval from `-1 / 4` to `1 / 4`, with slopes up to
`± 3 / 8`. -/
def plateau (x : ℝ) : ℝ := 1 - Real.smoothTransition ((64 * x ^ 2 - 4) / 5)

/-- The hill is a smooth function. -/
theorem contDiff_hill : ContDiff ℝ ∞ hill :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.pow 2)))).div_const _

/-- The plateau is a smooth function. -/
theorem contDiff_plateau : ContDiff ℝ ∞ plateau :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const).div_const _))

/-- The hill has the height `1 / 4` at the origin. -/
theorem hill_zero : hill 0 = 1 / 4 := by simp [hill]

/-- The hill is nowhere negative. -/
theorem hill_nonneg (x : ℝ) : 0 ≤ hill x :=
  div_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) (by norm_num)

/-- The hill is nowhere higher than `1 / 4`. -/
theorem hill_le (x : ℝ) : hill x ≤ 1 / 4 :=
  div_le_div_of_nonneg_right (sub_le_self _ (Real.smoothTransition.nonneg _)) (by norm_num)

/-- From `1 / 7` on, in absolute value, the hill is `0`. -/
theorem hill_of_ge {x : ℝ} (h : 1 / 49 ≤ x ^ 2) : hill x = 0 := by
  rw [hill, Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_div]

/-- The plateau is nowhere negative. -/
theorem plateau_nonneg (x : ℝ) : 0 ≤ plateau x := sub_nonneg.2 (Real.smoothTransition.le_one _)

/-- The plateau is nowhere higher than `1`. -/
theorem plateau_le (x : ℝ) : plateau x ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)

/-- Up to `1 / 4` in absolute value the plateau has the height `1`. -/
theorem plateau_of_le {x : ℝ} (h : x ^ 2 ≤ 1 / 16) : plateau x = 1 := by
  rw [plateau, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- From `3 / 8` on, in absolute value, the plateau is `0`. -/
theorem plateau_of_ge {x : ℝ} (h : 9 / 64 ≤ x ^ 2) : plateau x = 0 := by
  rw [plateau, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Below `3 / 8` in absolute value the plateau is positive. -/
theorem plateau_pos {x : ℝ} (h : x ^ 2 < 9 / 64) : 0 < plateau x :=
  sub_pos.2 (Real.smoothTransition.lt_one_of_lt_one (by linarith))

/-- The hill and the plateau descend away from `0`. -/
theorem mul_deriv_hill_nonpos (x : ℝ) : x * deriv hill x ≤ 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 49 * x ^ 2) (49 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul 49
  have h2 := (((Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)
    (49 * x ^ 2)).hasDerivAt.comp x h1).const_sub 1).div_const 4
  have h3 : deriv hill x = _ := h2.deriv
  have h4 := Real.smoothTransition.monotone.deriv_nonneg (x := 49 * x ^ 2)
  rw [h3]
  nlinarith [mul_nonneg h4 (sq_nonneg x)]

/-- The plateau does not rise as one moves away from the origin. -/
theorem mul_deriv_plateau_nonpos (x : ℝ) : x * deriv plateau x ≤ 0 := by
  have h1 : HasDerivAt (fun x : ℝ => (64 * x ^ 2 - 4) / 5) (64 * (2 * x) / 5) x := by
    simpa using (((hasDerivAt_pow 2 x).const_mul 64).sub_const 4).div_const 5
  have h2 := ((Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp)
    ((64 * x ^ 2 - 4) / 5)).hasDerivAt.comp x h1).const_sub 1
  have h3 : deriv plateau x = _ := h2.deriv
  have h4 := Real.smoothTransition.monotone.deriv_nonneg (x := (64 * x ^ 2 - 4) / 5)
  rw [h3]
  nlinarith [mul_nonneg h4 (sq_nonneg x)]

/-- The distance of a point from the middle of the two strands of radii `a + 1` and `a + 2`. -/
def offset (a : ℕ) (q : ℂ × ℝ) : ℝ := ‖q.1‖ - (a + 3 / 2)

/-- The function that vanishes on two strands with a tube, or on an arc below another one. -/
def tubeFn (a : ℕ) (c d e w : ℝ) (q : ℂ × ℝ) : ℝ :=
  4 * offset a q ^ 2 - 1 - c * hill (offset a q) + d * plateau (q.2 - 1 / 2) *
    (1 + e * hill (q.2 - 1 / 2) - w * (q.1.re / ‖q.1‖) - 4 * (q.2 - 1 / 2) ^ 2)

/-- For smooth parameters the function of the tube is smooth off the axis, jointly with the time. -/
theorem contDiffOn_tubeFn (a : ℕ) {c d e w : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (he : ContDiff ℝ ∞ e) (hw : ContDiff ℝ ∞ w) : ContDiffOn ℝ ∞
      (fun p : ℝ × ℂ × ℝ => tubeFn a (c p.1) (d p.1) (e p.1) (w p.1) p.2) {p | p.2.1 ≠ 0} := by
  intro p hp
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => p.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => ‖p.2.1‖) p := h1.norm ℝ hp
  have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => offset a p.2) p := h2.sub contDiffAt_const
  have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => p.2.2 - 1 / 2) p :=
    ((contDiff_snd.comp contDiff_snd).sub contDiff_const).contDiffAt
  have h5 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => p.2.1.re / ‖p.2.1‖) p :=
    (Complex.reCLM.contDiff.contDiffAt.comp p h1).div h2 (norm_ne_zero_iff.2 hp)
  have hf : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℝ => f p.1) p :=
    fun hf => (hf.comp contDiff_fst).contDiffAt
  exact ((((contDiffAt_const.mul (h3.pow 2)).sub contDiffAt_const).sub
    ((hf hc).mul (contDiff_hill.contDiffAt.comp p h3))).add
      (((hf hd).mul (contDiff_plateau.contDiffAt.comp p h4)).mul
        (((contDiffAt_const.add ((hf he).mul (contDiff_hill.contDiffAt.comp p h4))).sub
          ((hf hw).mul h5)).sub (contDiffAt_const.mul (h4.pow 2))))).contDiffWithinAt

section Derivatives

variable (a : ℕ) (c d e w : ℝ) {q : ℂ × ℝ}

/-- Off the axis the function of the tube is differentiable. -/
theorem differentiableAt_tubeFn (hq : q.1 ≠ 0) : DifferentiableAt ℝ (tubeFn a c d e w) q := by
  have h1 : IsOpen {p : ℝ × ℂ × ℝ | p.2.1 ≠ 0} :=
    isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const
  have h2 := ((contDiffOn_tubeFn a (c := fun _ => c) (d := fun _ => d) (e := fun _ => e)
    (w := fun _ => w) contDiff_const contDiff_const contDiff_const contDiff_const).contDiffAt
      (h1.mem_nhds (show ((0 : ℝ), q) ∈ _ from hq))).comp q
        (contDiff_const.prodMk contDiff_id).contDiffAt
  exact h2.differentiableAt (by simp)

/-- The derivative along the rays from the axis. -/
theorem hasDerivAt_tubeFn_ray (hq : q.1 ≠ 0) :
    HasDerivAt (fun t : ℝ => tubeFn a c d e w (q + t • (q.1, (0 : ℝ))))
      ((8 * offset a q - c * deriv hill (offset a q)) * ‖q.1‖) 0 := by
  have hN : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) * ‖q.1‖ - (a + 3 / 2)) ‖q.1‖ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖q.1‖).sub_const ((a : ℝ) + 3 / 2)
  have h0 : (1 + 0) * ‖q.1‖ - ((a : ℝ) + 3 / 2) = offset a q := by rw [offset]; ring
  have h2 : HasDerivAt (fun t : ℝ => hill ((1 + t) * ‖q.1‖ - (a + 3 / 2)))
      (deriv hill (offset a q) * ‖q.1‖) 0 := by
    refine HasDerivAt.comp (0 : ℝ) (h₂ := hill) ?_ h1
    rw [h0]
    exact (contDiff_hill.differentiable (by simp) _).hasDerivAt
  have h3 := ((((h1.fun_pow 2).const_mul 4).sub_const 1).fun_sub (h2.const_mul c)).add_const
    (d * plateau (q.2 - 1 / 2) *
      (1 + e * hill (q.2 - 1 / 2) - w * (q.1.re / ‖q.1‖) - 4 * (q.2 - 1 / 2) ^ 2))
  rw [h0] at h3
  refine (h3.congr_of_eventuallyEq ?_).congr_deriv (by push_cast; ring)
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  have ht : 0 < 1 + t := by linarith [show -1 < t from ht]
  have h4 : (q + t • (q.1, (0 : ℝ))) = ((1 + t) • q.1, q.2) :=
    Prod.ext (by simp [add_mul]) (by simp)
  rw [h4, tubeFn, offset]
  simp only [norm_smul, Real.norm_of_nonneg ht.le, Complex.smul_re, smul_eq_mul]
  rw [mul_div_mul_left _ _ ht.ne']

/-- The derivative along vertical lines. -/
theorem hasDerivAt_tubeFn_vertical :
    HasDerivAt (fun t : ℝ => tubeFn a c d e w (q + t • ((0 : ℂ), (1 : ℝ))))
      (d * (deriv plateau (q.2 - 1 / 2) *
          (1 + e * hill (q.2 - 1 / 2) - w * (q.1.re / ‖q.1‖) - 4 * (q.2 - 1 / 2) ^ 2) +
        plateau (q.2 - 1 / 2) * (e * deriv hill (q.2 - 1 / 2) - 8 * (q.2 - 1 / 2)))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => q.2 + t - 1 / 2) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add q.2).sub_const (1 / 2)
  have hf : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      HasDerivAt (fun t : ℝ => f (q.2 + t - 1 / 2)) (deriv f (q.2 - 1 / 2)) 0 := fun {f} hf => by
    have h2 := HasDerivAt.comp (0 : ℝ) (h₂ := f)
      (hf.differentiable (by simp) (q.2 + 0 - 1 / 2)).hasDerivAt h1
    simpa [Function.comp_def] using h2
  have h3 := (((hf contDiff_plateau).const_mul d).fun_mul
    (((((hf contDiff_hill).const_mul e).const_add 1).sub_const (w * (q.1.re / ‖q.1‖))).fun_sub
      ((h1.fun_pow 2).const_mul 4))).const_add
        (4 * offset a q ^ 2 - 1 - c * hill (offset a q))
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · simp [tubeFn, offset]
  · simp only [add_zero]
    push_cast
    ring

/-- The derivative along horizontal circles around the axis. -/
theorem hasDerivAt_tubeFn_circle (hq : q.1 ≠ 0) :
    HasDerivAt (fun t : ℝ => tubeFn a c d e w (q + t • (Complex.I * q.1, (0 : ℝ))))
      (d * plateau (q.2 - 1 / 2) * (w * (q.1.im / ‖q.1‖))) 0 := by
  have hN : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have h1 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) 0 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1).sqrt (by norm_num)
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2) * ‖q.1‖ - (a + 3 / 2)) 0 0 := by
    simpa using (h1.mul_const ‖q.1‖).sub_const ((a : ℝ) + 3 / 2)
  have h0 : √(1 + 0 ^ 2) * ‖q.1‖ - ((a : ℝ) + 3 / 2) = offset a q := by simp [offset]
  have h3 : HasDerivAt (fun t : ℝ => hill (√(1 + t ^ 2) * ‖q.1‖ - (a + 3 / 2))) 0 0 := by
    have := HasDerivAt.comp (0 : ℝ) (h₂ := hill)
      (contDiff_hill.differentiable (by simp) _).hasDerivAt h2
    simpa [Function.comp_def] using this
  have h4 : HasDerivAt (fun t : ℝ => (q.1.re - t * q.1.im) / (√(1 + t ^ 2) * ‖q.1‖))
      (-(q.1.im / ‖q.1‖)) 0 := by
    have h5 := (((hasDerivAt_id (0 : ℝ)).mul_const q.1.im).const_sub q.1.re).fun_div
      (h1.mul_const ‖q.1‖) (by simpa using hN)
    refine h5.congr_deriv ?_
    simp
    field_simp
  have h5 := ((((h2.fun_pow 2).const_mul 4).sub_const 1).fun_sub (h3.const_mul c)).fun_add
    ((((h4.const_mul w).const_sub (1 + e * hill (q.2 - 1 / 2))).sub_const
      (4 * (q.2 - 1 / 2) ^ 2)).const_mul (d * plateau (q.2 - 1 / 2)))
  refine (h5.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by ring)
  have h6 : ‖q.1 + t • (Complex.I * q.1)‖ = √(1 + t ^ 2) * ‖q.1‖ := by
    have h7 : q.1 + t • (Complex.I * q.1) = ((1 : ℝ) + t * Complex.I) * q.1 := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [h7, norm_mul, Complex.norm_add_mul_I, one_pow]
  have h8 : (q.1 + t • (Complex.I * q.1)).re = q.1.re - t * q.1.im := by simp [sub_eq_add_neg]
  simp only [tubeFn, offset, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_zero,
    add_zero, h6, h8]

end Derivatives

/-! ### The surfaces -/

/-- The parameters for which the zero set is a smooth surface. -/
structure IsTube (c d e w : ℝ) : Prop where
  c_mem : c ∈ Icc (0 : ℝ) 1
  d_mem : d ∈ Icc (0 : ℝ) 1
  e_mem : e ∈ Icc (0 : ℝ) 1
  w_mem : w ∈ Icc (0 : ℝ) (1 / 8)
  ne_sub : d * (1 + e / 4 - w) ≠ 1 + c / 4
  ne_add : d * (1 + e / 4 + w) ≠ 1 + c / 4

namespace IsTube

variable {a : ℕ} {c d e w : ℝ} (h : IsTube c d e w) {q : ℂ × ℝ}

/-- The real part of a complex number, divided by its norm, lies between `-1` and `1`. -/
theorem abs_re_div_norm_le (z : ℂ) : |z.re / ‖z‖| ≤ 1 := by
  rw [abs_div, abs_norm]
  exact div_le_one_of_le₀ (Complex.abs_re_le_norm z) (norm_nonneg z)

include h

/-- Where the plateau is not `0`, its factor is positive. -/
theorem factor_pos (hq : (q.2 - 1 / 2) ^ 2 < 9 / 64) :
    0 < 1 + e * hill (q.2 - 1 / 2) - w * (q.1.re / ‖q.1‖) - 4 * (q.2 - 1 / 2) ^ 2 := by
  have h1 := mul_nonneg h.e_mem.1 (hill_nonneg (q.2 - 1 / 2))
  have h2 := abs_le.1 (abs_re_div_norm_le q.1)
  have h3 := mul_le_mul_of_nonneg_left h2.2 h.w_mem.1
  linarith [h.w_mem.2]

/-- For admissible parameters the last term of the function of the tube is nonnegative. -/
theorem term_nonneg : 0 ≤ d * plateau (q.2 - 1 / 2) *
    (1 + e * hill (q.2 - 1 / 2) - w * (q.1.re / ‖q.1‖) - 4 * (q.2 - 1 / 2) ^ 2) := by
  rcases lt_or_ge ((q.2 - 1 / 2) ^ 2) (9 / 64) with h1 | h1
  · exact mul_nonneg (mul_nonneg h.d_mem.1 (plateau_nonneg _)) (h.factor_pos h1).le
  · rw [plateau_of_ge h1, mul_zero, zero_mul]

/-- The zeros are near the middle of the two strands. -/
theorem abs_offset_le (h0 : tubeFn a c d e w q = 0) : |offset a q| ≤ 3 / 5 := by
  have h1 := h.term_nonneg (q := q)
  have h2 := mul_le_mul h.c_mem.2 (hill_le (offset a q)) (hill_nonneg _) zero_le_one
  rw [tubeFn] at h0
  exact abs_le_of_sq_le_sq' (by nlinarith) (by norm_num) |> abs_le.2

/-- Near the levels `0` and `1` the surface consists of the two strands. -/
theorem tubeFn_eq_zero_iff (hq : 9 / 64 ≤ (q.2 - 1 / 2) ^ 2) :
    tubeFn a c d e w q = 0 ↔ offset a q ^ 2 = 1 / 4 := by
  rw [tubeFn, plateau_of_ge hq, mul_zero, zero_mul, add_zero]
  rcases le_or_gt (1 / 49) (offset a q ^ 2) with h1 | h1
  · rw [hill_of_ge h1]
    constructor <;> intro h <;> linarith
  · have h2 := mul_nonneg h.c_mem.1 (hill_nonneg (offset a q))
    exact iff_of_false (by nlinarith) (by linarith)

/-- The function is regular. -/
theorem fderiv_ne_zero (hq : q.1 ≠ 0) (h0 : tubeFn a c d e w q = 0) :
    fderiv ℝ (tubeFn a c d e w) q ≠ 0 := by
  have hN : 0 < ‖q.1‖ := norm_pos_iff.2 hq
  have hd := differentiableAt_tubeFn a c d e w hq
  by_cases h1 : offset a q = 0
  swap
  · refine fderiv_ne_zero_of_hasDerivAt hd (hasDerivAt_tubeFn_ray a c d e w hq)
      (mul_ne_zero (fun h2 => ?_) hN.ne')
    have h4 := mul_le_mul_of_nonneg_left (mul_deriv_hill_nonpos (offset a q)) h.c_mem.1
    have h5 : 0 < offset a q ^ 2 := by positivity
    have h6 := congrArg (fun x => offset a q * x) h2
    simp only [mul_zero] at h6
    linarith
  rw [tubeFn, h1, hill_zero] at h0
  have h2 : (q.2 - 1 / 2) ^ 2 < 9 / 64 := by
    by_contra! h2
    rw [plateau_of_ge h2] at h0
    linarith [h.c_mem.1]
  have h3 := h.factor_pos h2
  have h4 := plateau_pos h2
  have h5 : 0 < d := by
    refine h.d_mem.1.lt_of_ne fun h5 => ?_
    rw [← h5] at h0
    linarith [h.c_mem.1]
  by_cases h6 : q.2 - 1 / 2 = 0
  swap
  · refine fderiv_ne_zero_of_hasDerivAt hd (hasDerivAt_tubeFn_vertical a c d e w)
      (mul_ne_zero h5.ne' fun h7 => ?_)
    have h8 := mul_le_mul_of_nonneg_right (mul_deriv_plateau_nonpos (q.2 - 1 / 2)) h3.le
    have h9 := mul_le_mul_of_nonneg_left (mul_deriv_hill_nonpos (q.2 - 1 / 2)) h.e_mem.1
    have h10 := mul_le_mul_of_nonneg_left h9 h4.le
    have h11 : 0 < plateau (q.2 - 1 / 2) * (q.2 - 1 / 2) ^ 2 := by positivity
    have h12 := congrArg (fun x => (q.2 - 1 / 2) * x) h7
    simp only [mul_zero] at h12
    nlinarith
  have h7 : plateau (q.2 - 1 / 2) = 1 := plateau_of_le (by rw [h6]; norm_num)
  refine fderiv_ne_zero_of_hasDerivAt hd (hasDerivAt_tubeFn_circle a c d e w hq) ?_
  rw [h7, mul_one]
  rw [h7, h6, hill_zero] at h0
  refine mul_ne_zero h5.ne' fun h8 => ?_
  rcases mul_eq_zero.1 h8 with h8 | h8
  · rw [h8] at h0
    refine h.ne_sub ?_
    rw [h8]
    linarith
  · have h9 : q.1.im = 0 := by
      simpa [hN.ne'] using h8
    have h10 : ‖q.1‖ = |q.1.re| := by
      rw [Complex.norm_def, Complex.normSq_apply, h9, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
    have h11 : q.1.re ≠ 0 := fun h => hN.ne' (by rw [h10, h, abs_zero])
    rw [h10] at h0
    rcases lt_or_gt_of_ne h11 with h12 | h12
    · rw [abs_of_neg h12, div_neg, div_self h11] at h0
      exact h.ne_add (by linarith)
    · rw [abs_of_pos h12, div_self h11] at h0
      exact h.ne_sub (by linarith)

end IsTube

/-- The distance from the middle of the two strands is a continuous function. -/
theorem continuous_offset (a : ℕ) : Continuous (offset a) :=
  (continuous_norm.comp continuous_fst).sub continuous_const

/-- A point at a distance less than `1` from the middle of the two strands does not lie on the axis.
-/
theorem fst_ne_zero_of_offset {a : ℕ} {q : ℂ × ℝ} (h : |offset a q| < 1) : q.1 ≠ 0 := by
  intro h0
  rw [offset, h0, norm_zero, abs_lt] at h
  have : (0 : ℝ) ≤ a := a.cast_nonneg
  linarith [h.1]

/-- The circles near the middle of the two strands. -/
theorem mem_circles_iff_offset {a b : ℕ} {q : ℂ × ℝ} (h : |offset a q| < 1) :
    q.1 ∈ circles (a + 2 + b) ↔ offset a q ^ 2 = 1 / 4 := by
  have h1 := abs_lt.1 h
  rw [offset] at h1 ⊢
  constructor
  · rintro ⟨i, hi, h2⟩
    rw [h2] at h1 ⊢
    have h3 : a < i + 1 := by
      have : (a : ℝ) < i + 1 := by linarith
      exact_mod_cast this
    have h4 : i < a + 2 := by
      have : (i : ℝ) < a + 2 := by linarith
      exact_mod_cast this
    obtain rfl | rfl : i = a ∨ i = a + 1 := by omega
    · ring
    · push_cast
      ring
  · intro h2
    have h3 : (‖q.1‖ - (a + 1)) * (‖q.1‖ - (a + 2)) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h3 | h3
    · exact ⟨a, by omega, by linarith⟩
    · exact ⟨a + 1, by omega, by push_cast; linarith⟩

/-- The strands of radii `1, …, a + 2 + b`, of which those of radii `a + 1` and `a + 2` are replaced
by the zero set of the function. -/
def tube (a b : ℕ) {c d e w : ℝ} (h : IsTube c d e w) :
    DottedSurface (roundCurve (a + 2 + b)) (roundCurve (a + 2 + b)) where
  carrier := {q | if |offset a q| < 1 then tubeFn a c d e w q = 0 else q.1 ∈ circles (a + 2 + b)}
  dots := ∅
  isClosed := by
    have h1 : {q : ℂ × ℝ | if |offset a q| < 1 then tubeFn a c d e w q = 0 else
        q.1 ∈ circles (a + 2 + b)} = {q | 1 ≤ |offset a q|} ∩ Prod.fst ⁻¹' circles (a + 2 + b) ∪
          {q | |offset a q| ≤ 3 / 5} ∩ tubeFn a c d e w ⁻¹' {0} := by
      ext q
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff]
      split_ifs with h1
      · simp only [h1.not_ge, false_and, false_or]
        exact ⟨fun h0 => ⟨h.abs_offset_le h0, h0⟩, And.right⟩
      · simp only [not_lt.1 h1, true_and, iff_self_or]
        exact fun h2 => absurd (h2.1.trans_lt (by norm_num)) h1
    rw [h1]
    refine ((isClosed_le continuous_const (continuous_offset a).abs).inter
      ((roundCurve (a + 2 + b)).isCompact.isClosed.preimage continuous_fst)).union
      (ContinuousOn.preimage_isClosed_of_isClosed (fun q hq => ?_)
        (isClosed_le (continuous_offset a).abs continuous_const) isClosed_singleton)
    exact (differentiableAt_tubeFn a c d e w (fst_ne_zero_of_offset
      (hq.trans_lt (by norm_num)))).continuousAt.continuousWithinAt
  isSurfaceAt q hq := by
    rcases lt_or_ge |offset a q| 1 with h1 | h1
    · have hU : IsOpen {q : ℂ × ℝ | |offset a q| < 1} :=
        isOpen_lt (continuous_offset a).abs continuous_const
      have h2 : tubeFn a c d e w q = 0 := by simpa only [mem_ofPred_eq, if_pos h1] using hq
      refine ⟨_, tubeFn a c d e w, hU, h1, fun x hx => ?_, fun x hx => ?_,
        h.fderiv_ne_zero (fst_ne_zero_of_offset h1) h2⟩
      · have h3 : IsOpen {p : ℝ × ℂ × ℝ | p.2.1 ≠ 0} :=
          isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const
        exact (((contDiffOn_tubeFn a (c := fun _ => c) (d := fun _ => d) (e := fun _ => e)
          (w := fun _ => w) contDiff_const contDiff_const contDiff_const contDiff_const).contDiffAt
            (h3.mem_nhds (show ((0 : ℝ), x) ∈ _ from fst_ne_zero_of_offset hx))).comp x
              (contDiff_const.prodMk contDiff_id).contDiffAt).contDiffWithinAt
      · rw [mem_ofPred_eq, if_pos (show |offset a x| < 1 from hx)]
    · have h2 : q.1 ∈ circles (a + 2 + b) := by
        simpa only [mem_ofPred_eq, if_neg h1.not_gt] using hq
      refine ((DottedSurface.cylinder (roundCurve (a + 2 + b))).isSurfaceAt q
        ⟨h2, mem_univ _⟩).congr (V := {q | 3 / 5 < |offset a q|})
        (isOpen_lt continuous_const (continuous_offset a).abs)
        (show 3 / 5 < |offset a q| by linarith) fun x hx => ?_
      have hx : 3 / 5 < |offset a x| := hx
      show (if _ then _ else _) ↔ x.1 ∈ circles (a + 2 + b) ∧ True
      rw [and_true]
      split_ifs with h3
      · refine iff_of_false (fun h4 => (h.abs_offset_le h4).not_gt hx) fun h4 => ?_
        rw [mem_circles_iff_offset h3, ← sq_abs] at h4
        nlinarith
      · rfl
  exists_isCompact := by
    refine ⟨Metric.closedBall 0 (a + 2 + b + 1) ∩ {z | 1 / 2 ≤ ‖z‖},
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm),
      fun z hz => ?_, fun q hq => ⟨⟨?_, ?_⟩, mem_univ _⟩⟩
    · rintro rfl
      have h1 : (1 : ℝ) / 2 ≤ ‖(0 : ℂ)‖ := hz.2
      rw [norm_zero] at h1
      linarith
    all_goals
      have ha : (0 : ℝ) ≤ a := a.cast_nonneg
      have hb : (0 : ℝ) ≤ b := b.cast_nonneg
      rcases lt_or_ge |offset a q| 1 with h1 | h1
    · rw [mem_closedBall_zero_iff]
      rw [offset, abs_lt] at h1
      linarith [h1.2]
    · obtain ⟨i, hi, h2⟩ : q.1 ∈ circles (a + 2 + b) := by
        simpa only [mem_ofPred_eq, if_neg h1.not_gt] using hq
      have h3 : (i : ℝ) + 1 ≤ (a + 2 + b : ℕ) := by exact_mod_cast hi
      push_cast at h3
      rw [mem_closedBall_zero_iff]
      linarith
    · rw [offset, abs_lt] at h1
      show 1 / 2 ≤ ‖q.1‖
      linarith [h1.1]
    · obtain ⟨i, hi, h2⟩ : q.1 ∈ circles (a + 2 + b) := by
        simpa only [mem_ofPred_eq, if_neg h1.not_gt] using hq
      show 1 / 2 ≤ ‖q.1‖
      have : (0 : ℝ) ≤ i := i.cast_nonneg
      linarith
  exists_collar := by
    have key : ∀ (z : ℂ) (t : ℝ), 9 / 64 ≤ (t - 1 / 2) ^ 2 →
        ((z, t) ∈ {q : ℂ × ℝ | if |offset a q| < 1 then tubeFn a c d e w q = 0 else
          q.1 ∈ circles (a + 2 + b)} ↔ z ∈ circles (a + 2 + b)) := fun z t ht => by
      rw [mem_ofPred_eq]
      split_ifs with h1
      · rw [h.tubeFn_eq_zero_iff ht, ← mem_circles_iff_offset (b := b) h1]
      · rfl
    exact ⟨1 / 8, by norm_num, fun z t => ⟨fun ht => key z t (by nlinarith),
      fun ht => key z t (by nlinarith)⟩⟩
  finite_dots := finite_empty
  dots_subset := empty_subset _

/-- Near the two strands the surface is the zero set of the function. -/
theorem mem_tube {a b : ℕ} {c d e w : ℝ} {h : IsTube c d e w} {q : ℂ × ℝ} (hq : |offset a q| < 1) :
    q ∈ (tube a b h).carrier ↔ tubeFn a c d e w q = 0 := by
  show (if _ then _ else _) ↔ _
  rw [if_pos hq]

/-- Away from the two strands the surface consists of the cylinders over the circles. -/
theorem mem_tube_of_ge {a b : ℕ} {c d e w : ℝ} {h : IsTube c d e w} {q : ℂ × ℝ}
    (hq : 1 ≤ |offset a q|) : q ∈ (tube a b h).carrier ↔ q.1 ∈ circles (a + 2 + b) := by
  show (if _ then _ else _) ↔ _
  rw [if_neg hq.not_gt]

/-- **The surfaces of a family are isotopic.** -/
theorem cls_tube_eq {k : Type*} [CommRing k] (a b : ℕ) {c d e w : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e) (hw : ContDiff ℝ ∞ w)
    (h : ∀ s, IsTube (c s) (d s) (e s) (w s)) :
    cls k (tube a b (h 0)) = cls k (tube a b (h 1)) := by
  have hO : IsOpen {q : ℂ × ℝ | |offset a q| < 1 ∧ q.2 ∈ Ioo 0 1} :=
    (isOpen_lt (continuous_offset a).abs continuous_const).inter
      (isOpen_Ioo.preimage continuous_snd)
  have hC : IsCompact {q : ℂ × ℝ | |offset a q| ≤ 3 / 5 ∧ q.2 ∈ Icc (1 / 8) (7 / 8)} := by
    refine ((isCompact_closedBall (0 : ℂ) (a + 3)).prod
      (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 7 / 8))).of_isClosed_subset
        ((isClosed_le (continuous_offset a).abs continuous_const).inter
          (isClosed_Icc.preimage continuous_snd)) fun q hq => ⟨?_, hq.2⟩
    have := abs_le.1 hq.1
    rw [offset] at this
    rw [mem_closedBall_zero_iff]
    linarith [this.2]
  have hends : ∀ (q : ℂ × ℝ), q.2 ∉ Icc (1 / 8 : ℝ) (7 / 8) → 9 / 64 ≤ (q.2 - 1 / 2) ^ 2 := by
    intro q hq
    rw [mem_Icc, not_and_or, not_le, not_le] at hq
    rcases hq with hq | hq <;> nlinarith
  obtain ⟨Θ, hΘ, hG⟩ := exists_isSupportedFamily_of_regularOn
    (G := fun s => tubeFn a (c s) (d s) (e s) (w s)) hO
    ((contDiffOn_tubeFn a hc hd he hw).mono fun p hp => fst_ne_zero_of_offset hp.2.1) hC
    (fun q hq => ⟨hq.1.trans_lt (by norm_num), by linarith [hq.2.1], by linarith [hq.2.2]⟩)
    (fun s _ q hq h0 => by
      by_cases h1 : q.2 ∈ Icc (1 / 8 : ℝ) (7 / 8)
      · exact Or.inl ⟨(h s).abs_offset_le h0, h1⟩
      · refine Or.inr fun r => ?_
        have h2 := hends q h1
        rwa [(h r).tubeFn_eq_zero_iff h2, ← (h s).tubeFn_eq_zero_iff h2])
    fun s _ q hq h0 =>
      (h s).fderiv_ne_zero (fst_ne_zero_of_offset (hq.1.trans_lt (by norm_num))) h0
  refine cls_eq_of_isotopy (hΘ.mono fun q hq => ⟨fst_ne_zero_of_offset hq.1, hq.2⟩) ?_
    (image_empty _)
  ext q
  obtain ⟨p, rfl⟩ := (hΘ.bijective 1).2 q
  rw [(hΘ.bijective 1).1.mem_set_image]
  by_cases hp : p ∈ {q : ℂ × ℝ | |offset a q| < 1 ∧ q.2 ∈ Ioo 0 1}
  · rw [mem_tube hp.1, mem_tube (hΘ.mapsTo 1 hp).1]
    exact (hG p hp).symm
  · rw [hΘ.eq_of_notMem 1 hp]
    rcases lt_or_ge |offset a p| 1 with h1 | h1
    · have h2 := hends p fun h2 => hp ⟨h1, by linarith [h2.1], by linarith [h2.2]⟩
      rw [mem_tube h1, mem_tube h1, (h 0).tubeFn_eq_zero_iff h2, (h 1).tubeFn_eq_zero_iff h2]
    · rw [mem_tube_of_ge h1, mem_tube_of_ge h1]

end FurtherNotions.AnnularCobordism
