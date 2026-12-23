/-
The lines on the slices of a surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.FilledLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Line
import Canon.Lemmas.Skein.SmoothTransitionHalf

/-!
# The lines on the slices of a surgery triangle

The second manifold of a surgery triangle has one more curve, a parallel of the core of its solid
torus.  The lines on the closed four-manifold of the triangle are isomorphic to the lines on the
three manifolds which are dual to the curves: fixed matrices compare them.

## Main definitions

* `FurtherProofs.InstantonKnot.tubeLine`: lines on a solid torus, dual to a parallel of the core.
* `FurtherProofs.InstantonKnot.Circuit.coreLine`: the lines on the three solid tori.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.mul_mul_line_ne_zero`: the four-manifold.
* `FurtherProofs.InstantonKnot.Circuit.filledLine_mul_filledLine_ne_zero`: the parallel may be
  moved to the core.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open Official

/-- Lines over a solid torus, which are dual to a parallel of the core and constant far out. -/
def tubeLine (c : ℝ) (q : Circle × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pairLine (q.2 - c * q.1, Real.smoothTransition (1 - ‖q.2‖ ^ 2))

variable {c : ℝ} (hc : |c| < 1) {q : Circle × ℂ}
include hc

theorem norm_mul_circle_lt (a : Circle) : ‖(c * a : ℂ)‖ < 1 := by
  rwa [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]

theorem tubeLine_eq (hq : 1 ≤ ‖q.2‖) : tubeLine c q = !![1, 0; 0, 0] := by
  rw [tubeLine, Real.smoothTransition.zero_of_nonpos (by nlinarith), Complex.ofReal_zero]
  refine pairLine_of_snd_eq_zero (sub_ne_zero.2 fun h => ?_)
  exact (norm_mul_circle_lt hc q.1).not_ge (h ▸ hq)

theorem isLineOf_tubeLine :
    IsLineOf ((𝓡 1).prod 𝓘(ℝ, ℂ)) {q : Circle × ℂ | q.2 = c * q.1} (tubeLine c) := by
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : Circle × ℂ => q.2 - c * q.1 :=
    contMDiff_snd.sub ((contDiff_const.mul contDiff_id).contMDiff.comp
      (contMDiff_coe_sphere.comp contMDiff_fst))
  have h2 : ContDiff ℝ ∞ fun w : ℂ => (Real.smoothTransition (1 - ‖w‖ ^ 2) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have h3 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun q : Circle × ℂ =>
    (Real.smoothTransition (1 - ‖q.2‖ ^ 2) : ℂ) := h2.contMDiff.comp contMDiff_snd
  have hdiv (p : ℂ × ℂ) (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.2⁻¹ * p.1) p :=
    (contDiffAt_snd.inv hp).mul contDiffAt_fst
  refine isLineOf_of_eventuallyEq (fun q hq => ?_) fun q hq => ?_
  · have h4 := sub_ne_zero.2 hq
    refine ⟨_, (hdiv (_, _) h4).contMDiffAt.comp q (h3.prodMk_space h1 q), ?_⟩
    filter_upwards [h1.continuous.continuousAt.eventually_ne h4] with q hq
    show _ = pairLine (1, (q.2 - c * q.1)⁻¹ * Real.smoothTransition (1 - ‖q.2‖ ^ 2))
    rw [← pairLine_smul hq, mul_one, mul_inv_cancel_left₀ hq, tubeLine]
  · have h4 : ‖q.2‖ < 1 := hq ▸ norm_mul_circle_lt hc q.1
    have h5 : (Real.smoothTransition (1 - ‖q.2‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (Real.smoothTransition.pos_of_pos (by nlinarith [norm_nonneg q.2])).ne'
    have h6 := (hdiv (_, _) h5).contMDiffAt.comp q (h1.prodMk_space h3 q)
    have h7 : q.2 - c * q.1 = 0 := sub_eq_zero.2 hq
    refine ⟨_, h6, ?_, ?_, ?_⟩
    · show _ * (q.2 - c * q.1) = 0
      rw [h7, mul_zero]
    · have h8 : HasFDerivAt (𝕜 := ℝ) (fun w : ℂ => (Real.smoothTransition (1 - ‖w‖ ^ 2) : ℂ)⁻¹ *
          (w - c * q.1)) ((Real.smoothTransition (1 - ‖q.2‖ ^ 2) : ℂ)⁻¹ • .id ℝ ℂ) q.2 := by
        refine (((h2.contDiffAt.inv h5).differentiableAt (by simp)).hasFDerivAt.mul
          ((hasFDerivAt_id q.2).sub_const (c * q.1 : ℂ))).congr_fderiv ?_
        ext
        simp [h7]
      have h9 : HasMFDerivAt 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun w : ℂ => (q.1, w)) q.2 _ :=
        (hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2)
      have h10 := hasMFDerivAt_unique ((h6.mdifferentiableAt (by simp)).hasMFDerivAt.comp q.2 h9)
        h8.hasMFDerivAt
      exact fun z : ℂ => ⟨_, (congrArg (fun L : ℂ →L[ℝ] ℂ =>
        L (Real.smoothTransition (1 - ‖q.2‖ ^ 2) * z)) h10).trans (inv_mul_cancel_left₀ h5 z)⟩
    · filter_upwards [h3.continuous.continuousAt.eventually_ne h5] with q hq
      show _ = pairLine ((Real.smoothTransition (1 - ‖q.2‖ ^ 2) : ℂ)⁻¹ * (q.2 - c * q.1), 1)
      rw [← pairLine_smul hq, mul_one, mul_inv_cancel_left₀ hq, tubeLine]

omit hc

theorem exists_projectsOnto_pairLine {v : ℂ × ℂ} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ProjectsOnto (pairLine v) ![r * v.1, r * v.2] := by
  refine ⟨_, inv_pos.2 (Real.sqrt_pos.2 (lengthSq_pos hv)), ?_⟩
  have h1 := projectsOnto_pairLine hv
  simpa only [unitPair, Complex.real_smul] using h1

theorem pair_ne_zero (hc : |c| < 1) (q : Circle × ℂ) :
    (q.2 - c * q.1, (Real.smoothTransition (1 - ‖q.2‖ ^ 2) : ℂ)) ≠ 0 := fun h => by
  have h1 := Complex.ofReal_eq_zero.1 (congrArg Prod.snd h)
  rw [Real.smoothTransition.zero_iff_nonpos, sub_eq_zero.1 (congrArg Prod.fst h)] at h1
  nlinarith [norm_mul_circle_lt hc q.1, norm_nonneg (c * q.1 : ℂ)]

/-- The lines which are dual to a parallel of the core may be compared with those dual to the
core. -/
theorem tubeLine_mul_tubeLine_ne_zero (hc : c ^ 2 ≤ 1 / 3) (q : Circle × ℂ) :
    tubeLine c q * 1 * tubeLine 0 q ≠ 0 := by
  obtain ⟨r, hr, h1⟩ := exists_projectsOnto_pairLine (pair_ne_zero (c := 0) (by simp) q)
  obtain ⟨r', hr', h2⟩ := exists_projectsOnto_pairLine
    (pair_ne_zero ((sq_lt_one_iff_abs_lt_one c).1 (by linarith)) q)
  refine h1.mul_mul_ne_zero h2 ?_
  set S := Real.smoothTransition (1 - ‖q.2‖ ^ 2)
  have h3 : 0 < (conj (q.2 - c * q.1) * q.2 + S ^ 2).re := by
    have h4 : (c * conj (q.1 : ℂ) * q.2).re ≤ |c| * ‖q.2‖ := by
      refine (Complex.re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    have h5 : (conj (q.2 - c * q.1) * q.2 + S ^ 2).re =
        ‖q.2‖ ^ 2 - (c * conj (q.1 : ℂ) * q.2).re + S ^ 2 := by
      rw [map_sub, map_mul, Complex.conj_ofReal, sub_mul, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    have h6 := sq_abs c
    have h7 := abs_nonneg c
    rw [h5]
    obtain h8 | h8 := le_total (‖q.2‖ ^ 2) (1 / 2)
    · have h9 : 1 / 2 ≤ S := Skein.smoothTransition_half.ge.trans
        (Real.smoothTransition.monotone (by linarith))
      nlinarith [sq_nonneg (2 * ‖q.2‖ - |c|)]
    · have h9 : |c| < ‖q.2‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
      nlinarith [sq_nonneg S]
  have h4 : (r * r' * (conj (q.2 - c * q.1) * q.2 + S ^ 2) : ℂ) ≠ 0 := by
    refine mul_ne_zero (by simp [hr.ne', hr'.ne']) fun h4 => h3.ne' (by rw [h4, Complex.zero_re])
  refine Eq.trans_ne ?_ h4
  simp [Fin.sum_univ_two, Matrix.one_apply]
  ring

namespace Circuit

open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane

/-- The lines in the solid tori of the three fillings.  Only in the second one they depend on the
point. -/
def coreLine (c : ℝ) (k : Fin 3) : Circle × ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 1 then tubeLine c else fun _ => !![1, 0; 0, 0]

theorem coreLine_eq (hc : |c| < 1) (k : Fin 3) {q : Circle × ℂ} (hq : 1 ≤ ‖q.2‖) :
    coreLine c k q = !![1, 0; 0, 0] := by
  rw [coreLine]
  split_ifs
  exacts [tubeLine_eq hc hq, rfl]

/-- The lines in the solid tori are dual to a parallel of the core in the second one. -/
theorem isLineOf_coreLine (hc : |c| < 1) (k : Fin 3) : IsLineOf ((𝓡 1).prod 𝓘(ℝ, ℂ))
    {q : Circle × ℂ | k = 1 ∧ q.2 = c * q.1} (coreLine c k) := by
  rw [coreLine]
  split_ifs with hk
  · simpa only [hk, true_and] using isLineOf_tubeLine hc
  · refine ⟨⟨fun a b => contMDiff_const, fun _ => ⟨![1, 0], by simp, fun a b => ?_⟩⟩, fun q => ?_,
      fun q hq => absurd hq.1 hk⟩
    · fin_cases a <;> fin_cases b <;> simp
    · simp [hk]

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {τ : Circle × ℂ → Y}
  {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'}
  {Q : Y → Matrix (Fin 2) (Fin 2) ℂ} (hQ' : IsLineField (𝓡 3) Q)
include hQ'

/-- The lines which are dual to the parallel may be compared with those dual to the core. -/
theorem filledLine_mul_filledLine_ne_zero {n : ℕ} (h : IsFilling n τ ψ τ') (hc : c ^ 2 ≤ 1 / 3)
    (k : Fin 3) (y : Y') :
    filledLine ψ τ' Q (coreLine c k) y * 1 * filledLine ψ τ' Q (coreLine 0 k) y ≠ 0 := by
  by_cases hy : y ∈ range τ'
  · obtain ⟨q, rfl⟩ := hy
    rw [filledLine_tube h, filledLine_tube h, coreLine, coreLine]
    split_ifs
    · exact tubeLine_mul_tubeLine_ne_zero hc q
    · exact ProjectsOnto.mul_one_mul_ne_zero (s := ![1, 0]) ⟨by simp, fun a b => by
        fin_cases a <;> fin_cases b <;> simp⟩
  · rw [filledLine, filledLine, extend_apply' _ _ _ hy, extend_apply' _ _ _ hy]
    obtain ⟨s, hs⟩ := hQ'.exists_projectsOnto (ψ.symm y)
    exact hs.mul_one_mul_ne_zero

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] (hτ : IsTube τ) {k : Fin 3} (h : IsFilling k τ ψ τ')
  (hQ : ∀ q, Q (τ q) = !![1, 0; 0, 0])
include h hQ

/-- The first two coordinates carry the line to that on the filling, wherever there are levels.  The
points of the solid torus may be moved along the rays from the core. -/
theorem mul_mul_line_ne_zero {x : Circuit hτ} (hx : x ∈ range (outer hτ) ∪ height hτ ⁻¹' arc k)
    {y : Y'} (hy : (levelMap hτ ψ τ' k x).2 = y ∨
      ∃ (a : Circle) (w : ℂ), ∃ l > (0 : ℝ), τ' (a, w) = y ∧
        (levelMap hτ ψ τ' k x).2 = τ' (a, l * w)) :
    filledLine ψ τ' Q (coreLine 0 k) y * (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℂ) *
      line hτ Q x ≠ 0 := by
  suffices H : ∃ s s', ProjectsOnto (line hτ Q x) s ∧
      ProjectsOnto (filledLine ψ τ' Q (coreLine 0 k) y) s' ∧
        conj (s' 0) * s 0 + conj (s' 1) * s 1 ≠ 0 by
    obtain ⟨s, s', hs, hs', h1⟩ := H
    exact hs.mul_mul_ne_zero hs' (by simpa [Fin.sum_univ_two, Fin.sum_univ_three] using h1)
  obtain ⟨p, rfl⟩ | ⟨z, rfl, hz⟩ := exists_plane_or_notMem hτ x
  · obtain ⟨x, hx0, h1, h2⟩ := exists_unit (p : ProjectivePlane)
    obtain ⟨r, hr, h3⟩ := exists_projectsOnto_planeLine hx0 h2
    have h4 : share (k + 1) (p : ProjectivePlane) ≠ 0 ∧
        share (k + 2) (p : ProjectivePlane) ≠ 0 := by
      obtain ⟨z, hz⟩ | hx := hx
      · obtain ⟨h4, -⟩ := (plane_eq_outer_iff hτ).1 hz.symm
        exact ⟨share_ne_zero_of_tube_ne_zero h4 _, share_ne_zero_of_tube_ne_zero h4 _⟩
      · exact share_ne_zero_of_angle_mem p.2 hx
    have hN : 0 < ‖imbalance p‖ := norm_pos_iff.2 p.2
    obtain ⟨w, l, hl, rfl, hw⟩ : ∃ w : ℂ, ∃ l > (0 : ℝ),
        τ' ((tube k (p : ProjectivePlane)).1, w) = y ∧
          (tube k (p : ProjectivePlane)).2 = l * w := by
      rw [levelMap_plane] at hy
      obtain rfl | ⟨a, w, l, hl, rfl, hy⟩ := hy
      · exact ⟨(tube k (p : ProjectivePlane)).2, 1, one_pos, rfl, by
          rw [Complex.ofReal_one, one_mul]⟩
      · have h5 := h.right.injective hy
        exact ⟨w, l, hl, by rw [h5], congrArg Prod.snd h5⟩
    rw [line_plane, filledLine_tube h]
    rw [← h1] at h4 hN hw ⊢
    by_cases hk : k = 1
    · subst hk
      set f := fade (mk ⟨x, hx0⟩) with hf
      set f' := Real.smoothTransition (1 - ‖w‖ ^ 2) with hf'
      have h5 : x 0 ≠ 0 := fun h0 => h4.2 (by
        rw [show (1 + 2 : Fin 3) = 0 from rfl, share_mk hx0 h2, h0]; simp)
      have h6 (a : Circle) : tubeLine 0 (a, w) = pairLine (w, f') := by
        show pairLine (w - (0 : ℝ) * a, f') = _
        rw [Complex.ofReal_zero, zero_mul, sub_zero]
      obtain ⟨g, hg, h8⟩ : ∃ g : ℝ, 0 < g ∧ w = g * (x 1 * conj (x 0)) := by
        refine ⟨√(share (1 + 1) (mk ⟨x, hx0⟩)) / ‖imbalance (mk ⟨x, hx0⟩)‖ / l, div_pos (div_pos
          (Real.sqrt_pos.2 ((share_nonneg _ _).lt_of_ne' h4.1)) hN) hl, ?_⟩
        have h9 : (tube 1 (mk ⟨x, hx0⟩)).2 = (√(share (1 + 1) (mk ⟨x, hx0⟩)) /
          ‖imbalance (mk ⟨x, hx0⟩)‖ : ℝ) * (x 1 * conj (x 0)) := by rw [← pairing_mk hx0 h2]; rfl
        have h10 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
        rw [Complex.ofReal_div, div_mul_eq_mul_div, ← h9, hw, mul_div_cancel_left₀ _ h10]
      have h7 (h7 : x 1 = 0) : f = 1 ∧ f' = 1 :=
        ⟨fade_eq_one (k := 1) (by rw [share_mk hx0 h2, h7]; simp), by simp [hf', h8, h7]⟩
      obtain ⟨r', hr', h9⟩ := exists_projectsOnto_pairLine (v := (w, (f' : ℂ))) fun h9 => by
        have h10 : x 1 = 0 := by simpa [h8, hg.ne', h5] using congrArg Prod.fst h9
        simpa [(h7 h10).2] using congrArg Prod.snd h9
      refine ⟨_, _, h3, (h6 _ ▸ h9 :), fun h10 => ?_⟩
      have h11 : ((r * r' * ((g * ‖x 1‖ ^ 2 + f' * f) * ‖x 0‖ ^ 2) : ℝ) : ℂ) = 0 := by
        simp [factor, h8] at h10
        push_cast
        rw [← Complex.mul_conj', ← Complex.mul_conj']
        linear_combination conj (x 0) * h10
      have h12 : 0 < g * ‖x 1‖ ^ 2 + f' * f := by
        by_cases h12 : x 1 = 0
        · rw [(h7 h12).1, (h7 h12).2]
          positivity
        · have h13 := norm_pos_iff.2 h12
          have h14 : 0 ≤ f' * f :=
            mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
          positivity
      have h13 := norm_pos_iff.2 h5
      exact (by positivity : 0 < r * r' * ((g * ‖x 1‖ ^ 2 + f' * f) * ‖x 0‖ ^ 2)).ne'
        (Complex.ofReal_eq_zero.1 h11)
    · have h5 : x 1 ≠ 0 := fun h5 => by
        have h6 : share 1 (mk ⟨x, hx0⟩) = 0 := by rw [share_mk hx0 h2, h5]; simp
        fin_cases k
        exacts [h4.1 h6, hk rfl, h4.2 h6]
      refine ⟨_, ![1, 0], h3, ?_, ?_⟩
      · rw [coreLine, if_neg hk]
        exact ⟨by simp, fun a b => by fin_cases a <;> fin_cases b <;> simp⟩
      · simp [factor, hr.ne', h5]
  · obtain ⟨s, hs⟩ := hQ'.exists_projectsOnto (z.2 : Y)
    have h1 := ψ.left_inv (h.source_eq.ge z.2.2)
    have h2 : ψ z.2 ∉ range τ' := fun h2 => hz (h1 ▸ (h.symm_apply_mem_range hτ.injective
      (ψ.map_source (h.source_eq.ge z.2.2))).2 h2)
    rw [levelMap_outer hτ h] at hy
    obtain rfl | ⟨a, w, l, -, -, hy⟩ := hy
    · have h3 : filledLine ψ τ' Q (coreLine 0 k) (ψ z.2) = Q z.2 :=
        (filledLine_eq hτ.injective h hQ (fun q => coreLine_eq (by simp) k) fun q hq =>
          absurd ⟨q, hq⟩ h2).trans (congrArg Q h1)
      rw [line_outer hτ hQ fun q hq => absurd ⟨q, hq⟩ hz, h3]
      refine ⟨_, s, projectsOnto_widen hs, hs, ?_⟩
      have h3 := hs.sum_eq
      rw [Fin.sum_univ_two] at h3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_comm, mul_comm (conj (s 1)), h3]
      exact one_ne_zero
    · exact absurd ⟨_, hy.symm⟩ h2

end Circuit

end FurtherProofs.InstantonKnot
