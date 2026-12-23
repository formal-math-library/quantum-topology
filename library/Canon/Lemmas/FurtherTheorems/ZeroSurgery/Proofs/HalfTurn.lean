import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FamilyLevel
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FreeTurn
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.RelativeCompetitor

/-!
# Sheets turned by a function that is negative near the edge

A sheet `φ` of a piece is turned by a function `w` that is negative near the edge. Where `w` is not
negative, the turned sheet is compared with the sheet itself. The part of the turned sheet with `w`
between `k - 1` and `k` has a copy in the thin cuts along `φ`, the level `k` of the angle there. The
parts of `R₋` and `R₊` above that level are copies of the parts of the sheet with `w` at least `k`
and `k - 1`, so the inequality for relative competitors in the taut children of the cut compares the
three Euler characteristics. The sum over all `k` is the result.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_hasEulerChar_turn_nonneg_le`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- The distance from one to the point of the right half of the circle with a given imaginary part,
negative below the axis. -/
private def chord (y : ℝ) : ℝ := 2 * Real.sin (Real.arcsin y / 2)

private theorem chord_sq {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) :
    chord z.im ^ 2 = Complex.normSq (z - 1) := by
  have h1 : Real.cos (Real.arcsin z.im) = z.re := by
    rw [Real.cos_arcsin, ← Real.sqrt_sq hre]
    congr 1
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  have h2 := Real.cos_two_mul (Real.arcsin z.im / 2)
  have h3 := Real.sin_sq_add_cos_sq (Real.arcsin z.im / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, h1] at h2
  rw [normSq_sub_one hz, chord, h2]
  linarith

private theorem chord_zero : chord 0 = 0 := by simp [chord]

private theorem hasDerivAt_chord_zero : HasDerivAt chord 1 0 := by
  have h := Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  exact ((h.div_const 2).sin.const_mul 2).congr_deriv (by simp)

private theorem chord_pos {y : ℝ} (hy : 0 < y) : 0 < chord y :=
  mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos (Real.arcsin_pos.2 hy)) (by
    linarith [Real.arcsin_le_pi_div_two y, Real.pi_pos]))

private theorem chord_neg (y : ℝ) : chord (-y) = -chord y := by
  rw [chord, chord, Real.arcsin_neg, neg_div, Real.sin_neg, mul_neg]

private theorem chord_neg_of_neg {y : ℝ} (hy : y < 0) : chord y < 0 := by
  have := chord_pos (neg_pos.2 hy)
  rw [chord_neg] at this
  linarith

private theorem im_mem_Ioo {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) : z.im ∈ Ioo (-1 : ℝ) 1 := by
  have := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at this
  rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one]
  nlinarith

private theorem eq_one_of_im {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) (him : z.im = 0) : z = 1 := by
  refine Complex.ext ?_ him
  have := Complex.sq_norm z
  rw [hz, Complex.normSq_apply, him] at this
  rw [Complex.one_re]
  nlinarith

private theorem sheetTurn_eq_arcsin {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (hre : 0 < z.re) :
    sheetTurn z = Real.arcsin z.im / (2 * π) + if z.im < 0 then 1 else 0 := by
  rw [sheetTurn_eq_signedTurn hz h1 hre, signedTurn, Real.arcsin_eq_arctan (im_mem_Ioo hz hre)]
  congr 4
  have := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at this
  rw [← Real.sqrt_sq hre.le]
  congr 1
  linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {w : N → ℝ}

/-- Composed with a submersion a submersion stays one. -/
private theorem surjective_mfderiv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : N → E} {Ψ : E → F} {L : E →L[ℝ] F} {x : N}
    (hA : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) A x) (hΨ : HasFDerivAt Ψ L (A x)) (hL : Surjective L)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, E) A x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => Ψ (A y)) x) := by
  have e := (hΨ.hasMFDerivAt.comp x hA.hasMFDerivAt).mfderiv
  exact (congrArg (fun B : _ →L[ℝ] _ => Surjective B) e).mpr (hL.comp h)

/-- Where the angle is large on the edge of a cut the height is above the bound. -/
private theorem lt_height_of_edge {ρ : ℝ} (hneg : ∀ x, P.height x ≤ ρ → w x < 0) {k j : ℤ}
    (hk : 0 < k) (hj : j = 0 ∨ j = 1) {s : ℝ} (hs : 0 ≤ s) {x : N}
    (h1 : chord (φ x).im + (2 * j - 1) * (s / √(P.height x)) = 0)
    (h2 : 0 ≤ w x + Real.arcsin (φ x).im / (2 * π) + j - k) : ρ < P.height x := by
  refine lt_of_not_ge fun h => (hneg x h).not_ge ?_
  have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : |Real.arcsin (φ x).im / (2 * π)| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
    linarith [abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin (φ x).im, Real.arcsin_le_pi_div_two (φ x).im⟩]
  rcases hj with rfl | rfl <;> push_cast at h1 h2
  · linarith [(abs_le.1 h4).2]
  · have h6 : chord (φ x).im ≤ 0 := by
      linarith [div_nonneg hs (Real.sqrt_nonneg (P.height x))]
    have h8 : Real.arcsin (φ x).im / (2 * π) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (Real.arcsin_nonpos.2 (le_of_not_gt fun h => h6.not_gt (chord_pos h))) Real.two_pi_pos.le
    linarith

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- The copies of a part of the sheet on the edge of a thin cut: above the sheet for `j = 0` and
below it for `j = 1`. -/
private theorem eventually_edgeLevel (hφ : P.IsSheet φ) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w)
    (hc : ∀ x ∈ P.sheet φ, ∀ k : ℤ, w x = k →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, w y)) x))
    {ρ : ℝ} (hρ : 0 < ρ) (hneg : ∀ x, P.height x ≤ ρ → w x < 0) {k j : ℤ} (hk : 0 < k)
    (hj : j = 0 ∨ j = 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ x, 0 < P.height x → 0 < (φ x).re →
        chord (φ x).im + (2 * j - 1) * (s / √(P.height x)) = 0 →
        w x + Real.arcsin (φ x).im / (2 * π) + j - k = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ (s ^ 2) y,
          w y + Real.arcsin (φ y).im / (2 * π) + j - k)) x)) ∧
      Nonempty (↥{x | (0 < P.height x ∧ 0 < (φ x).re) ∧
          chord (φ x).im + (2 * j - 1) * (s / √(P.height x)) = 0 ∧
          0 ≤ w x + Real.arcsin (φ x).im / (2 * π) + j - k} ≃ₜ
        ↥(P.sheet φ ∩ {x | (k - j : ℝ) ≤ w x})) := by
  set D : Set N := {x | 0 < P.height x ∧ 0 < (φ x).re}
  have hn {x} (hx : x ∈ D) : ‖φ x‖ = 1 := hφ.norm_eq_one x hx.1.le
  have hD : IsOpen D := (isOpen_lt continuous_const P.continuous_height).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hasin {x} (hx : x ∈ D) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => Real.arcsin (φ x).im) x := by
    have h : ContDiffAt ℝ ∞ Real.arcsin (φ x).im := Real.contDiffAt_arcsin
      (im_mem_Ioo (hn hx) hx.2).1.ne' (im_mem_Ioo (hn hx) hx.2).2.ne
    exact ContMDiffAt.comp (g := Real.arcsin) (f := fun x => (φ x).im) x h.contMDiffAt (him x)
  have hch {x} (hx : x ∈ D) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => chord (φ x).im) x := by
    have h : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.sin (t / 2) := by fun_prop
    exact h.contMDiff.contMDiffAt.comp x (hasin hx)
  have hsq {x} (hx : x ∈ D) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (√(P.height x))⁻¹) x := by
    have h : ContDiffAt ℝ ∞ (fun t : ℝ => (√t)⁻¹) (P.height x) :=
      (Real.contDiffAt_sqrt hx.1.ne').inv (Real.sqrt_ne_zero'.2 hx.1)
    exact h.contMDiffAt.comp x (P.isCompactSide.contMDiff x)
  set G : N × ℝ → ℝ := fun q => chord (φ q.1).im + (2 * j - 1) * (q.2 / √(P.height q.1))
  set f : N × ℝ → ℝ := fun q => w q.1 + Real.arcsin (φ q.1).im / (2 * π) + j - k
  have hW : IsOpen (D ×ˢ (univ : Set ℝ)) := hD.prod isOpen_univ
  have hfst {g : N → ℝ} {q : N × ℝ} (h : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g q.1) :
      ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q => g q.1) q := h.comp q contMDiffAt_fst
  have hG : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G (D ×ˢ univ) := fun q hq =>
    ((hfst (hch hq.1)).add (contMDiffAt_const.mul
      (contMDiffAt_snd.mul (hfst (hsq hq.1))))).contMDiffWithinAt
  have hf : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (D ×ˢ univ) := fun q hq =>
    ((((hfst (hw q.1)).add ((hfst (hasin hq.1)).div_const (2 * π))).add contMDiffAt_const).sub
      contMDiffAt_const).contMDiffWithinAt
  set K : Set N := {x | ρ ≤ P.height x ∧ 1 / 2 ≤ (φ x).re}
  have hK : IsCompact K := P.isCompact_side.of_isClosed_subset
    ((isClosed_le continuous_const P.continuous_height).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)))
    fun x hx => hρ.le.trans hx.1
  have hKD : K ⊆ D := fun x hx => ⟨hρ.trans_le hx.1, by linarith [hx.2]⟩
  have hj2 : (2 * (j : ℝ) - 1) ^ 2 = 1 := by rcases hj with rfl | rfl <;> norm_num
  have hin : ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ x ∈ D, G (x, s) = 0 → 0 ≤ f (x, s) → x ∈ K := by
    filter_upwards [Ico_mem_nhdsGE (Real.sqrt_pos.2 hρ)] with s hs x hx h1 h2
    have h3 := lt_height_of_edge hneg hk hj hs.1 h1 h2
    refine ⟨h3.le, ?_⟩
    have h4 := chord_sq (hn hx) hx.2.le
    rw [eq_neg_of_add_eq_zero_left h1, neg_sq, mul_pow, hj2, one_mul, div_pow,
      Real.sq_sqrt hx.1.le, normSq_sub_one (hn hx)] at h4
    have h5 : s ^ 2 / P.height x ≤ 1 := (div_le_one hx.1).2
      (((Real.lt_sqrt hs.1).1 hs.2).le.trans h3.le)
    linarith
  have hG0 (x) : G (x, 0) = chord (φ x).im := by simp [G]
  have hone {x} (hx : x ∈ D) (h : G (x, 0) = 0) : φ x = 1 := by
    rw [hG0] at h
    exact eq_one_of_im (hn hx) hx.2 (le_antisymm (le_of_not_gt fun h' => (chord_pos h').ne' h)
      (le_of_not_gt fun h' => (chord_neg_of_neg h').ne h))
  have hreg : ∀ x ∈ D, G (x, 0) = 0 → 0 ≤ f (x, 0) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => G (y, 0)) x) := fun x hx h _ => by
    rw [show (fun y => G (y, 0)) = fun y => chord (φ y).im from funext hG0]
    have h1 := hone hx h
    have h2 : HasFDerivAt chord (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) (φ x).im := by
      rw [h1, Complex.one_im]
      exact hasDerivAt_chord_zero.hasFDerivAt
    exact surjective_mfderiv_comp ((him x).mdifferentiableAt (by simp)) h2
      (fun a => ⟨a, by simp⟩) (surjective_mfderiv_of_ne_zero (hφ.regular x hx.1.le h1))
  have htr (x) (hx : x ∈ D) (h : G (x, 0) = 0) (h' : f (x, 0) = 0) :
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G (y, 0), f (y, 0))) x) := by
    rw [show (fun y => (G (y, 0), f (y, 0))) = fun y => (chord (φ y).im, f (y, 0)) from
      funext fun y => Prod.ext (hG0 y) rfl]
    have h1 := hone hx h
    have h2 : w x = (k - j : ℤ) := by
      have h3 : w x + Real.arcsin (φ x).im / (2 * π) + j - k = 0 := h'
      rw [h1, Complex.one_im, Real.arcsin_zero, zero_div] at h3
      push_cast
      linarith
    have hΨ : HasFDerivAt (fun p : ℝ × ℝ => (chord p.1, p.2 + Real.arcsin p.1 / (2 * π) + j - k))
        (((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ +
          ((1 / √(1 - 0 ^ 2)) / (2 * π) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) ((φ x).im, w x) := by
      rw [h1, Complex.one_im]
      have h3 : HasFDerivAt (chord ∘ Prod.fst) ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
          ((0 : ℝ), w x) := hasDerivAt_chord_zero.comp_hasFDerivAt_of_eq _ hasFDerivAt_fst rfl
      have h4 : HasFDerivAt ((fun t => Real.arcsin t / (2 * π)) ∘ Prod.fst)
          ((1 / √(1 - 0 ^ 2) / (2 * π) : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((0 : ℝ), w x) :=
        ((Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)).div_const
          (2 * π)).comp_hasFDerivAt_of_eq _ hasFDerivAt_fst rfl
      exact h3.prodMk (((hasFDerivAt_snd.add h4).add_const _).sub_const _)
    refine surjective_mfderiv_comp (A := fun y => ((φ y).im, w y))
      (((him x).mdifferentiableAt (by simp)).prodMk_space ((hw x).mdifferentiableAt (by simp))) hΨ
      (fun p => ⟨(p.1, p.2 - (1 / √(1 - 0 ^ 2)) / (2 * π) * p.1), by simp⟩)
      (hc x ⟨hx.1.le, h1⟩ (k - j) h2)
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  filter_upwards [eventually_nonempty_homeomorph_level hD hG hf hK hKD hin hreg htr,
    self_mem_nhdsWithin] with s hs hs0
  refine ⟨fun x h1 h2 h3 h4 => ?_, hs.2.map fun e => e.trans (Homeomorph.setCongr ?_)⟩
  · have hx : x ∈ D := ⟨h1, h2⟩
    have h5 : 0 < s / √(P.height x) := div_pos hs0 (Real.sqrt_pos.2 h1)
    have h6 : (fun y => (P.cutHeight φ (s ^ 2) y, f (y, s))) =ᶠ[𝓝 x] fun y =>
        ((chord (φ y).im - (2 * j - 1) * (s / √(P.height y))) * P.height y * G (y, s),
          f (y, s)) := by
      filter_upwards [hD.mem_nhds hx] with y hy
      refine Prod.ext ?_ rfl
      have h7 : (s / √(P.height y)) ^ 2 * P.height y = s ^ 2 := by
        rw [div_pow, Real.sq_sqrt hy.1.le, div_mul_cancel₀ _ hy.1.ne']
      show Complex.normSq (φ y - 1) * P.height y - s ^ 2 =
        (chord (φ y).im - (2 * j - 1) * (s / √(P.height y))) * P.height y *
          (chord (φ y).im + (2 * j - 1) * (s / √(P.height y)))
      rw [← chord_sq (hn hy) hy.2.le, ← h7]
      linear_combination (s / √(P.height y)) ^ 2 * P.height y * hj2
    have hGs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => G (y, s)) x :=
      ((hch hx).add (contMDiffAt_const.mul (contMDiffAt_const.mul (hsq hx)))).mdifferentiableAt hd0
    have hfs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => f (y, s)) x :=
      ((((hw x).add ((hasin hx).div_const (2 * π))).add contMDiffAt_const).sub
        contMDiffAt_const).mdifferentiableAt hd0
    have hus : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
        (fun y => (chord (φ y).im - (2 * j - 1) * (s / √(P.height y))) * P.height y) x :=
      (((hch hx).sub (contMDiffAt_const.mul (contMDiffAt_const.mul (hsq hx)))).mul
        (P.isCompactSide.contMDiff x)).mdifferentiableAt hd0
    rw [h6.mfderiv_eq]
    refine surjective_mfderiv_swap_pair (hus.mul hGs) hfs (surjective_pair_mul hfs hus hGs ?_ h3
      (surjective_mfderiv_swap_pair hfs hGs (hs.1 x hx h3 h4)))
    refine mul_ne_zero (fun h => h5.ne' ?_) h1.ne'
    have h8 : (2 * (j : ℝ) - 1) * (s / √(P.height x)) = 0 := by linarith
    exact (mul_eq_zero.1 h8).resolve_left fun h => by simp [h] at hj2
  ext x
  refine ⟨fun ⟨hx, h1, h2⟩ => ?_, fun ⟨hx, h1⟩ => ?_⟩
  · have h3 := hone hx h1
    have h4 : 0 ≤ w x + Real.arcsin (φ x).im / (2 * π) + j - k := h2
    rw [h3, Complex.one_im, Real.arcsin_zero, zero_div] at h4
    exact ⟨⟨hx.1.le, h3⟩, show (k - j : ℝ) ≤ w x by linarith⟩
  · have h2 : (0 : ℝ) ≤ k - j := by
      have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rcases hj with rfl | rfl <;> push_cast <;> linarith
    have h3 : 0 < P.height x := hρ.trans (lt_of_not_ge fun h => (hneg x h).not_ge (h2.trans h1))
    refine ⟨⟨h3, by rw [hx.2, Complex.one_re]; exact one_pos⟩, ?_, ?_⟩
    · rw [hG0, hx.2, Complex.one_im, chord_zero]
    · show 0 ≤ w x + Real.arcsin (φ x).im / (2 * π) + j - k
      rw [hx.2, Complex.one_im, Real.arcsin_zero, zero_div]
      linarith [show (k - j : ℝ) ≤ w x from h1]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Where a sheet is crossed by a turn of it, the differential of the turned map is that of the map
and a multiple of that of the turning function. -/
private theorem mvfderiv_im_turn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w) {x : N} (hx : φ x = 1) (hx' : Sutured.turn φ w x = 1)
    (v : TangentSpace (𝓡 3) x) : mvfderiv (𝓡 3) (fun y => (Sutured.turn φ w y).im) x v =
      mvfderiv (𝓡 3) (fun y => (φ y).im) x v + 2 * π * mvfderiv (𝓡 3) w x v := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hθ : mvfderiv (𝓡 3) (fun y => 2 * π * w y) x v = 2 * π * mvfderiv (𝓡 3) w x v := by
    rw [mvfderiv_fun_mul (f := fun _ : N => 2 * π) mdifferentiableAt_const
      ((hw x).mdifferentiableAt hd0), mvfderiv_const]
    simp
  refine (mfderiv_im_mul_exp hφ (contMDiff_const.mul hw) (θ := fun y => 2 * π * w y)
    (by simp [hx]) hx' v).trans ?_
  rw [← hθ, mvfderiv_im_eq ((hφ x).mdifferentiableAt hd0), hx]
  simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero]
  rfl

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Where the turning function is a whole number it is transversal to the turned sheet. -/
private theorem surjective_mfderiv_turn (hφ : P.IsSheet φ) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w)
    (ht : P.IsSheet (Sutured.turn φ w))
    (hc : ∀ x ∈ P.sheet φ, ∀ k : ℤ, w x = k →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, w y)) x))
    {x : N} (hx : x ∈ P.sheet (Sutured.turn φ w)) {n : ℤ} (hn : w x = n) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((Sutured.turn φ w y).im, w y)) x) := by
  have hx' : Sutured.turn φ w x = 1 := hx.2
  have h3 : φ x = 1 := by
    rwa [Sutured.turn, hn, (exp_two_pi_eq_iff (t := 0)).2 ⟨n, by simp⟩, mul_zero, Circle.exp_zero,
      Circle.coe_one, mul_one] at hx'
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hwd := (hw x).mdifferentiableAt hd0
  have him {χ : N → ℂ} (h : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (χ y).im) x :=
    (Complex.imCLM.contDiff.contMDiff.comp h x).mdifferentiableAt hd0
  refine (surjective_mfderiv_pair_iff (him ht.contMDiff) hwd).2 fun a b => ?_
  obtain ⟨v, hv, hv'⟩ := (surjective_mfderiv_pair_iff (him hφ.contMDiff) hwd).1
    (hc x ⟨hx.1, h3⟩ n hn) (a - 2 * π * b) b
  refine ⟨v, (mvfderiv_im_turn hφ.contMDiff hw h3 hx' v).trans ?_, hv'⟩
  rw [hv', show mvfderiv (𝓡 3) (fun y => (φ y).im) x v = _ from hv]
  ring

/-- The part of a turned sheet in a thin cut is a copy of a part of the turned sheet. -/
private theorem eventually_turnLevel (hφ : P.IsSheet φ) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w)
    (ht : P.IsSheet (Sutured.turn φ w))
    (hc : ∀ x ∈ P.sheet φ, ∀ k : ℤ, w x = k →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, w y)) x))
    {ρ : ℝ} (hρ : 0 < ρ) (hneg : ∀ x, P.height x ≤ ρ → w x < 0) {k : ℤ} (hk : 0 < k) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Nonempty
      (↥{x | (0 < P.height x ∧ (k - 2 < w x ∧ w x < k + 1) ∧ 0 < (Sutured.turn φ w x).re) ∧
          (Sutured.turn φ w x).im = 0 ∧
          0 ≤ 2 * Real.sin (π * (w x - (k - 1))) - s / √(P.height x)} ≃ₜ
        ↥(P.sheet (Sutured.turn φ w) ∩ {x | k - 1 ≤ w x ∧ w x ≤ k})) := by
  set ψ := Sutured.turn φ w with hψ
  set D : Set N := {x | 0 < P.height x ∧ (k - 2 < w x ∧ w x < k + 1) ∧ 0 < (ψ x).re}
  have hre : Continuous fun x => (ψ x).re := Complex.continuous_re.comp ht.contMDiff.continuous
  have hwc := hw.continuous
  have hD : IsOpen D := (isOpen_lt continuous_const P.continuous_height).inter
    (((isOpen_lt continuous_const hwc).inter (isOpen_lt hwc continuous_const)).inter
      (isOpen_lt continuous_const hre))
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (ψ x).im :=
    Complex.imCLM.contDiff.contMDiff.comp ht.contMDiff
  have hsq {x} (hx : x ∈ D) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (√(P.height x))⁻¹) x := by
    have h : ContDiffAt ℝ ∞ (fun t : ℝ => (√t)⁻¹) (P.height x) :=
      (Real.contDiffAt_sqrt hx.1.ne').inv (Real.sqrt_ne_zero'.2 hx.1)
    exact h.contMDiffAt.comp x (P.isCompactSide.contMDiff x)
  have hsin : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => 2 * Real.sin (π * (w x - (k - 1))) := by
    have h : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.sin (π * (t - (k - 1))) := by fun_prop
    exact h.contMDiff.comp hw
  set G : N × ℝ → ℝ := fun q => (ψ q.1).im
  set f : N × ℝ → ℝ := fun q => 2 * Real.sin (π * (w q.1 - (k - 1))) - q.2 / √(P.height q.1)
  have hfst {g : N → ℝ} {q : N × ℝ} (h : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g q.1) :
      ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q => g q.1) q := h.comp q contMDiffAt_fst
  have hG : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G (D ×ˢ univ) := fun q hq =>
    (hfst (him q.1)).contMDiffWithinAt
  have hf : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (D ×ˢ univ) := fun q hq =>
    ((hfst (hsin q.1)).sub (contMDiffAt_snd.mul (hfst (hsq hq.1)))).contMDiffWithinAt
  set K : Set N := {x | ρ ≤ P.height x ∧ (k - 1 ≤ w x ∧ w x ≤ k) ∧ 1 ≤ (ψ x).re}
  have hK : IsCompact K := P.isCompact_side.of_isClosed_subset
    ((isClosed_le continuous_const P.continuous_height).inter
      (((isClosed_le continuous_const hwc).inter (isClosed_le hwc continuous_const)).inter
        (isClosed_le continuous_const hre)))
    fun x hx => hρ.le.trans hx.1
  have hKD : K ⊆ D := fun x hx => ⟨hρ.trans_le hx.1,
    ⟨by linarith [hx.2.1.1], by linarith [hx.2.1.2]⟩, one_pos.trans_le hx.2.2⟩
  have hone {x} (hx : x ∈ D) (h : (ψ x).im = 0) : ψ x = 1 :=
    eq_one_of_im (ht.norm_eq_one x hx.1.le) hx.2.2 h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hwin {x} (hx : x ∈ D) (h : 0 ≤ Real.sin (π * (w x - (k - 1)))) : k - 1 ≤ w x ∧ w x ≤ k := by
    refine ⟨le_of_not_gt fun h' => h.not_gt ?_, le_of_not_gt fun h' => h.not_gt ?_⟩
    · exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, hx.2.1.1])
    · rw [show π * (w x - (k - 1)) = π * (w x - k) + π by ring, Real.sin_add_pi]
      exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, hx.2.1.2]))
  have hin : ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ x ∈ D, G (x, s) = 0 → 0 ≤ f (x, s) → x ∈ K := by
    filter_upwards [self_mem_nhdsWithin] with s hs x hx h1 h2
    have h3 := hwin hx (by
      have : s / √(P.height x) ≤ 2 * Real.sin (π * (w x - (k - 1))) := sub_nonneg.1 h2
      linarith [div_nonneg (mem_Ici.1 hs) (Real.sqrt_nonneg (P.height x))])
    exact ⟨le_of_not_ge fun h => (hneg x h).not_ge (by linarith), h3, by rw [hone hx h1]; simp⟩
  have hf0 (x) : f (x, 0) = 2 * Real.sin (π * (w x - (k - 1))) := by simp [f]
  have hreg : ∀ x ∈ D, G (x, 0) = 0 → 0 ≤ f (x, 0) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => G (y, 0)) x) := fun x hx h _ =>
    surjective_mfderiv_of_ne_zero (ht.regular x hx.1.le (hone hx h))
  have htr (x) (hx : x ∈ D) (h : G (x, 0) = 0) (h' : f (x, 0) = 0) :
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G (y, 0), f (y, 0))) x) := by
    rw [hf0] at h'
    have h1 : Real.sin (π * (w x - (k - 1))) = 0 := by linarith
    have h2 := hwin hx h1.ge
    obtain ⟨n, hn⟩ : ∃ n : ℤ, w x = n := by
      by_contra! h3
      refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.2 (lt_of_le_of_ne h2.1
        fun e => h3 (k - 1) (by rw [← e]; push_cast; rfl)))) ?_).ne' h1
      have := lt_of_le_of_ne h2.2 (h3 k)
      nlinarith [Real.pi_pos]
    have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have h5 : HasDerivAt (fun t : ℝ => 2 * Real.sin (π * (t - (k - 1))))
        (2 * (Real.cos (π * (w x - (k - 1))) * (π * 1))) (w x) :=
      ((((hasDerivAt_id (w x)).sub_const _).const_mul π).sin).const_mul 2
    have h6 : 2 * (Real.cos (π * (w x - (k - 1))) * (π * 1)) ≠ 0 := by
      refine mul_ne_zero two_ne_zero (mul_ne_zero (fun h => ?_) (by simp [Real.pi_ne_zero]))
      have := Real.sin_sq_add_cos_sq (π * (w x - (k - 1)))
      rw [h1, h] at this
      norm_num at this
    rw [show (fun y => (G (y, 0), f (y, 0))) = fun y => ((ψ y).im,
      2 * Real.sin (π * (w y - (k - 1)))) from funext fun y => Prod.ext rfl (hf0 y)]
    exact surjective_mfderiv_pair_comp ((him x).mdifferentiableAt hd0)
      ((hw x).mdifferentiableAt hd0)
      (surjective_mfderiv_turn hφ hw ht hc ⟨hx.1.le, hone hx h⟩ hn) h5 h6
  filter_upwards [eventually_nonempty_homeomorph_level hD hG hf hK hKD hin hreg htr] with s hs
  refine hs.2.map fun e => e.trans (Homeomorph.setCongr ?_)
  ext x
  refine ⟨fun ⟨hx, h1, h2⟩ => ?_, fun ⟨hx, h1⟩ => ?_⟩
  · rw [hf0] at h2
    exact ⟨⟨hx.1.le, hone hx h1⟩, hwin hx (by linarith)⟩
  · have h2 : 0 < P.height x :=
      hρ.trans (lt_of_not_ge fun h => (hneg x h).not_ge (by linarith [h1.1]))
    refine ⟨⟨h2, ⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩, ?_, ?_⟩
    · rw [show ψ x = 1 from hx.2, Complex.one_re]
      exact one_pos
    · exact (congrArg Complex.im (hx.2 : ψ x = 1)).trans Complex.one_im
    · rw [hf0]
      exact mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (by linarith [h1.1])) (by nlinarith [Real.pi_pos, h1.2]))

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- Off the sheet the distance from one is that of the turn. -/
private theorem normSq_eq_sin_sq {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    Complex.normSq (z - 1) = (2 * Real.sin (π * sheetTurn z)) ^ 2 := by
  have h2 : z.re = Real.cos (2 * (π * sheetTurn z)) := by
    conv_lhs => rw [← exp_sheetTurn hz h1]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, mul_assoc]
  have h3 := Real.sin_sq_add_cos_sq (π * sheetTurn z)
  rw [normSq_sub_one hz, h2, Real.cos_two_mul]
  linarith

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The part of the turned sheet in a cut, in terms of the turned map. -/
private theorem setOf_cut_eq (hφ : P.IsSheet φ) {k : ℤ} {s : ℝ} (hs : 0 < s) :
    {x | 0 ≤ P.cutHeight φ (s ^ 2) x ∧ sideAngle φ w x = k} =
      {x | (0 < P.height x ∧ (k - 2 < w x ∧ w x < k + 1) ∧ 0 < (Sutured.turn φ w x).re) ∧
          (Sutured.turn φ w x).im = 0 ∧
          0 ≤ 2 * Real.sin (π * (w x - (k - 1))) - s / √(P.height x)} := by
  ext x
  have hdiv (hh : 0 < P.height x) : (s / √(P.height x)) ^ 2 = s ^ 2 / P.height x := by
    rw [div_pow, Real.sq_sqrt hh.le]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ?_⟩
  · have h3 : s ^ 2 ≤ Piece.cutGauge φ x * P.height x := sub_nonneg.1 h1
    have hh : 0 < P.height x := pos_of_mul_pos_right ((sq_pos_of_pos hs).trans_le h3)
      (Complex.normSq_nonneg _)
    have hn := hφ.norm_eq_one x hh.le
    have hne : φ x ≠ 1 := fun h => by
      rw [Piece.cutGauge, h, sub_self, map_zero, zero_mul] at h3
      exact (sq_pos_of_pos hs).not_ge h3
    have h4 := sheetTurn_mem_Ioo (φ x)
    have h5 : sheetTurn (φ x) + w x = k := h2
    have h6 : Sutured.turn φ w x = 1 := by
      rw [Sutured.turn]
      conv_lhs => enter [1]; rw [← exp_sheetTurn hn hne]
      rw [← Circle.coe_mul, ← Circle.exp_add, ← mul_add, h5,
        (exp_two_pi_eq_iff (t := 0)).2 ⟨k, by simp⟩, mul_zero, Circle.exp_zero, Circle.coe_one]
    refine ⟨⟨hh, ⟨by linarith [h4.2], by linarith [h4.1]⟩, by simp [h6]⟩, by simp [h6],
      sub_nonneg.2 ?_⟩
    rw [show π * (w x - (k - 1)) = π - π * sheetTurn (φ x) by rw [← h5]; ring, Real.sin_pi_sub]
    refine le_of_sq_le_sq ?_ (mul_nonneg two_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le h4.1.le) (by nlinarith [Real.pi_pos, h4.2])))
    rw [← normSq_eq_sin_sq hn hne, hdiv hh]
    exact (div_le_iff₀ hh).2 h3
  · have hn := hφ.norm_eq_one x h1.le
    have hsh := div_pos hs (Real.sqrt_pos.2 h1)
    have h6 : 0 < Real.sin (π * (w x - (k - 1))) := by linarith
    have h7 : 0 < w x - (k - 1) := lt_of_not_ge fun h => h6.not_ge <|
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h)
        (by nlinarith [Real.pi_pos, h2.1])
    have h8 : w x < k := lt_of_not_ge fun h => h6.not_ge <| by
      rw [show π * (w x - (k - 1)) = π * (w x - k) + π by ring, Real.sin_add_pi]
      exact neg_nonpos_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, h2.2]))
    have h9 : Sutured.turn φ w x = 1 :=
      eq_one_of_im (by rw [Sutured.turn, norm_mul, hn, Circle.norm_coe, one_mul]) h3 h4
    have hφx : φ x = (Circle.exp (2 * π * (k - w x)) : ℂ) := by
      have h : (Circle.exp (2 * π * w x) : ℂ) ≠ 0 := Circle.coe_ne_zero _
      refine mul_right_cancel₀ h (h9.trans ?_)
      rw [← Circle.coe_mul, ← Circle.exp_add, ← mul_add, sub_add_cancel,
        (exp_two_pi_eq_iff (t := 0)).2 ⟨k, by simp⟩, mul_zero, Circle.exp_zero, Circle.coe_one]
    have hne : φ x ≠ 1 := fun h => by
      obtain ⟨n, hn⟩ := (exp_two_pi_eq_iff (s := k - w x) (t := 0)).1 (Subtype.ext (by
        rw [← hφx, h, mul_zero, Circle.exp_zero, Circle.coe_one]))
      have h10 : (0 : ℝ) < n := by linarith
      have h11 : (n : ℝ) < 1 := by linarith
      norm_cast at h10 h11
      omega
    have h10 : sheetTurn (φ x) + w x = k := by
      obtain ⟨n, hn'⟩ := (exp_two_pi_eq_iff (s := sheetTurn (φ x)) (t := k - w x)).1
        (Subtype.ext (by rw [← hφx, exp_sheetTurn hn hne]))
      have h11 := sheetTurn_mem_Ioo (φ x)
      have h12 : (-1 : ℝ) < n := by linarith [h11.1]
      have h13 : (n : ℝ) < 1 := by linarith [h11.2]
      norm_cast at h12 h13
      obtain rfl : n = 0 := by omega
      push_cast at hn'
      linarith
    refine ⟨sub_nonneg.2 ?_, h10⟩
    rw [Piece.cutGauge, normSq_eq_sin_sq hn hne, ← div_le_iff₀ h1, ← hdiv h1,
      show π * sheetTurn (φ x) = π - π * (w x - (k - 1)) by rw [← h10]; ring, Real.sin_pi_sub]
    exact pow_le_pow_left₀ hsh.le (sub_nonneg.1 h5) 2

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- On the edge of a thin cut, away from the edge of the piece, the suture function has the sign of
the side below the sheet. -/
private theorem eventually_cutSign (hφ : P.IsSheet φ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x, P.cutHeight φ (s ^ 2) x = 0 → ρ < P.height x →
      ‖φ x‖ = 1 ∧ φ x ≠ 1 ∧ 0 < (φ x).re ∧ Piece.cutGauge φ x * P.height x = s ^ 2 ∧
        ((φ x).im < 0 ∧ 0 < P.cutSign φ x ∨ 0 < (φ x).im ∧ P.cutSign φ x < 0) := by
  obtain ⟨M, hM⟩ := P.isCompact_side.exists_bound_of_continuousOn P.continuous_sign.continuousOn
  have hM0 : 0 < |M| + 1 := by positivity
  have ht : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_pow 2).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const hρ,
    ht.eventually_lt_const (show 0 < ρ ^ 3 / (2 * (|M| + 1) ^ 2) by positivity)]
    with s hs h1 h2 x hx hh
  have hs0 : 0 < s := hs
  have hh0 := hρ.trans hh
  have hn := hφ.norm_eq_one x hh0.le
  have hq : Piece.cutGauge φ x * P.height x = s ^ 2 := sub_eq_zero.1 hx
  have hq0 : 0 < Piece.cutGauge φ x := pos_of_mul_pos_left (hq ▸ sq_pos_of_pos hs0) hh0.le
  have hq1 : Piece.cutGauge φ x < 1 := by
    by_contra! h
    nlinarith
  have hre : Piece.cutGauge φ x = 2 - 2 * (φ x).re := normSq_sub_one hn
  have him : (φ x).im ^ 2 = 1 - (φ x).re ^ 2 := by
    have := Complex.sq_norm (φ x)
    rw [hn, Complex.normSq_apply] at this
    linarith
  have hsign := hM x hh0.le
  rw [Real.norm_eq_abs] at hsign
  have hb : (Piece.cutGauge φ x * P.sign x) ^ 2 < (P.height x * (φ x).im) ^ 2 := by
    set q := Piece.cutGauge φ x
    set A := (|M| + 1) ^ 2
    have hA : 0 < A := by positivity
    have e1 : P.sign x ^ 2 ≤ A :=
      sq_le_sq' (by linarith [neg_abs_le (P.sign x), le_abs_self M])
        (by linarith [le_abs_self (P.sign x), le_abs_self M])
    have e2 : s ^ 2 * (2 * A) < ρ ^ 3 := (lt_div_iff₀ (by positivity)).1 h2
    have e3 : q * (2 * A) < ρ ^ 2 := by
      have h3 : q * ρ ≤ s ^ 2 := hq ▸ mul_le_mul_of_nonneg_left hh.le hq0.le
      refine lt_of_mul_lt_mul_right (a := ρ) ?_ hρ.le
      nlinarith
    have e4 : ρ ^ 2 < P.height x ^ 2 := pow_lt_pow_left₀ hh hρ.le two_ne_zero
    have e5 : (φ x).im ^ 2 = q - q ^ 2 / 4 := by
      rw [him, show (φ x).re = 1 - q / 2 by linarith]
      ring
    rw [mul_pow, mul_pow, e5]
    have e6 : q ^ 2 * P.sign x ^ 2 ≤ q ^ 2 * A := mul_le_mul_of_nonneg_left e1 (sq_nonneg q)
    have e7 : q ^ 2 * A < P.height x ^ 2 * (q / 2) := by nlinarith
    have e8 : P.height x ^ 2 * (q / 2) ≤ P.height x ^ 2 * (q - q ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    linarith
  refine ⟨hn, fun h => hq0.ne' (by rw [Piece.cutGauge, h, sub_self, map_zero]), by linarith, hq, ?_⟩
  have h3 := sq_lt_sq.1 hb
  rcases lt_trichotomy (φ x).im 0 with h | h | h
  · refine .inl ⟨h, ?_⟩
    rw [abs_of_neg (mul_neg_of_pos_of_neg hh0 h)] at h3
    exact sub_pos.2 (by linarith [neg_abs_le (Piece.cutGauge φ x * P.sign x)])
  · rw [h, mul_zero, abs_zero] at h3
    exact absurd (abs_nonneg _) h3.not_ge
  · refine .inr ⟨h, ?_⟩
    rw [abs_of_pos (mul_pos hh0 h)] at h3
    exact sub_neg.2 (by linarith [le_abs_self (Piece.cutGauge φ x * P.sign x)])

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The part of large angle of one side of the edge of a thin cut, in terms of the map near the
sheet. -/
private theorem eventually_setOf_edge_eq (hφ : P.IsSheet φ) {ρ : ℝ} (hρ : 0 < ρ)
    (hneg : ∀ x, P.height x ≤ ρ → w x < 0) {k j : ℤ} (hk : 0 < k) (hj : j = 0 ∨ j = 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      {x | P.cutHeight φ (s ^ 2) x = 0 ∧ 0 ≤ (2 * j - 1) * P.cutSign φ x ∧ k ≤ sideAngle φ w x} =
        {x | (0 < P.height x ∧ 0 < (φ x).re) ∧
          chord (φ x).im + (2 * j - 1) * (s / √(P.height x)) = 0 ∧
          0 ≤ w x + Real.arcsin (φ x).im / (2 * π) + j - k} := by
  filter_upwards [eventually_cutSign hφ hρ, self_mem_nhdsWithin] with s hs hs0
  replace hs0 : 0 < s := hs0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  ext x
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨⟨h1, h2⟩, h3, h4⟩ => ?_⟩
  · have h4 : ρ < P.height x := lt_of_not_ge fun h => by
      have h5 : (k : ℝ) ≤ sheetTurn (φ x) + w x := h3
      linarith [hneg x h, (sheetTurn_mem_Ioo (φ x)).2]
    obtain ⟨hn, hne, hre, hq, h5⟩ := hs x h1 h4
    have hh := hρ.trans h4
    have h6 : chord (φ x).im ^ 2 = (s / √(P.height x)) ^ 2 := by
      rw [chord_sq hn hre.le, div_pow, Real.sq_sqrt hh.le, eq_div_iff hh.ne']
      exact hq
    have h7 : (k : ℝ) ≤ sheetTurn (φ x) + w x := h3
    rw [sheetTurn_eq_arcsin hn hne hre] at h7
    have h8 := div_pos hs0 (Real.sqrt_pos.2 hh)
    refine ⟨⟨hh, hre⟩, ?_⟩
    rcases hj with rfl | rfl <;> rcases h5 with ⟨h5, h9⟩ | ⟨h5, h9⟩ <;> push_cast at h2 ⊢
    · linarith
    · rw [if_neg h5.not_gt] at h7
      exact ⟨by linarith [(sq_eq_sq₀ (chord_pos h5).le h8.le).1 h6], by linarith⟩
    · rw [if_pos h5] at h7
      have h10 := chord_neg_of_neg h5
      rw [← neg_sq (chord _)] at h6
      exact ⟨by linarith [(sq_eq_sq₀ (neg_pos.2 h10).le h8.le).1 h6], by linarith⟩
    · linarith
  · have h5 := lt_height_of_edge hneg hk hj hs0.le h3 h4
    have hn := hφ.norm_eq_one x h1.le
    have hj2 : (2 * (j : ℝ) - 1) ^ 2 = 1 := by rcases hj with rfl | rfl <;> norm_num
    have h6 : P.cutHeight φ (s ^ 2) x = 0 := by
      rw [Piece.cutHeight, Piece.cutGauge, ← chord_sq hn h2.le, eq_neg_of_add_eq_zero_left h3,
        neg_sq, mul_pow, hj2, one_mul, div_pow, Real.sq_sqrt h1.le, div_mul_cancel₀ _ h1.ne',
        sub_self]
    obtain ⟨-, hne, -, -, h7⟩ := hs x h6 h5
    have h8 := div_pos hs0 (Real.sqrt_pos.2 h1)
    refine ⟨h6, ?_⟩
    show _ ∧ (k : ℝ) ≤ sheetTurn (φ x) + w x
    rw [sheetTurn_eq_arcsin hn hne h2]
    rcases hj with rfl | rfl <;> rcases h7 with ⟨h7, h9⟩ | ⟨h7, h9⟩ <;> push_cast at h3 h4 ⊢
    · linarith [chord_neg_of_neg h7]
    · rw [if_neg h7.not_gt]
      exact ⟨by linarith, by linarith⟩
    · rw [if_pos h7]
      exact ⟨by linarith, by linarith⟩
    · linarith [chord_pos h7]

/-- A part of a level in a set without spheres that is open in it off the edge of the side has no
spheres. -/
private theorem sphereFree_of_isLevelPart [SigmaCompactSpace N] (hN : IsOrientableManifold 3 N)
    {L O T : Set N} {h F : N → ℝ} (hL : IsLevelPart L O h F) (hLT : L ⊆ T) (hT : SphereFree T)
    (hin : ∀ x ∈ L, h x ≠ 0 → ∃ U, IsOpen U ∧ x ∈ U ∧ T ∩ U ⊆ L) : SphereFree L := by
  refine fun x hx => ⟨fun e => ?_⟩
  have hoff : ∀ y ∈ connectedComponentIn L x, h y ≠ 0 := fun y hy h0 => by
    obtain ⟨a, ha, -, h1, -⟩ := exists_hasEulerChar_component_levelPart hN hL.isCompactSide
      hL.contMDiff hL.isOpen hL.eq hL.isCompact hL.regular hL.transverse ⟨x, hx⟩
    obtain ⟨ψ⟩ := nonempty_homeomorph_connectedComponent (⟨x, hx⟩ : L)
    rw [connectedComponentIn_eq_image hx] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have := (ha.unique ((hasEulerChar_spaceSphere.of_homeomorph e.symm).of_homeomorph ψ.symm)) ▸
      h1 ⟨z, hz, h0⟩
    norm_num at this
  obtain ⟨hK, U, hU, hKU⟩ := hL.exists_isOpen_component hx
  have hsub := connectedComponentIn_subset L x
  have hxK := mem_connectedComponentIn hx
  choose! V hV hxV hVL using hin
  have hO : IsOpen (U ∩ ⋃ y ∈ connectedComponentIn L x, V y) :=
    hU.inter (isOpen_biUnion fun y hy => hV y (hsub hy) (hoff y hy))
  have hTO : T ∩ (U ∩ ⋃ y ∈ connectedComponentIn L x, V y) ⊆ connectedComponentIn L x :=
    fun y ⟨h1, h2, h3⟩ => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 h3
      exact hKU.ge ⟨hVL z (hsub hz) (hoff z hz) ⟨h1, hyz⟩, h2⟩
  have hKO : connectedComponentIn L x ⊆ U ∩ ⋃ y ∈ connectedComponentIn L x, V y := fun y hy =>
    ⟨(hKU.le hy).2, mem_biUnion hy (hxV y (hsub hy) (hoff y hy))⟩
  have hTx := connectedComponentIn_subset T x
  have heq : connectedComponentIn T x = connectedComponentIn L x := by
    refine Subset.antisymm (fun y hy => ?_)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxK (hsub.trans hLT))
    have hd : connectedComponentIn T x ∩ ((U ∩ ⋃ y ∈ connectedComponentIn L x, V y) ∩
        (connectedComponentIn L x)ᶜ) = ∅ :=
      eq_empty_of_forall_notMem fun z ⟨h1, h2, h3⟩ => h3 (hTO ⟨hTx h1, h2⟩)
    rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn _ _ hO
      hK.isOpen_compl (fun z hz => or_iff_not_imp_right.2 fun h => hKO (not_not.1 h)) hd with h | h
    · exact hTO ⟨hTx hy, h hy⟩
    · exact absurd hxK (h (mem_connectedComponentIn (hLT hx)))
  exact (hT x (hLT hx)).false ((Homeomorph.setCongr heq).trans e)

/-- The count in one child of a cut: the part of the turned sheet there is a competitor. -/
private theorem exists_childCount [SigmaCompactSpace N] (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w) (ht : P.IsSheet (Sutured.turn φ w))
    (hfree : SphereFree (P.sheet (Sutured.turn φ w))) {k : ℤ} {δ : ℝ} (hδ : 0 < δ) {C : Piece N}
    (hC : P.IsChildOfWidth φ δ C) (htaut : C.IsTaut)
    (hs : ∀ x, P.cutHeight φ δ x = 0 → P.cutSign φ x = 0 → sideAngle φ w x < k)
    (htr : ∀ x, P.cutHeight φ δ x = 0 → sideAngle φ w x = k → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.cutHeight φ δ y, sideAngle φ w y - k)) x))
    (hdisc : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
      ¬ MapsTo D (sphere 0 1) (C.rMinus ∩ {x | sideAngle φ w x = k}) ∧
      (MapsTo D (sphere 0 1) (C.rPlus ∩ {x | sideAngle φ w x = k}) →
        (connectedComponentIn (C.edge ∩ {x | sideAngle φ w x ≤ k}) (D 1) ∩ C.sutures).Nonempty)) :
    ∃ t b c, HasEulerChar ↥(C.side ∩ {x | sideAngle φ w x = k}) t ∧
      HasEulerChar ↥(C.rMinus ∩ {x | k ≤ sideAngle φ w x}) b ∧
      HasEulerChar ↥(C.rPlus ∩ {x | k ≤ sideAngle φ w x}) c ∧ t + b ≤ c := by
  obtain ⟨H, hH⟩ := P.isCompact_side.exists_bound_of_continuousOn P.continuous_height.continuousOn
  set δ' := δ / (|H| + 1)
  have hδ' : 0 < δ' := by positivity
  set F : N → ℝ := fun x => farTurn (δ' / 2) (φ x) + w x - k
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F :=
    (((contDiff_farTurn _).contMDiff.comp hφ.contMDiff).add hw).sub contMDiff_const
  have hside (x) (hx : x ∈ C.side) : 0 < P.height x ∧ δ' ≤ Complex.normSq (φ x - 1) := by
    have h1 : δ ≤ Piece.cutGauge φ x * P.height x := sub_nonneg.1 (hC.cutHeight_nonneg hx)
    have h2 : 0 < P.height x := (hC.side_subset hx).1
    refine ⟨h2, (div_le_iff₀ (by positivity)).2 (h1.trans (mul_le_mul_of_nonneg_left ?_
      (Complex.normSq_nonneg _)))⟩
    have := hH x (show 0 ≤ P.height x from h2.le)
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (P.height x), le_abs_self H]
  have hnear (x) (hx : x ∈ C.side) :
      ∀ᶠ y in 𝓝 x, ‖φ y‖ = 1 ∧ φ y ≠ 1 ∧ F y = sideAngle φ w y - k := by
    obtain ⟨h1, h2⟩ := hside x hx
    have hc : Continuous fun y => Complex.normSq (φ y - 1) :=
      Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)
    filter_upwards [P.continuous_height.continuousAt.eventually (lt_mem_nhds h1),
      hc.continuousAt.eventually (lt_mem_nhds ((half_lt_self hδ').trans_le h2))] with y h3 h4
    have hn := hφ.norm_eq_one y h3.le
    refine ⟨hn, fun h => ?_, ?_⟩
    · rw [h, sub_self, map_zero] at h4
      linarith
    · show farTurn (δ' / 2) (φ y) + w y - k = sheetTurn (φ y) + w y - k
      rw [farTurn_eq (half_pos hδ') hn h4.le]
  have hFx (x) (hx : x ∈ C.side) : F x = sideAngle φ w x - k := (hnear x hx).self_of_nhds.2.2
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hexp (y) (h1 : ‖φ y‖ = 1) (h2 : φ y ≠ 1) (h3 : F y = sideAngle φ w y - k) :
      Sutured.turn φ w y = (Circle.exp (2 * π * F y) : ℂ) := by
    rw [Sutured.turn]
    conv_lhs => enter [1]; rw [← exp_sheetTurn h1 h2]
    rw [← Circle.coe_mul, ← Circle.exp_add, ← mul_add, exp_two_pi_eq_iff.2 ⟨k, _⟩]
    rw [h3]
    exact (sub_add_cancel _ _).symm
  have hside' (x) (hx : x ∈ C.side) : Sutured.turn φ w x = (Circle.exp (2 * π * F x) : ℂ) :=
    let h := (hnear x hx).self_of_nhds
    hexp x h.1 h.2.1 h.2.2
  have hsin (x) (hx : x ∈ C.side) :
      (fun y => (Sutured.turn φ w y).im) =ᶠ[𝓝 x] fun y => Real.sin (2 * π * F y) := by
    filter_upwards [hnear x hx] with y ⟨h1, h2, h3⟩
    rw [hexp y h1 h2 h3, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hint (x) (hx : x ∈ C.side) (h : Sutured.turn φ w x = 1) : ∃ n : ℤ, F x = n := by
    obtain ⟨n, hn⟩ := (exp_two_pi_eq_iff (s := F x) (t := 0)).1 (Subtype.ext (by
      rw [← hside' x hx, h, mul_zero, Circle.exp_zero, Circle.coe_one]))
    exact ⟨n, by linarith⟩
  have hturn (x) (hx : x ∈ C.side) (h : F x = 0) : Sutured.turn φ w x = 1 := by
    rw [hside' x hx, h, mul_zero, Circle.exp_zero, Circle.coe_one]
  have hreg (x) (hx : x ∈ C.side) (h : F x = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0 := fun h0 => by
    refine ht.regular x (hside x hx).1.le (hturn x hx h) ?_
    have h1 := ((hasDerivAt_id (F x)).const_mul (2 * π)).sin
    rw [(hsin x hx).mfderiv_eq]
    refine ((h1.hasFDerivAt.hasMFDerivAt.comp x
      ((hF x).mdifferentiableAt hd0).hasMFDerivAt).mfderiv).trans ?_
    rw [h0]
    exact ContinuousLinearMap.comp_zero _
  have htr' (x) (hx : x ∈ C.edge) (h : F x = 0) :
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (C.height y, F y)) x) := by
    have hx' := Piece.edge_subset_side hx
    obtain ⟨U, hU, hCU, hUh⟩ := hC.2.2.1
    have h1 : (fun y => (C.height y, F y)) =ᶠ[𝓝 x]
        fun y => (P.cutHeight φ δ y, sideAngle φ w y - k) := by
      filter_upwards [hnear x hx', hU.mem_nhds (hCU hx')] with y h2 h3
      exact Prod.ext (hUh h3) h2.2.2
    rw [h1.mfderiv_eq]
    exact htr x (by rw [← hUh (hCU hx')]; exact hx) (by linarith [hFx x hx'])
  have hL : IsLevelPart (C.side ∩ {x | F x = 0}) univ C.height F :=
    { isCompactSide := C.isCompactSide
      contMDiff := hF
      isOpen := isOpen_univ
      eq := Set.ext fun x => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
      isCompact := C.isCompact_side.inter_right (isClosed_eq hF.continuous continuous_const)
      regular := fun x hx => hreg x hx.1 hx.2
      transverse := fun x hx h => surjective_mfderiv_swap_pair ((hF x).mdifferentiableAt hd0)
        ((C.isCompactSide.contMDiff x).mdifferentiableAt hd0) (htr' x h hx.2) }
  have hLfree : SphereFree (C.side ∩ {x | F x = 0}) := by
    refine sphereFree_of_isLevelPart hN (T := P.sheet (Sutured.turn φ w)) hL
      (fun x hx => ⟨(hside x hx.1).1.le, hturn x hx.1 hx.2⟩) hfree fun x hx h =>
        ⟨{y | 0 < C.height y ∧ |F y| < 1}, ?_, ⟨lt_of_le_of_ne hx.1 (Ne.symm h), ?_⟩, ?_⟩
    · exact (isOpen_lt continuous_const C.continuous_height).inter
        (isOpen_lt hF.continuous.abs continuous_const)
    · rw [show F x = 0 from hx.2, abs_zero]
      exact one_pos
    · rintro y ⟨hy, hy1, hy2⟩
      obtain ⟨n, hn⟩ := hint y hy1.le hy.2
      refine ⟨hy1.le, ?_⟩
      rw [hn] at hy2
      have : |n| < 1 := by exact_mod_cast hy2
      show F y = 0
      rw [hn, Int.abs_lt_one_iff.1 this, Int.cast_zero]
  have hs' (x) (hx : x ∈ C.sutures) : F x < 0 := by
    have h1 : x ∈ C.edge ∩ {x | P.cutSign φ x = 0} := hC.sutures_eq ▸ hx
    have h2 : x ∈ C.side ∩ {x | P.cutHeight φ δ x = 0} := hC.edge_eq ▸ h1.1
    linarith [hFx x h2.1, hs x h2.2 h1.2]
  have hcut {S : Set N} (hS : S ⊆ C.side) : S ∩ {x | F x = 0} = S ∩ {x | sideAngle φ w x = k} ∧
      S ∩ {x | 0 ≤ F x} = S ∩ {x | (k : ℝ) ≤ sideAngle φ w x} ∧
      S ∩ {x | F x ≤ 0} = S ∩ {x | sideAngle φ w x ≤ k} := by
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;> refine and_congr_right fun hx => ?_
    · show F x = 0 ↔ sideAngle φ w x = k
      rw [hFx x (hS hx), sub_eq_zero]
    · show 0 ≤ F x ↔ (k : ℝ) ≤ sideAngle φ w x
      rw [hFx x (hS hx), sub_nonneg]
    · show F x ≤ 0 ↔ sideAngle φ w x ≤ k
      rw [hFx x (hS hx), sub_nonpos]
  have hp : C.rPlus ⊆ C.side := fun x hx => Piece.edge_subset_side hx.1
  have hm : C.rMinus ⊆ C.side := fun x hx => Piece.edge_subset_side hx.1
  obtain ⟨-, t, hχt, -⟩ := exists_hasEulerChar_levelPart hN hL.isCompactSide hL.contMDiff hL.isOpen
    hL.eq hL.isCompact hL.regular hL.transverse
  obtain ⟨-, b, c, hχb, hχc, -⟩ := exists_hasEulerChar_edgeParts hN hF hs' htr'
  have key := eulerCharacteristic_level_add_le hN htaut hF hs' hreg htr' hLfree
    (fun D hD hDs h => (hdisc D hD hDs).1 (by rwa [← (hcut hm).1]))
    fun D hD hDs h => by
      rw [(hcut Piece.edge_subset_side).2.2]
      exact (hdisc D hD hDs).2 (by rwa [← (hcut hp).1])
  rw [hχt.eulerCharacteristic_eq, hχb.eulerCharacteristic_eq, hχc.eulerCharacteristic_eq] at key
  exact ⟨t, b, c, by rwa [← (hcut subset_rfl).1], by rwa [← (hcut hm).2.1],
    by rwa [← (hcut hp).2.1], key⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The Euler characteristics of the parts of a compact set in disjoint pieces add up. -/
private theorem hasEulerChar_sum {X Y : Set N} (e : X ≃ₜ Y) (hY : IsCompact Y) {m : ℕ}
    {Q : Fin m → Piece N} (hd : Pairwise (Disjoint on fun i => (Q i).side)) {A : Fin m → Set N}
    (hA : ∀ i, A i = (Q i).side ∩ X) (hX : X ⊆ ⋃ i, (Q i).side) {χ : Fin m → ℤ}
    (h : ∀ i, HasEulerChar (A i) (χ i)) : HasEulerChar Y (∑ i, χ i) := by
  have hc : IsCompact X := isCompact_iff_compactSpace.2
    (have := isCompact_iff_compactSpace.1 hY; e.symm.compactSpace)
  refine (HasEulerChar.biUnion_of_isCompact Finset.univ (A := A)
    (fun i _ => hA i ▸ (Q i).isCompact_side.inter hc) (fun i _ j _ hij => ?_)
    fun i _ => h i).of_homeomorph ((Homeomorph.setCongr ?_).trans e)
  · show Disjoint (A i) (A j)
    rw [hA, hA]
    exact (hd hij).mono inter_subset_left inter_subset_left
  · simp only [Finset.mem_univ, iUnion_true, hA, ← iUnion_inter]
    exact inter_eq_right.2 hX

/-- The count in the cuts: the part of the turned sheet in one level of the turning function. -/
private theorem exists_levelCount [SigmaCompactSpace N] (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w) (ht : P.IsSheet (Sutured.turn φ w))
    (hfree : SphereFree (P.sheet (Sutured.turn φ w)))
    (hc : ∀ x ∈ P.sheet φ, ∀ k : ℤ, w x = k →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, w y)) x))
    {ρ : ℝ} (hρ : 0 < ρ) (hneg : ∀ x, P.height x ≤ ρ → w x < 0)
    (htaut : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C, P.IsChildOfWidth φ δ C → C.IsTaut) {k : ℤ} (hk : 0 < k)
    (hdisc : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C, P.IsChildOfWidth φ δ C →
      ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
        ¬ MapsTo D (sphere 0 1) (C.rMinus ∩ {x | sideAngle φ w x = k}) ∧
        (MapsTo D (sphere 0 1) (C.rPlus ∩ {x | sideAngle φ w x = k}) →
          (connectedComponentIn (C.edge ∩ {x | sideAngle φ w x ≤ k}) (D 1) ∩ C.sutures).Nonempty)) :
    ∃ t b c, HasEulerChar ↥(P.sheet (Sutured.turn φ w) ∩ {x | k - 1 ≤ w x ∧ w x ≤ k}) t ∧
      HasEulerChar ↥(P.sheet φ ∩ {x | (k : ℝ) ≤ w x}) b ∧
      HasEulerChar ↥(P.sheet φ ∩ {x | (k - 1 : ℝ) ≤ w x}) c ∧ t + b ≤ c := by
  obtain ⟨ε, -, hε⟩ := hφ.exists_isAdmissibleWidth one_pos
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_pow 2).tendsto' 0 0 (by norm_num)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mem_Ioi.2 (sq_pos_of_pos hs)⟩
  obtain ⟨s, hs0, hδ, ⟨e0, ⟨E0⟩⟩, ⟨e1, ⟨E1⟩⟩, g0, g1, ⟨T⟩, hcs, htaut, hdisc⟩ :=
    (eventually_mem_nhdsWithin.and ((hsq.eventually (Ioc_mem_nhdsGT hε.1)).and
      ((eventually_edgeLevel hφ hw hc hρ hneg hk (j := 0) (.inl rfl)).and
      ((eventually_edgeLevel hφ hw hc hρ hneg hk (j := 1) (.inr rfl)).and
      ((eventually_setOf_edge_eq hφ hρ hneg hk (j := 0) (.inl rfl)).and
      ((eventually_setOf_edge_eq hφ hρ hneg hk (j := 1) (.inr rfl)).and
      ((eventually_turnLevel hφ hw ht hc hρ hneg hk).and ((eventually_cutSign hφ hρ).and
      ((hsq.eventually htaut).and (hsq.eventually hdisc)))))))))).exists
  replace hs0 : 0 < s := hs0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hhigh (x) (h : k ≤ sideAngle φ w x) : ρ < P.height x := lt_of_not_ge fun h' => by
    have h5 : (k : ℝ) ≤ sheetTurn (φ x) + w x := h
    linarith [hneg x h', (sheetTurn_mem_Ioo (φ x)).2]
  have hs (x) (h1 : P.cutHeight φ (s ^ 2) x = 0) (h2 : P.cutSign φ x = 0) :
      sideAngle φ w x < k := by
    by_contra! h
    obtain ⟨-, -, -, -, ⟨-, h3⟩ | ⟨-, h3⟩⟩ := hcs x h1 (hhigh x h) <;> linarith
  have htr (x) (h1 : P.cutHeight φ (s ^ 2) x = 0) (h2 : sideAngle φ w x = k) :
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.cutHeight φ (s ^ 2) y, sideAngle φ w y - k)) x) := by
    have hh := hhigh x h2.ge
    obtain ⟨-, hne, hre, -, h3⟩ := hcs x h1 hh
    have hφc := hφ.contMDiff.continuous
    have key (j : ℤ) (h4 : ∀ᶠ y in 𝓝 x, (if (φ y).im < 0 then 1 else 0 : ℝ) = j)
        (h5 : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ (s ^ 2) y,
          w y + Real.arcsin (φ y).im / (2 * π) + j - k)) x)) :
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (P.cutHeight φ (s ^ 2) y, sideAngle φ w y - k)) x) := by
      have h6 : (fun y => (P.cutHeight φ (s ^ 2) y, sideAngle φ w y - k)) =ᶠ[𝓝 x]
          fun y => (P.cutHeight φ (s ^ 2) y, w y + Real.arcsin (φ y).im / (2 * π) + j - k) := by
        filter_upwards [h4, P.continuous_height.continuousAt.eventually (lt_mem_nhds (hρ.trans hh)),
          hφc.continuousAt.eventually_ne hne,
          (Complex.continuous_re.comp hφc).continuousAt.eventually (lt_mem_nhds hre)]
          with y h7 h8 h9 h10
        refine Prod.ext rfl ?_
        show sheetTurn (φ y) + w y - k = w y + Real.arcsin (φ y).im / (2 * π) + j - k
        rw [sheetTurn_eq_arcsin (hφ.norm_eq_one y h8.le) h9 h10, h7]
        ring
      rwa [h6.mfderiv_eq]
    have h4 : sheetTurn (φ x) + w x = k := h2
    rw [sheetTurn_eq_arcsin (hφ.norm_eq_one x (hρ.trans hh).le) hne hre] at h4
    have him : Continuous fun y => (φ y).im := Complex.continuous_im.comp hφc
    rcases h3 with ⟨h3, h5⟩ | ⟨h3, h5⟩
    · obtain ⟨⟨h6, h7⟩, h8, -⟩ := g1.le ⟨h1, by push_cast; linarith, h2.ge⟩
      rw [if_pos h3] at h4
      refine key 1 ?_ (e1 x h6 h7 h8 (by push_cast; linarith))
      filter_upwards [him.continuousAt.eventually (gt_mem_nhds h3)] with y h9
      rw [if_pos h9, Int.cast_one]
    · obtain ⟨⟨h6, h7⟩, h8, -⟩ := g0.le ⟨h1, by push_cast; linarith, h2.ge⟩
      rw [if_neg h3.not_gt] at h4
      refine key 0 ?_ (e0 x h6 h7 h8 (by push_cast; linarith))
      filter_upwards [him.continuousAt.eventually (lt_mem_nhds h3)] with y h9
      rw [if_neg h9.not_gt, Int.cast_zero]
  obtain ⟨m, Q, hQ, hd, hU⟩ := hφ.exists_children (hε.mono hδ)
  choose t b c h1 h2 h3 h4 using fun i => exists_childCount hN hφ hw ht hfree (sq_pos_of_pos hs0)
    (hQ i) (htaut _ (hQ i)) hs htr (hdisc _ (hQ i))
  have hcl : IsClosed {x | k - 1 ≤ w x ∧ w x ≤ k} :=
    (isClosed_le continuous_const hw.continuous).inter (isClosed_le hw.continuous continuous_const)
  have hcl' (a : ℝ) : IsClosed {x | a ≤ w x} := isClosed_le continuous_const hw.continuous
  refine ⟨∑ i, t i, ∑ i, b i, ∑ i, c i,
    hasEulerChar_sum ((Homeomorph.setCongr (setOf_cut_eq hφ hs0)).trans T)
      (ht.isCompact_sheet.inter_right hcl) hd (fun i => ?_) (fun x hx => hU.ge hx.1) h1,
    hasEulerChar_sum (((Homeomorph.setCongr g0).trans E0).trans (Homeomorph.setCongr ?_))
      (hφ.isCompact_sheet.inter_right (hcl' _)) hd (fun i => ?_) (fun x hx => hU.ge hx.1.ge) h2,
    hasEulerChar_sum (((Homeomorph.setCongr g1).trans E1).trans (Homeomorph.setCongr ?_))
      (hφ.isCompact_sheet.inter_right (hcl' _)) hd (fun i => ?_) (fun x hx => hU.ge hx.1.ge) h3, ?_⟩
  · ext x
    exact ⟨fun h => ⟨h.1, (hQ i).cutHeight_nonneg h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · simp
  · rw [(hQ i).rMinus_eq, (hQ i).edge_eq]
    ext x
    refine ⟨fun ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ => ⟨h5, h6, ?_, h8⟩,
      fun ⟨h5, h6, h7, h8⟩ => ⟨⟨⟨h5, h6⟩, ?_⟩, h8⟩⟩
    · push_cast
      linarith [show P.cutSign φ x ≤ 0 from h7]
    · push_cast at h7
      show P.cutSign φ x ≤ 0
      linarith
  · simp
  · rw [(hQ i).rPlus_eq, (hQ i).edge_eq]
    ext x
    refine ⟨fun ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩ => ⟨h5, h6, ?_, h8⟩,
      fun ⟨h5, h6, h7, h8⟩ => ⟨⟨⟨h5, h6⟩, ?_⟩, h8⟩⟩
    · push_cast
      linarith [show 0 ≤ P.cutSign φ x from h7]
    · push_cast at h7
      show 0 ≤ P.cutSign φ x
      linarith
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h4 i

/-- **Half turns**: when the children of thin cuts along a sheet are taut, the part of the turned
sheet where the turning function is not negative has at most the Euler characteristic of that part
of the sheet. Here the turning function is negative near the edge of the piece, the turned sheet has
no spheres, and the circles along which it meets the edges of the cuts at a positive angle bound no
discs, up to those in `R₊` that are joined to the sutures on the side of smaller angles. -/
theorem exists_hasEulerChar_turn_nonneg_le [SigmaCompactSpace N] (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w) (ht : P.IsSheet (Sutured.turn φ w))
    (hfree : SphereFree (P.sheet (Sutured.turn φ w)))
    (hc : ∀ x ∈ P.sheet φ, ∀ k : ℤ, w x = k →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, w y)) x))
    {ρ : ℝ} (hρ : 0 < ρ) (hneg : ∀ x, P.height x ≤ ρ → w x < 0)
    (htaut : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C, P.IsChildOfWidth φ δ C → C.IsTaut)
    (hdisc : ∀ k : ℤ, 0 < k → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C, P.IsChildOfWidth φ δ C →
      ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) C.side →
        ¬ MapsTo D (sphere 0 1) (C.rMinus ∩ {x | sideAngle φ w x = k}) ∧
        (MapsTo D (sphere 0 1) (C.rPlus ∩ {x | sideAngle φ w x = k}) →
          (connectedComponentIn (C.edge ∩ {x | sideAngle φ w x ≤ k}) (D 1) ∩ C.sutures).Nonempty)) :
    ∃ a b, HasEulerChar ↥(P.sheet (Sutured.turn φ w) ∩ {x | 0 ≤ w x}) a ∧
      HasEulerChar ↥(P.sheet φ ∩ {x | 0 ≤ w x}) b ∧ a ≤ b := by
  obtain ⟨K, hK⟩ := P.isCompact_side.exists_bound_of_continuousOn hw.continuous.continuousOn
  suffices ∀ (n : ℕ) (j : ℤ), 0 ≤ j → K < j + n →
      ∃ a b, HasEulerChar ↥(P.sheet (Sutured.turn φ w) ∩ {x | (j : ℝ) ≤ w x}) a ∧
        HasEulerChar ↥(P.sheet φ ∩ {x | (j : ℝ) ≤ w x}) b ∧ a ≤ b by
    obtain ⟨n, hn⟩ := exists_nat_gt K
    have h := this n 0 le_rfl (by simpa using hn)
    rwa [Int.cast_zero] at h
  intro n
  induction n with
  | zero =>
    intro j hj hjK
    have h (χ : N → ℂ) : IsEmpty ↥(P.sheet χ ∩ {x | (j : ℝ) ≤ w x}) := ⟨fun ⟨x, hx, hx'⟩ => by
      have h1 := (le_abs_self _).trans (hK x hx.1)
      have h2 : (j : ℝ) ≤ w x := hx'
      push_cast at hjK
      linarith⟩
    exact ⟨0, 0, have := h (Sutured.turn φ w); hasEulerChar_of_isEmpty,
      have := h φ; hasEulerChar_of_isEmpty, le_rfl⟩
  | succ n ih =>
    intro j hj hjK
    obtain ⟨a, b, ha, hb, hab⟩ := ih (j + 1) (by omega) (by push_cast at hjK ⊢; linarith)
    obtain ⟨t, b', c, h1, h2, h3, h4⟩ := exists_levelCount hN hφ hw ht hfree hc hρ hneg htaut
      (Int.lt_add_one_iff.2 hj) (hdisc _ (Int.lt_add_one_iff.2 hj))
    obtain rfl := hb.unique h2
    have hj' : ((j + 1 : ℤ) : ℝ) - 1 = j := by push_cast; ring
    rw [hj'] at h1 h3
    refine ⟨t + a, c, ?_, h3, by linarith⟩
    have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hψ := ht.contMDiff
    have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (Sutured.turn φ w x).im :=
      Complex.imCLM.contDiff.contMDiff.comp hψ
    have hcl (a : ℝ) : IsClosed {x | a ≤ w x} := isClosed_le continuous_const hw.continuous
    have hS := ht.isCompact_sheet
    have hj1 : (j : ℝ) < (j + 1 : ℤ) := by push_cast; linarith
    have hj0 : (0 : ℝ) ≤ j := by exact_mod_cast hj
    refine IsLevelSplit.hasEulerChar
      (O := {x | (0 < P.height x ∧ j < w x) ∧ 0 < (Sutured.turn φ w x).re})
      (G := fun x => (Sutured.turn φ w x).im) (s := fun x => w x - (j + 1 : ℤ))
      { isOpen := ((isOpen_lt continuous_const P.continuous_height).inter
          (isOpen_lt continuous_const hw.continuous)).inter
          (isOpen_lt continuous_const (Complex.continuous_re.comp hψ.continuous))
        contMDiff_fst := him
        contMDiff_snd := hw.sub contMDiff_const
        isCompact := hS.inter_right (hcl _)
        isClosed_left := hS.isClosed.inter
          ((hcl _).inter (isClosed_le hw.continuous continuous_const))
        isClosed_right := hS.isClosed.inter (hcl _)
        union_eq := by
          rw [← inter_union_distrib_left]
          congr 1
          ext x
          exact ⟨fun h => h.elim And.left (hj1.le.trans ·), fun h =>
            (le_total (w x) (j + 1 : ℤ)).imp (fun h' => ⟨h, h'⟩) id⟩
        inter_subset := fun x ⟨⟨hx, h5⟩, _, h6⟩ => by
          have h7 : j < w x := hj1.trans_le h6
          refine ⟨⟨hρ.trans (lt_of_not_ge fun h => (hneg x h).not_ge (hj0.trans h7.le)), h7⟩, ?_⟩
          rw [show Sutured.turn φ w x = 1 from hx.2]
          exact one_pos
        mem_iff := fun x ⟨⟨h5, h6⟩, h7⟩ =>
          ⟨fun h => (congrArg Complex.im h.1.2).trans Complex.one_im,
            fun h => ⟨⟨h5.le, eq_one_of_im (ht.norm_eq_one x h5.le) h7 h⟩, h6.le⟩⟩
        left_iff := fun x _ h =>
          ⟨fun h' => sub_nonpos.2 h'.2.2, fun h' => ⟨h.1, h.2, sub_nonpos.1 h'⟩⟩
        right_iff := fun x _ h => ⟨fun h' => sub_nonneg.2 h'.2, fun h' => ⟨h.1, sub_nonneg.1 h'⟩⟩
        transverse := fun x ⟨⟨hx, h5⟩, _, h6⟩ => by
          have h7 := (hasDerivAt_id (w x)).sub_const ((j + 1 : ℤ) : ℝ)
          exact surjective_mfderiv_swap_pair ((hw.sub contMDiff_const x).mdifferentiableAt hd0)
            ((him x).mdifferentiableAt hd0)
            (surjective_mfderiv_pair_comp ((him x).mdifferentiableAt hd0)
              ((hw x).mdifferentiableAt hd0)
              (surjective_mfderiv_turn hφ hw ht hc hx (le_antisymm h5.2 h6)) h7 one_ne_zero) } h1 ha

end FurtherTheorems.ZeroSurgery
