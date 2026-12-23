/-
Changes of the third wall of a regular wall triple.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Walls

/-!
# Changing the third wall

The third wall matters only where one of the first two is not negative.  Where it is
`2 left - right` a multiple of the first wall by a factor between zero and one may be taken away
from it; the triple stays regular as long as the new zero level is.

## Main results

* `HandleCalculus.Trisect.WallTriple.IsRegular.congr_top`: changes where both walls are negative.
* `HandleCalculus.Trisect.WallTriple.IsRegular.sub_mul_left`: subtracting a multiple of `left`.
* `HandleCalculus.Trisect.WallTriple.IsRegular.of_local`: regularity is local.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect.WallTriple.IsRegular

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {W : WallTriple M}

/-- The third wall may be changed where the first two are negative. -/
theorem congr_top (hW : W.IsRegular) {c : M → ℝ} (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c)
    (he : ∀ x, 0 ≤ W.left x ∨ 0 ≤ W.right x → c =ᶠ[𝓝 x] W.top) :
    (WallTriple.mk W.left W.right c).IsRegular ∧
      (WallTriple.mk W.left W.right c).piece = W.piece := by
  refine ⟨{
    contMDiff_left := hW.contMDiff_left
    contMDiff_right := hW.contMDiff_right
    contMDiff_top := hc
    left_ne_zero := hW.left_ne_zero
    right_ne_zero := hW.right_ne_zero
    top_ne_zero := fun x hx ha => by
      have h := he x (.inl ha)
      show differential (𝓡 4) 𝓘(ℝ, ℝ) c x ≠ 0
      rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) c x = differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x from
        h.mfderiv_eq]
      exact hW.top_ne_zero x (h.self_of_nhds ▸ hx) ha
    top_pos_of_neg := fun x ha hb => by
      show 0 < c x
      rw [(he x (.inl ha.ge)).self_of_nhds]
      exact hW.top_pos_of_neg x ha hb
    top_neg_of_pos := fun x ha hb => by
      show c x < 0
      rw [(he x (.inl ha.ge)).self_of_nhds]
      exact hW.top_neg_of_pos x ha hb
    top_eq_near := fun x ha hb => by
      filter_upwards [hW.top_eq_near x ha hb, he x (.inl ha.ge)] with y h1 h2 hy
      exact h2.trans (h1 hy)
    top_nonpos := fun x ha hb => by
      show c x ≤ 0
      rw [(he x (.inr hb)).self_of_nhds]
      exact hW.top_nonpos x ha hb
    top_pos := fun x ha hb => by
      show 0 < c x
      rw [(he x (.inl ha.le)).self_of_nhds]
      exact hW.top_pos x ha hb
    indep_left_right := hW.indep_left_right
    indep_right_top := fun x ha hb => by
      show LinearIndependent ℝ
        ![differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x, differential (𝓡 4) 𝓘(ℝ, ℝ) c x]
      rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) c x = differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x from
        (he x (.inl ha.ge)).mfderiv_eq]
      exact hW.indep_right_top x ha hb }, funext fun i => ?_⟩
  ext x
  fin_cases i
  · exact Iff.rfl
  · exact and_congr_right fun hb => by
      show c x ≤ 0 ↔ _
      rw [(he x (.inr hb)).self_of_nhds]
  · exact and_congr_right fun ha => by
      show 0 ≤ c x ↔ _
      rw [(he x (.inl ha)).self_of_nhds]

/-- Where the third wall is `2 left - right`, a multiple of the first with a factor in the unit
interval may be subtracted from it. -/
theorem sub_mul_left (hW : W.IsRegular) {r : M → ℝ} (hr : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ r)
    (hr01 : ∀ x, r x ∈ Icc (0 : ℝ) 1)
    (hlin : ∀ x, r x ≠ 0 → W.top x = 2 * W.left x - W.right x)
    (hne : ∀ x, W.top x - r x * W.left x = 0 → 0 ≤ W.left x →
      differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => W.top y - r y * W.left y) x ≠ 0) :
    (WallTriple.mk W.left W.right fun y => W.top y - r y * W.left y).IsRegular where
  contMDiff_left := hW.contMDiff_left
  contMDiff_right := hW.contMDiff_right
  contMDiff_top := hW.contMDiff_top.sub (hr.mul hW.contMDiff_left)
  left_ne_zero := hW.left_ne_zero
  right_ne_zero := hW.right_ne_zero
  top_ne_zero := hne
  top_pos_of_neg x ha hb := by
    simp only [show W.left x = 0 from ha, mul_zero, sub_zero]
    exact hW.top_pos_of_neg x ha hb
  top_neg_of_pos x ha hb := by
    simp only [show W.left x = 0 from ha, mul_zero, sub_zero]
    exact hW.top_neg_of_pos x ha hb
  top_eq_near x ha hb := by
    filter_upwards [hW.top_eq_near x ha hb] with y hy h0
    simp only [show W.left y = 0 from h0, mul_zero, sub_zero]
    exact hy h0
  top_nonpos x ha hb := by
    show W.top x - r x * W.left x ≤ 0
    rcases eq_or_ne (r x) 0 with h | h
    · rw [h, zero_mul, sub_zero]
      exact hW.top_nonpos x ha hb
    · rw [hlin x h]
      nlinarith [(hr01 x).1, (hr01 x).2]
  top_pos x ha hb := by
    show 0 < W.top x - r x * W.left x
    rcases eq_or_ne (r x) 0 with h | h
    · rw [h, zero_mul, sub_zero]
      exact hW.top_pos x ha hb
    · rw [hlin x h]
      nlinarith [(hr01 x).1, (hr01 x).2]
  indep_left_right := hW.indep_left_right
  indep_right_top x ha hb := by
    show LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x,
      differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => W.top y - r y * W.left y) x]
    have hd : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u → HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) u x
        (differential (𝓡 4) 𝓘(ℝ, ℝ) u x) := fun hu =>
      ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt
    have e : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => W.top y - r y * W.left y) x =
        differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x - r x • differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x := by
      refine ((hd hW.contMDiff_top).sub ((hd hr).mul (hd hW.contMDiff_left))).mfderiv.trans ?_
      refine ContinuousLinearMap.ext fun v => ?_
      show differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x v - (r x * differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x v +
        W.left x * differential (𝓡 4) 𝓘(ℝ, ℝ) r x v) = differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x v -
          r x * differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x v
      rw [show W.left x = 0 from ha]
      ring
    rw [e]
    rcases eq_or_ne (r x) 0 with h | h
    · rw [h, zero_smul, sub_zero]
      exact hW.indep_right_top x ha hb
    have e' : differential (𝓡 4) 𝓘(ℝ, ℝ) W.top x =
        (2 : ℝ) • differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x - differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x := by
      refine Eq.trans ?_ (((hd hW.contMDiff_left).const_smul (2 : ℝ)).sub
        (hd hW.contMDiff_right)).mfderiv
      refine Filter.EventuallyEq.mfderiv_eq ?_
      filter_upwards [hr.continuous.continuousAt.eventually_ne h] with y hy
      rw [hlin y hy]
      rfl
    rw [e', LinearIndependent.pair_iff]
    intro p q hpq
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hW.indep_left_right x ha hb)
      (q * (2 - r x)) (p - q) (by rw [← hpq]; module)
    have hq : q = 0 := (mul_eq_zero.1 h1).resolve_right (by linarith [(hr01 x).2])
    exact ⟨by linarith, hq⟩

/-- Walls are regular if near each point they are those of a regular triple or the third is
`(2 - ρ) left - right` for a constant `ρ` in the unit interval, with regular levels and the first
two transverse. -/
theorem of_local {a b c : M → ℝ} (ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b) (hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c)
    (h : ∀ x, (∃ W : WallTriple M, W.IsRegular ∧ a =ᶠ[𝓝 x] W.left ∧ b =ᶠ[𝓝 x] W.right ∧
        c =ᶠ[𝓝 x] W.top) ∨
      ((∃ ρ ∈ Icc (0 : ℝ) 1, c =ᶠ[𝓝 x] fun y => (2 - ρ) * a y - b y) ∧
        (a x = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) a x ≠ 0) ∧
        (b x = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) b x ≠ 0) ∧
        (c x = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) c x ≠ 0) ∧
        (a x = 0 → b x = 0 → LinearIndependent ℝ
          ![differential (𝓡 4) 𝓘(ℝ, ℝ) a x, differential (𝓡 4) 𝓘(ℝ, ℝ) b x]))) :
    (WallTriple.mk a b c).IsRegular := by
  have hd : ∀ {u u' : M → ℝ} {x : M}, u =ᶠ[𝓝 x] u' →
      differential (𝓡 4) 𝓘(ℝ, ℝ) u x = differential (𝓡 4) 𝓘(ℝ, ℝ) u' x := fun e => e.mfderiv_eq
  constructor
  · exact ha
  · exact hb
  · exact hc
  all_goals dsimp only
  all_goals intro x
  all_goals rcases h x with ⟨W, hW, ea, eb, ec⟩ | ⟨⟨ρ, hρ, ec⟩, na, nb, nc, hi⟩
  · rw [ea.self_of_nhds, eb.self_of_nhds, hd ea]; exact hW.left_ne_zero x
  · exact fun h0 _ => na h0
  · rw [ea.self_of_nhds, eb.self_of_nhds, hd eb]; exact hW.right_ne_zero x
  · exact fun h0 _ => nb h0
  · rw [ea.self_of_nhds, ec.self_of_nhds, hd ec]; exact hW.top_ne_zero x
  · exact fun h0 _ => nc h0
  · rw [ea.self_of_nhds, eb.self_of_nhds, ec.self_of_nhds]; exact hW.top_pos_of_neg x
  · intro h1 h2; rw [ec.self_of_nhds]; dsimp only; rw [h1]; linarith
  · rw [ea.self_of_nhds, eb.self_of_nhds, ec.self_of_nhds]; exact hW.top_neg_of_pos x
  · intro h1 h2; rw [ec.self_of_nhds]; dsimp only; rw [h1]; linarith
  · rw [ea.self_of_nhds, eb.self_of_nhds]
    intro h1 h2
    filter_upwards [hW.top_eq_near x h1 h2, ea, eb, ec] with y hy e1 e2 e3
    rw [e1, e2, e3]; exact hy
  · intro _ _
    filter_upwards [ec] with y hy h0
    rw [hy, h0]; ring
  · rw [ea.self_of_nhds, eb.self_of_nhds, ec.self_of_nhds]; exact hW.top_nonpos x
  · intro h1 h2; rw [ec.self_of_nhds]; nlinarith [hρ.2]
  · rw [ea.self_of_nhds, eb.self_of_nhds, ec.self_of_nhds]; exact hW.top_pos x
  · intro h1 h2; rw [ec.self_of_nhds]; nlinarith [hρ.2]
  · rw [ea.self_of_nhds, eb.self_of_nhds, hd ea, hd eb]; exact hW.indep_left_right x
  · exact hi
  · rw [ea.self_of_nhds, eb.self_of_nhds, hd eb, hd ec]; exact hW.indep_right_top x
  · intro h1 h2
    have e : differential (𝓡 4) 𝓘(ℝ, ℝ) c x =
        (2 - ρ) • differential (𝓡 4) 𝓘(ℝ, ℝ) a x - differential (𝓡 4) 𝓘(ℝ, ℝ) b x :=
      (hd ec).trans ((((ha x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul (2 - ρ)).sub
        ((hb x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [e, LinearIndependent.pair_iff]
    intro p q hpq
    obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 (hi h1 h2) (q * (2 - ρ)) (p - q)
      (by rw [← hpq]; module)
    have hq : q = 0 := (mul_eq_zero.1 e1).resolve_right (by linarith [hρ.2])
    exact ⟨by linarith, hq⟩

end HandleCalculus.Trisect.WallTriple.IsRegular

end
