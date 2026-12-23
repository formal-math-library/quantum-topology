/-
Solid tori around the round circle with any framing.
-/
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.TubeTwist

/-!
# Twisted tubes around the round circle

The exponential tube of the round circle of `ℝ³` is turned `k` times along the circle. The circle and
the parallel `t ↦ T (t, 1)` of the twisted tube `T` have the linking number `-k`, so that these tubes
frame the circle in all possible ways.
-/

open scoped Manifold ContDiff
open Knot Real

noncomputable section

namespace Published2.Links.LevelDiagram

/-- The exponential tube of the round circle, turned `k` times along the circle. -/
def twistedFun (k : ℤ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  ExpTube.tubeFun (Tube.twistMap k p)

theorem twistedFun_one (k : ℤ) (t : ℝ) :
    twistedFun k (t, 1) =
      !₂[exp (cos (k * t)) * cos t, exp (cos (k * t)) * sin t, sin (k * t)] := by
  have h : Complex.exp (k * (t : ℂ) * Complex.I) * 1 = ⟨cos (k * t), sin (k * t)⟩ := by
    rw [mul_one, show (k : ℂ) * (t : ℂ) = ((k * t : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
  rw [twistedFun, Tube.twistMap, ExpTube.tubeFun]
  simp only [h]

/-- The Gauss linking integral of the round circle and of a parallel of the twisted tube. -/
theorem linkingIntegral_twistedFun (k : ℤ) :
    linkingIntegral unknotCurve (fun t => twistedFun k (t, 1)) = 4 * π * ((-k : ℤ) : ℝ) := by
  obtain ⟨K, hK, hv⟩ := FramedLink.exists_unknot_twisted k
  obtain ⟨ε₀, hε₀, h⟩ := FramedLink.exists_pos_forall_linkingIntegral_pushoff_unknot k hK hv
  set ε : ℝ := min ε₀ (1 / 2) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε1 : ε ≤ 1 / 2 := min_le_right _ _
  have h1 := h ε hε (min_le_left _ _)
  set ρ : ℝ → ℝ → ℝ := fun u t => (1 - smoothTransition u) * exp (cos (k * t)) +
    smoothTransition u * (1 + ε * cos (k * t)) with hρ
  set σ : ℝ → ℝ := fun u => (1 - smoothTransition u) + smoothTransition u * ε with hσ
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos (k * p.2) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_snd)
  have hρs : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ p.1 p.2 :=
    ((contDiff_const.sub hs).mul (contDiff_exp.comp hc)).add
      (hs.mul (contDiff_const.add (contDiff_const.mul hc)))
  have hper : ∀ t : ℝ, cos (k * (t + 2 * π)) = cos (k * t) ∧ sin (k * (t + 2 * π)) = sin (k * t) :=
    fun t => by
      rw [mul_add]
      exact ⟨cos_add_int_mul_two_pi _ k, sin_add_int_mul_two_pi _ k⟩
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => unknotCurve s)
    (g₂ := fun u t => !₂[ρ u t * cos t, ρ u t * sin t, σ u * sin (k * t)])
    ((contDiff_unknotCurve.comp contDiff_snd).of_le ENat.LEInfty.out)
    (ContDiff.of_le (contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact hρs.mul (contDiff_cos.comp contDiff_snd)
      · exact hρs.mul (contDiff_sin.comp contDiff_snd)
      · exact ((contDiff_const.sub hs).add (hs.mul contDiff_const)).mul
          (contDiff_sin.comp (contDiff_const.mul contDiff_snd))) ENat.LEInfty.out)
    (fun _ => periodic_unknotCurve)
    (fun u t => by simp only [hρ, (hper t).1, (hper t).2, cos_add_two_pi, sin_add_two_pi])
    (fun u s t he => ?_) 0 1
  · have e0 : (fun t => twistedFun k (t, 1)) =
        fun t => !₂[ρ 0 t * cos t, ρ 0 t * sin t, σ 0 * sin (k * t)] := funext fun t => by
      simp only [twistedFun_one, hρ, hσ, smoothTransition.zero]
      simp
    have e1 : K.pushoff 0 ε = fun t => !₂[ρ 1 t * cos t, ρ 1 t * sin t, σ 1 * sin (k * t)] :=
      funext fun t => by
        change K.toLink 0 t + ε • K.framing 0 t = _
        rw [hv, hK]
        ext i
        fin_cases i <;>
          simp [hρ, hσ, smoothTransition.one, unknot, Link.ofContDiff, unknotCurve] <;> ring
    rw [e0, key, ← e1]
    rwa [show K.toFun 0 = unknotCurve by rw [hK]; rfl] at h1
  · have hu0 := smoothTransition.nonneg u
    have hu1 := smoothTransition.le_one u
    have h0 : cos s = ρ u t * cos t := congrFun (congrArg WithLp.ofLp he) 0
    have h1 : sin s = ρ u t * sin t := congrFun (congrArg WithLp.ofLp he) 1
    have h2 : 0 = σ u * sin (k * t) := congrFun (congrArg WithLp.ofLp he) 2
    have hσ0 : 0 < σ u := by
      rcases hu1.eq_or_lt with hu | hu
      · simp [hσ, hu, hε]
      · have := mul_nonneg hu0 hε.le
        simp only [hσ]
        linarith
    have hsin : sin (k * t) = 0 := ((mul_eq_zero.1 h2.symm).resolve_left hσ0.ne')
    have hsq : ρ u t ^ 2 = 1 := by
      have e1 := sin_sq_add_cos_sq s
      rw [h0, h1] at e1
      linear_combination e1 - ρ u t ^ 2 * sin_sq_add_cos_sq t
    have hcos : cos (k * t) = 1 ∨ cos (k * t) = -1 := by
      have e1 := sin_sq_add_cos_sq (k * t)
      rw [hsin] at e1
      exact sq_eq_one_iff.1 (by linarith)
    have comb : ∀ {x y c : ℝ}, c < x → c < y →
        c < (1 - smoothTransition u) * x + smoothTransition u * y := fun {x y c} hx hy => by
      rcases le_total x y with hxy | hxy
      · linarith [mul_nonneg hu0 (sub_nonneg.2 hxy)]
      · linarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hxy)]
    rcases hcos with hc1 | hc1
    · have hlt : 1 < ρ u t := by
        simp only [hρ, hc1]
        exact comb (one_lt_exp_iff.2 one_pos) (by linarith)
      exact (one_lt_pow₀ hlt two_ne_zero).ne' hsq
    · have hlt : 0 < ρ u t := by
        simp only [hρ, hc1]
        exact comb (exp_pos _) (by linarith)
      have hlt' : -1 < -ρ u t := by
        have h := comb (c := -1) (x := -exp (-1)) (y := -(1 + ε * -1))
          (neg_lt_neg (exp_lt_one_iff.2 (by norm_num))) (by linarith)
        simp only [hρ, hc1]
        linarith
      exact (pow_lt_one₀ hlt.le (by linarith) two_ne_zero).ne hsq

end Published2.Links.LevelDiagram
