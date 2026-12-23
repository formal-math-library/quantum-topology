/-
Turning space around the components of a link inside a tube.
-/
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.TubeCoordinates

/-!
# Rotations supported in a tube

Given periodic angles along the components of a link, a smooth family of diffeomorphisms of
space, the identity at time zero, fixes the link and turns, at time one, the disc coordinate of a
tube backwards by the angles to first order along the link.

## Main results

* `Knot.GordonLitherland.exists_tubeRotation`: the family.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot.GordonLitherland

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {L : Link (𝓡 3) E3 n}

/-- **The rotation in a tube.**  For periodic smooth angles `θ j` some smooth family of
diffeomorphisms starting at the identity fixes the link and has at time one a differential that
multiplies the differential of the disc coordinate along the link by `exp (-i θ j)`. -/
theorem exists_tubeRotation (T : Tube L) (θ : Fin n → ℝ → ℝ) (hθ : ∀ j, ContDiff ℝ ∞ (θ j))
    (hθp : ∀ j, Function.Periodic (θ j) (2 * Real.pi)) :
    ∃ ψ : ℝ → E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3, ContDiff ℝ ∞ (fun p : ℝ × E3 => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡 3) E3 ∞ ∧ (∀ s j t, ψ s (L j t) = L j t) ∧
      ∀ j t a, fderiv ℝ (T.discCoordE j) (L j t) (fderiv ℝ (ψ 1) (L j t) a) =
        Complex.exp (-(θ j t : ℂ) * Complex.I) * fderiv ℝ (T.discCoordE j) (L j t) a := by
  classical
  set b : ℂ → ℝ := fun w => Real.smoothTransition (2 * (1 - ‖w‖ ^ 2)) with hb
  have hbs : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))
  set G : ℝ → Fin n → ℝ × ℂ → ℂ := fun s j p =>
    Complex.exp (((-(s * b p.2 * θ j p.1) : ℝ) : ℂ) * Complex.I) * p.2 with hG
  have hnorm : ∀ s j p, ‖G s j p‖ = ‖p.2‖ := fun s j p => by
    simp only [hG, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hGG : ∀ s j t w, G s j (t, G (-s) j (t, w)) = w := fun s j t w => by
    have hbb : b (G (-s) j (t, w)) = b w := by simp only [hb, hnorm]
    simp only [hG] at hbb ⊢
    rw [hbb, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    simp
  have hfar : ∀ s j (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → G s j p = p.2 := fun s j p hp => by
    simp [hG, hb, Real.smoothTransition.zero_of_nonpos (show 2 * (1 - ‖p.2‖ ^ 2) ≤ 0 by nlinarith)]
  have hper : ∀ s j (t : ℝ) (k : ℤ) w, G s j (t + k * (2 * Real.pi), w) = G s j (t, w) :=
    fun s j t k w => by simp only [hG, ((hθp j).int_mul k) t]
  set f : ℝ → E3 → E3 := fun s x =>
    if h : ∃ (j : Fin n) (p : ℝ × ℂ), T j p = x then
      T h.choose (h.choose_spec.choose.1, G s h.choose h.choose_spec.choose) else x with hf
  have happ : ∀ s j p, f s (T j p) = T j (p.1, G s j p) := by
    intro s j ⟨t, w⟩
    have h : ∃ (i : Fin n) (q : ℝ × ℂ), T i q = T j (t, w) := ⟨j, _, rfl⟩
    simp only [hf, dif_pos h]
    have hsp := h.choose_spec.choose_spec
    set q := h.choose_spec.choose
    obtain ⟨t', w'⟩ := q
    obtain ⟨hij, hw, k, hk⟩ := T.injective hsp
    subst hw
    rw [hij, show t' = t + k * (2 * Real.pi) by linarith, hper, T.apply_add_int_mul]
  have hout : ∀ s x, (∀ j p, T j p ≠ x) → f s x = x := fun s x hx => by
    have h : ¬ ∃ (j : Fin n) (p : ℝ × ℂ), T j p = x := fun ⟨j, p, h⟩ => hx j p h
    simp only [hf, dif_neg h]
  -- the family is smooth
  have hGs : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => G p.1 j p.2 := fun j =>
    ((Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (((contDiff_fst.mul (hbs.comp (contDiff_snd.comp contDiff_snd))).mul
        ((hθ j).comp (contDiff_fst.comp contDiff_snd))).neg)).mul contDiff_const))).mul
      (contDiff_snd.comp contDiff_snd)
  have hsm : ContDiff ℝ ∞ fun p : ℝ × E3 => f p.1 p.2 := by
    refine contDiff_iff_contDiffAt.2 fun ⟨s, x⟩ => ?_
    by_cases hx : ∃ (j : Fin n) (p : ℝ × ℂ), T j p = x
    · obtain ⟨j, p₀, rfl⟩ := hx
      obtain ⟨g, hg0, hg2, hg3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
        ((T.contMDiff_self j) p₀) (T.mfderiv_self_bijective j p₀)
      have hg : ContDiffAt ℝ ∞ g (T j p₀) := contMDiffAt_iff_contDiffAt.1 hg2
      have hg' : ContDiffAt ℝ ∞ (fun q : ℝ × E3 => g q.2) (s, T j p₀) :=
        hg.comp (s, T j p₀) contDiffAt_snd
      refine ((T.contDiff_apply j).contDiffAt.comp (s, T j p₀)
        ((contDiffAt_fst.comp _ hg').prodMk ((hGs j).contDiffAt.comp (s, T j p₀)
          (contDiffAt_fst.prodMk hg')))).congr_of_eventuallyEq ?_
      have hev : ∀ᶠ q : ℝ × E3 in 𝓝 (s, T j p₀), T j (g q.2) = q.2 :=
        (continuousAt_snd (p := (s, T j p₀))).eventually hg3
      filter_upwards [hev] with q hq
      conv_lhs => rw [← hq]
      rw [happ]
      rfl
    · set C : Set E3 := ⋃ j, T j '' (univ ×ˢ Metric.closedBall (0 : ℂ) 1) with hC
      have hCc : IsClosed C :=
        (isCompact_iUnion fun j => T.isCompact_image_prod j (isCompact_closedBall _ _)).isClosed
      have hxC : x ∉ C := fun h => by
        obtain ⟨j, p, -, hp⟩ := mem_iUnion.1 h
        exact hx ⟨j, p, hp⟩
      refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hCc.isOpen_compl.mem_nhds hxC)] with q hq
      by_cases hq' : ∀ j p, T j p ≠ q.2
      · exact hout _ _ hq'
      · push Not at hq'
        obtain ⟨j, ⟨t, w⟩, hjp⟩ := hq'
        rw [← hjp, happ, hfar _ _ _ ?_]
        by_contra hw
        exact hq (mem_iUnion.2
          ⟨j, (t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_le.1 hw).le⟩, hjp⟩)
  have hinv : ∀ s x, f s (f (-s) x) = x := by
    intro s x
    by_cases hx : ∀ j p, T j p ≠ x
    · rw [hout _ _ hx, hout _ _ hx]
    · push Not at hx
      obtain ⟨j, ⟨t, w⟩, rfl⟩ := hx
      rw [happ, happ, hGG]
  have hslice : ∀ s, ContDiff ℝ ∞ (f s) := fun s => hsm.comp (contDiff_const.prodMk contDiff_id)
  let ψ : ℝ → E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 := fun s =>
    ⟨⟨f s, f (-s), fun x => by simpa using hinv (-s) x, hinv s⟩, (hslice s).contMDiff,
      (hslice (-s)).contMDiff⟩
  have hψ : ∀ s x, ψ s x = f s x := fun s x => rfl
  refine ⟨ψ, hsm, Diffeomorph.ext fun x => ?_, fun s j t => ?_, fun j t a => ?_⟩
  · rw [hψ]
    by_cases hx : ∀ j p, T j p ≠ x
    · exact hout _ _ hx
    · push Not at hx
      obtain ⟨j, ⟨t, w⟩, rfl⟩ := hx
      simp [happ, hG]
  · rw [hψ, ← T.core, happ]
    simp [hG]
  -- the differential along the core
  obtain ⟨e, he⟩ : ∃ v, fderiv ℝ (T j) (t, 0) v = a := by
    obtain ⟨v, hv⟩ := (T.mfderiv_self_bijective j (t, 0)).2 a
    rw [mfderiv_eq_fderiv] at hv
    exact ⟨v, hv⟩
  have hTd : DifferentiableAt ℝ (T j) (t, 0) := (T.contDiff_apply j).differentiable (by simp) _
  have hfd : DifferentiableAt ℝ (f 1) (T j (t, 0)) := (hslice 1).differentiable (by simp) _
  have hdd : DifferentiableAt ℝ (T.discCoordE j) (T j (t, 0)) :=
    ((T.contDiffOn_discCoordE j).contDiffAt ((T.isOpen_range j).mem_nhds (mem_range_self _))
      ).differentiableAt (by simp)
  have hfix : f 1 (T j (t, 0)) = T j (t, 0) := by simp [happ, hG]
  have hcomp : (fun p => T.discCoordE j (f 1 (T j p))) =ᶠ[𝓝 (t, 0)]
      fun p : ℝ × ℂ => Complex.exp (-(θ j p.1 : ℂ) * Complex.I) * p.2 := by
    have hnear : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, 0), b p.2 = 1 := by
      have : ∀ᶠ p : ℝ × ℂ in 𝓝 (t, 0), ‖p.2‖ ^ 2 < 1 / 2 :=
        ((continuous_snd.norm.pow 2).continuousAt).eventually_lt continuousAt_const (by norm_num)
      filter_upwards [this] with p hp
      exact Real.smoothTransition.one_of_one_le (by linarith)
    filter_upwards [hnear] with p hp
    simp [happ, hG, hp]
  have hrot : HasFDerivAt (fun p : ℝ × ℂ => Complex.exp (-(θ j p.1 : ℂ) * Complex.I) * p.2)
      (Complex.exp (-(θ j t : ℂ) * Complex.I) • ContinuousLinearMap.snd ℝ ℝ ℂ) (t, 0) := by
    have he : DifferentiableAt ℝ
        (fun p : ℝ × ℂ => Complex.exp (-(θ j p.1 : ℂ) * Complex.I)) (t, 0) :=
      ((((Complex.ofRealCLM.contDiff.comp ((hθ j).comp contDiff_fst)).neg.mul
        contDiff_const).cexp).differentiable (by simp)) _
    refine (he.hasFDerivAt.fun_mul (hasFDerivAt_snd (p := ((t, 0) : ℝ × ℂ)))).congr_fderiv ?_
    ext v <;> simp
  have hL : L j t = T j (t, 0) := (T.core j t).symm
  rw [hL, show ((ψ 1 : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) : E3 → E3) = f 1 from rfl, ← he,
    T.fderiv_discCoordE_apply]
  have h1 : HasFDerivAt (fun p => T.discCoordE j (f 1 (T j p)))
      (((fderiv ℝ (T.discCoordE j) (T j (t, 0))).comp (fderiv ℝ (f 1) (T j (t, 0)))).comp
        (fderiv ℝ (T j) (t, 0))) (t, 0) := by
    refine HasFDerivAt.comp (g := fun x => T.discCoordE j (f 1 x)) (t, 0) ?_ hTd.hasFDerivAt
    refine HasFDerivAt.comp (g := T.discCoordE j) _ ?_ hfd.hasFDerivAt
    rw [hfix]
    exact hdd.hasFDerivAt
  have h2 := congrArg (fun l : ℝ × ℂ →L[ℝ] ℂ => l e)
    (h1.unique (hrot.congr_of_eventuallyEq hcomp))
  simpa [smul_eq_mul] using h2

end Knot.GordonLitherland
