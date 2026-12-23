/-
The blend of the pairs of a long neck as a family in the size of the neck, and its inverses.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.InverseFamily
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairMap
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathTwist
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaSets

/-!
# The blend for all sizes of the neck

The blend of the pairs of a long neck is smooth in the size of the neck, up to size zero, where it
is the identity.  So on the annulus of the cut-off it has inverses that depend smoothly on the size,
and the derivatives of the inverses tend to the identity.

## Main definitions

* `FurtherTheory.FloerNaturality.bandPairs`: the pairs near the annulus of the cut-off.
* `FurtherTheory.FloerNaturality.IsUntwist`: the inverse of the derivative of the blend.

## Main results

* `FurtherTheory.FloerNaturality.contMDiffAt_torusBlend_family`: the blend as a family.
* `FurtherTheory.FloerNaturality.exists_untwist`: the derivatives of the inverses.
-/

open Set Metric Topology Filter HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

/-- The blend is smooth in the size of the neck and the pair. -/
theorem contDiffAt_blend_family {L : PeriodPair} {n : ℕ∞} {β : ℂ → ℝ} {a : ℝ × (ℂ × ℂ)}
    (hβ : ContDiffAt ℝ n β a.2.1) (ha : a.2.1 ≠ 0)
    (hR : AnalyticAt ℂ (fun q : ℂ × ℂ => PairFunction.remainder L q.1 q.2)
      (a.2.2 + β a.2.1 * (a.1 / a.2.1), a.1 / a.2.1)) :
    ContDiffAt ℝ n (fun a : ℝ × (ℂ × ℂ) => blend L a.1 β a.2) a := by
  have h₁ : ContDiffAt ℝ n (fun q : ℝ × (ℂ × ℂ) => q.2.1) a := contDiffAt_fst.comp a contDiffAt_snd
  have h₂ : ContDiffAt ℝ n (fun q : ℝ × (ℂ × ℂ) => q.2.2) a := contDiffAt_snd.comp a contDiffAt_snd
  have hl : ContDiffAt ℝ n (fun q : ℝ × (ℂ × ℂ) => (q.1 : ℂ)) a :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp a contDiffAt_fst
  have hb : ContDiffAt ℝ n (fun q : ℝ × (ℂ × ℂ) => (β q.2.1 : ℂ)) a :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp a (hβ.comp a h₁)
  have hη : ContDiffAt ℝ n (fun q : ℝ × (ℂ × ℂ) => (q.1 : ℂ) / q.2.1) a := by
    simp only [div_eq_mul_inv]
    exact hl.mul (h₁.inv ha)
  have hin : ContDiffAt ℝ n
      (fun q : ℝ × (ℂ × ℂ) => (q.2.2 + β q.2.1 * ((q.1 : ℂ) / q.2.1), (q.1 : ℂ) / q.2.1)) a :=
    (h₂.add (hb.mul hη)).prodMk hη
  have hout : ContDiffAt ℝ n (fun q : ℝ × (ℂ × ℂ) =>
      PairFunction.remainder L (q.2.2 + β q.2.1 * ((q.1 : ℂ) / q.2.1)) ((q.1 : ℂ) / q.2.1)) a :=
    ContDiffAt.comp (g := fun q : ℂ × ℂ => PairFunction.remainder L q.1 q.2) a
      (hR.contDiffAt.restrict_scalars ℝ) hin
  exact (h₁.add (hb.mul (hl.mul hout))).prodMk (h₂.add (hb.mul hη))

section Torus

variable {β : ℂ → ℝ} {l : ℝ} {ζ e : ℂ} (hβ : ContDiff ℝ ∞ β) (hζ : ζ ≠ 0)
  (hR : AnalyticAt ℂ (fun q : ℂ × ℂ => PairFunction.remainder torusPeriods q.1 q.2)
    (e + β ζ * (l / ζ), l / ζ))
include hβ hζ hR

/-- The blend on the torus is smooth in the size of the neck and the pair. -/
theorem contMDiffAt_torusBlend_family :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun a : ℝ × (ℂ × AngleTorus) => torusBlend a.1 β a.2) (l, (ζ, centredProj e)) := by
  obtain ⟨s, hse, hs, -, hsc⟩ := exists_localLift (e := e)
  have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × (ℂ × ℂ)) ∞
      (fun a : ℝ × (ℂ × AngleTorus) => (a.1, (a.2.1, s a.2.2))) (l, (ζ, centredProj e)) :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_fst.comp (l, (ζ, centredProj e))
      contMDiffAt_snd).prodMk_space (ContMDiffAt.comp (l, (ζ, centredProj e)) (g := s)
        (f := fun a : ℝ × (ℂ × AngleTorus) => a.2.2) hsc
        (contMDiffAt_snd.comp (l, (ζ, centredProj e)) contMDiffAt_snd)))
  have hmid : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun a : ℝ × (ℂ × AngleTorus) => blend torusPeriods a.1 β (a.2.1, s a.2.2))
      (l, (ζ, centredProj e)) :=
    (show ContMDiffAt 𝓘(ℝ, ℝ × (ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun a : ℝ × (ℂ × ℂ) => blend torusPeriods a.1 β a.2) (l, (ζ, s (centredProj e))) by
        rw [hse]
        exact (contDiffAt_blend_family (n := ⊤) hβ.contDiffAt hζ hR).contMDiffAt).comp
      (l, (ζ, centredProj e)) hin
  refine (((ContinuousLinearMap.fst ℝ ℂ ℂ).contMDiff.contMDiffAt.comp _ hmid).prodMk
    (contMDiff_centredProj.contMDiffAt.comp _
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).contMDiff.contMDiffAt.comp _ hmid))).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd.comp continuousAt_snd :
    ContinuousAt (fun a : ℝ × (ℂ × AngleTorus) => a.2.2) (l, (ζ, centredProj e))).eventually hs]
    with a ha
  conv_lhs => rw [show a.2 = (a.2.1, centredProj (s a.2.2)) from Prod.ext rfl ha.symm]
  exact torusBlend_centredProj a.1 β a.2.1 (s a.2.2)

/-- Its derivative in the pair is smooth in the size of the neck and the pair. -/
theorem contMDiffAt_blendTwist_family :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
      (fun a : ℝ × (ℂ × AngleTorus) => blendTwist a.1 β a.2) (l, (ζ, centredProj e)) := by
  obtain ⟨s, hse, hs, -, hsc⟩ := exists_localLift (e := e)
  have hin : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × (ℂ × ℂ)) ∞
      (fun a : ℝ × (ℂ × AngleTorus) => (a.1, (a.2.1, s a.2.2))) (l, (ζ, centredProj e)) :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_fst.comp (l, (ζ, centredProj e))
      contMDiffAt_snd).prodMk_space (ContMDiffAt.comp (l, (ζ, centredProj e)) (g := s)
        (f := fun a : ℝ × (ℂ × AngleTorus) => a.2.2) hsc
        (contMDiffAt_snd.comp (l, (ζ, centredProj e)) contMDiffAt_snd)))
  have hF : ContDiffAt ℝ ∞ (fun a : ℝ × (ℂ × ℂ) => fderiv ℝ (blend torusPeriods a.1 β) a.2)
      (l, (ζ, e)) :=
    ContDiffAt.fderiv (n := ∞) (f := fun (a : ℝ × (ℂ × ℂ)) p => blend torusPeriods a.1 β p)
      (g := fun a => a.2)
      (ContDiffAt.comp ((l, (ζ, e)), (ζ, e))
        (g := fun a : ℝ × (ℂ × ℂ) => blend torusPeriods a.1 β a.2)
        (f := fun a : (ℝ × (ℂ × ℂ)) × (ℂ × ℂ) => (a.1.1, a.2))
        (contDiffAt_blend_family (n := ⊤) hβ.contDiffAt hζ hR)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
      contDiffAt_snd le_rfl
  have hmain := (show ContMDiffAt 𝓘(ℝ, ℝ × (ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
    (fun a : ℝ × (ℂ × ℂ) => fderiv ℝ (blend torusPeriods a.1 β) a.2 -
      ContinuousLinearMap.id ℝ (ℂ × ℂ)) (l, (ζ, s (centredProj e))) by
        rw [hse]
        exact (hF.sub contDiffAt_const).contMDiffAt).comp (l, (ζ, centredProj e)) hin
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_snd.comp continuousAt_snd :
    ContinuousAt (fun a : ℝ × (ℂ × AngleTorus) => a.2.2) (l, (ζ, centredProj e))).eventually hs]
    with a ha
  show blendTwist a.1 β a.2 = _
  rw [blendTwist, fderiv_blend_add_coe]
  · rfl
  · exact (centredProj_eq_iff _ _).1 (ha.trans (centredProj_centredLift a.2.2).symm)

end Torus

/-! ### The inverses on the annulus of the cut-off -/

/-- The pairs near the annulus of the cut-off, with the sum near the cross. -/
def bandPairs (r : ℝ) : Set (ℂ × AngleTorus) :=
  {q | r / 2 < ‖q.1‖ ∧ ‖q.1‖ < 3 * r ∧ q.2 ∈ crossNbhd 1}

/-- At size zero the blend is the identity. -/
theorem blend_zero (L : PeriodPair) (β : ℂ → ℝ) : blend L 0 β = id := by
  funext p
  simp [blend]

/-- At size zero the blend on the torus is the identity. -/
theorem torusBlend_zero (β : ℂ → ℝ) (q : ℂ × AngleTorus) : torusBlend 0 β q = q := by
  rw [torusBlend, blend_zero]
  exact Prod.ext rfl (centredProj_centredLift q.2)

/-- At size zero there is no twist. -/
theorem blendTwist_zero (β : ℂ → ℝ) (q : ℂ × AngleTorus) : blendTwist 0 β q = 0 := by
  rw [blendTwist, blend_zero, fderiv_id, sub_self]

/-- Where the cut-off is constant the twist commutes with `i`. -/
theorem mulI_mul_blendTwist {l c : ℝ} {β : ℂ → ℝ} {q : ℂ × AngleTorus}
    (hc : ∀ᶠ z in 𝓝 q.1, β z = c) (hq : q.1 ≠ 0)
    (hR : AnalyticAt ℂ (fun p : ℂ × ℂ => PairFunction.remainder torusPeriods p.1 p.2)
      (centredLift q.2 + c * (l / q.1), l / q.1)) :
    Scaling.mulI (ℂ × ℂ) * blendTwist l β q = blendTwist l β q * Scaling.mulI (ℂ × ℂ) := by
  have hd := differentiableAt_blend (L := torusPeriods) (p := (q.1, centredLift q.2)) hc hq hR
  rw [blendTwist, hd.fderiv_restrictScalars ℝ]
  refine ContinuousLinearMap.ext fun v => ?_
  show Complex.I • (fderiv ℂ (blend torusPeriods l β) (q.1, centredLift q.2) v - v) =
    fderiv ℂ (blend torusPeriods l β) (q.1, centredLift q.2) (Complex.I • v) - Complex.I • v
  rw [smul_sub, map_smul]

/-- The inverse of `1 + T` less one, for small `T`. -/
theorem norm_inverse_sub_one_le {T : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hT : ‖T‖ ≤ 1 / 4) :
    ‖Ring.inverse (1 + T) - 1‖ ≤ 1 / 2 := by
  have hu := isUnit_one_add_of_norm_le (hT.trans (by norm_num))
  set N := Ring.inverse (1 + T) - 1 with hN
  have h : N = -T - N * T := by
    have h1 := Ring.inverse_mul_cancel _ hu
    rw [show Ring.inverse (1 + T) = 1 + N by rw [hN]; abel] at h1
    have h2 : (1 + N) * (1 + T) = 1 + N + T + N * T := by noncomm_ring
    rw [h2] at h1
    have h3 : N + T + N * T = 0 := by
      have := sub_eq_zero.2 h1
      rw [← this]
      abel
    have h4 : N = -(T + N * T) := eq_neg_of_add_eq_zero_left (by rw [← h3]; abel)
    rw [h4]
    conv_rhs => rw [← h4]
    abel
  have h1 : ‖N‖ ≤ ‖T‖ + ‖N‖ * ‖T‖ := by
    conv_lhs => rw [h]
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; gcongr; exact norm_mul_le _ _)
  nlinarith [norm_nonneg N, norm_nonneg T]

/-- **The twist undone**: near the annulus of the cut-off the endomorphisms `1 + N` are the inverses
of the derivatives of the blend for the size `l`, read at the image. -/
structure IsUntwist (l r : ℝ) (β : ℂ → ℝ) (N : ℂ × AngleTorus → (ℂ × ℂ →L[ℝ] ℂ × ℂ)) :
    Prop where
  /-- They are close to the identity. -/
  norm_le : ∀ q ∈ bandPairs r, ‖N q‖ ≤ 1 / 2
  /-- Off the annulus they are complex linear. -/
  comm : ∀ q ∈ bandPairs r, ‖q.1‖ < 3 * r / 4 ∨ 9 * r / 4 < ‖q.1‖ →
    Scaling.mulI (ℂ × ℂ) * N q = N q * Scaling.mulI (ℂ × ℂ)
  /-- They are the inverses. -/
  exists_eq : ∀ q ∈ bandPairs r, 3 * r / 4 ≤ ‖q.1‖ → ∃ p : ℂ × AngleTorus,
    (r / 2 < ‖p.1‖ ∧ ‖p.1‖ < 3 * r) ∧ centredLift p.2 ∈ offLattice torusPeriods 1 ∧
      torusBlend l β p = q ∧ (1 + N q) * (1 + blendTwist l β p) = 1 ∧
        (1 + blendTwist l β p) * (1 + N q) = 1

/-- **The derivatives of the inverses of the blend** near the annulus of the cut-off are smooth in
the size of the neck and the pair, up to size zero, where they are the identity. -/
theorem exists_untwist {β : ℂ → ℝ} {B r : ℝ} (hβ : IsNeckCutoff β B r) :
    ∃ l₀ > 0, ∃ N : ℝ → ℂ × AngleTorus → (ℂ × ℂ →L[ℝ] ℂ × ℂ),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
        (fun a : ℝ × (ℂ × AngleTorus) => N a.1 a.2) (Ioo (-l₀) l₀ ×ˢ bandPairs r) ∧
      (∀ q ∈ bandPairs r, N 0 q = 0) ∧ ∀ l ∈ Ioo (-l₀) l₀, IsUntwist l r β (N l) := by
  have hr := hβ.pos
  set eT := torusCoordinates.coord 0 with heT
  obtain ⟨ρ, hρ, -, -, C, -, hR⟩ := exists_bound_remainder (L := torusPeriods)
    (by norm_num : (0 : ℝ) < 1 / 8)
  set a : ℝ := r / 4 * min ρ (1 / 8) with ha
  have ha0 : 0 < a := mul_pos (by positivity) (lt_min hρ (by norm_num))
  set V : Set (ℂ × AngleTorus) :=
    {q | r / 4 < ‖q.1‖} ∩ {q | q.2 ∈ (eT.symm '' closedBall 0 1)ᶜ} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isClosed_disc torusCoordinates_target (by norm_num)).isOpen_compl.preimage continuous_snd)
  -- where the remainder is analytic
  have hη : ∀ l ∈ Ioo (-a) a, ∀ q ∈ V, ‖(l : ℂ) / q.1‖ ≤ min ρ (1 / 8) := by
    intro l hl q hq
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      div_le_iff₀ ((by positivity : (0 : ℝ) < r / 4).trans hq.1)]
    refine (abs_le.2 ⟨hl.1.le, hl.2.le⟩).trans ?_
    rw [ha, mul_comm]
    exact mul_le_mul_of_nonneg_left hq.1.le (le_min hρ.le (by norm_num))
  have hshift : ∀ l ∈ Ioo (-a) a, ∀ q ∈ V, ∀ c ∈ Icc (0 : ℝ) 1,
      ‖(c : ℂ) * ((l : ℂ) / q.1)‖ ≤ 1 / 8 := fun l hl q hq c hc => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans
      ((hη l hl q hq).trans (min_le_right _ _))
  have han : ∀ l ∈ Ioo (-a) a, ∀ q ∈ V, ∀ c ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => PairFunction.remainder torusPeriods p.1 p.2)
        (centredLift q.2 + c * (l / q.1), l / q.1) := by
    intro l hl q hq c hc
    refine (hR _ ?_ _ ((hη l hl q hq).trans (min_le_left _ _))).1
    have h := mem_offLattice_of_norm_sub_le (centredLift_mem_offLattice hq.2)
      (t := centredLift q.2 + c * (l / q.1)) (ε := 1 / 8)
      (by rw [add_sub_cancel_left]; exact hshift l hl q hq c hc)
    rwa [show (1 : ℝ) / 4 - 1 / 8 = 1 / 8 by norm_num] at h
  have hpt : ∀ q : ℂ × AngleTorus, q = (q.1, centredProj (centredLift q.2)) := fun q =>
    Prod.ext rfl (centredProj_centredLift q.2).symm
  have hne : ∀ q ∈ V, q.1 ≠ 0 := fun q hq =>
    norm_pos_iff.1 ((by positivity : (0 : ℝ) < r / 4).trans hq.1)
  -- the compact set
  set K : Set (ℂ × AngleTorus) := (closedBall 0 (3 * r) \ ball 0 (r / 2)) ×ˢ
    (eT.symm '' ball 0 2)ᶜ with hK
  have hKc : IsCompact K := ((isCompact_closedBall _ _).diff isOpen_ball).prod
    (eT.isOpen_image_symm_of_subset_target isOpen_ball
      (torusCoordinates_target ▸ ball_subset_ball (by norm_num))).isClosed_compl.isCompact
  have hKV : K ⊆ V := by
    rintro q ⟨⟨-, h1⟩, h2⟩
    refine ⟨?_, fun h => h2 (image_mono (closedBall_subset_ball (by norm_num)) h)⟩
    rw [mem_ball_zero_iff, not_lt] at h1
    exact (by linarith : r / 4 < r / 2).trans_le h1
  have hΓ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × (ℂ × AngleTorus) => torusBlend p.1 β p.2) (Ioo (-a) a ×ˢ V) := fun p hp => by
    rw [show p = (p.1, (p.2.1, centredProj (centredLift p.2.2))) from Prod.ext rfl (hpt p.2)]
    exact (contMDiffAt_torusBlend_family hβ.contDiff (hne _ hp.2)
      (han p.1 hp.1 p.2 hp.2 _ (hβ.mem_Icc _))).contMDiffWithinAt
  obtain ⟨l₁, hl₁, W, hWo, hKW, hWV, Q, hQ, hQ0, hQl⟩ := exists_inverse_family
    (Γ := fun l => torusBlend l β) hKc hVo hKV ha0 hΓ fun q _ => torusBlend_zero β q
  -- the twist at the inverses
  set l₂ := min l₁ a with hl₂
  have hl₂0 : 0 < l₂ := lt_min hl₁ ha0
  set T : ℝ × (ℂ × AngleTorus) → (ℂ × ℂ →L[ℝ] ℂ × ℂ) := fun p => blendTwist p.1 β (Q p.1 p.2)
    with hT
  have hQ₂ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : ℝ × (ℂ × AngleTorus) => Q p.1 p.2) (Ioo (-l₂) l₂ ×ˢ W) :=
    hQ.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)) le_rfl)
  have hmem : ∀ p ∈ Ioo (-l₂) l₂ ×ˢ W, p.1 ∈ Ioo (-a) a ∧ p.1 ∈ Ioo (-l₁) l₁ := fun p hp =>
    ⟨⟨(neg_le_neg (min_le_right _ _)).trans_lt hp.1.1, hp.1.2.trans_le (min_le_right _ _)⟩,
      (neg_le_neg (min_le_left _ _)).trans_lt hp.1.1, hp.1.2.trans_le (min_le_left _ _)⟩
  have hTc : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞ T
      (Ioo (-l₂) l₂ ×ˢ W) := fun p hp => by
    obtain ⟨hpa, hp₁⟩ := hmem p hp
    have hQV := (hQl p.1 hp₁ p.2 hp.2).1
    refine ContMDiffAt.comp_contMDiffWithinAt p
      (g := fun a : ℝ × (ℂ × AngleTorus) => blendTwist a.1 β a.2)
      (f := fun p : ℝ × (ℂ × AngleTorus) => (p.1, Q p.1 p.2)) ?_
      (contMDiffWithinAt_fst.prodMk (hQ₂ p hp))
    rw [show (p.1, Q p.1 p.2) = (p.1, ((Q p.1 p.2).1, centredProj (centredLift (Q p.1 p.2).2))) from
      Prod.ext rfl (hpt _)]
    exact contMDiffAt_blendTwist_family hβ.contDiff (hne _ hQV) (han _ hpa _ hQV _ (hβ.mem_Icc _))
  have hTo : IsOpen (Ioo (-l₂) l₂ ×ˢ W) := isOpen_Ioo.prod hWo
  -- a smaller interval
  set O : Set (ℝ × (ℂ × AngleTorus)) := (Ioo (-l₂) l₂ ×ˢ W) ∩
    {p | ‖T p‖ < 1 / 4 ∧ |‖(Q p.1 p.2).1‖ - ‖p.2.1‖| < r / 4} with hO
  have hOo : IsOpen O := by
    have h1 : ContinuousOn (fun p => (‖T p‖, |‖(Q p.1 p.2).1‖ - ‖p.2.1‖|)) (Ioo (-l₂) l₂ ×ˢ W) :=
      hTc.continuousOn.norm.prodMk ((hQ₂.continuousOn.fst.norm.sub
        (continuous_snd.fst.norm.continuousOn)).abs)
    exact h1.isOpen_inter_preimage hTo (isOpen_Iio.prod isOpen_Iio)
  have hKO : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨l, q⟩ ⟨rfl : l = 0, hq⟩
    refine ⟨⟨⟨neg_lt_zero.2 hl₂0, hl₂0⟩, hKW hq⟩, ?_, ?_⟩
    · show ‖blendTwist 0 β _‖ < _
      rw [blendTwist_zero, norm_zero]
      norm_num
    · show |‖(Q 0 q).1‖ - ‖q.1‖| < _
      rw [hQ0 q (hKW hq), sub_self, abs_zero]
      positivity
  obtain ⟨U₁, U₂, hU₁, -, h0U, hKU, hUO⟩ := generalized_tube_lemma isCompact_singleton hKc hOo hKO
  obtain ⟨l₀, hl₀, hl₀U⟩ := Metric.isOpen_iff.1 hU₁ 0 (h0U rfl)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hl₀U
  have hB : bandPairs r ⊆ K := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨⟨mem_closedBall_zero_iff.2 h2.le, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, not_lt]
      exact h1.le
    · rintro ⟨w, hw, hwq⟩
      exact disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) (hwq ▸
        eT.map_target (torusCoordinates_target ▸ ball_subset_ball (by norm_num) hw)) h3
  have hmO : ∀ l ∈ Ioo (-l₀) l₀, ∀ q ∈ K, (l, q) ∈ O := fun l hl q hq =>
    hUO ⟨hl₀U hl, hKU hq⟩
  have hunit : ∀ l ∈ Ioo (-l₀) l₀, ∀ q ∈ K, IsUnit (1 + T (l, q)) := fun l hl q hq =>
    isUnit_one_add_of_norm_le ((hmO l hl q hq).2.1.le.trans (by norm_num))
  refine ⟨l₀, hl₀, fun l q => Ring.inverse (1 + T (l, q)) - 1, fun p hp => ?_, fun q hq => ?_,
    fun l hl => ⟨fun q hq => norm_inverse_sub_one_le (hmO l hl q (hB hq)).2.1.le,
      fun q hq hq' => ?_, fun q hq hq' => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hunit p.1 hp.1 p.2 (hB hp.2)
    have h1 : ContDiffAt ℝ ∞ (fun M : ℂ × ℂ →L[ℝ] ℂ × ℂ => Ring.inverse (1 + M) - 1) (T p) := by
      refine (ContDiffAt.comp (T p) (g := Ring.inverse) ?_
        (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
      show ContDiffAt ℝ ∞ Ring.inverse (1 + T p)
      rw [← hu]
      exact u.contDiffAt_ringInverse
    exact (h1.contMDiffAt.comp p (hTc.contMDiffAt (hTo.mem_nhds
      (hmO p.1 hp.1 p.2 (hB hp.2)).1))).contMDiffWithinAt
  · show Ring.inverse (1 + blendTwist 0 β _) - 1 = 0
    rw [blendTwist_zero, add_zero, Ring.inverse_one, sub_self]
  · obtain ⟨⟨hlW, -⟩, hTq, hQq⟩ := hmO l hl q (hB hq)
    have hQV := (hQl l (hmem _ ⟨hlW, hKW (hB hq)⟩).2 q (hKW (hB hq))).1
    have hcomm : Scaling.mulI (ℂ × ℂ) * T (l, q) = T (l, q) * Scaling.mulI (ℂ × ℂ) := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hQq
      simp only at h1 h2
      rcases hq' with hq' | hq'
      · refine mulI_mul_blendTwist (c := 1) ?_ (hne _ hQV)
          (han l (hmem _ ⟨hlW, hKW (hB hq)⟩).1 _ hQV 1 (by norm_num))
        filter_upwards [continuous_norm.continuousAt.eventually_lt_const
          (show ‖(Q l q).1‖ < r by linarith)] with z hz
        exact hβ.eq_one z hz.le
      · refine mulI_mul_blendTwist (c := 0) ?_ (hne _ hQV)
          (han l (hmem _ ⟨hlW, hKW (hB hq)⟩).1 _ hQV 0 (by norm_num))
        filter_upwards [continuous_norm.continuousAt.eventually_const_lt
          (show 2 * r < ‖(Q l q).1‖ by linarith)] with z hz
        exact hβ.eq_zero z hz.le
    have hc : Commute (Scaling.mulI (ℂ × ℂ)) (1 + T (l, q)) := (Commute.one_right _).add_right hcomm
    obtain ⟨u, hu⟩ := hunit l hl q (hB hq)
    rw [← hu] at hc
    simp only [← hu, Ring.inverse_unit]
    exact (hc.units_inv_right.sub_right (Commute.one_right _)).eq
  · obtain ⟨hlW, hTq, hQq⟩ := hmO l hl q (hB hq)
    obtain ⟨hQV, hΓQ, -⟩ := hQl l (hmem _ hlW).2 q hlW.2
    obtain ⟨h1, h2⟩ := abs_lt.1 hQq
    simp only at h1 h2
    have hu := hunit l hl q (hB hq)
    refine ⟨Q l q, ⟨by linarith, ?_⟩, ?_, hΓQ, ?_, ?_⟩
    · by_contra h
      push Not at h
      have h0 := torusBlend_of_eq_zero l (q := Q l q) (hβ.eq_zero _
          ((mul_le_mul_of_nonneg_right (by norm_num) hr.le).trans h))
      rw [show torusBlend l β (Q l q) = q from hΓQ] at h0
      rw [← h0] at h
      exact (hq.2.1.trans_le h).false
    · have hc := hq.2.2
      rw [← show torusBlend l β (Q l q) = q from hΓQ, torusBlend_snd] at hc
      have h3 := mem_offLattice_of_proj_mem (C := crossNbhd 1)
        (fun y hy => centredLift_mem_offLattice_crossNbhd hy) hc
      refine offLattice_mono (by norm_num : (1 : ℝ) ≤ 2 - 1 / 8)
        (mem_offLattice_of_norm_sub_le h3 ?_)
      rw [sub_add_cancel_left, norm_neg]
      exact hshift l (hmem _ hlW).1 _ hQV _ (hβ.mem_Icc _)
    · simp only [add_sub_cancel]
      exact Ring.inverse_mul_cancel _ hu
    · simp only [add_sub_cancel]
      exact Ring.mul_inverse_cancel _ hu

end FurtherTheory.FloerNaturality

end
