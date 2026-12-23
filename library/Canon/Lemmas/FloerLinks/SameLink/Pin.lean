/-
A homeomorphism isotopic to the identity agrees on a compact set with one of compact support.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Topology.CircleIsotopy
import Mathlib.Analysis.Complex.Basic

/-!
# Pinning a homeomorphism of the plane at infinity

The end `g` of an isotopy of the plane agrees on any compact set with a homeomorphism that fixes
the points far out.  An ambient isotopy of compact support rounds the image of a large circle; the
homeomorphism of circles so obtained has degree one, as `g` is isotopic to the identity, and is
untwisted in a collar.

## Main results

* `FloerLinks.SameLink.exists_homeomorph_eqOn_fix_far`: the statement in the complex plane.
* `FloerLinks.SameLink.exists_homeomorph_eqOn_eventually_id`: the statement for plane isotopies.
-/

open Set Metric Filter Topology Jordan

open scoped unitInterval

noncomputable section

namespace FloerLinks.SameLink

/-- A family of injective maps gives homotopic maps of a circle to the directions seen from the
image of the centre. -/
theorem degree_dir_eq_one {F : I → ℂ → ℂ} (hF : Continuous fun p : I × ℂ => F p.1 p.2)
    (hinj : ∀ t, Function.Injective (F t)) (h0 : ∀ z, F 0 z = z) {R ρ : ℝ} (hR : 0 < R)
    (hρ : ∀ ζ : Circle, ‖F 1 (R * ζ)‖ = ρ) (hcentre : ‖F 1 0‖ < ρ) (θ : C(Circle, Circle))
    (hθ : ∀ ζ : Circle, θ ζ = dir (F 1 (R * ζ))) : Circle.degree θ = 1 := by
  have hne : ∀ (t : I) (ζ : Circle), F t (R * ζ) - F t 0 ≠ 0 := fun t ζ h =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Circle.coe_ne_zero ζ)
      (hinj t (sub_eq_zero.1 h))
  have hc1 : Continuous fun p : I × Circle => dir (F p.1 (R * p.2) - F p.1 0) :=
    continuousOn_dir.comp_continuous
      ((hF.comp (continuous_fst.prodMk
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).sub
        (hF.comp (continuous_fst.prodMk continuous_const)))
      fun p => hne p.1 p.2
  have hne' : ∀ (t : I) (ζ : Circle), F 1 (R * ζ) - ((t : ℝ) : ℂ) * F 1 0 ≠ 0 := fun t ζ h => by
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [hρ, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1] at h1
    nlinarith [t.2.2, norm_nonneg (F 1 0)]
  have hF1 : Continuous (F 1) := hF.comp (Continuous.prodMk_right (1 : I))
  have hc2 : Continuous fun p : I × Circle =>
      dir (F 1 (R * p.2) - ((p.1 : ℝ) : ℂ) * F 1 0) :=
    continuousOn_dir.comp_continuous (by fun_prop) fun p => hne' p.1 p.2
  let f₀ : C(Circle, Circle) := ⟨fun ζ => dir (F 1 (R * ζ) - F 1 0), hc1.comp
    (Continuous.prodMk_right (1 : I))⟩
  have e1 : (ContinuousMap.id Circle).Homotopic f₀ := ⟨{
    toFun := fun p => dir (F p.1 (R * p.2) - F p.1 0)
    continuous_toFun := hc1
    map_zero_left := fun ζ => by simp [h0, dir_ofReal_mul hR]
    map_one_left := fun ζ => rfl }⟩
  have e2 : θ.Homotopic f₀ := ⟨{
    toFun := fun p => dir (F 1 (R * p.2) - ((p.1 : ℝ) : ℂ) * F 1 0)
    continuous_toFun := hc2
    map_zero_left := fun ζ => by simp [hθ]
    map_one_left := fun ζ => by simp [f₀] }⟩
  rw [Circle.degree_eq_of_homotopic e2, ← Circle.degree_eq_of_homotopic e1, Circle.degree_id]

/-- A map of a closed disc onto another, of degree one on the circle, extends to a homeomorphism
of the plane that fixes the points far out. -/
theorem exists_homeomorph_collar (g₁ : ℂ ≃ₜ ℂ) {R ρ B : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hRB : R < B)
    (hρB : ρ < B) (hball : g₁ '' ball 0 R = ball 0 ρ) (θ : Circle ≃ₜ Circle)
    (hθ : ∀ ζ : Circle, g₁ (R * ζ) = ρ * (θ ζ : ℂ))
    (hdeg : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ g₂ : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ ≤ R → g₂ z = g₁ z) ∧ ∀ z, B ≤ ‖z‖ → g₂ z = z := by
  obtain ⟨G, hG, hGb, hG0, hG1⟩ := Circle.exists_isotopy_id θ hdeg
  let τ : ℝ → I := fun s => projIcc 0 1 zero_le_one ((s - R) / (B - R))
  let N : ℝ → ℝ := fun s =>
    if s ≤ B then ρ + (s - R) / (B - R) * (B - ρ) else s
  have hBR : 0 < B - R := sub_pos.2 hRB
  have hNc : Continuous N := Continuous.if_le (by fun_prop) continuous_id continuous_id
    continuous_const fun s (hs : s = B) => by
      subst hs
      rw [div_self hBR.ne']
      simp
  have hNR : N R = ρ := by simp [N, hRB.le]
  have hNB : ∀ s, B ≤ s → N s = s := fun s hs => by
    rcases hs.eq_or_lt with rfl | h
    · simp only [N, le_refl, if_true]
      rw [div_self hBR.ne']
      ring
    · simp [N, not_le.2 h]
  have hNmono : StrictMono N := by
    intro s s' hss
    have hlt : ∀ t, t ≤ B → ρ + (t - R) / (B - R) * (B - ρ) ≤ B := fun t ht => by
      have : (t - R) / (B - R) ≤ 1 := (div_le_one hBR).2 (by linarith)
      nlinarith
    simp only [N]
    split_ifs with h h' h'
    · have : (s - R) / (B - R) < (s' - R) / (B - R) := div_lt_div_of_pos_right (by linarith) hBR
      nlinarith
    · have := hlt s h
      linarith [not_le.1 h']
    · linarith [not_le.1 h]
    · exact hss
  have hτR : τ R = 0 := by
    simp [τ, projIcc_of_le_left]
  have hτB : ∀ s, B ≤ s → τ s = 1 := fun s hs =>
    projIcc_of_right_le _ ((le_div_iff₀ hBR).2 (by linarith))
  let M : ℂ → ℂ := fun z => (N ‖z‖ : ℂ) * G (τ ‖z‖) (dir z)
  have hMnorm : ∀ z, R ≤ ‖z‖ → ‖M z‖ = N ‖z‖ := fun z hz => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hρ.le.trans (hNR ▸ hNmono.monotone hz))]
  have hne : ∀ z : ℂ, R ≤ ‖z‖ → z ≠ 0 := fun z hz h => by
    rw [h, norm_zero] at hz
    linarith
  have hMR : ∀ z, ‖z‖ = R → M z = g₁ z := fun z hz => by
    have hz' : z = (R : ℂ) * dir z := by rw [← hz, norm_mul_dir (hne z hz.ge)]
    conv_rhs => rw [hz', hθ]
    simp only [M, hz, hNR, hτR, hG0]
  let k : ℂ → ℂ := fun z => if ‖z‖ ≤ R then g₁ z else M z
  have hk1 : ∀ z, ‖z‖ ≤ R → k z = g₁ z := fun z hz => if_pos hz
  have hk2 : ∀ z, R ≤ ‖z‖ → k z = M z := fun z hz => by
    rcases hz.eq_or_lt with h | h
    · rw [hk1 z h.ge, hMR z h.symm]
    · exact if_neg (not_le.2 h)
  have hkc : Continuous k := by
    refine continuous_if_le continuous_norm continuous_const g₁.continuous.continuousOn ?_
      fun z hz => (hMR z hz).symm
    exact (Complex.continuous_ofReal.comp (hNc.comp continuous_norm)).continuousOn.mul
      (continuous_subtype_val.comp_continuousOn (hG.comp_continuousOn
        ((((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)).continuousOn).prodMk
          (continuousOn_dir.mono fun z hz => hne z hz))))
  have hclosed : g₁ '' closedBall 0 R = closedBall 0 ρ := by
    rw [← closure_ball _ hR.ne', g₁.image_closure, hball, closure_ball _ hρ.ne']
  have hkb : Function.Bijective k := by
    refine ⟨fun z w h => ?_, fun u => ?_⟩
    · have hsmall : ∀ z, ‖z‖ ≤ R → ‖k z‖ ≤ ρ := fun z hz => by
        rw [hk1 z hz]
        exact mem_closedBall_zero_iff.1 (hclosed ▸ mem_image_of_mem g₁
          (mem_closedBall_zero_iff.2 hz))
      have hbig : ∀ z, R < ‖z‖ → ρ < ‖k z‖ := fun z hz => by
        rw [hk2 z hz.le, hMnorm z hz.le]
        exact hNR ▸ hNmono hz
      rcases le_or_gt ‖z‖ R with hz | hz <;> rcases le_or_gt ‖w‖ R with hw | hw
      · rw [hk1 z hz, hk1 w hw] at h
        exact g₁.injective h
      · have h1 := hbig w hw
        rw [← h] at h1
        linarith [hsmall z hz]
      · have h1 := hbig z hz
        rw [h] at h1
        linarith [hsmall w hw]
      · rw [hk2 z hz.le, hk2 w hw.le] at h
        have hn : ‖z‖ = ‖w‖ := hNmono.injective (by rw [← hMnorm z hz.le, ← hMnorm w hw.le, h])
        have hN0 : (N ‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
          ((hρ.trans (hNR ▸ hNmono hw)).ne')
        simp only [M, hn] at h
        have hd : dir z = dir w := (hGb _).1 (Circle.coe_injective (mul_left_cancel₀ hN0 h))
        rw [← norm_mul_dir (hne z hz.le), ← norm_mul_dir (hne w hw.le), hd, hn]
    · rcases le_or_gt ‖u‖ ρ with hu | hu
      · obtain ⟨z, hz, rfl⟩ := hclosed.symm ▸ mem_closedBall_zero_iff.2 hu
        exact ⟨z, hk1 z (mem_closedBall_zero_iff.1 hz)⟩
      obtain ⟨s, hs, hsu⟩ : ∃ s, R < s ∧ N s = ‖u‖ := by
        rcases le_or_gt B ‖u‖ with h | h
        · exact ⟨‖u‖, hRB.trans_le h, hNB _ h⟩
        · obtain ⟨s, hs, hsu⟩ := intermediate_value_Ioc hRB.le hNc.continuousOn
            (show ‖u‖ ∈ Ioc (N R) (N B) from ⟨hNR ▸ hu, (hNB B le_rfl).symm ▸ h.le⟩)
          exact ⟨s, hs.1, hsu⟩
      obtain ⟨ζ, hζ⟩ := (hGb (τ s)).2 (dir u)
      have hs0 : 0 < s := hR.trans hs
      have hn : ‖(s : ℂ) * ζ‖ = s := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      refine ⟨(s : ℂ) * ζ, ?_⟩
      rw [hk2 _ (hn.symm ▸ hs.le)]
      simp only [M, hn, dir_ofReal_mul hs0, hζ, hsu]
      exact norm_mul_dir (norm_pos_iff.1 (hρ.trans hu))
  obtain ⟨g₂, hg₂⟩ := exists_homeomorph_of_bijective hkc hkb
  refine ⟨g₂, fun z hz => (hg₂ z).trans (hk1 z hz), fun z hz => ?_⟩
  rw [hg₂, hk2 z (hRB.le.trans hz)]
  simp only [M, hNB _ hz, hτB _ hz, hG1]
  exact norm_mul_dir (hne z (hRB.le.trans hz))

/-- The end of a continuous family of homeomorphisms of the plane that starts at the identity
agrees on a compact set with a homeomorphism that fixes the points far out. -/
theorem exists_homeomorph_eqOn_fix_far (g : ℂ ≃ₜ ℂ) {Ψ : I → ℂ ≃ₜ ℂ}
    (hΨ : Continuous fun p : I × ℂ => Ψ p.1 p.2) (hΨ0 : ∀ z, Ψ 0 z = z) (hΨ1 : ∀ z, Ψ 1 z = g z)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ g' : ℂ ≃ₜ ℂ, EqOn g' g K ∧ ∃ B, ∀ z, B ≤ ‖z‖ → g' z = z := by
  obtain ⟨R, hR, hKR⟩ := (hK.insert (g.symm 0)).isBounded.subset_ball_lt 0 0
  have hJ : IsJordanCurve (g '' sphere 0 R) := (isJordanCurve_sphere hR).image g
  have hin : inside (g '' sphere 0 R) = g '' ball 0 R := by rw [inside_image, inside_sphere hR]
  have h0 : (0 : ℂ) ∈ inside (g '' sphere 0 R) := by
    rw [hin]
    exact ⟨_, hKR (mem_insert _ _), g.apply_symm_apply 0⟩
  obtain ⟨a, ha, hball⟩ : ∃ a > 0, closedBall (0 : ℂ) a ⊆ inside (g '' sphere 0 R) := by
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hJ.isOpen_inside 0 h0
    exact ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hδsub⟩
  obtain ⟨b, hb⟩ := hJ.isCompact.isBounded.subset_ball 0
  obtain ⟨H, hHc, hH0, hH1, -, hHout⟩ :=
    Surface.exists_isotopy_sphere_of_isJordanCurve hJ ha hball hb
  set ρ := 17 * a / 18 with hρdef
  have hρ : 0 < ρ := by positivity
  set g₁ : ℂ ≃ₜ ℂ := g.trans (H 1) with hg₁def
  have hg₁ : ∀ z, g₁ z = H 1 (g z) := fun z => rfl
  have hsphere : g₁ '' sphere 0 R = sphere 0 ρ := by
    show (fun z => H 1 (g z)) '' sphere 0 R = _
    rw [← image_image (H 1) g, hH1]
  have hg₁ball : g₁ '' ball 0 R = ball 0 ρ := by
    rw [← inside_sphere hR, ← inside_image, hsphere, inside_sphere hρ]
  have hmap : ∀ ζ : Circle, g₁ (R * ζ) = ρ * (dir (g₁ (R * ζ)) : ℂ) := fun ζ => by
    have h : ‖g₁ (R * ζ)‖ = ρ := mem_sphere_zero_iff_norm.1 (hsphere ▸ mem_image_of_mem g₁
      (mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le])))
    conv_rhs => rw [← h]
    exact (norm_mul_dir (norm_pos_iff.1 (h.symm ▸ hρ))).symm
  have hmap' : ∀ ζ : Circle, g₁.symm (ρ * ζ) = R * (dir (g₁.symm (ρ * ζ)) : ℂ) := fun ζ => by
    have hmem : (ρ : ℂ) * ζ ∈ g₁ '' sphere 0 R := by
      rw [hsphere, mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
    obtain ⟨z, hz, hze⟩ := hmem
    rw [← hze, g₁.symm_apply_apply]
    rw [mem_sphere_zero_iff_norm] at hz
    rw [← hz]
    exact (norm_mul_dir (norm_pos_iff.1 (hz.symm ▸ hR))).symm
  let θ : Circle ≃ₜ Circle :=
    { toFun := fun ζ => dir (g₁ (R * ζ))
      invFun := fun ζ => dir (g₁.symm (ρ * ζ))
      left_inv := fun ζ => by
        show dir (g₁.symm (ρ * (dir (g₁ (R * ζ)) : ℂ))) = ζ
        rw [← hmap, g₁.symm_apply_apply, dir_ofReal_mul hR]
      right_inv := fun ζ => by
        show dir (g₁ (R * (dir (g₁.symm (ρ * ζ)) : ℂ))) = ζ
        rw [← hmap', g₁.apply_symm_apply, dir_ofReal_mul hρ]
      continuous_toFun := continuousOn_dir.comp_continuous (by fun_prop) fun ζ h => by
        have := hmap ζ
        rw [mem_singleton_iff.1 h] at this
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero _) this.symm
      continuous_invFun := continuousOn_dir.comp_continuous (by fun_prop) fun ζ h => by
        have := hmap' ζ
        rw [mem_singleton_iff.1 h] at this
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') (Circle.coe_ne_zero _) this.symm }
  have hdeg : Circle.degree (θ : C(Circle, Circle)) = 1 := by
    refine degree_dir_eq_one (F := fun t z => H t (Ψ t z))
      (hHc.comp (continuous_fst.prodMk hΨ)) (fun t => (H t).injective.comp (Ψ t).injective)
      (fun z => by simp [hH0, hΨ0]) hR (ρ := ρ) (fun ζ => ?_) ?_ _ fun ζ => ?_
    · show ‖H 1 (Ψ 1 (R * ζ))‖ = ρ
      rw [hΨ1, ← hg₁, hmap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
    · show ‖H 1 (Ψ 1 0)‖ < ρ
      rw [hΨ1, ← hg₁]
      exact mem_ball_zero_iff.1 (hg₁ball ▸ mem_image_of_mem g₁ (mem_ball_self hR))
    · show dir (g₁ (R * ζ)) = dir (H 1 (Ψ 1 (R * ζ)))
      rw [hΨ1, hg₁]
  set B := max (max R ρ + 1) b
  obtain ⟨g₂, hg₂in, hg₂out⟩ := exists_homeomorph_collar g₁ hR hρ (B := B)
    (lt_max_of_lt_left (by linarith [le_max_left R ρ]))
    (lt_max_of_lt_left (by linarith [le_max_right R ρ])) hg₁ball θ hmap hdeg
  refine ⟨g₂.trans (H 1).symm, fun z hz => ?_, B, fun z hz => ?_⟩
  · show (H 1).symm (g₂ z) = g z
    rw [hg₂in z (mem_ball_zero_iff.1 (hKR (mem_insert_of_mem _ hz))).le, hg₁,
      Homeomorph.symm_apply_apply]
  · show (H 1).symm (g₂ z) = z
    rw [hg₂out z hz, Homeomorph.symm_apply_eq, hHout 1 z ((le_max_right _ _).trans hz)]

/-- The end of an isotopy of the plane agrees on a compact set with a homeomorphism that is the
identity near infinity. -/
theorem exists_homeomorph_eqOn_eventually_id (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : ∃ ψ : FoamCat.PlaneIsotopy, ∀ x, ψ.toFun 1 x = g x) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    ∃ g' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn g' g K ∧ ∀ᶠ x in cocompact (ℝ × ℝ), g' x = x := by
  obtain ⟨ψ, hψ⟩ := hg
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨g', hg', B, hB⟩ := exists_homeomorph_eqOn_fix_far (e.symm.trans (g.trans e))
    (Ψ := fun t => e.symm.trans ((ψ.toFun t).trans e))
    (e.continuous.comp (ψ.2.1.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (e.symm.continuous.comp continuous_snd))))
    (fun z => by
      show e (ψ.toFun 0 (e.symm z)) = z
      rw [show ψ.toFun 0 (e.symm z) = e.symm z from ψ.2.2 _, e.apply_symm_apply])
    (fun z => by
      show e (ψ.toFun 1 (e.symm z)) = e (g (e.symm z))
      rw [hψ])
    (hK.image e.continuous)
  refine ⟨e.trans (g'.trans e.symm), fun x hx => ?_, ?_⟩
  · show e.symm (g' (e x)) = g x
    rw [hg' (mem_image_of_mem e hx)]
    show e.symm (e (g (e.symm (e x)))) = g x
    simp
  · refine mem_cocompact.2 ⟨e ⁻¹' closedBall 0 B,
      e.isCompact_preimage.2 (isCompact_closedBall 0 B), fun x hx => ?_⟩
    have hx' : ¬ ‖e x‖ ≤ B := fun h => hx (mem_closedBall_zero_iff.2 h)
    show e.symm (g' (e x)) = x
    rw [hB _ (not_le.1 hx').le, e.symm_apply_apply]

end FloerLinks.SameLink
