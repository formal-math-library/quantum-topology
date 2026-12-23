import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.SectionEmbedding

/-!
# Decay in the strip without the origin

A map on the strip without the origin that is real on the edges and decays exponentially with its
first derivative at the two ends, and in the coordinates of the third corner there, gives a section
of class `W^{1,p}`.  The bounds are only needed in the open strip and late at each end.

## Main results

* `hasPuncturedDecay_of_ends`: the decay in the coordinates of the section.
-/

open Set Filter Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence FarFloer.Signs
open scoped ContDiff Real Topology

noncomputable section

namespace Published2.Links.HolomorphicPolygon

variable {d : ℕ}

/-- A map that is smooth near an end of the strip, and decays exponentially with its derivative late
in the open strip, does so up to the edges and from any positive time on. -/
private theorem exists_decay {g : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ}
    (hg : ContDiffOn ℝ ∞ g (Orientation.endRegion σ 0)) {K k R : ℝ} (hk : 0 < k)
    (h : ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖g q‖ ≤ K * Real.exp (-k * |q.2|) ∧ ‖fderiv ℝ g q‖ ≤ K * Real.exp (-k * |q.2|))
    {a : ℝ} (ha : 0 < a) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ x ∈ strip, a ≤ ((σ : ℤ) : ℝ) * x.2 →
      ‖g x‖ ≤ K' * Real.exp (-k * |x.2|) ∧
        ‖fderivWithin ℝ g strip x‖ ≤ K' * Real.exp (-k * |x.2|) := by
  have hcont := hg.continuousOn
  have hcont' : ContinuousOn (fun x => fderivWithin ℝ g strip x) (Orientation.endRegion σ 0) :=
    ((hg.fderivWithin (uniqueDiffOn_endRegion σ 0) (m := 0) (by simp)).continuousOn).congr
      fun x hx => (fderivWithin_inter ((isOpen_end σ 0).mem_nhds hx.2)).symm
  have hband : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-(max (R + 1) a)) (max (R + 1) a)) ∩
      {x : ℝ × ℝ | a ≤ ((σ : ℤ) : ℝ) * x.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_const.mul continuous_snd))
  have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (-(max (R + 1) a)) (max (R + 1) a)) ∩
      {x : ℝ × ℝ | a ≤ ((σ : ℤ) : ℝ) * x.2} ⊆ Orientation.endRegion σ 0 := fun x hx =>
    ⟨⟨hx.1.1, mem_univ _⟩, ha.trans_le hx.2⟩
  obtain ⟨D, hD⟩ := hband.exists_bound_of_continuousOn (hcont.mono hsub)
  obtain ⟨D', hD'⟩ := hband.exists_bound_of_continuousOn (hcont'.mono hsub)
  set K' := max |K| ((max |D| |D'|) * Real.exp (k * max (R + 1) a))
  refine ⟨K', le_max_of_le_left (abs_nonneg K), fun x hx hxa => ?_⟩
  have habs : |x.2| = ((σ : ℤ) : ℝ) * x.2 := by
    have hx0 : 0 < ((σ : ℤ) : ℝ) * x.2 := ha.trans_le hxa
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hx0 ⊢ <;> linarith
  rcases lt_or_ge (max (R + 1) a) |x.2| with hfar | hnear
  · set U : Set (ℝ × ℝ) := {q | max R 0 < ((σ : ℤ) : ℝ) * q.2}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul continuous_snd)
    have hxU : x ∈ U := by
      have h₁ := (le_max_left (R + 1) a).trans_lt hfar
      exact max_lt (by linarith) (ha.trans_le hxa)
    have hcl : x ∈ closure (U ∩ openStrip) :=
      hU.inter_closure ⟨hxU, by
        rwa [openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]⟩
    have hsubU : U ∩ openStrip ⊆ Orientation.endRegion σ 0 := fun q hq =>
      ⟨TR.openStrip_subset_strip hq.2, (le_max_right R 0).trans_lt hq.1⟩
    have hxe : x ∈ Orientation.endRegion σ 0 := ⟨hx, ha.trans_le hxa⟩
    have hexp : Continuous fun q : ℝ × ℝ => K' * Real.exp (-k * |q.2|) := by fun_prop
    have hK : ∀ q : ℝ × ℝ, K * Real.exp (-k * |q.2|) ≤ K' * Real.exp (-k * |q.2|) := fun q =>
      mul_le_mul_of_nonneg_right ((le_abs_self K).trans (le_max_left _ _)) (Real.exp_nonneg _)
    refine ⟨ContinuousWithinAt.closure_le hcl ((hcont x hxe).mono hsubU).norm
        hexp.continuousWithinAt fun q hq => ?_,
      ContinuousWithinAt.closure_le hcl ((hcont' x hxe).mono hsubU).norm
        hexp.continuousWithinAt fun q hq => ?_⟩
    · exact (h q hq.2 ((le_max_left R 0).trans hq.1.le)).1.trans (hK q)
    · rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hq.2)
        TR.openStrip_subset_strip)]
      exact (h q hq.2 ((le_max_left R 0).trans hq.1.le)).2.trans (hK q)
  · have hx' : x ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-(max (R + 1) a)) (max (R + 1) a)) ∩
        {x : ℝ × ℝ | a ≤ ((σ : ℤ) : ℝ) * x.2} := ⟨⟨hx.1, abs_le.1 hnear⟩, hxa⟩
    have hb : max |D| |D'| ≤ K' * Real.exp (-k * |x.2|) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by nlinarith))
    exact ⟨(hD x hx').trans (((le_abs_self D).trans (le_max_left _ _)).trans hb),
      (hD' x hx').trans (((le_abs_self D').trans (le_max_right _ _)).trans hb)⟩

/-- Early points in the coordinates of the third corner are near the origin of the strip. -/
private theorem cornerSize_cornerPoint_lt {q : ℝ × ℝ} (hq : q.2 ≤ -3) :
    cornerSize 0 (equivRealProdCLM.symm (cornerPoint q)) < 1 / 256 := by
  have hq0 : q.2 < 0 := by linarith
  have hR : 64 ≤ ‖halfPlanePoint q‖ := by
    rw [norm_halfPlanePoint]
    refine le_trans ?_ (Real.exp_le_exp.2 (show 3 * π ≤ -(π * q.2) by nlinarith [Real.pi_pos]))
    rw [show (3 : ℝ) * π = ((3 : ℕ) : ℝ) * π by norm_num, Real.exp_nat_mul]
    refine le_trans (by norm_num : (64 : ℝ) ≤ 4 ^ 3) (pow_le_pow_left₀ (by norm_num) ?_ 3)
    linarith [Real.add_one_le_exp π, Real.pi_gt_three]
  have hw : 63 ≤ ‖halfPlanePoint q + 1‖ := by
    have := norm_sub_norm_le (halfPlanePoint q) (-1)
    rw [norm_neg, norm_one, sub_neg_eq_add] at this
    linarith
  have h2 : (2 / ‖halfPlanePoint q + 1‖) ≤ 2 / 63 := by gcongr
  have h3 : (2 / ‖halfPlanePoint q + 1‖) ^ 2 ≤ (2 / 63 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  rw [cornerSize_zero, halfPlanePoint_cornerPoint hq0,
    div_sub_one (FarFloer.ContactIndependence.add_one_ne_zero hq0), norm_div,
    show halfPlanePoint q - 1 - (halfPlanePoint q + 1) = -2 by ring, norm_neg, Complex.norm_ofNat]
  norm_num at h3
  linarith

/-- **Decay.**  A map on the strip without the origin that is real on the edges, and decays
exponentially with its first derivative late in the open strip at both ends and early in the
coordinates of the third corner, decays in the sense of the sections of class `W^{1,p}`. -/
theorem hasPuncturedDecay_of_ends {f : ℝ × ℝ → Fin d → ℂ} (hf : ContDiffOn ℝ ∞ f triangleStrip)
    (hre : ∀ t : ℝ, f (0, t) ∈ realVectors d ∧ f (1, t) ∈ realVectors d) {K k R : ℝ} (hk : 0 < k)
    (hend : ∀ σ : ℤˣ, ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖f q‖ ≤ K * Real.exp (-k * |q.2|) ∧ ‖fderiv ℝ f q‖ ≤ K * Real.exp (-k * |q.2|))
    (hcorner : ∀ q ∈ openStrip, R ≤ -q.2 → ‖f (cornerPoint q)‖ ≤ K * Real.exp (-k * |q.2|) ∧
      ‖fderiv ℝ (f ∘ cornerPoint) q‖ ≤ K * Real.exp (-k * |q.2|)) :
    ∃ K' k', 0 ≤ K' ∧ 0 < k' ∧ Punctured.HasPuncturedDecay ({0} : Finset ℝ) K' k' f := by
  obtain ⟨K₁, hK₁, h₁⟩ :=
    exists_decay (hf.mono (endRegion_subset_triangleStrip 1)) hk (hend 1) one_pos
  obtain ⟨K₂, hK₂, h₂⟩ :=
    exists_decay (hf.mono (endRegion_subset_triangleStrip (-1))) hk (hend (-1)) one_pos
  have hv : ContDiffOn ℝ ∞ (f ∘ cornerPoint) (Orientation.endRegion (-1) 0) :=
    hf.comp (contDiffOn_cornerPoint.mono fun q hq => by simpa using hq.2) mapsTo_cornerPoint
  obtain ⟨K₃, hK₃, h₃⟩ := exists_decay hv hk (fun q hq hR => hcorner q hq (by simpa using hR))
    (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨S, hS, hSs, hcases⟩ := triangle_cases 3
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hf.continuousOn.mono hSs)
  obtain ⟨D', hD'⟩ := hS.exists_bound_of_continuousOn (f := fun x => fderivWithin ℝ f strip x)
    (((hf.fderivWithin uniqueDiffOn_triangleStrip (m := 0) (by simp)).continuousOn.congr
      fun x hx => (fderivWithin_triangleStrip f hx).symm).mono hSs)
  obtain ⟨T, hT⟩ := hS.exists_bound_of_continuousOn (f := fun x : ℝ × ℝ => x.2)
    continuous_snd.continuousOn
  set K' := max (max K₁ K₂) (max (4 * K₃) (max |D| |D'| * Real.exp (k * |T|)))
  have hK0 : 0 ≤ K' := le_max_of_le_left (le_max_of_le_left hK₁)
  have hweak : ∀ {a A t : ℝ}, a ≤ A * Real.exp (-k * |t|) → A ≤ K' → a ≤ K' * Real.exp (-k * |t|) :=
    fun ha hA => ha.trans (mul_le_mul_of_nonneg_right hA (Real.exp_nonneg _))
  refine ⟨K', k, hK0, hk, ⟨?_, fun x hx he' => ?_, fun x hx hbig => ?_, fun c hcm y hy hdeep => ?_⟩⟩
  · rw [puncturedStrip_zero]
    exact hf.of_le (by exact_mod_cast le_top)
  · intro i
    rcases he' with h | h
    · rw [show x = (0, x.2) from Prod.ext h rfl]
      exact (hre x.2).1 i
    · rw [show x = (1, x.2) from Prod.ext h rfl]
      exact (hre x.2).2 i
  · rw [puncturedStrip_zero] at hx
    rcases hcases x hx with hm | ht | ⟨q, -, hq0, hq, rfl⟩
    · have hb : max |D| |D'| ≤ K' * Real.exp (-k * |x.2|) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_nonneg _))
        rw [mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
        have := (Real.norm_eq_abs x.2 ▸ hT x hm).trans (le_abs_self T)
        nlinarith
      exact ⟨(hD x hm).trans (((le_abs_self D).trans (le_max_left _ _)).trans hb),
        (hD' x hm).trans (((le_abs_self D').trans (le_max_right _ _)).trans hb)⟩
    · rcases le_abs.1 ht with h | h
      · exact (h₁ x hx.1 (by simp; linarith)).imp
          (hweak · ((le_max_left _ _).trans (le_max_left _ _)))
          (hweak · ((le_max_left _ _).trans (le_max_left _ _)))
      · exact (h₂ x hx.1 (by simp; linarith)).imp
          (hweak · ((le_max_right _ _).trans (le_max_left _ _)))
          (hweak · ((le_max_right _ _).trans (le_max_left _ _)))
    · exact absurd (hbig 0 (Finset.mem_singleton_self 0)) (cornerSize_cornerPoint_lt hq).not_ge
  · obtain rfl := Finset.mem_singleton.1 hcm
    have hy2 : y.2 ≤ -(1 / 8) := by
      by_contra h
      have h' : Real.exp (-1) < Real.exp (2 * π * y.2) :=
        Real.exp_lt_exp.2 (by nlinarith [Real.pi_lt_four, Real.pi_pos, not_le.1 h])
      have : (1 / 16 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith
    obtain ⟨hs, hle, hcp, a, ha, hd⟩ := sideCoordinate_spec hy (by linarith : y.2 < 0)
    set q := holoMap sideCoordinate y
    have hq : q.2 < 0 := by linarith
    obtain ⟨b₀, b₁⟩ := h₃ q hs (by simp; linarith)
    have hexp : Real.exp (-k * |q.2|) ≤ Real.exp (k * y.2) := by
      refine Real.exp_le_exp.2 ?_
      rw [abs_of_neg hq]
      nlinarith
    have hK3 : 4 * K₃ ≤ K' := (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · rw [← hcp]
      exact b₀.trans (mul_le_mul (by linarith) hexp (Real.exp_nonneg _) hK0)
    · have hopen : IsOpen {z : ℝ × ℝ | z.2 < 0} := isOpen_lt continuous_snd continuous_const
      have hev : (fun w => f (holoMap (cornerInv 0) w)) =ᶠ[𝓝[strip] y]
          (f ∘ cornerPoint) ∘ holoMap sideCoordinate :=
        mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds (by simp; linarith)))
          fun z hz => congrArg f (sideCoordinate_spec hz.1 hz.2).2.2.1.symm
      have hdv : DifferentiableWithinAt ℝ (f ∘ cornerPoint) strip q :=
        (differentiableWithinAt_inter ((isOpen_end (-1) 0).mem_nhds (by simp; linarith))).1
          ((hv q ⟨hs, by simp; linarith⟩).differentiableWithinAt (by simp))
      have hcomp : HasFDerivWithinAt ((f ∘ cornerPoint) ∘ holoMap sideCoordinate)
          ((fderivWithin ℝ (f ∘ cornerPoint) strip q).comp (planeMul a)) strip y :=
        (hasFDerivWithinAt_inter (hopen.mem_nhds (by simp; linarith))).1
          (hdv.hasFDerivWithinAt.comp y hd.hasFDerivWithinAt
            fun z hz => (sideCoordinate_spec hz.1 hz.2).1)
      rw [hev.fderivWithin_eq (by simp [q, hcp]), hcomp.fderivWithin (TR.uniqueDiffOn_strip y hy)]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul b₁ ((Punctured.norm_planeMul_le a).trans (by linarith : 2 * ‖a‖ ≤ 4))
        (norm_nonneg _) (mul_nonneg hK₃ (Real.exp_nonneg _))).trans ?_
      rw [mul_comm, ← mul_assoc]
      exact mul_le_mul hK3 hexp (Real.exp_nonneg _) hK0

end Published2.Links.HolomorphicPolygon
