/-
The linearised equation of the strip at a fold is onto.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldGauge

/-!
# Solving the linearised equation at a fold

In the frame of the lines the linearised equation of the strip at a fold consists of three scalar
equations.  The first two can be solved by functions that decay at both ends, and then the third one
by a function with a real limit at infinity.

## Main results

* `KnotContact.LineFamily.IsFold.isRegular_problem`: the linearised equation is onto.
-/

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate

noncomputable section

namespace KnotContact

namespace LineFamily

variable {F : LineFamily} {r b ϱ a ε : ℝ} {h : ℝ → ℝ} {J : Phase → Phase →L[ℝ] Phase}
  {u : ℂ → Phase} {G : ℂ → ℂ} {K : SpaceKnot} {p : Space} {x y : LinkChord K p}

/-- **The linearised equation of the strip at a fold is onto.** -/
theorem IsFold.isRegular_problem (hF : F.IsFold (conormalCone K ∪ fibreCone p) r b ϱ a ε h)
    (ha : 0 < a) (hp : ∀ s, K 0 s ≠ p) (hJ : IsCylindrical J) (hs : F.IsSplit J r b)
    (hG : F.IsOverLens r b ϱ a u G)
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J (fun _ : Fin 1 => 0) u (x.cylinder false)
      fun _ => y.cylinder false) :
    ((linkTarget K p J).problem (fun _ : Fin 1 => 0) u (x.radial J)).IsRegular := by
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  have hi : (linkTarget K p J).IsInvariant := isInvariant_linkTarget hJ
  have haϱ := hF.lt.trans hF.lt_radius
  have hF' := hF.toIsContact
  rintro f ⟨hf0, hfs, hfb, hft⟩
  change ∀ z ∉ puncturedHalf (fun _ : Fin 1 => (0 : ℝ)), f z = 0 at hf0
  change ContDiffOn ℝ ∞ f (puncturedHalf (fun _ : Fin 1 => (0 : ℝ))) at hfs
  replace hfb : IsExpDecaying (-1) fun w => conj (Complex.exp w) • f (Complex.exp w) := by
    have h1 := hfb (0 : Fin 1)
    change IsExpDecaying (-1) fun w => conj (Complex.exp w) • f ((0 : ℝ) + Complex.exp w) at h1
    simpa only [Complex.ofReal_zero, zero_add] using h1
  let A (w : ℂ) : Vec →L[ℝ] Vec := F.gauge (linkTarget K p J) ((lensMap ϱ a w, 0), (G w).im)
  have hAi {w : ℂ} (hw : w ∈ endStrip) : (A w).IsInvertible :=
    hF'.isInvertible_gauge hT (hF.lensMap_mem_ball ha hw)
  -- the right-hand side in the frame of the lines
  let φ (z : ℂ) : Vec := (A (halfLog z)).inverse (f z)
  have hinv := hF'.contDiffOn_inverse_gauge hT
  have hAs : ContDiffOn ℝ ∞ (fun w => (A w).inverse) endStrip := hF.contDiffOn_comp ha hG hinv
  have hL : ContDiffOn ℝ ∞ halfLog (upperHalf \ {0}) := fun z hz =>
    (LongAxisCapping.contDiffAt_halfLog hz.1 hz.2).contDiffWithinAt
  rw [puncturedHalf_zero] at hfs
  have hφs : ContDiffOn ℝ ∞ φ (upperHalf \ {0}) :=
    (hAs.comp hL fun z hz => halfLog_mem_endStrip hz.1).clm_apply hfs
  have hcs : ContDiffOn ℝ ∞ (fun w => conj (Complex.exp w) • f (Complex.exp w)) endStrip :=
    contDiff_conj_exp.contDiffOn.smul (hfs.comp Complex.contDiff_exp.contDiffOn mapsTo_exp_sdiff)
  have hφe {w : ℂ} (hw : w ∈ endStrip) : conj (Complex.exp w) • φ (Complex.exp w) =
      (A w).inverse (conj (Complex.exp w) • f (Complex.exp w)) := by
    rw [eq_comm, (hAi hw).inverse_apply_eq, hF'.gauge_smul hT hJ hs (hF.lensMap_mem_ball ha hw)
      (hG.im_mem w hw)]
    simp only [φ, halfLog_exp hw.1 hw.2]
    rw [(hAi hw).self_apply_inverse]
  have hφ' : IsSmallAtEnds fun z => conj z • φ z := by
    refine (isSmallAtEnds_iff (Complex.conjCLE.contDiff.contDiffOn.smul hφs)).2 ⟨?_, ?_⟩
    · refine ((hF.isEndBounded_comp ha hG (.inl rfl) (x.isCylinderMap false) hu.asymptotic_top
        hinv).clm_apply (.inl rfl) hft (R := 0) (hcs.mono inter_subset_left)).congr (R := 0)
          fun w hw _ => hφe hw
    · refine ((hF.isEndBounded_comp ha hG (.inr rfl) (y.isCylinderMap false)
        (by simpa using hu.asymptotic 0) hinv).clm_apply (.inr rfl) hfb (R := 0)
          (hcs.mono inter_subset_left)).congr (R := 0) fun w hw _ => hφe hw
  have hφ (i : Fin 3) : IsSmallAtEnds fun z => conj z * φ z i :=
    ⟨hφ'.1.clm_comp (.proj i), hφ'.2.clm_comp (.proj i)⟩
  -- the first two coordinates
  obtain ⟨v₀, hv₀s, hv₀b, hv₀e, hv₀⟩ := exists_lens_solution ha haϱ (contDiffOn_pi.1 hφs 0) (hφ 0)
  have hε := abs_le.1 hF.abs_eq_one.le
  obtain ⟨v₁, ρ₁, hv₁s, hρ₁, hv₁b, hv₁e, hv₁0, hv₁1⟩ := LongAxisCapping.exists_coordinate_solution
    (a := 1 / 2 - ε / 4) (by linarith) (by linarith) one_ne_zero (contDiffOn_pi.1 hφs 1) (hφ 1).1
      (hφ 1).2
  rw [hρ₁ (by linarith)] at hv₁1
  -- the coupling of the first and the third coordinate
  let Ψ (q : (ℂ × ℂ) × ℝ) : ℂ := F.density q.1.1.re *
    conj ((Real.arcsin (a / ϱ) / Real.pi : ℝ) / (2 * a) * ((a + q.1.1) * (a - q.1.1)))
  have hΨ : ContDiffOn ℝ ∞ Ψ (ball 0 r ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : (ℂ × ℂ) × ℝ => F.density q.1.1.re) (ball 0 r ×ˢ univ) :=
      hF.contDiffOn_density.comp (Complex.reCLM.contDiff.comp contDiff_fst.fst).contDiffOn
        fun q hq => abs_lt.1 (((Complex.abs_re_le_norm _).trans (norm_fst_le q.1)).trans_lt
          (mem_ball_zero_iff.1 hq.1))
    have h2 : ContDiff ℝ ∞ fun q : (ℂ × ℂ) × ℝ => (Real.arcsin (a / ϱ) / Real.pi : ℝ) / (2 * a) *
      ((a + q.1.1) * (a - q.1.1)) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).mul
      (Complex.conjCLE.contDiff.comp h2).contDiffOn
  let D (w : ℂ) : ℂ := Ψ ((lensMap ϱ a w, 0), (G w).im)
  have hD {w : ℂ} (hw : w ∈ endStrip) :
      D w = F.density (lensMap ϱ a w).re * conj (deriv (lensMap ϱ a) w) := by
    rw [(lensMap_relations ha haϱ hw).1.deriv]
  have hDs : ContDiffOn ℝ ∞ (fun z => D (halfLog z)) (upperHalf \ {0}) :=
    (hF.contDiffOn_comp ha hG hΨ).comp hL fun z hz => halfLog_mem_endStrip hz.1
  have hDv : IsSmallAtEnds fun z => D (halfLog z) * v₀ z := by
    have hv := (isSmallAtEnds_iff hv₀s).1 hv₀
    have hvs : ContDiffOn ℝ ∞ (fun w => v₀ (Complex.exp w)) endStrip :=
      hv₀s.comp Complex.contDiff_exp.contDiffOn mapsTo_exp_sdiff
    refine (isSmallAtEnds_iff (hDs.mul hv₀s)).2 ⟨?_, ?_⟩
    · refine (((hF.isEndBounded_comp ha hG (.inl rfl) (x.isCylinderMap false) hu.asymptotic_top
        hΨ).clm_comp (ContinuousLinearMap.mul ℝ ℂ)).clm_apply (.inl rfl) hv.1 (R := 0)
          (hvs.mono inter_subset_left)).congr (R := 0) fun w hw _ => ?_
      rw [halfLog_exp hw.1 hw.2]
      rfl
    · refine (((hF.isEndBounded_comp ha hG (.inr rfl) (y.isCylinderMap false)
        (by simpa using hu.asymptotic 0) hΨ).clm_comp (ContinuousLinearMap.mul ℝ ℂ)).clm_apply
          (.inr rfl) hv.2 (R := 0) (hvs.mono inter_subset_left)).congr (R := 0) fun w hw _ => ?_
      rw [halfLog_exp hw.1 hw.2]
      rfl
  have hcs' : ContDiffOn ℝ ∞ (fun z : ℂ => conj z⁻¹) (upperHalf \ {0}) :=
    Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_id.inv fun z hz => hz.2)
  have hφ₂ : IsSmallAtEnds fun z => conj z * (φ z 2 + D (halfLog z) * conj z⁻¹ * v₀ z) :=
    ((hφ 2).add hDv).congr fun z _ hz0 => by
      have h1 : conj z * conj z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
      linear_combination D (halfLog z) * v₀ z * h1
  obtain ⟨v₂, ρ₂, hv₂s, -, hv₂b, hv₂e, hv₂0, hv₂1⟩ := LongAxisCapping.exists_coordinate_solution
    (a := 0) le_rfl one_pos one_ne_zero (φ := fun z => φ z 2 + D (halfLog z) * conj z⁻¹ * v₀ z)
      ((contDiffOn_pi.1 hφs 2).add ((hDs.mul hcs').mul hv₀s)) hφ₂.1 hφ₂.2
  let η (z : ℂ) : Vec := ![v₀ z, v₁ z, v₂ z]
  have hηs : ContDiffOn ℝ ∞ η (upperHalf \ {0}) := contDiffOn_pi.2 fun i => by
    fin_cases i
    exacts [hv₀s, hv₁s, hv₂s]
  refine ⟨F.lensField (linkTarget K p J) ϱ a G η, hF.lensField_mem_discSections ha hp hJ hG hu
    (puncturedHalf_zero ▸ hηs) (fun s hs0 => ⟨hv₀b s hs0, ?_, ?_⟩) (ρ := ρ₂) ?_ ?_, 0, ?_⟩
  · obtain ⟨k, hk⟩ := hv₁b s hs0
    exact ⟨k, by rw [← one_mul (Complex.exp _)]; exact hk⟩
  · obtain ⟨k, hk⟩ := hv₂b s hs0
    exact ⟨k, hk.trans (by simp)⟩
  · refine isExpDecaying_neg_one_of_flip (LongAxisCapping.isExpBelow_pi fun i => ?_)
    fin_cases i
    exacts [hv₀.2, hv₁0, hv₂0]
  · refine (isExpBelow_zero_iff.1 (LongAxisCapping.isExpBelow_pi fun i => ?_)).2
    fin_cases i
    · simpa [η] using hv₀.1
    · simpa [η] using hv₁1
    · simpa [η] using hv₂1
  · have h0 : ∑ j, (0 : Fin (1 * 2) → ℝ) j • ((linkTarget K p J).problem (fun _ : Fin 1 => 0) u
        (x.radial J)).image j = 0 := by simp
    refine (congrArg (_ + ·) h0).trans ((add_zero _).trans (funext fun z => ?_))
    by_cases hz : z ∈ puncturedHalf fun _ : Fin 1 => 0
    · have hz' : z ∈ upperHalf \ {0} := puncturedHalf_zero ▸ hz
      have hd {f : ℂ → Vec} (hf : ContDiffOn ℝ ∞ f (upperHalf \ {0})) :
          DifferentiableWithinAt ℝ f upperHalf z :=
        ((hf z hz').differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hz'.2))
      have hη (i : Fin 3) (v : ℂ) : fderivWithin ℝ η upperHalf z v i =
          fderivWithin ℝ (fun z => η z i) upperHalf z v := by
        rw [((hasFDerivWithinAt_pi'.1 (hd hηs).hasFDerivWithinAt) i).fderivWithin
          (uniqueDiffOn_upperHalf z hz.1)]
        rfl
      refine (hF.dbarOperator_lensField ha hT hi hJ hs hG hu hz (hd hηs)).trans ?_
      have h1 : φ z = fderivWithin ℝ η upperHalf z 1 + Complex.I • fderivWithin ℝ η upperHalf z
          Complex.I - Pi.single 2 (F.density (lensMap ϱ a (halfLog z)).re *
            conj (deriv (lensMap ϱ a) (halfLog z) * z⁻¹) * η z 0) := by
        have h2 := hv₂e z hz'.1 hz'.2
        rw [hD (halfLog_mem_endStrip hz.1)] at h2
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hη]
        fin_cases i
        · simpa [η] using (hv₀e z hz'.1 hz'.2).symm
        · simpa [η] using (hv₁e z hz'.1 hz'.2).symm
        · simp [η] at h2 ⊢
          linear_combination -h2
      rw [← h1]
      exact (hAi (halfLog_mem_endStrip hz.1)).self_apply_inverse (f z)
    · exact (if_neg hz).trans (hf0 z hz).symm

end LineFamily

end KnotContact

end
