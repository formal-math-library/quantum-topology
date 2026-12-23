/-
Paths of changes of frame of framed strips.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Compare
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeHomotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Paths of changes of frame

A change of a strip without punctures, defined on the closed strip, is a change for any punctures,
since the coordinate at a puncture has derivative tending to zero.  Every change is joined by a
segment to one that is the identity deep in all ends, and that one, as a change of the strip, is
joined to the identity; both paths are continuous uniformly with the scaled derivatives.

## Main definitions

* `FloerTheory.RectangleSigns.IsChangePath`: uniformly continuous paths of changes.

## Main results

* `FloerTheory.RectangleSigns.isStripChange_of_isChange`: changes of the strip are changes.
* `FloerTheory.RectangleSigns.IsStripChange.exists_paths`: two paths from a change to the identity.
-/

open Complex (equivRealProdCLM)
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Real ContDiff Topology Manifold

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {C : Finset ℝ} {M : ℝ × ℝ → RealLinearMaps d}

/-- Deep in the coordinate at a puncture the point tends to the puncture and the derivative of
the coordinate to zero. -/
theorem tendsto_cornerInv (c s : ℝ) :
    Tendsto (holoMap (cornerInv c)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 (0, c)) ∧
      Tendsto (fun w => (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)))⁻¹)
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 0) := by
  set e : ℝ × ℝ → ℂ := fun w => Complex.exp (-(π * Complex.I * equivRealProdCLM.symm w))
  have he : Tendsto e ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_atBot.comp
      ((tendsto_snd).const_mul_atBot Real.pi_pos)).congr fun w => ?_)
    simp [e, Complex.norm_exp, Complex.equivRealProdCLM_symm_apply]
  have hlog : Tendsto (fun w => Complex.log (1 - e w) / (π * Complex.I))
      ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 0) := by
    have h1 : Tendsto (fun w => 1 - e w) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 1) := by
      simpa using he.const_sub 1
    simpa using ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1).div_const
      ((π : ℂ) * Complex.I)
  refine ⟨?_, ?_⟩
  · have h := (equivRealProdCLM.continuous.tendsto _).comp (hlog.const_add ((c : ℂ) * Complex.I))
    rw [show equivRealProdCLM ((c : ℂ) * Complex.I + 0) = ((0 : ℝ), c) by
      simp [Complex.equivRealProdCLM_apply]] at h
    exact h
  · have h : Tendsto (fun w => e w / (1 - e w)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 0) := by
      have := he.div (he.const_sub 1) (by simp)
      simpa [Pi.div_def] using this
    refine h.congr' ?_
    filter_upwards [he.eventually_ne zero_ne_one] with w hw
    rw [cornerDeriv, holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerExp_cornerInv hw,
      inv_div, sub_sub_cancel]

/-- The derivative in the operator norm is bounded by its two columns. -/
theorem norm_le_columns {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × ℝ →L[ℝ] F) : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [show L u = u.1 • L (1, 0) + u.2 • L (0, 1) by rw [← map_smul, ← map_smul, ← map_add]; simp,
    add_mul, mul_comm _ ‖u‖, mul_comm _ ‖u‖]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
  exacts [mul_le_mul_of_nonneg_right (norm_fst_le u) (norm_nonneg _),
    mul_le_mul_of_nonneg_right (norm_snd_le u) (norm_nonneg _)]

/-- **A change of the strip is a change for any punctures.** -/
theorem isStripChange_of_isChange (hC : IsSpaced C) (hM : IsChange M) : IsStripChange C M := by
  obtain ⟨R, hR⟩ := exists_puncturedStrip_far hC
  have hend : ∀ (σ : ℤˣ) (l : Filter ℝ), Tendsto (fun t => ((σ : ℤ) : ℝ) * t) l atTop →
      IsChangeEnd l M := fun σ l hl s hs => by
    refine ⟨Metric.tendsto_nhds.2 fun ε hε => ?_,
      (Metric.tendsto_nhds (α := ℝ × ℝ →L[ℝ] RealLinearMaps d)).2 fun ε hε => ?_⟩
    · obtain ⟨T, hT⟩ := (hM.endLimit σ).exists_norm_sub_le (half_pos hε)
      filter_upwards [prod_mem_prod self_mem_nhdsWithin (hl (Ici_mem_atTop T))] with w hw
      rw [dist_eq_norm]
      linarith [hT w ⟨hw.1, trivial⟩ hw.2]
    · obtain ⟨T, hT⟩ := ((hM.endLimit σ).fderivWithin_apply (1, 0)).exists_norm_sub_le
        (show 0 < ε / 3 by positivity)
      obtain ⟨T', hT'⟩ := ((hM.endLimit σ).fderivWithin_apply (0, 1)).exists_norm_sub_le
        (show 0 < ε / 3 by positivity)
      filter_upwards [prod_mem_prod self_mem_nhdsWithin (hl (Ici_mem_atTop (max T T')))] with w hw
      have h1 := hT w ⟨hw.1, trivial⟩ ((le_max_left _ _).trans hw.2)
      have h2 := hT' w ⟨hw.1, trivial⟩ ((le_max_right _ _).trans hw.2)
      simp only [derivWithin_fun_const, Pi.zero_apply, smul_zero, sub_zero] at h1 h2
      rw [dist_zero_right (E := ℝ × ℝ →L[ℝ] RealLinearMaps d)]
      linarith [norm_le_columns (fderivWithin ℝ M strip w)]
  refine ⟨hM.contDiffOn.mono fun x hx => hx.1, fun x hx => ⟨hM.isUnit x hx.1, hM.commute x hx.1⟩,
    fun x hx => hM.edge x hx.1, hend 1 atTop (by simp [← Function.id_def, tendsto_id]),
    hend (-1) atBot (by simpa using tendsto_neg_atBot_atTop), fun c hc s hs => ?_⟩
  obtain ⟨hW, hk⟩ := tendsto_cornerInv c s
  have h0 : ((0 : ℝ), c) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, trivial⟩
  have hev : ∀ᶠ w in (𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot,
      w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-R) := prod_mem_prod self_mem_nhdsWithin (Iio_mem_atBot _)
  have hm : MapsTo (holoMap (cornerInv c)) (Icc (0 : ℝ) 1 ×ˢ Iio (-R))
      (Punctured.puncturedStrip C) := fun w hw => ((hR w ⟨hw.1, trivial⟩).2 c hc hw.2).1
  have hW' : Tendsto (holoMap (cornerInv c)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot)
      (𝓝[strip] ((0 : ℝ), c)) :=
    tendsto_nhdsWithin_iff.2 ⟨hW, hev.mono fun w hw => (hm hw).1⟩
  refine ⟨?_, ?_⟩
  · have := (hM.contDiffOn.continuousOn _ h0).tendsto.comp hW'
    rwa [hM.edge _ h0 (Or.inl rfl)] at this
  · obtain ⟨B, hB⟩ := hM.exists_bound_fderivWithin (1, 0)
    obtain ⟨B', hB'⟩ := hM.exists_bound_fderivWithin (0, 1)
    refine squeeze_zero_norm' (E := ℝ × ℝ →L[ℝ] RealLinearMaps d) ?_ (by
      simpa [-norm_inv] using ((hk.norm.const_mul (2 : ℝ)).const_mul (|B| + |B'|)))
    filter_upwards [hev] with w hw
    rw [(fderivWithin_endField isOpen_Iio hw ((hR w ⟨hw.1, trivial⟩).2 c hc hw.2).2 hm
      (hM.contDiffOn.mono fun x hx => hx.1)).2]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_
      (Punctured.norm_planeMul_le _) (norm_nonneg _) (by positivity))
    exact (norm_le_columns _).trans
      (add_le_add ((hB _ (hm hw).1).trans (le_abs_self B))
        ((hB' _ (hm hw).1).trans (le_abs_self B')))

/-- A path of changes that is continuous uniformly on the open strip with the scaled
derivatives. -/
structure IsChangePath (C : Finset ℝ) (Q : ℝ → ℝ × ℝ → RealLinearMaps d) : Prop where
  change : ∀ σ ∈ Icc (0 : ℝ) 1, IsStripChange C (Q σ)
  uniform : ∀ σ₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] σ₀, ∀ x ∈ openStrip,
    ‖Q σ x - Q σ₀ x‖ ≤ ε ∧ Punctured.scale C x * ‖fderiv ℝ (Q σ) x - fderiv ℝ (Q σ₀) x‖ ≤ ε

/-- A path of changes of the strip is a path of changes. -/
theorem isChangePath_of_joined (hC : IsSpaced C) {Q : ℝ → ℝ × ℝ → RealLinearMaps d}
    (hQ : ∀ σ ∈ Icc (0 : ℝ) 1, IsChange (Q σ)) (hc : IsSupContinuousC1 Q (Icc 0 1)) :
    IsChangePath C Q := by
  refine ⟨fun σ hσ => isStripChange_of_isChange hC (hQ σ hσ), fun σ₀ hσ₀ ε hε => ?_⟩
  filter_upwards [hc.1 σ₀ hσ₀ ε hε, hc.2 (1, 0) σ₀ hσ₀ (ε / 2) (half_pos hε),
    hc.2 (0, 1) σ₀ hσ₀ (ε / 2) (half_pos hε)] with σ h h1 h2 x hx
  have hxs : x ∈ strip := ⟨Ioo_subset_Icc_self hx.1, trivial⟩
  have hn : strip ∈ 𝓝 x := mem_of_superset (isOpen_openStrip.mem_nhds hx)
    fun y hy => ⟨Ioo_subset_Icc_self hy.1, trivial⟩
  refine ⟨h x hxs, (mul_le_of_le_one_left (norm_nonneg (fderiv ℝ (Q σ) x - fderiv ℝ (Q σ₀) x))
    (Punctured.scale_spec C x).2.1).trans ?_⟩
  have e1 := h1 x hxs
  have e2 := h2 x hxs
  rw [fderivWithin_of_mem_nhds hn, fderivWithin_of_mem_nhds hn, ← sub_apply] at e1 e2
  linarith [norm_le_columns (fderiv ℝ (Q σ) x - fderiv ℝ (Q σ₀) x)]

/-- A change is near one deep in every end. -/
theorem IsStripChange.exists_compact_far (hC : IsSpaced C) (hM : IsStripChange C M) :
    ∃ S : Set (ℝ × ℝ), IsCompact S ∧ (∀ x ∈ S, ∀ c ∈ C,
      cornerSize c (equivRealProdCLM.symm x) ≠ 0) ∧
      ∀ x ∈ Punctured.puncturedStrip C, x ∉ S → ‖M x - 1‖ < 1 / 2 := by
  classical
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  have hev : ∀ {l : Filter ℝ} {N : ℝ × ℝ → RealLinearMaps d}, IsChangeEnd l N →
      ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖N (s, t) - 1‖ < 1 / 2 := fun hN =>
    eventually_norm_sub_lt_of_tendsto (c := fun _ => 1) continuousOn_const
      (fun s hs => (hN s hs).1) h1
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hev hM.top)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (hev hM.bot)
  choose U hU using fun c : C => eventually_atBot.1 (hev (hM.corner c c.2))
  set ε := fun c : C => min (Real.exp (2 * π * U c)) (1 / 24)
  set R := max (max T₁ (-T₂)) 0
  refine ⟨{x | x.1 ∈ Icc (0 : ℝ) 1 ∧ |x.2| ≤ R ∧
      ∀ c : C, ε c ≤ cornerSize c (equivRealProdCLM.symm x)}, ?_, fun x hx c hc => ?_,
    fun x hx hxS => ?_⟩
  · refine (isCompact_Icc.prod (isCompact_Icc (a := -R) (b := R))).of_isClosed_subset ?_
      fun x hx => ⟨hx.1, abs_le.1 hx.2.1⟩
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_snd.abs continuous_const).inter
        (isClosed_iInter fun c => isClosed_le continuous_const
          (contDiff_cornerSize (c : ℝ)).continuous))
  · exact (lt_of_lt_of_le (lt_min (Real.exp_pos _) (by norm_num)) (hx.2.2 ⟨c, hc⟩)).ne'
  · simp only [mem_ofPred_eq, not_and, not_forall, not_le] at hxS
    by_cases hR : |x.2| ≤ R
    · obtain ⟨c, hc⟩ := hxS hx.1.1 hR
      obtain ⟨hy, hye, -, hinv, -⟩ := Punctured.cornerMap_near hC c.2 hx
      have ht : (holoMap (cornerMap (c : ℝ)) x).2 ≤ U c := by
        have h := hye.trans_lt (hc.trans_le (min_le_left _ _))
        rw [Real.exp_lt_exp] at h
        nlinarith [Real.pi_pos]
      simpa [hinv] using hU c _ ht _ hy
    · rcases le_abs'.1 (not_le.1 hR).le with h | h
      · exact hT₂ x.2 (by linarith [le_max_right T₁ (-T₂), le_max_left (max T₁ (-T₂)) 0]) x.1 hx.1.1
      · exact hT₁ x.2 (by linarith [le_max_left T₁ (-T₂), le_max_left (max T₁ (-T₂)) 0]) x.1 hx.1.1

/-- Where one field is the identity, the segment to it tends to the identity in an end as well. -/
theorem IsChangeEnd.segment {l : Filter ℝ} {N N₁ : ℝ × ℝ → RealLinearMaps d} (hN : IsChangeEnd l N)
    {U : Set ℝ} (hU : U ∈ l) (hUo : IsOpen U)
    (hNU : ∀ t ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, N₁ (s, t) = 1) (a : ℝ) :
    IsChangeEnd l fun w => (1 - a) • N w + a • N₁ w := by
  intro s hs
  obtain ⟨h1, h2⟩ := hN s hs
  refine ⟨?_, ?_⟩
  · have h := ((h1.sub_const 1).const_smul (1 - a)).const_add 1
    rw [sub_self, smul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin hU] with w hw
    rw [hNU w.2 hw.2 w.1 hw.1]
    module
  · have h : Tendsto (fun w => (1 - a) • fderivWithin ℝ N strip w)
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) :=
      squeeze_zero_norm' (E := ℝ × ℝ →L[ℝ] RealLinearMaps d)
        (Eventually.of_forall fun w => ContinuousLinearMap.opNorm_smul_le _ _) (by
          simpa [ContinuousLinearMap.opNorm_zero] using
            (Tendsto.norm (E := ℝ × ℝ →L[ℝ] RealLinearMaps d) h2).const_mul ‖1 - a‖)
    refine h.congr' ?_
    filter_upwards [prod_mem_prod self_mem_nhdsWithin hU] with w hw
    have he : (fun v => (1 - a) • N v + a • N₁ v) =ᶠ[𝓝[strip] w]
        fun v => (1 - a) • N v + a • (1 : RealLinearMaps d) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((hUo.preimage continuous_snd).mem_nhds hw.2)] with v hv hv'
      rw [hNU v.2 hv' v.1 hv.1]
    rw [he.fderivWithin_eq (he.eq_of_nhdsWithin (show w ∈ strip from ⟨hw.1, trivial⟩)),
      fderivWithin_add_const]
    exact (fderivWithin_const_smul_field (1 - a)
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw.1, trivial⟩)).symm

/-- **Two paths from a change to the identity.** -/
theorem IsStripChange.exists_paths (hC : IsSpaced C) (hM : IsStripChange C M) :
    ∃ Q Q' : ℝ → ℝ × ℝ → RealLinearMaps d, IsChangePath C Q ∧ IsChangePath C Q' ∧
      EqOn (Q 0) M (Punctured.puncturedStrip C) ∧ EqOn (Q 1) (Q' 1) (Punctured.puncturedStrip C) ∧
      EqOn (Q' 0) (fun _ => 1) (Punctured.puncturedStrip C) := by
  classical
  obtain ⟨S, hSc, hSp, hS⟩ := hM.exists_compact_far hC
  set O : Set (ℝ × ℝ) := {x | ∀ c ∈ C, cornerSize c (equivRealProdCLM.symm x) ≠ 0}
  have hO : IsOpen O := by
    simp only [O, Set.ofPred_forall]
    exact isOpen_biInter_finset fun c _ =>
      isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const
  obtain ⟨L, hL, hSL, hLO⟩ := exists_compact_between hSc hO hSp
  obtain ⟨f, hf1, hf0, hfI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℝ × ℝ)
    (n := (⊤ : ℕ∞)) hSc.isClosed hSL
  set χ : ℝ × ℝ → ℝ := ⇑f
  have hχ : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 f.contMDiff
  set P := Punctured.puncturedStrip C
  set M₁ : ℝ × ℝ → RealLinearMaps d := fun x => if x ∈ P then 1 + χ x • (M x - 1) else 1
  have hout : ∀ x, x ∉ L → M₁ x = 1 := fun x hx => by
    by_cases hxP : x ∈ P
    · simp only [M₁, if_pos hxP, show χ x = 0 from hf0 x hx]
      module
    · exact if_neg hxP
  obtain ⟨T, hT⟩ : ∃ T, ∀ x ∈ L, |x.2| ≤ T := by
    obtain ⟨T, hT⟩ := hL.exists_bound_of_continuousOn continuous_snd.continuousOn
    exact ⟨T, fun x hx => by simpa [Real.norm_eq_abs] using hT x hx⟩
  have hpos : ∀ a ∈ Icc (0 : ℝ) 1, ∀ x ∈ P, IsUnit ((1 - a) • M x + a • M₁ x) ∧
      Commute ((1 - a) • M x + a • M₁ x) (Gauge.mulI d) := fun a ha x hx => by
    have e : (1 - a) • M x + a • M₁ x = 1 + (1 - a + a * χ x) • (M x - 1) := by
      simp only [M₁, if_pos hx]
      module
    refine ⟨?_, ?_⟩
    · by_cases hxS : x ∈ S
      · rw [e, show χ x = 1 from hf1.self_of_nhdsSet x hxS,
          show 1 - a + a * 1 = (1 : ℝ) by ring, one_smul, add_sub_cancel]
        exact (hM.commute x hx).1
      · have hn : ‖-((1 - a + a * χ x) • (M x - 1))‖ < 1 := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (by nlinarith [ha.1, ha.2, (hfI x).1])]
          exact lt_of_le_of_lt (mul_le_mul (show 1 - a + a * χ x ≤ 1 by nlinarith [ha.1, (hfI x).2])
            (hS x hx hxS).le (norm_nonneg _) zero_le_one) (by norm_num)
        rw [e]
        simpa [Units.val_oneSub] using (Units.oneSub _ hn).isUnit
    · rw [e]
      exact (Commute.one_left _).add_left
        (commute_smul (((hM.commute x hx).2).sub_left (Commute.one_left _)) _)
  have hM₁one : ∀ x, x ∉ P → M₁ x = 1 := fun x hx => if_neg hx
  have hM₁edge : ∀ x, x.1 = 0 ∨ x.1 = 1 → M₁ x = 1 := fun x he => by
    by_cases hx : x ∈ P
    · simp only [M₁, if_pos hx, hM.edge x hx he, sub_self, smul_zero, add_zero]
    · exact hM₁one x hx
  have hM₁c : IsChange M₁ := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x _ he => hM₁edge x he,
      fun σ => (EndLimit.const 1 σ).congr (T₀ := T + 1) fun x _ hxT => hout x fun hxL => ?_⟩
    · by_cases hxP : x ∈ P
      · exact (((contDiffWithinAt_const.add (hχ.contDiffWithinAt.smul
          ((hM.contDiffOn x hxP).sub contDiffWithinAt_const))).congr
            (fun y hy => if_pos hy) (if_pos hxP)).mono_of_mem_nhdsWithin
              (Punctured.puncturedStrip_mem_nhdsWithin hxP))
      · have hxL : x ∉ L := fun h => hxP ⟨hx, hLO h⟩
        refine contDiffWithinAt_const.congr_of_eventuallyEq (f := fun _ => (1 : RealLinearMaps d))
          ?_ (hout x hxL)
        filter_upwards [nhdsWithin_le_nhds (hL.isClosed.isOpen_compl.mem_nhds hxL)] with y hy
        exact hout y hy
    · by_cases hxP : x ∈ P
      · have h := (hpos 1 (right_mem_Icc.2 zero_le_one) x hxP).1
        rwa [show (1 - (1 : ℝ)) • M x + (1 : ℝ) • M₁ x = M₁ x by module] at h
      · rw [hM₁one x hxP]
        exact isUnit_one
    · by_cases hxP : x ∈ P
      · have h := (hpos 1 (right_mem_Icc.2 zero_le_one) x hxP).2
        rwa [show (1 - (1 : ℝ)) • M x + (1 : ℝ) • M₁ x = M₁ x by module] at h
      · rw [hM₁one x hxP]
        exact Commute.one_left _
    · have h := (hT x hxL)
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hxT <;>
        linarith [le_abs_self x.2, neg_le_abs x.2]
  have hM₁s := isStripChange_of_isChange hC hM₁c
  obtain ⟨Q', hQ'0, hQ'1, hQ', hQ'c⟩ := hM₁c.joined_one
  obtain ⟨Rf, hRf⟩ := exists_puncturedStrip_far hC
  refine ⟨fun a x => (1 - a) • M x + a • M₁ x, Q', ⟨fun a ha =>
    ⟨(hM.contDiffOn.const_smul (1 - a)).add (hM₁s.contDiffOn.const_smul a), hpos a ha,
      fun x hx he => ?_, ?_, ?_, fun c hc => ?_⟩, fun a₀ _ ε hε => ?_⟩,
    isChangePath_of_joined hC hQ' hQ'c, fun x _ => by module,
    fun x hx => by rw [hQ'1 hx.1]; module, fun x hx => hQ'0 hx.1⟩
  · beta_reduce
    rw [hM.edge x hx he, hM₁edge x he]
    module
  · have hN : ∀ t ∈ Ioi T, ∀ s ∈ Icc (0 : ℝ) 1, M₁ (s, t) = 1 := fun t ht s _ => hout _ fun h =>
      (hT _ h).not_gt (lt_of_lt_of_le ht (le_abs_self t))
    exact hM.top.segment (Ioi_mem_atTop T) isOpen_Ioi hN a
  · have hN : ∀ t ∈ Iio (-T), ∀ s ∈ Icc (0 : ℝ) 1, M₁ (s, t) = 1 := fun t ht s _ => hout _ fun h =>
      (hT _ h).not_gt (lt_of_lt_of_le (lt_neg.1 ht) (neg_le_abs t))
    exact hM.bot.segment (Iio_mem_atBot _) isOpen_Iio hN a
  · obtain ⟨U, hU⟩ : ∃ U, ∀ t < U, ∀ s ∈ Icc (0 : ℝ) 1, M₁ (holoMap (cornerInv c) (s, t)) = 1 := by
      have hnot : ((0 : ℝ), c) ∈ Lᶜ := fun hxL => hLO hxL c hc (by simp [cornerSize, cornerExp,
        Complex.equivRealProdCLM_symm_apply])
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hL.isClosed.isOpen_compl _ hnot
      obtain ⟨U, hU⟩ := eventually_atBot.1 (eventually_norm_sub_lt_of_tendsto
        (c := fun _ : ℝ => ((0 : ℝ), c)) continuousOn_const
        (fun s _ => (tendsto_cornerInv c s).1) hδ)
      exact ⟨U, fun t ht s hs => hout _ (hball (mem_ball_iff_norm.2 (hU t ht.le s hs)))⟩
    exact (hM.corner c hc).segment (N₁ := fun w => M₁ (holoMap (cornerInv c) w))
      (Iio_mem_atBot U) isOpen_Iio hU a
  · obtain ⟨B, hB⟩ := (hM.isScaledGauge hC).1.bounded
    obtain ⟨B₁, hB₁⟩ := (hM₁s.isScaledGauge hC).1.bounded
    set K := |B| + |B₁| + 1
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a₀ (show 0 < ε / K by positivity))]
      with a ha x hx
    have hxP : P ∈ 𝓝 x := mem_of_superset (isOpen_interior.mem_nhds
      (Punctured.interior_strip_eq_openStrip ▸ hx)) Punctured.interior_strip_subset
    have hd : ∀ b : ℝ, fderiv ℝ (fun y => (1 - b) • M y + b • M₁ y) x =
        (1 - b) • fderiv ℝ M x + b • fderiv ℝ M₁ x := fun b =>
      ((((hM.contDiffOn.contDiffAt hxP).differentiableAt (by simp)).hasFDerivAt.fun_const_smul
        (1 - b)).fun_add (((hM₁s.contDiffOn.contDiffAt hxP).differentiableAt
          (by simp)).hasFDerivAt.fun_const_smul b)).fderiv
    have hk : |a - a₀| * K ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]
      exact (Real.dist_eq a a₀ ▸ Metric.mem_ball.1 ha).le
    obtain ⟨h1, h2⟩ := hB x hx
    obtain ⟨h1', h2'⟩ := hB₁ x hx
    have hs := (Punctured.scale_spec C x).1.le
    refine ⟨?_, ?_⟩
    · rw [show (1 - a) • M x + a • M₁ x - ((1 - a₀) • M x + a₀ • M₁ x) =
        (a - a₀) • (M₁ x - M x) by module, norm_smul, Real.norm_eq_abs]
      refine le_trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)) hk
      linarith [le_abs_self B, le_abs_self B₁]
    · rw [hd, hd, show (1 - a) • fderiv ℝ M x + a • fderiv ℝ M₁ x -
        ((1 - a₀) • fderiv ℝ M x + a₀ • fderiv ℝ M₁ x) =
        (a - a₀) • (fderiv ℝ M₁ x - fderiv ℝ M x) by module]
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_smul_le _ _) hs).trans ?_
      rw [Real.norm_eq_abs, mul_left_comm]
      refine le_trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
        (norm_sub_le (fderiv ℝ M₁ x) (fderiv ℝ M x)) hs).trans ?_) (abs_nonneg _)) hk
      rw [mul_add]
      linarith [le_abs_self B, le_abs_self B₁]

end FloerTheory.RectangleSigns

end
