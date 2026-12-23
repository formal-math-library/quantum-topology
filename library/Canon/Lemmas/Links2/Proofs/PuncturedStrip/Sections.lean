import Canon.Lemmas.FloerAnalysis.LP.ReflectionWeak
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedWeak
import Canon.Lemmas.Links2.Proofs.PuncturedStrip.Jets
import Canon.Lemmas.Port.Analysis.DiffeomorphStep

/-!
# Sobolev sections on the strip with boundary punctures

In the proofs about polygons a section on the strip with boundary punctures is of class `W^{1,p}` if
it is in the charts: on the strip away from the punctures, and in a strip-like coordinate near each
of them.  These are the official sections.

## Main results

* `exists_equiv_sections`: the space of the proofs is the official one.
-/

open FloerAnalysis FloerAnalysis.Punctured HeegaardFloer MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal Real

namespace Published2.Links.PuncturedStrip

open Published2.PuncturedStrip (domain area HasStripLikeEnds sections)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The product of a continuous function of compact support and a function of class `L^p` is of
class `L^p`. -/
theorem memLp_smul_of_hasCompactSupport {p : ℝ≥0∞} {μ : Measure (ℝ × ℝ)} {w : ℝ × ℝ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) {f : ℝ × ℝ → V} (hf : MemLp f p μ) :
    MemLp (fun x => w x • f x) p μ := by
  obtain ⟨B, hB⟩ := hw.bounded_above_of_compact_support hc
  refine hf.of_le_mul (c := B) (hw.aestronglyMeasurable.smul hf.1) (.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

variable [CompleteSpace V]

/-- A function that has a weak derivative after every cutting off inside the open strip has it. -/
theorem hasWeakPartial_of_cut {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (h : ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → HasCompactSupport lam → tsupport lam ⊆ openStrip →
      HasWeakPartial strip v (fun x => lam x • f x) fun x =>
        lam x • g x + fderiv ℝ lam x v • f x) :
    HasWeakPartial strip v f g := by
  intro w hw hc hs
  obtain ⟨lam, hl, hl1, hlc, hls⟩ := Port.exists_contDiff_bump hc isOpen_openStrip
    (interior_strip_eq_openStrip ▸ hs)
  have key : ∀ x, w x • (lam x • g x + fderiv ℝ lam x v • f x) = w x • g x ∧
      fderiv ℝ w x v • lam x • f x = fderiv ℝ w x v • f x := fun x => by
    by_cases hx : x ∈ tsupport w
    · have h1 : lam =ᶠ[𝓝 x] fun _ => 1 := eventually_nhdsSet_iff_forall.1 hl1 x hx
      simp [h1.eq_of_nhds, h1.fderiv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
  simpa only [key] using h lam hl hlc hls w hw hc hs

variable {C : Finset ℝ} {ρ : ℝ × ℝ → ℝ}

/-- Weak derivatives on the strip with punctures are weak derivatives on the strip. -/
theorem hasWeakPartial_domain_iff {v : ℝ × ℝ} {f g : ℝ × ℝ → V} :
    HasWeakPartial (domain C ∅) v f g ↔ HasWeakPartial strip v f g := by
  have hi : interior (domain C ∅) = interior strip := by
    rw [← puncturedStrip_eq_domain]
    exact (interior_mono puncturedStrip_subset).antisymm
      (interior_maximal interior_strip_subset isOpen_interior)
  simp only [HasWeakPartial, IntegrableOn, restrict_domain, hi]

variable {hρ : HasStripLikeEnds C ∅ ρ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : Submodule ℝ V} {T S : ℂ → ℂ}

omit [Fact (1 ≤ p)] in
/-- The official sections, for jets along the frame of the proofs. -/
theorem mem_sections_iff {ξ : Lp (V × V × V) p (puncturedMeasure C)}
    {ζ : Lp (V × V × V) p (area C ∅ ρ)} (h : ∀ᵐ x ∂volume.restrict strip,
      (ζ x).1 = (ξ x).1 ∧ ρ x • (ζ x).2 = unscale C x • (ξ x).2) :
    ζ ∈ sections hρ 0 (fun _ => R) (fun _ => R) p ↔
      HasWeakPartial strip (1, 0) (fun x => (ξ x).1) (fun x => unscale C x • (ξ x).2.1) ∧
      HasWeakPartial strip (0, 1) (fun x => (ξ x).1) (fun x => unscale C x • (ξ x).2.2) ∧
      ∃ u : ℝ × ℝ → V, ContinuousOn u (puncturedStrip C) ∧
        (fun x => (ξ x).1) =ᵐ[volume.restrict strip] u ∧
        ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → u x ∈ R := by
  have h₀ : (fun x => (ζ x).1) =ᵐ[volume.restrict strip] fun x => (ξ x).1 := h.mono fun _ hx => hx.1
  have h₁ : (fun x => ρ x • (ζ x).2.1) =ᵐ[volume.restrict strip]
      fun x => unscale C x • (ξ x).2.1 := h.mono fun _ hx => congrArg Prod.fst hx.2
  have h₂ : (fun x => ρ x • (ζ x).2.2) =ᵐ[volume.restrict strip]
      fun x => unscale C x • (ξ x).2.2 := h.mono fun _ hx => congrArg Prod.snd hx.2
  have hmem : ∀ x : ℝ × ℝ, x ∈ puncturedStrip C ↔ x ∈ domain C ∅ := fun x => by
    rw [puncturedStrip_eq_domain]
  refine Published2.PuncturedStrip.mem_sections_zero.trans (and_congr ?_ (and_congr ?_
    (exists_congr fun u => and_congr ?_ (and_congr ?_ ?_))))
  · rw [hasWeakPartial_domain_iff]
    exact ⟨fun k => k.congr h₀ h₁, fun k => k.congr h₀.symm h₁.symm⟩
  · rw [hasWeakPartial_domain_iff]
    exact ⟨fun k => k.congr h₀ h₂, fun k => k.congr h₀.symm h₂.symm⟩
  · rw [puncturedStrip_eq_domain]
  · rw [restrict_domain]
    exact ⟨h₀.symm.trans, h₀.trans⟩
  · rw [puncturedStrip_eq_domain]
    refine ⟨?_, fun k => ⟨fun t ht => k (0, t) ?_ (.inl rfl), fun t ht => k (1, t) ?_ (.inr rfl)⟩⟩
    · rintro ⟨k, k'⟩ ⟨_, t⟩ hx (rfl | rfl)
      exacts [k t fun ht => hx.2 (.inl ⟨rfl, ht⟩), k' t (Finset.notMem_empty t)]
    · simpa [domain] using ht
    · simp [domain]

/-- A section of the strip, moved by a biholomorphism of the open strip and cut off, is an official
section on the strip with punctures. -/
theorem mem_sections_of_moved {ξ : Lp (V × V × V) p (puncturedMeasure C)}
    {ζ : Lp (V × V × V) p (area C ∅ ρ)} (hζ : ∀ᵐ x ∂volume.restrict strip,
      (ζ x).1 = (ξ x).1 ∧ ρ x • (ζ x).2 = unscale C x • (ξ x).2)
    {n : Lp (V × V × V) p (volume.restrict strip)} (hn : n ∈ chartSpace R p)
    (hT : DifferentiableOn ℂ T complexStrip) (hS : DifferentiableOn ℂ S complexStrip)
    (hTm : MapsTo T complexStrip complexStrip) (hSm : MapsTo S complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) (hTS : LeftInvOn T S complexStrip)
    (hTc : ContinuousOn (holoMap T) (puncturedStrip C)) (hTs : MapsTo (holoMap T) strip strip)
    (hTe : ∀ x : ℝ × ℝ, x.1 = 0 ∨ x.1 = 1 → (holoMap T x).1 = 0 ∨ (holoMap T x).1 = 1)
    {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (he : ∀ᵐ x ∂puncturedMeasure C, ξ x = jetPull (θ x) (scale C x • fderiv ℝ θ x)
      (scale C x * deriv T (Complex.equivRealProdCLM.symm x)) (n (holoMap T x))) :
    ζ ∈ sections hρ 0 (fun _ => R) (fun _ => R) p := by
  have hcut : ∀ v : ℝ × ℝ, HasWeakPartial strip v (fun x => (ξ x).1)
      fun x => unscale C x • (v.1 • (ξ x).2.1 + v.2 • (ξ x).2.2) := fun v =>
    hasWeakPartial_of_cut fun lam hl hc hs => by
      have h := hasWeakPartial_cut_moved hl hc hs v hn.1 hT hS hTm hSm hST hTS hθ he
      unfold cutValue cutDeriv at h
      simpa only [mul_smul] using h
  obtain ⟨-, u, hu, hnu, hue⟩ := hn
  refine (mem_sections_iff hζ).2 ⟨by simpa using hcut (1, 0), by simpa using hcut (0, 1),
    fun x => θ x • u (holoMap T x), ?_, ?_, fun x hx hxe => ?_⟩
  · exact hθ.continuous.continuousOn.smul (hu.comp hTc fun x hx => hTs hx.1)
  · filter_upwards [(restrict_strip_absolutelyContinuous C).ae_le he,
      ae_comp_holoMap hS hTm hST hnu] with x h h'
    exact (congrArg Prod.fst h).trans (congrArg (θ x • ·) h')
  · refine R.smul_mem _ ?_
    rcases hTe x hxe with h | h
    · have := (hue (holoMap T x).2).1
      rwa [← h] at this
    · have := (hue (holoMap T x).2).2
      rwa [← h] at this

/-- The part of an official section in a chart of the strip with punctures is a section of the
strip. -/
theorem mem_chartSpace_of_moved {ξ : Lp (V × V × V) p (puncturedMeasure C)}
    (h₁ : HasWeakPartial strip (1, 0) (fun x => (ξ x).1) fun x => unscale C x • (ξ x).2.1)
    (h₂ : HasWeakPartial strip (0, 1) (fun x => (ξ x).1) fun x => unscale C x • (ξ x).2.2)
    {u : ℝ × ℝ → V} (hu : ContinuousOn u (puncturedStrip C))
    (hξu : (fun x => (ξ x).1) =ᵐ[volume.restrict strip] u)
    (hue : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → u x ∈ R)
    (hT : DifferentiableOn ℂ T complexStrip) (hS : DifferentiableOn ℂ S complexStrip)
    (hTm : MapsTo T complexStrip complexStrip) (hSm : MapsTo S complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) (hTS : LeftInvOn T S complexStrip) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hTc : ContinuousOn (holoMap T) (O ∩ strip))
    (hTs : MapsTo (holoMap T) (O ∩ strip) (puncturedStrip C))
    (hTe : ∀ y ∈ O ∩ strip, y.1 = 0 ∨ y.1 = 1 → (holoMap T y).1 = 0 ∨ (holoMap T y).1 = 1)
    {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hHO : tsupport H ∩ strip ⊆ O)
    {η : Lp (V × V × V) p (volume.restrict strip)}
    (he : ∀ᵐ y ∂volume.restrict strip, η y = jetPull (H y) (fderiv ℝ H y)
      (deriv T (Complex.equivRealProdCLM.symm y) * unscale C (holoMap T y)) (ξ (holoMap T y))) :
    η ∈ chartSpace R p := by
  have hη : ∀ L : V × V × V →L[ℝ] V, MemLp (fun y => L (η y)) p (volume.restrict strip) := fun L =>
    L.comp_memLp' (Lp.memLp η)
  have hξ : LocallyIntegrable (fun x => (ξ x).1) (volume.restrict strip) :=
    ((ContinuousLinearMap.fst ℝ V (V × V)).comp_memLp' ((Lp.memLp ξ).mono_measure
      (restrict_strip_le_puncturedMeasure C))).locallyIntegrable Fact.out
  have hweak : ∀ v : ℝ × ℝ, HasWeakPartial strip v (fun y => (η y).1)
      fun y => v.1 • (η y).2.1 + v.2 • (η y).2.2 := fun v => by
    refine hasWeakPartial_of_cut fun lam hl hc hs => ?_
    obtain ⟨μ, hμ, hμ1, hμc, hμs⟩ := Port.exists_contDiff_bump
      (hc.isCompact.image_of_continuousOn ((continuousOn_holoMap hT).mono hs)) isOpen_openStrip
      (image_subset_iff.2 fun y hy => mapsTo_holoMap hTm (hs hy))
    have k₁ : HasWeakPartial strip (1, 0) (cutValue μ ξ) (cutDeriv C μ (1, 0) ξ) := by
      have h := LP.hasWeakPartial_smul (U' := strip) (K := univ)
        (measurableSet_Icc.prod .univ) subset_rfl isClosed_univ (by simp) hμ (by simp) hξ h₁
      unfold cutValue cutDeriv
      simpa only [mul_smul, one_smul, zero_smul, add_zero] using h
    have k₂ : HasWeakPartial strip (0, 1) (cutValue μ ξ) (cutDeriv C μ (0, 1) ξ) := by
      have h := LP.hasWeakPartial_smul (U' := strip) (K := univ)
        (measurableSet_Icc.prod .univ) subset_rfl isClosed_univ (by simp) hμ (by simp) hξ h₂
      unfold cutValue cutDeriv
      simpa only [mul_smul, one_smul, zero_smul, zero_add] using h
    refine hasWeakPartial_transfer (memLp_cut hμ hμc hμs (1, 0) ξ).1
      (memLp_cut hμ hμc hμs (1, 0) ξ).2 (memLp_cut hμ hμc hμs (0, 1) ξ).2 k₁ k₂ hT hS hTm hSm hST
      hTS (hl.mul hH).contDiffOn ?_ ?_ v (he.mono fun y hy => ?_) (he.mono fun y hy => ?_)
    · exact memLp_smul_of_hasCompactSupport hl.continuous hc
        (hη (ContinuousLinearMap.fst ℝ V (V × V)))
    · refine .add (memLp_smul_of_hasCompactSupport hl.continuous hc (.add ?_ ?_)) ?_
      · exact (hη ((ContinuousLinearMap.fst ℝ V V).comp (.snd ℝ V (V × V)))).const_smul v.1
      · exact (hη ((ContinuousLinearMap.snd ℝ V V).comp (.snd ℝ V (V × V)))).const_smul v.2
      · exact memLp_smul_of_hasCompactSupport ((hl.continuous_fderiv (by simp)).clm_apply
          continuous_const) (hc.fderiv_apply (𝕜 := ℝ) v) (hη (.fst ℝ V (V × V)))
    · by_cases hyl : y ∈ tsupport lam
      · have h1 := eventually_nhdsSet_iff_forall.1 hμ1 _ (mem_image_of_mem (holoMap T) hyl)
        simp [cutValue, h1.self_of_nhds, hy, mul_smul]
      · simp [image_eq_zero_of_notMem_tsupport hyl]
    · have hlin : fderiv ℝ H y v = v.1 * fderiv ℝ H y (1, 0) + v.2 * fderiv ℝ H y (0, 1) := by
        conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only
      rw [fderiv_fun_mul (hl.differentiable (by simp) y) (hH.differentiable (by simp) y)]
      by_cases hyl : y ∈ tsupport lam
      · have h1 : μ =ᶠ[𝓝 (holoMap T y)] fun _ => 1 :=
          eventually_nhdsSet_iff_forall.1 hμ1 _ (mem_image_of_mem (holoMap T) hyl)
        simp only [cutValue, cutDeriv, h1.eq_of_nhds, h1.fderiv_eq, hy, jetPull_apply,
          fderiv_fun_const, Pi.zero_apply, add_apply, smul_apply, smul_eq_mul, hlin,
          Complex.equivRealProdCLM_symm_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          zero_apply]
        module
      · simp [image_eq_zero_of_notMem_tsupport hyl, fderiv_of_notMem_tsupport ℝ hyl]
  refine ⟨⟨by simpa using! hweak (1, 0), by simpa using! hweak (0, 1)⟩,
    fun y => H y • u (holoMap T y), fun y hy => ?_, ?_, fun t => ?_⟩
  · by_cases hyO : y ∈ O
    · exact ((hH.continuous.continuousOn.smul (hu.comp hTc hTs)) y ⟨hyO, hy⟩).mono_of_mem_nhdsWithin
        (Filter.inter_mem (nhdsWithin_le_nhds (hO.mem_nhds hyO)) self_mem_nhdsWithin)
    · have h0 : H =ᶠ[𝓝 y] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hyO (hHO ⟨h, hy⟩)
      exact ((continuousAt_const (y := (0 : V))).congr
        (h0.mono fun z hz => by simp [hz])).continuousWithinAt
  · filter_upwards [he, ae_comp_holoMap hS hTm hST hξu] with y h h'
    exact (congrArg Prod.fst h).trans (congrArg (H y • ·) h')
  · have hedge : ∀ a : ℝ, a = 0 ∨ a = 1 → H (a, t) • u (holoMap T (a, t)) ∈ R := fun a ha => by
      by_cases h0 : H (a, t) = 0
      · simp [h0]
      have hs : (a, t) ∈ strip := ⟨by rcases ha with rfl | rfl <;> simp, trivial⟩
      have hm : (a, t) ∈ O ∩ strip := ⟨hHO ⟨subset_closure h0, hs⟩, hs⟩
      exact R.smul_mem _ (hue _ (hTs hm) (hTe _ hm ha))
    exact ⟨hedge 0 (.inl rfl), hedge 1 (.inr rfl)⟩

omit [CompleteSpace V] [Fact (1 ≤ p)] in
/-- Low down the inverse of the coordinate at a puncture is continuous, carries the strip to the
strip without the punctures, and edges to edges. -/
theorem cornerInv_spec (hC : IsSpaced C) {c : ℝ} (hc : c ∈ C) {O : Set (ℝ × ℝ)}
    (hO : ∀ y ∈ O, Real.exp (2 * π * y.2) < 1 / 12) :
    ContinuousOn (holoMap (cornerInv c)) (O ∩ strip) ∧
      MapsTo (holoMap (cornerInv c)) (O ∩ strip) (puncturedStrip C) ∧
      ∀ y ∈ O ∩ strip, y.1 = 0 ∨ y.1 = 1 →
        (holoMap (cornerInv c) y).1 = 0 ∨ (holoMap (cornerInv c) y).1 = 1 := by
  have hre : ∀ y ∈ O ∩ strip, (Complex.equivRealProdCLM.symm y).re ∈ Icc (0 : ℝ) 1 := fun y hy => by
    simpa [Complex.equivRealProdCLM_symm_apply] using hy.2.1
  have hne : ∀ y ∈ O ∩ strip,
      Complex.exp (-(π * Complex.I * Complex.equivRealProdCLM.symm y)) ≠ 1 := fun y hy h => by
    have h1 := congrArg (‖·‖ ^ 2) h
    simp only [Complex.norm_exp, norm_one, one_pow, ← Real.exp_nat_mul] at h1
    have h2 := hO y hy.1
    rw [show 2 * π * y.2 = (2 : ℕ) * (-(π * Complex.I * Complex.equivRealProdCLM.symm y)).re by
      simp [Complex.equivRealProdCLM_symm_apply, mul_assoc], h1] at h2
    norm_num at h2
  refine ⟨?_, fun y hy => ⟨⟨(re_cornerInv (hre y hy)).1, trivial⟩, fun d hd => ?_⟩,
    fun y hy h => ?_⟩
  · exact Complex.equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerInv.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn fun y hy => ⟨hre y hy, hne y hy⟩)
  · have hs : cornerSize c (Complex.equivRealProdCLM.symm (holoMap (cornerInv c) y)) =
        Real.exp (2 * π * y.2) := by
      rw [holoMap, ContinuousLinearEquiv.symm_apply_apply,
        (cornerMap_cornerInv_closed (hre y hy) (hne y hy)).2]
      simp [Complex.equivRealProdCLM_symm_apply]
    by_cases h : c = d
    · exact h ▸ hs ▸ (Real.exp_pos _).ne'
    · have := hC.le_cornerSize hc hd h (hs.trans_lt (hO y hy.1))
      exact (lt_of_lt_of_le (by norm_num) this).ne'
  · refine (re_cornerInv (hre y hy)).2 ?_
    simpa [Complex.equivRealProdCLM_symm_apply] using h

/-- **The Sobolev space of the strip with boundary punctures.**  The sections of class `W^{1,p}` of
the proofs, with values in `R` on the edges, are the official ones: the two spaces are isomorphic as
topological vector spaces, by keeping the map and its derivatives. -/
theorem exists_equiv_sections (hC : IsSpaced C) (hρ : HasStripLikeEnds C ∅ ρ) (R : Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ e : puncturedSpace R hC p ≃L[ℝ] sections hρ 0 (fun _ => R) (fun _ => R) p,
      ∀ ξ : puncturedSpace R hC p, ∀ᵐ x ∂volume.restrict strip,
        ((e ξ : Lp (V × V × V) p (area C ∅ ρ)) x).1 =
          ((ξ : Lp (V × V × V) p (puncturedMeasure C)) x).1 ∧
        ρ x • ((e ξ : Lp (V × V × V) p (area C ∅ ρ)) x).2 =
          unscale C x • ((ξ : Lp (V × V × V) p (puncturedMeasure C)) x).2 := by
  obtain ⟨e, he⟩ := exists_jetEquiv hρ V p
  have key : ∀ ξ, e ξ ∈ sections hρ 0 (fun _ => R) (fun _ => R) p ↔ ξ ∈ puncturedSpace R hC p := by
    refine fun ξ => ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h₁, h₂, u, hu, hξu, hue⟩ := (mem_sections_iff (he ξ)).1 h
      refine mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩
      · refine mem_chartSpace_of_moved h₁ h₂ hu hξu hue (T := id) (S := id) differentiableOn_id
          differentiableOn_id (mapsTo_id _) (mapsTo_id _) (fun _ _ => rfl) (fun _ _ => rfl)
          (O := ⋂ c ∈ C, {x | cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0})
          (isOpen_biInter_finset fun c _ =>
            isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const) ?_ ?_ ?_
          (contDiff_mainCut (P := inner) (contDiff_profile _ _) C) ?_ ?_
        · rw [holoMap_id]; exact continuousOn_id
        · rw [holoMap_id]; exact fun x hx => ⟨hx.2, mem_iInter₂.1 hx.1⟩
        · rw [holoMap_id]; exact fun x _ h => h
        · refine fun x hx => mem_iInter₂.2 fun c hc h0 => notMem_tsupport_iff_eventuallyEq.2 ?_ hx.1
          exact mainCut_eventually_eq_zero hC (by norm_num) (by norm_num) hc
            (h0.trans_lt (by norm_num))
        · filter_upwards [coeFn_mainRestrict hC ξ] with x hx
          rw [hx, mainRestrictField, deriv_id, holoMap_id, id]
      · obtain ⟨k₁, k₂, k₃⟩ := cornerInv_spec hC c.2
          (O := {y | Real.exp (2 * π * y.2) < 1 / 12}) fun _ hy => hy
        refine mem_chartSpace_of_moved h₁ h₂ hu hξu hue (T := cornerInv c) (S := cornerMap c)
          (fun w hw => (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt)
          (fun z hz => (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt)
          mapsTo_cornerInv mapsTo_cornerMap cornerMap_cornerInv cornerInv_cornerMap
          (isOpen_lt (by fun_prop) continuous_const) k₁ k₂ k₃
          (contDiff_endCut (P := inner) (contDiff_profile _ _))
          (fun y hy => by_contra fun hn => notMem_tsupport_iff_eventuallyEq.2 ?_ hy.1)
          (coeFn_cornerRestrict hC c ξ)
        exact endCut_eventually_eq_zero (by norm_num)
          (lt_of_lt_of_le (by norm_num) (not_lt.1 hn))
    · obtain ⟨hm, hc⟩ := mem_puncturedSpace.1 h
      rw [← extend_restrict hC ξ, map_add, map_sum]
      refine add_mem ?_ (sum_mem fun c _ => ?_)
      · refine mem_sections_of_moved (he _) hm (T := id) (S := id) differentiableOn_id
          differentiableOn_id (mapsTo_id _) (mapsTo_id _) (fun _ _ => rfl) (fun _ _ => rfl)
          ?_ ?_ ?_ (contDiff_mainCut (P := hole) (contDiff_profile _ _) C) ?_
        · rw [holoMap_id]; exact continuousOn_id
        · rw [holoMap_id]; exact mapsTo_id _
        · rw [holoMap_id]; exact fun x h => h
        · filter_upwards [coeFn_mainExtend hC (mainRestrict hC ξ)] with x hx
          rw [hx, mainExtendField, deriv_id, holoMap_id, id]
      · refine mem_sections_of_moved (he _) (hc c) (T := cornerMap c) (S := cornerInv c)
          (fun z hz => (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt)
          (fun w hw => (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt)
          mapsTo_cornerMap mapsTo_cornerInv cornerInv_cornerMap cornerMap_cornerInv
          (continuousOn_holoMap_cornerMap c.2) mapsTo_holoMap_cornerMap (fun x hx => ?_)
          (contDiff_punctureCut (P := outer) (contDiff_profile _ _) (c : ℝ)) ?_
        · refine re_cornerMap_eq_zero_or_one (c := (c : ℝ))
            (z := Complex.equivRealProdCLM.symm x) ?_
          simpa [Complex.equivRealProdCLM_symm_apply] using hx
        · filter_upwards [coeFn_cornerExtend hC c (cornerRestrict hC c ξ), ae_mem_interior C]
            with x hx hs
          rw [hx, cornerExtendField, (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hs)).deriv]
  refine ⟨e.ofSubmodules _ _ ?_, fun ξ => he ξ⟩
  ext ζ
  refine ⟨?_, fun h => ⟨e.symm ζ, (key _).1 (by rwa [e.apply_symm_apply]), e.apply_symm_apply ζ⟩⟩
  rintro ⟨ξ, hξ, rfl⟩
  exact (key ξ).2 hξ

/-- The sections of the proofs with real values on the edges are the official sections with values
in the real vectors on the edges. -/
theorem exists_equiv_puncturedSections (hC : IsSpaced C) (hρ : HasStripLikeEnds C ∅ ρ) {d : ℕ}
    {R : Submodule ℝ (Fin d → ℂ)} (hR : ∀ v, v ∈ R ↔ ∀ k, (v k).im = 0) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    ∃ e : PuncturedSections d hC p ≃L[ℝ] sections hρ 0 (fun _ => R) (fun _ => R) p,
      ∀ ξ : PuncturedSections d hC p, ∀ᵐ x ∂volume.restrict strip,
        ((e ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (area C ∅ ρ)) x).1 =
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).1 ∧
        ρ x •
            ((e ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (area C ∅ ρ)) x).2 =
          unscale C x •
            ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2 := by
  obtain rfl : CR.realSubspace d = R := Submodule.ext fun v => (hR v).symm
  exact exists_equiv_sections hC hρ _ p

end Published2.Links.PuncturedStrip
