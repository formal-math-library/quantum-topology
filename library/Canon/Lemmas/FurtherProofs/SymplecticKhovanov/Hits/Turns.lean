/-
The turns at the ends of a one-manifold of discs are the signed number of its hits.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Basic
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Curves
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Passages

/-!
# Hits and turns

Let conditions cut out a one-manifold of discs.  A function `E` makes a path along a segment of the
strip for each disc, and this path passes the origin where the disc meets the zeros of `E`, with the
sign of the zero.  So the turns of the paths at the ends, with the signs of the ends, add up to the
signed number of these zeros.

## Main results

* `SeidelSmith.IsCutOut.exists_isPassage`: passages of the paths.
* `SeidelSmith.IsCutOut.exists_isPassage_hits`: the hits of a disc are finitely many passages.
* `SeidelSmith.IsCutOut.sum_sign_mul_turnsBetween_eq`: **the turns at the ends**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis SymplecticKhovanov ContinuousLog
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

/-- A function with simple zeros has finitely many of them in a compact set. -/
theorem finite_setOf_eq_zero {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K)
    (h : ∀ a ∈ K, f a = 0 → deriv f a ≠ 0) : {a ∈ K | f a = 0}.Finite := by
  refine (hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
    inter_subset_left).finite (.of_nhdsWithin fun a ha => ?_)
  have h1 := h a ha.1 ha.2
  have h2 := eventually_nhdsWithin_iff.1
    ((differentiableAt_of_deriv_ne_zero h1).hasDerivAt.eventually_ne (c := 0) h1)
  refine le_pure_iff.2 (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [h2] with z hz hzK
  exact by_contra fun hne => hz hne hzK.2

/-- The points of a segment are inner points of the strip. -/
theorem segmentPoint_mem_openStrip {s₀ s₁ t : ℝ} (τ : ℝ) (hs₀ : 0 < s₀) (hs : s₀ < s₁)
    (hs₁ : s₁ < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    Complex.equivRealProdCLM (segmentPoint s₀ s₁ τ t) ∈ openStrip := by
  refine ⟨?_, mem_univ _⟩
  change s₀ + t * (s₁ - s₀) ∈ Ioo 0 1
  constructor <;> nlinarith [ht.1, ht.2]

/-- The points of a segment with a property are given by numbers of the unit interval. -/
theorem image_segmentPoint {s₀ s₁ : ℝ} (hs : s₀ < s₁) (τ : ℝ) (P : ℂ → Prop) :
    segmentPoint s₀ s₁ τ '' {t ∈ Icc (0 : ℝ) 1 | P (segmentPoint s₀ s₁ τ t)} =
      {c ∈ Icc s₀ s₁ ×ℂ {τ} | P c} := by
  ext c
  constructor
  · rintro ⟨t, ⟨ht, h⟩, rfl⟩
    exact ⟨⟨⟨by simp [segmentPoint]; nlinarith [ht.1], by simp [segmentPoint]; nlinarith [ht.2]⟩,
      rfl⟩, h⟩
  · rintro ⟨⟨h1, h2⟩, h⟩
    have h3 := sub_pos.2 hs
    have h4 : segmentPoint s₀ s₁ τ ((c.re - s₀) / (s₁ - s₀)) = c :=
      Complex.ext (by simp [segmentPoint, h3.ne']) (mem_singleton_iff.1 h2).symm
    exact ⟨_, ⟨⟨div_nonneg (sub_nonneg.2 h1.1) h3.le, (div_le_one h3).2 (by linarith [h1.2])⟩,
      h4.symm ▸ h⟩, h4⟩

/-- The values of a function along discs are continuous in the disc and the point of a segment. -/
theorem continuousOn_planeForm {X : Type*} [TopologicalSpace X] {E : X → ℂ} (hE : Continuous E)
    {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s₁) (hs₁ : s₁ < 1)
    (S : Set C(closedBall (0 : ℂ) 1, X)) :
    ContinuousOn (fun x : S × ℝ => planeForm E (stripForm x.1.1) (segmentPoint s₀ s₁ τ x.2))
      (univ ×ˢ Icc 0 1) := by
  obtain ⟨f, hf, hfu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := X)
  refine ContinuousOn.congr (f := fun x : S × ℝ => E (f (x.1.1, s₀ + x.2 * (s₁ - s₀), τ))) (hE.comp
    (hf.comp (by fun_prop))).continuousOn fun x hx => ?_
  exact congrArg E (hfu _ _ (TR.openStrip_subset_strip
    (segmentPoint_mem_openStrip τ hs₀ hs hs₁ hx.2))).symm

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}

/-- A zero with a sign is simple, and the function is holomorphic there along the disc. -/
theorem HasHitSign.deriv_ne_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    {w : C(closedBall (0 : ℂ) 1, X)} (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    {E : X → ℂ} {c : ℂ} {ε : ℤ} (hε : ε ≠ 0) (h : HasHitSign o J φ G E c w ε) :
    deriv (planeForm E (stripForm w)) c ≠ 0 := fun h0 => by
  obtain ⟨g, -, hs⟩ := h
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hw.2.1 hw.2.2.2
  obtain ⟨v, hv⟩ := (hs.bijective hT hJ (hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ) hc hw hξ
    hε).2 fun _ => 1
  have := congrFun hv (Fin.natAdd k 0)
  simp [hitHeight, h0] at this

/-- **Passages.**  Let a disc of a set cut out by conditions meet the zeros of `E` on a segment
finitely often, each time with a sign.  Then the path of `E` along the segment passes the origin, in
the direction of the coordinates of the set, with these signs. -/
theorem IsCutOut.exists_isPassage (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w) (w : S) {E : X → ℂ}
    (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s₁)
    (hs₁ : s₁ < 1) {Z : Finset ℝ}
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, planeForm E (stripForm w.1) (segmentPoint s₀ s₁ τ t) = 0 → t ∈ Z)
    (hZ' : ∀ t ∈ Z, t ∈ Ioo (0 : ℝ) 1 ∧ planeForm E (stripForm w.1) (segmentPoint s₀ s₁ τ t) = 0 ∧
      ∃ ε ≠ 0, HasHitSign o J φ G E (segmentPoint s₀ s₁ τ t) w.1 ε) :
    ∃ (κ : ℝ → S) (L : ℝ → ℂ →L[ℝ] ℂ), IsPassage (positiveCoordinates o J φ G S)
        (fun u t => planeForm E (stripForm u.1) (segmentPoint s₀ s₁ τ t)) w κ Z L ∧
      ∀ t ∈ Z, orientationSign (L t) = hitSign o J φ G E (segmentPoint s₀ s₁ τ t) w.1 := by
  have hwM := hG.subset w.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hwM.2.1 hwM.2.2.2
  obtain ⟨κ, γ, η, hκ0, hκc, hκd, hγ0, hγ, hsec, hsign⟩ := hG.exists_curve (o := o) hp hp' hα hβ hT
    hJ hF h𝒥 hreg w hc hξ
  subst hγ0
  set q : ℝ → ℝ × ℝ := fun t => (s₀ + t * (s₁ - s₀), τ) with hq
  have hqo : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ openStrip := fun t ht =>
    segmentPoint_mem_openStrip τ hs₀ hs hs₁ ht
  -- the change of the height along the curve
  let ζ : ℝ → Fin d → ℂ := fun t =>
    GLUB.fibreDeriv Φ (q t, CR.rep (γ 0) (q t)) (CR.rep η (q t))
  let D : ℝ → ℂ := fun t => derivAt (E := Fin d → ℂ) E (stripForm w.1 (q t)) (ζ t)
  let c : ℝ → ℂ := fun t => deriv (planeForm E (stripForm w.1)) (segmentPoint s₀ s₁ τ t)
  have hheight : ∀ t, ∀ ε ≠ 0, HasHitSign o J φ G E (segmentPoint s₀ s₁ τ t) w.1 ε →
      (SignType.sign (-(D t / c t).im) : ℤ) = ε := fun t ε hε ⟨h, hh, hfs⟩ => by
    let A : (Fin d → ℂ) →L[ℝ] ℂ := derivAt (E := Fin d → ℂ) E (stripForm w.1 (q t))
    let l : StripSections d p →ₗ[ℝ] Fin 1 → ℝ := LinearMap.pi fun _ =>
      -(Complex.imLm ∘ₗ LinearMap.mulRight ℝ (c t)⁻¹ ∘ₗ
        (A.comp (GLUB.fibreDeriv Φ (q t, CR.rep (γ 0) (q t)))).toLinearMap ∘ₗ
          LinearMap.proj (φ := fun _ => Fin d → ℂ) (q t) ∘ₗ CR.rep)
    have hl : ∀ v, l v = fun _ => hitHeight E (stripForm w.1) (segmentPoint s₀ s₁ τ t) fun q =>
        GLUB.fibreDeriv Φ (q, CR.rep (γ 0) q) (CR.rep v q) := fun v => funext fun _ => by
      rw [hitHeight, div_eq_mul_inv]
      rfl
    have h1 := hsign h _ l ε hh hε hl hfs
    rwa [hl] at h1
  have hdet : ∀ t, ∀ L : ℂ →L[ℝ] ℂ, L 1 = D t → L Complex.I = ((s₁ - s₀ : ℝ) : ℂ) * c t →
      c t ≠ 0 → planeDet L = (s₁ - s₀) * Complex.normSq (c t) * -(D t / c t).im :=
    fun t L h1 h2 h0 => by
    have h3 : D t = D t / c t * c t := (div_mul_cancel₀ _ h0).symm
    rw [planeDet, h1, h2]
    generalize D t / c t = z at h3
    rw [h3, Complex.normSq_apply]
    simp
    ring
  have hc0 : ∀ t ∈ Z, c t ≠ 0 := fun t ht => by
    obtain ⟨ε, hε, h1⟩ := (hZ' t ht).2.2
    exact h1.deriv_ne_zero hp hp' hα hβ hT hJ hF hwM hε
  have hsm := TR.contDiffOn_rep hc hξ (StripDisc.contMDiffOn_stripForm hwM.2.2.2.1)
  have hder : ∀ t ∈ Z, HasFDerivAt
      (fun z : ℂ => planeForm E (stripForm (κ z.re).1) (segmentPoint s₀ s₁ τ z.im))
      (Complex.reCLM.smulRight (D t) + Complex.imCLM.smulRight (((s₁ - s₀ : ℝ) : ℂ) * c t))
      (t * Complex.I) := fun t ht => by
    have htI := Ioo_subset_Icc_self (hZ' t ht).1
    have h1 : fderiv ℝ (E ∘ stripForm w.1) (q t) (1, 0) = c t := by
      have h2 : HasFDerivAt (planeForm E (stripForm w.1) ∘ Complex.equivRealProdCLM.symm) _ (q t) :=
        ((differentiableAt_of_deriv_ne_zero
          (hc0 t ht)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp (q t)
            (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt
      have h3 : planeForm E (stripForm w.1) ∘ Complex.equivRealProdCLM.symm = E ∘ stripForm w.1 :=
        funext fun x => by simp [planeForm]
      rw [h3] at h2
      rw [h2.fderiv]
      simp [c, Complex.equivRealProdCLM_symm_apply]
    have h2 := hasFDerivAt_comp_section hp hp' hc hγ hξ (hqo t htI)
      ((hsm.contDiffAt (isOpen_openStrip.mem_nhds (hqo t htI))).differentiableAt (by simp)) (hE _)
    have hB : HasFDerivAt (fun z : ℂ => (z.re, s₀ + z.im * (s₁ - s₀), τ))
        (Complex.reCLM.prod ((Complex.imCLM.smulRight (s₁ - s₀)).prod 0)) (t * Complex.I) :=
      Complex.reCLM.hasFDerivAt.prodMk ((((Complex.imCLM.smulRight
        (s₁ - s₀)).hasFDerivAt).const_add s₀).prodMk (hasFDerivAt_const τ _))
    have hB0 : ((t * Complex.I : ℂ).re, s₀ + (t * Complex.I : ℂ).im * (s₁ - s₀), τ) = (0, q t) := by
      simp [hq]
    refine ((HasFDerivAt.comp (t * Complex.I : ℂ) (hB0 ▸ h2) hB).congr_fderiv
      ?_).congr_of_eventuallyEq ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      have h3 : ((v.im * (s₁ - s₀), 0) : ℝ × ℝ) = (v.im * (s₁ - s₀)) • (1, 0) := by simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_apply, smul_eq_mul, Complex.imCLM_apply,
        Complex.reCLM_apply, h3, map_smul, h1]
      rw [mul_smul, Complex.real_smul (x := s₁ - s₀)]
    · have h3 : Tendsto Complex.re (𝓝 (t * Complex.I)) (𝓝 0) :=
        Complex.continuous_re.tendsto' _ _ (by simp)
      have h4 : Tendsto Complex.im (𝓝 (t * Complex.I)) (𝓝 t) :=
        Complex.continuous_im.tendsto' _ _ (by simp)
      filter_upwards [h3.eventually hsec, h4.eventually (isOpen_Ioo.mem_nhds (hZ' t ht).1)]
        with z h5 h6
      exact congrArg E (h5.2 _ (TR.openStrip_subset_strip (hqo _ (Ioo_subset_Icc_self h6))))
  have hL : ∀ t ∈ Z, planeDet (Complex.reCLM.smulRight (D t) +
      Complex.imCLM.smulRight (((s₁ - s₀ : ℝ) : ℂ) * c t)) =
        (s₁ - s₀) * Complex.normSq (c t) * -(D t / c t).im := fun t ht =>
    hdet t _ (by simp) (by simp) (hc0 t ht)
  have hpos : ∀ t ∈ Z, 0 < (s₁ - s₀) * Complex.normSq (c t) := fun t ht =>
    mul_pos (sub_pos.2 hs) (Complex.normSq_pos.2 (hc0 t ht))
  refine ⟨κ, _, .of_hasFDerivAt hκ0 hκc hκd (continuousOn_planeForm hE.continuous hs₀ hs hs₁ S) hZ
    fun t ht => ⟨(hZ' t ht).1, (hZ' t ht).2.1, ?_, hder t ht⟩, fun t ht => ?_⟩
  · obtain ⟨ε, hε, h1⟩ := (hZ' t ht).2.2
    rw [hL t ht]
    refine mul_ne_zero (hpos t ht).ne' fun h0 => hε ?_
    rw [← hheight t ε hε h1, h0, sign_zero, SignType.coe_zero]
  · obtain ⟨ε, hε, h1⟩ := (hZ' t ht).2.2
    rw [orientationSign, hL t ht, sign_mul, sign_pos (hpos t ht), one_mul]
    obtain ⟨h, hh, hs⟩ := id h1
    rcases hs.eq_one_or with rfl | rfl | rfl
    · rw [hheight t 1 hε h1, hitSign, if_pos h1]
    · have h2 : ¬HasHitSign o J φ G E (segmentPoint s₀ s₁ τ t) w.1 1 := fun h2 => by
        have := (hheight t _ hε h1).symm.trans (hheight t 1 one_ne_zero h2)
        norm_num at this
      rw [hheight t _ hε h1, hitSign, if_neg h2, if_pos h1]
    · exact absurd rfl hε

/-- **The hits of a disc.**  Let a disc of a set cut out by conditions meet the zeros of `E` on a
segment only with signs, and not at its ends.  Then it meets them finitely often, and the path of
`E` along the segment passes the origin with these signs. -/
theorem IsCutOut.exists_isPassage_hits (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
    (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w) (w : S) {E : X → ℂ}
    (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀) (hs : s₀ < s₁)
    (hs₁ : s₁ < 1) (hhit : ∀ a ∈ Icc s₀ s₁ ×ℂ {τ}, planeForm E (stripForm w.1) a = 0 →
      ∃ ε ≠ 0, HasHitSign o J φ G E a w ε) (h0 : planeForm E (stripForm w.1) ⟨s₀, τ⟩ ≠ 0)
    (h1 : planeForm E (stripForm w.1) ⟨s₁, τ⟩ ≠ 0) :
    {c ∈ Icc s₀ s₁ ×ℂ {τ} | planeForm E (stripForm w.1) c = 0}.Finite ∧
      ∃ (κ : ℝ → S) (Z : Finset ℝ) (L : ℝ → ℂ →L[ℝ] ℂ), IsPassage (positiveCoordinates o J φ G S)
        (fun u t => planeForm E (stripForm u.1) (segmentPoint s₀ s₁ τ t)) w κ Z L ∧
          ∑ᶠ c ∈ {c ∈ Icc s₀ s₁ ×ℂ {τ} | planeForm E (stripForm w.1) c = 0},
            hitSign o J φ G E c w.1 = ∑ t ∈ Z, orientationSign (L t) := by
  have hinj : Function.Injective (segmentPoint s₀ s₁ τ) := fun t t' h => by
    have := congrArg Complex.re h
    simpa [segmentPoint, (sub_pos.2 hs).ne'] using this
  have hT' : {c ∈ Icc s₀ s₁ ×ℂ {τ} | planeForm E (stripForm w.1) c = 0}.Finite := by
    refine finite_setOf_eq_zero (isCompact_Icc.reProdIm isCompact_singleton) ?_ fun c hc h2 => ?_
    · refine hE.continuous.comp_continuousOn ((StripDisc.continuousOn_stripForm w.1).comp
        Complex.equivRealProdCLM.continuous.continuousOn fun c hc => ⟨⟨?_, ?_⟩, mem_univ _⟩)
      · exact hs₀.le.trans hc.1.1
      · exact hc.1.2.trans hs₁.le
    · obtain ⟨ε, hε, h3⟩ := hhit c hc h2
      exact h3.deriv_ne_zero hp hp' hα hβ hT hJ hF (hG.subset w.2) hε
  have hfin : {t ∈ Icc (0 : ℝ) 1 |
      planeForm E (stripForm w.1) (segmentPoint s₀ s₁ τ t) = 0}.Finite :=
    .of_finite_image ((image_segmentPoint hs τ fun c => planeForm E (stripForm w.1) c = 0) ▸ hT')
      hinj.injOn
  have hz : ∀ t ∈ hfin.toFinset, t ∈ Ioo (0 : ℝ) 1 ∧
      planeForm E (stripForm w.1) (segmentPoint s₀ s₁ τ t) = 0 ∧
        ∃ ε ≠ 0, HasHitSign o J φ G E (segmentPoint s₀ s₁ τ t) w.1 ε := fun t ht => by
    obtain ⟨ht, h2⟩ := (Set.Finite.mem_toFinset _).1 ht
    refine ⟨⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, h2, hhit _
      ((image_segmentPoint hs τ fun _ => True).le (mem_image_of_mem _ ⟨ht, trivial⟩)).1 h2⟩
    · rintro rfl
      exact h0 (by simpa [segmentPoint] using h2)
    · rintro rfl
      exact h1 (by simpa [segmentPoint] using h2)
  obtain ⟨κ, L, hpass, hsign⟩ := hG.exists_isPassage (o := o) hp hp' hα hβ hT hJ hF h𝒥 hreg w
    hE (τ := τ) hs₀ hs hs₁ (fun t ht h2 => hfin.mem_toFinset.2 ⟨ht, h2⟩) hz
  refine ⟨hT', κ, _, L, hpass, ?_⟩
  rw [← image_segmentPoint hs τ, finsum_mem_image hinj.injOn,
    finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact Finset.sum_congr rfl fun t ht => (hsign t ht).symm

/-- **The turns at the ends.**  Let the discs of a one-manifold cut out by conditions meet the zeros
of `E` on a segment only with signs.  The paths of `E` along the segment converge at the ends to
paths without the origin; the turns of these, with the signs of the ends, add up to the signed
number of these zeros. -/
theorem IsCutOut.sum_sign_mul_turnsBetween_eq [SecondCountableTopology X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hG : IsCutOut J φ G S)
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w) {ι : Type*} [Finite ι] {e : ι → ℝ → S}
    (he : GLUB.IsEndSystem e) {σ : ι → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hend : ∀ i, ∀ᶠ t in atTop, GLUB.IsDirectedAt (positiveCoordinates o J φ G S) (e i) (σ i) t)
    {E : X → ℂ} (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) (hs₁ : s₁ < 1)
    (hhit : ∀ w ∈ S, ∀ a ∈ Icc s₀ s₁ ×ℂ {τ}, planeForm E (stripForm w) a = 0 →
      ∃ ε ≠ 0, HasHitSign o J φ G E a w ε) {b b' : ℂ}
    (hb : ∀ w ∈ S, 0 < (planeForm E (stripForm w) ⟨s₀, τ⟩ / b).re)
    (hb' : ∀ w ∈ S, 0 < (planeForm E (stripForm w) ⟨s₁, τ⟩ / b').re) {δ : ι → ℝ → ℂ}
    (hδ : ∀ i, ContinuousOn (δ i) (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, δ i t ≠ 0) ∧
      0 < (δ i 0 / b).re ∧ 0 < (δ i 1 / b').re ∧ TendstoUniformlyOn
        (fun t s => planeForm E (stripForm (e i t).1) (segmentPoint s₀ s₁ τ s)) (δ i) atTop
          (Icc 0 1)) :
    ∑ᶠ i, σ i * turnsBetween b b' (δ i) =
      ∑ᶠ w ∈ S, ∑ᶠ a ∈ {a ∈ Icc s₀ s₁ ×ℂ {τ} | planeForm E (stripForm w) a = 0},
        hitSign o J φ G E a w := by
  obtain ⟨hC, hM⟩ := hG.isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF h𝒥 hreg
  set γ : S → ℝ → ℂ := fun w t => planeForm E (stripForm w.1) (segmentPoint s₀ s₁ τ t)
  have hγ := continuousOn_planeForm (τ := τ) hE.continuous hs₀ hs hs₁ S
  have h0 : ∀ w, γ w 0 = planeForm E (stripForm w.1) ⟨s₀, τ⟩ := fun w => by simp [γ, segmentPoint]
  have h1 : ∀ w, γ w 1 = planeForm E (stripForm w.1) ⟨s₁, τ⟩ := fun w => by simp [γ, segmentPoint]
  have hne : ∀ {z c : ℂ}, 0 < (z / c).re → z ≠ 0 := fun h h0 => by simp [h0] at h
  choose κ T L hpass hsign using fun w : S => (hG.exists_isPassage_hits (o := o) hp hp' hα hβ hT hJ
    hF h𝒥 hreg w hE hs₀ hs hs₁ (hhit w.1 w.2) (hne (hb w.1 w.2)) (hne (hb' w.1 w.2))).2
  have hZ := finite_setOf_exists_eq_zero he hM hC hγ (fun w _ => ⟨_, _, _, hpass w⟩) fun i => by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (hδ i).1.norm
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hδ i).2.2.2.2 _
      (norm_pos_iff.2 ((hδ i).2.1 t₀ ht₀))] with t ht s hs h2
    have h3 := (hmin hs).trans_lt' (ht s hs)
    rw [show planeForm E (stripForm (e i t).1) (segmentPoint s₀ s₁ τ s) = 0 from h2,
      dist_zero_right] at h3
    exact lt_irrefl _ h3
  have h2 := SymplecticKhovanov.sum_sign_mul_turnsBetween_eq (γ := γ) he hM hC hσ hend hγ
    (fun w => by rw [h0]; exact hb w.1 w.2) (fun w => by rw [h1]; exact hb' w.1 w.2) hZ.toFinset
    (fun w hw t ht h2 => hw (hZ.mem_toFinset.2 ⟨t, ht, h2⟩)) (fun w _ => hpass w) hδ
  rw [h2, ← finsum_set_coe_eq_finsum_mem S, finsum_congr hsign,
    finsum_eq_sum_of_support_subset _ fun w hw => ?_]
  obtain ⟨t, ht, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h3 := (hpass w).hasFDerivAt t ht
  exact hZ.mem_toFinset.2 ⟨t, Ioo_subset_Icc_self h3.1, h3.2.1⟩

end SeidelSmith
