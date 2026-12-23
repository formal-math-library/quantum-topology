/-
Discs over the bigon at the mouths of the necks.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.EdgeValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.LargePair
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NearNecks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckDistance
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterAnnulus

/-!
# The mouths of the necks

A structure with necks differs from the one without them only near two points of the edges of the
bigon.  Off small squares about these points its discs over the bigon are near a disc of the
structure without necks.  So on the half circles where the necks begin they are short, and near the
value of this disc at the point of the edge.

## Main results

* `SeidelSmith.IsComparison.exists_forall_halfAnnulus`: strips near the two points.
* `SeidelSmith.IsComparison.exists_forall_mouth`: the discs at the mouths of the necks.
-/

open Set Filter HeegaardFloer EmbeddedKahler Function FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath)
open Manifold.IsChartExtension (restrictPath)
open Metric (closedBall)
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace SeidelSmith

/-! ### The beginning of a neck -/

section Neck

private theorem outerPart_subset {r r' : ℝ} (h : r ≤ r') : outerPart r' ⊆ outerPart r :=
  compl_subset_compl.2 (union_subset_union (Metric.closedBall_subset_closedBall h)
    (Metric.closedBall_subset_closedBall h))

variable {b : Bool} {ρ t : ℝ}

private theorem contDiff_neckPoint : ContDiff ℝ ∞ (neckPoint b ρ) := by
  cases b
  · exact contDiff_neckMap.const_smul ρ
  · exact contDiff_const.sub (contDiff_neckMap.const_smul ρ)

private theorem dist_neckPoint (hρ : 0 ≤ ρ) (z : ℝ × ℝ) :
    dist (neckPoint b ρ z) (if b then 1 else 0, 0) = ρ * ‖neckMap z‖ := by
  have h1 : ‖ρ • neckMap z‖ = ρ * ‖neckMap z‖ := by rw [norm_smul, Real.norm_of_nonneg hρ]
  cases b
  · simpa [neckPoint, Prod.mk_zero_zero] using h1
  · simpa [neckPoint, dist_eq_norm] using h1

/-- The beginning of the neck is a half circle. -/
private theorem norm_neckMap (t : ℝ) : 1 / 2 ≤ ‖neckMap (t, 0)‖ ∧ ‖neckMap (t, 0)‖ ≤ 1 := by
  have h1 : ‖neckMap (t, 0)‖ = max |Real.sin (π * t)| |Real.cos (π * t)| := by
    simp [neckMap, Prod.norm_def]
  rw [h1]
  refine ⟨?_, max_le (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)⟩
  by_contra! h
  obtain ⟨h2, h3⟩ := max_lt_iff.1 h
  nlinarith [Real.sin_sq_add_cos_sq (π * t), sq_abs (Real.sin (π * t)), sq_abs (Real.cos (π * t)),
    abs_nonneg (Real.sin (π * t)), abs_nonneg (Real.cos (π * t))]

private theorem neckPoint_mem_strip {z : ℝ × ℝ} (hρ : 0 ≤ ρ) (hz : z.1 ∈ Icc (0 : ℝ) 1)
    (h : ρ * Real.exp (-(π * z.2)) ≤ 1) : neckPoint b ρ z ∈ Icc (0 : ℝ) 1 ×ˢ univ := by
  have h1 : 0 ≤ Real.sin (π * z.1) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_nonneg hz.1) (mul_le_of_le_one_right Real.pi_nonneg hz.2)
  have h2 : ρ * Real.exp (-(π * z.2)) * Real.sin (π * z.1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, mul_le_one₀ h h1 (Real.sin_le_one _)⟩
  cases b
  · exact ⟨by simpa [neckPoint, neckMap, mul_assoc] using h2, mem_univ _⟩
  · refine ⟨?_, mem_univ _⟩
    have h3 : (neckPoint true ρ z).1 = 1 - ρ * Real.exp (-(π * z.2)) * Real.sin (π * z.1) := by
      simp [neckPoint, neckMap, mul_assoc]
    rw [h3]
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

private theorem norm_fderiv_neckPoint (hρ : 0 ≤ ρ) :
    ‖fderiv ℝ (neckPoint b ρ) (t, 0) (1, 0)‖ ≤ π * ρ := by
  have h1 : HasDerivAt (fun s : ℝ => neckMap (s, 0)) (π * Real.cos (π * t), π * Real.sin (π * t))
      t := by
    have h2 : HasDerivAt (fun s : ℝ => π * s) π t := by simpa using (hasDerivAt_id t).const_mul π
    have h3 := (h2.sin).prodMk (h2.cos).neg
    simpa [neckMap, mul_comm] using h3
  have h2 : ‖(π * Real.cos (π * t), π * Real.sin (π * t))‖ ≤ π := by
    rw [Prod.norm_def]
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact max_le (mul_le_of_le_one_right Real.pi_pos.le (Real.abs_cos_le_one _))
      (mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _))
  have h3 : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
  have h4 := ((contDiff_neckPoint (b := b) (ρ := ρ)).differentiable (by simp)
    (t, 0)).hasFDerivAt.comp_hasDerivAt t h3
  have h5 : ∃ c : ℝ, |c| = ρ ∧ HasDerivAt (neckPoint b ρ ∘ fun s : ℝ => (s, 0))
      (c • (π * Real.cos (π * t), π * Real.sin (π * t))) t := by
    cases b
    · exact ⟨ρ, abs_of_nonneg hρ, h1.const_smul ρ⟩
    · refine ⟨-ρ, by rw [abs_neg, abs_of_nonneg hρ], ?_⟩
      rw [neg_smul]
      exact (h1.const_smul ρ).const_sub _
  obtain ⟨c, hc, h6⟩ := h5
  rw [h4.unique h6, norm_smul, Real.norm_eq_abs, hc, mul_comm π ρ]
  exact mul_le_mul_of_nonneg_left h2 hρ

private theorem eventually_neckPoint_mem (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, 0), neckPoint b ρ z ∈ Icc (0 : ℝ) 1 ×ˢ univ := by
  have h1 : {z : ℝ × ℝ | ρ * Real.exp (-(π * z.2)) < 1} ∈ 𝓝 (t, (0 : ℝ)) :=
    (isOpen_lt (f := fun z : ℝ × ℝ => ρ * Real.exp (-(π * z.2))) (by fun_prop)
      continuous_const).mem_nhds (by simpa using hρ')
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with z hz hz' using
    neckPoint_mem_strip hρ hz.1 (le_of_lt hz')

/-- The speed of a map along the beginning of the neck. -/
private theorem norm_fderivWithin_neckPoint {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℝ → W} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : DifferentiableWithinAt ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) (neckPoint b ρ (t, 0))) :
    ‖fderivWithin ℝ (fun z => f (neckPoint b ρ z)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (1, 0)‖ ≤
      π * (ρ * ‖fderivWithin ℝ f (Icc (0 : ℝ) 1 ×ˢ univ) (neckPoint b ρ (t, 0))‖) := by
  have hn := ((contDiff_neckPoint (b := b) (ρ := ρ)).differentiable (by simp) (t, 0)).hasFDerivAt
  have h1 : fderivWithin ℝ (fun z => f (neckPoint b ρ z)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) = _ :=
    (hf.hasFDerivWithinAt.comp_of_tendsto (t, 0) hn.hasFDerivWithinAt (tendsto_nhdsWithin_iff.2
      ⟨hn.continuousAt.continuousWithinAt, eventually_neckPoint_mem hρ hρ'⟩)).fderivWithin
        ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) (t, 0) ⟨ht, mem_univ _⟩)
  rw [h1, ContinuousLinearMap.comp_apply, ← mul_assoc, mul_comm (π * ρ)]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_fderiv_neckPoint hρ) (norm_nonneg _))

end Neck

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z]
  [LindelofSpace (Z × PlanePair)] {ι : Z → E} {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {L V C K : Set Z} {deg : Z → ℤ} {T : Type} [TopologicalSpace T] [FirstCountableTopology T] {t : T}
  {D : Set (T × (Z × PlanePair))} {ε : ℝ}

/-- **Strips over the bigon off small squares** about the two points are short on half annuli about
them, and near the values there of discs of the structure `A`, for all structures near it. -/
theorem IsComparison.exists_forall_halfAnnulus {O : Set (Z × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (Z × PlanePair)}
    (hC : IsComparison J (fun _ => id) L V (fun _ => deg) A) (hA : IsSuspension J O A)
    (hι : IsKahlerEmbedding (d := d) ι) (hJ : IsTamedFamily ι C J)
    (hT : IsStraightPair (d := d) L V) (hL : IsExactSubset (d := d) ι L)
    (hV : IsExactSubset (d := d) ι V) (hK : IsCompact K) (hD : IsClosed D)
    (hD' : ∀ x y u s, IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u →
      (t, stripForm u (1 / 2, s)) ∈ D →
        2 ≤ suspendedDegree (fun _ => deg) x - suspendedDegree (fun _ => deg) y) (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∃ r ∈ Ioc 0 (ρ / 4),
      ∀ᶠ B in 𝓝[shearedOff (fun ζ => J (bend ζ)) O O A] A ×ˢ 𝓝 t, ∀ w x y,
        IsStripSolution (movingSet (fun _ => id) V) (restingSet L) (fun z => B.1 z.1) (outerPart r)
          w →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r,
          (w z).1 ∈ K ∧ (w z).2 = (rightCorner, stripForm planeBigon z)) →
        x ∈ restingSet L ∩ movingSet (fun _ => id) V →
        y ∈ restingSet L ∩ movingSet (fun _ => id) V →
        (∀ W ∈ 𝓝 x, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), w z ∈ W) →
        (∀ W ∈ 𝓝 y, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, w z ∈ W) →
        (suspendedDegree (fun _ => deg) x - suspendedDegree (fun _ => deg) y ≤ 2 ∨
          suspendedDegree (fun _ => deg) x - suspendedDegree (fun _ => deg) y ≤ 3 ∧
            ∃ s, (B.2, w (1 / 2, s)) ∈ D) →
        ∀ b ∈ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)), ∃ m ∈ edgeValues (restingSet L)
            (movingSet (fun _ => id) V) A (suspendedDegree fun _ => deg) {p | (t, p) ∈ D} b,
          ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r, ρ / 2 ≤ dist z b → dist z b ≤ ρ →
            dist (ι (w z).1) (ι m) ≤ ε ∧
              ρ * ‖fderivWithin ℝ (fun z => ι (w z).1) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ ε := by
  have : T2Space Z := hι.1.isEmbedding.t2Space
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  set δ : Z × PlanePair → ℤ := suspendedDegree fun _ => deg
  -- a confined pair for the strips over `K`
  obtain ⟨W, _, _, _, e, θ, kα, kβ, K', ℓ, hKK', hconf, hℓ⟩ := hC.exists_isConfinedPair_superset hι
    (fun t s hs x v hv => (hJ.isTamedStructure t).pos s hs x v hv) hT hL hV (hK.prod
      ((isCompact_singleton (x := rightCorner)).prod (isCompact_range planeBigon.continuous)))
  have hdeg : ∀ x y u, IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u →
      (∃ z z', u z ≠ u z') → δ y < δ x := fun x y u hu hne =>
    hconf.straight.degree_lt hconf.tamedPath (p := 3) (by norm_num) (by norm_num)
      (hC.hasIndices.hasRegularDiscs (isAlmostComplexPath_complexStructurePath_suspension hι)
        hconf.straight hconf.tamedPath (by norm_num) (by norm_num)) hu hne
  have hdeg' : ∀ x y u, IsDiscBetween (restingSet L) (movingSet (fun _ => id) V) A x y u →
      0 ≤ δ x - δ y := fun x y u hu => by
    by_cases h : ∃ z z', u z ≠ u z'
    · exact (sub_pos.2 (hdeg x y u hu h)).le
    · push Not at h
      have h1 : x = y := (hu.isWhitneyDisk.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans ((h _ _).trans
        (hu.isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl))
      rw [h1, sub_self]
  -- the structures near `A`
  set Q := shearedOff (fun ζ : PlanePair => J (bend ζ)) O O A
  have hF : IsExactMotion (d := d) ι (fun _ => id) (fun _ => id) V :=
    let ⟨k, hk, hkV⟩ := hV
    ⟨contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => k,
      hk.comp contMDiff_snd, fun _ _ => hkV⟩
  have hQ : ∀ J' ∈ Q, IsTamedPath (restingSet L) (movingSet (fun _ => id) V) J' := fun J' hJ' =>
    IsSuspension.isTamedPath hι hF hJ hJ'.1 (hL.inducedForm_eq_zero hι hT.flattened_fst)
      ((image_id V).symm ▸ hT.flattened_snd)
  have hAQ : A ∈ Q := ⟨hA, fun _ _ _ _ => rfl⟩
  have : FirstCountableTopology Q := firstCountableTopology_shearedOff
  let G : Set ((ℝ × ℝ) × (Z × PlanePair)) :=
    {q | q.1 ∈ HeegaardFloer.strip ∧ q.2.2 = (rightCorner, stripForm planeBigon q.1)}
  have hG : IsClosed G := isClosed_overBigon
  have hε' : 0 < ε / (‖ℓ‖ + 1) := by positivity
  obtain ⟨ρ₁, hρ₁, key₁⟩ := hconf.exists_forall_annulus hdeg hQ hAQ (C := univ) isClosed_univ t hG 2
    hε'
  obtain ⟨ρ₂, hρ₂, key₂⟩ := hconf.exists_forall_annulus hdeg hQ hAQ hD t hG 3 hε'
  refine ⟨min ρ₁ ρ₂, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨r₁, hr₁, key₁⟩ := key₁ ρ ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩
  obtain ⟨r₂, hr₂, key₂⟩ := key₂ ρ ⟨hρ.1, hρ.2.trans (min_le_right _ _)⟩
  have hρ0 : 0 < ρ := hρ.1
  set r := min (min r₁ r₂) (ρ / 4)
  have hr₁' : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂' : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨r, ⟨by positivity, min_le_right _ _⟩, ?_⟩
  have key := key₁.and key₂
  rw [nhds_prod_eq, eventually_prod_iff] at key
  obtain ⟨pT, hpT, pQ, hpQ, key⟩ := key
  rw [nhds_subtype_eq_comap, eventually_comap] at hpQ
  filter_upwards [((hpQ.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).prod_mk hpT]
  rintro ⟨B, t'⟩ ⟨⟨hB, hBQ⟩, ht'⟩ w x y hw hwK hx hy hbot htop hN b hb
  obtain ⟨key₁, key₂⟩ := key ht' (hB ⟨B, hBQ⟩ rfl)
  have hwK' : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r, w z ∈ K' ∧ (z, w z) ∈ G := fun z hz => by
    refine ⟨hKK' ⟨(hwK z hz).1, ?_⟩, hz.1, (hwK z hz).2⟩
    rw [(hwK z hz).2]
    refine ⟨rfl, ?_⟩
    simp only [stripForm, diskExtension]
    split_ifs <;> exact mem_range_self _
  have hends {x : Z × PlanePair} {S : ℝ → Set (ℝ × ℝ)}
      (h : ∀ W ∈ 𝓝 x, ∃ R : ℝ, ∀ z ∈ S R, w z ∈ W) (ε : ℝ) (hε : 0 < ε) :
      ∃ R : ℝ, ∀ z ∈ S R, dist (e (w z)) (e x) < ε :=
    h _ (hconf.contMDiff.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  have hO {u : C(closedBall (0 : ℂ) 1, Z × PlanePair)}
      (h : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, (z, stripForm u z) ∈ G) : IsOverBigon 0 u := fun z hz => by
    rw [add_zero]
    exact (h z hz).2
  -- the disc near the strip
  obtain ⟨p, q, u, hu, huO, hN', hann⟩ : ∃ p q u, IsDiscBetween (restingSet L)
      (movingSet (fun _ => id) V) A p q u ∧ IsOverBigon 0 u ∧ (δ p - δ q ≤ 2 ∨
        δ p - δ q ≤ 3 ∧ ∃ s, (t, stripForm u (1 / 2, s)) ∈ D) ∧
      ∀ b ∈ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ρ / 2 ≤ dist z b → dist z b ≤ ρ →
          dist (e (w z)) (e (stripForm u b)) ≤ ε / (‖ℓ‖ + 1) ∧
            ρ * ‖fderivWithin ℝ (fun z => e (w z)) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ ε / (‖ℓ‖ + 1) := by
    rcases hN with hN | ⟨hN, s, hs⟩
    · obtain ⟨p, q, u, hu, huO, hN', hann⟩ := key₁ w x y 0
        (hw.mono (isOpen_outerPart _) (outerPart_subset hr₁'))
        (fun z hz => hwK' z ⟨hz.1, outerPart_subset hr₁' hz.2⟩) hx hy hN (hends hbot) (hends htop)
          (mem_univ _)
      refine ⟨p, q, u, hu, hO huO, .inl ?_, hann⟩
      rcases hN' with hN' | ⟨p', q', u', hu', hN', -⟩
      · exact hN'.1
      · linarith [hdeg' p' q' u' hu']
    · obtain ⟨p, q, u, hu, huO, hN', hann⟩ := key₂ w x y s
        (hw.mono (isOpen_outerPart _) (outerPart_subset hr₂'))
        (fun z hz => hwK' z ⟨hz.1, outerPart_subset hr₂' hz.2⟩) hx hy hN (hends hbot) (hends htop)
          hs
      refine ⟨p, q, u, hu, hO huO, hN'.symm.imp ?_ id, hann⟩
      rintro ⟨p', q', u', hu', hN', hd⟩
      linarith [hD' p' q' u' 0 hu' hd]
  refine ⟨_, ⟨p, q, u, hu, huO, rfl, hN'⟩, fun z hz h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := hann b hb z hz.1 h1 h2
  have hle {x : ℝ} (hx : x ≤ ε / (‖ℓ‖ + 1)) (h0 : 0 ≤ x) : ‖ℓ‖ * x ≤ ε := by
    linarith [(le_div_iff₀ (by positivity)).1 hx]
  have hf : DifferentiableWithinAt ℝ (fun z => e (w z)) (Icc (0 : ℝ) 1 ×ˢ univ) z :=
    ((hconf.contMDiff.comp_contMDiffOn hw.contMDiffOn).contDiffOn.differentiableOn (by simp) z
      hz.symm).mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds
        ((isOpen_outerPart _).mem_nhds hz.2)) self_mem_nhdsWithin)
  have hf' := ℓ.hasFDerivAt.comp_hasFDerivWithinAt z hf.hasFDerivWithinAt
  simp only [← hℓ]
  refine ⟨(ℓ.dist_le_opNorm _ _).trans (hle h3 dist_nonneg),
    le_trans ?_ (hle h4 (by positivity))⟩
  rw [show (fun z => ℓ (e (w z))) = ℓ ∘ fun z => e (w z) from rfl, hf'.fderivWithin
    ((uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_univ) z hz.1), mul_left_comm ‖ℓ‖]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hρ.1.le

/-- **At the mouths of the necks** the discs over the bigon are short and near the values at the
edges of discs of the structure without necks, for all structures near one with small necks. -/
theorem IsComparison.exists_forall_mouth [Nonempty Z] {P : Type} [TopologicalSpace P]
    [ChartedSpace (Fin d → ℂ) P] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P] {j : Z → P}
    (hj : Manifold.IsChartExtension (Fin d → ℂ) j) {O : Set (P × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)}
    (hC : IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A))
    (hA : IsSuspension (fun t => hj.extendPath (J t)) O A) (hι : IsKahlerEmbedding (d := d) ι)
    (hJ : IsTamedFamily ι C J) (hT : IsStraightPair (d := d) L V)
    (hL : IsExactSubset (d := d) ι L) (hV : IsExactSubset (d := d) ι V) (hK : IsCompact K)
    (hD : IsClosed D) (hD' : ∀ x y u s, IsDiscBetween (restingSet L) (movingSet (fun _ => id) V)
      (restrictPath (Prod.map j id) A) x y u → (t, stripForm u (1 / 2, s)) ∈ D →
        2 ≤ suspendedDegree (fun _ => deg) x - suspendedDegree (fun _ => deg) y) (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
      ∀ {a : ℝ} {N : Bool → NeckData d Z} {U O' : Set (P × PlanePair)}
        {A' : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)}, 0 < a →
      (∀ b, (N b).IsTamed ι C) → U ⊆ O → (∀ p ∈ U, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4)) →
      A' = neckedStructure hj J N a r A →
      ∀ᶠ B in 𝓝[shearedOff (fun ζ => hj.extendPath (neckedFamily J N a r (bend ζ))) O' U A'] A' ×ˢ
          𝓝 t, ∀ x y u, IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) B.1
            (Prod.map j id x) (Prod.map j id y) u → IsOverBigon 0 u →
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ outerPart r, (stripForm u z).1 ∈ j '' K) →
        (suspendedDegree (fun _ => deg) x - suspendedDegree (fun _ => deg) y ≤ 2 ∨
          suspendedDegree (fun _ => deg) x - suspendedDegree (fun _ => deg) y ≤ 3 ∧
            ∃ s m, (B.2, m) ∈ D ∧ Prod.map j id m = stripForm u (1 / 2, s)) →
        ∀ (b : Bool) (v : ℝ × ℝ → Z), (∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, 0),
            j (v z) = (stripForm u (neckPoint b ρ z)).1) →
          ∃ m ∈ edgeValues (restingSet L) (movingSet (fun _ => id) V)
              (restrictPath (Prod.map j id) A) (suspendedDegree fun _ => deg) {p | (t, p) ∈ D}
                (if b then 1 else 0, 0),
            ∀ t ∈ Icc (0 : ℝ) 1, dist (ι (v (t, 0))) (ι m) ≤ ε ∧
              ‖fderivWithin ℝ (fun z => ι (v z)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (1, 0)‖ ≤ ε := by
  have hi : Injective (Prod.map j (id : PlanePair → PlanePair)) :=
    hj.isOpenEmbedding.injective.prodMap injective_id
  obtain ⟨ρ₀, hρ₀, key⟩ := hC.exists_forall_halfAnnulus (O := Prod.map j id ⁻¹' O) hA.restrict hι hJ
    hT hL hV hK hD hD' (div_pos hε Real.pi_pos)
  refine ⟨min ρ₀ (1 / 2), by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  have hρ1 : ρ ≤ 1 / 2 := hρ.2.trans (min_le_right _ _)
  obtain ⟨r₀, hr₀, key⟩ := key ρ ⟨hρ0, hρ.2.trans (min_le_left _ _)⟩
  have hr₀0 : 0 < r₀ := hr₀.1
  refine ⟨min r₀ (1 / 32), by positivity, fun r hr a N U O' A' ha hN hUO hU hA' => ?_⟩
  have hsub := outerPart_subset (hr.2.trans (min_le_left _ _))
  have hr16 : r < 1 / 16 := (hr.2.trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨S, hSA, hSc, hS⟩ := exists_structure_without_necks (O' := O') hj hA hN ha hr.1 hr16 hUO hU
    hA'
  rw [ContinuousWithinAt, hSA] at hSc
  have hSQ : ∀ᶠ B in 𝓝[shearedOff (fun ζ => hj.extendPath (neckedFamily J N a r (bend ζ))) O' U A']
      A', S B ∈ shearedOff (fun ζ : PlanePair => J (bend ζ)) (Prod.map j id ⁻¹' O)
        (Prod.map j id ⁻¹' O) (restrictPath (Prod.map j id) A) :=
    eventually_mem_nhdsWithin.mono fun B hB =>
      ⟨(hS B hB).1.1, fun s hs p hp => (hS B hB).1.2 s hs p fun h => hp (hUO h)⟩
  filter_upwards [((tendsto_nhdsWithin_iff.2 ⟨hSc, hSQ⟩).prodMap (tendsto_id (x := 𝓝 t))).eventually
    key, eventually_mem_nhdsWithin.prod_inl _]
  rintro ⟨B, t'⟩ key hB x y u hu huO huK hN b v hv
  obtain ⟨w, x', y', hw, hwu, hx, hxx, hy, hyy, hbot, htop⟩ := (hS B hB).2 hT (fun t =>
    (hJ.isTamedStructure t).isTamedPath hι (hL.inducedForm_eq_zero hι hT.flattened_fst)
      (hV.inducedForm_eq_zero hι hT.flattened_snd)) hu huO fun z hz =>
        image_subset_range _ _ (huK z hz)
  obtain rfl := hi hxx
  obtain rfl := hi hyy
  set c : ℝ × ℝ := (if b then 1 else 0, 0)
  obtain ⟨m, hm, hmw⟩ := key w x' y' (hw.mono (isOpen_outerPart _) hsub) (fun z hz => by
    have h1 := hwu z ⟨hz.1, hsub hz.2⟩
    obtain ⟨k, hk, hkz⟩ := huK z ⟨hz.1, hsub hz.2⟩
    refine ⟨(hj.isOpenEmbedding.injective (hkz.trans (congrArg Prod.fst h1).symm)) ▸ hk,
      (congrArg Prod.snd h1).trans ?_⟩
    simpa using huO z hz.1) hx hy hbot htop (hN.imp_right fun ⟨hN, s, m, hm, hms⟩ => ⟨hN, s, by
      have hs : ((1 / 2, s) : ℝ × ℝ) ∈ outerPart r := by
        have h1 (b : ℝ) : |1 / 2 - b| ≤ dist ((1 / 2, s) : ℝ × ℝ) (b, 0) := by
          rw [Prod.dist_eq, Real.dist_eq]
          exact le_max_left _ _
        have h2 := h1 0
        have h3 := h1 1
        norm_num at h2 h3
        rintro (h | h) <;> linarith [Metric.mem_closedBall.1 h]
      exact (hi ((hwu _ ⟨⟨by norm_num, mem_univ _⟩, hs⟩).trans hms.symm)) ▸ hm⟩) c (by
        cases b <;> simp [c])
  refine ⟨m, hm, fun τ hτ => ?_⟩
  set z₀ := neckPoint b ρ (τ, 0)
  have hz₀ : z₀ ∈ Icc (0 : ℝ) 1 ×ˢ univ := neckPoint_mem_strip hρ0.le hτ (by simp; linarith)
  have hz₁ : ρ / 2 ≤ dist z₀ c := by
    rw [dist_neckPoint hρ0.le]
    nlinarith [(norm_neckMap τ).1]
  have hz₂ : dist z₀ c ≤ ρ := (dist_neckPoint hρ0.le _).trans_le
    (mul_le_of_le_one_right hρ0.le (norm_neckMap τ).2)
  have hz₃ : z₀ ∈ outerPart r₀ := by
    have h1 : dist ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) = 1 := by simp [Prod.dist_eq]
    have h2 := dist_triangle_left ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) z₀
    have h3 := hr₀.2
    cases b <;> simp only [c, Bool.false_eq_true, if_true, if_false] at hz₁ hz₂ <;>
      rintro (h | h) <;> linarith [Metric.mem_closedBall.1 h]
  obtain ⟨h1, h2⟩ := hmw z₀ ⟨hz₀, hz₃⟩ hz₁ hz₂
  have hO := (isOpen_outerPart r).mem_nhds (hsub hz₃)
  have hev : (fun z => ι (v z)) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (τ, 0)]
      fun z => ι (w (neckPoint b ρ z)).1 := by
    filter_upwards [hv τ hτ, eventually_neckPoint_mem hρ0.le (by linarith),
      mem_nhdsWithin_of_mem_nhds (contDiff_neckPoint.continuous.continuousAt.preimage_mem_nhds hO)]
      with z h3 h4 h5
    rw [hj.isOpenEmbedding.injective (h3.trans (congrArg Prod.fst (hwu _ ⟨h4, h5⟩)).symm)]
  have hev' : ι (v (τ, 0)) = ι (w z₀).1 := hev.self_of_nhdsWithin ⟨hτ, mem_univ _⟩
  have hf : DifferentiableWithinAt ℝ (fun z => ι (w z).1) (Icc (0 : ℝ) 1 ×ˢ univ) z₀ :=
    (((hι.1.contMDiff.comp (contMDiff_fst.comp contMDiff_ofJoined)).comp_contMDiffOn
      hw.contMDiffOn).contDiffOn.differentiableOn (by simp) z₀
        ⟨hsub hz₃, hz₀⟩).mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds hO)
          self_mem_nhdsWithin)
  rw [hev', hev.fderivWithin_eq hev']
  exact ⟨h1.trans (div_le_self hε.le (by linarith [Real.pi_gt_three])),
    (norm_fderivWithin_neckPoint hρ0.le (by linarith) hτ hf).trans
      ((le_div_iff₀' Real.pi_pos).1 h2)⟩

end SeidelSmith
