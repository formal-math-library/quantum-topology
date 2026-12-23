/-
Smooth spheres near an injective image of a lens bound balls.
-/
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Fibres
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.LoopsFill

/-!
# Cells in a closed 3-manifold

However wildly a cell of the form of a lens over a rectangle lies in a closed 3-manifold, the
smooth spheres near it bound balls.  A point has this property by Alexander's theorem, and the
cell is seen through its coordinates, whose slabs are retracts of the space.

## Main results

* `FurtherProofs.NearSpheres.loopsFill_image_lens`
* `FurtherProofs.NearSpheres.ballsNear_image_lens`
-/

open Set Metric Function Topology CassonGordon
open scoped Manifold ContDiff

namespace FurtherProofs.NearSpheres

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- Smooth spheres near a point bound balls. -/
theorem ballsNear_singleton (p : N) : BallsNear {p} := by
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 c.open_target (c p) (mem_chart_target _ p)
  set B := OpenPartialHomeomorph.univBall (c p) r
  have hB : B.target = ball (c p) r := OpenPartialHomeomorph.univBall_target (c p) hr
  have hBc : ∀ q, B q ∈ c.target := fun q => hball (hB ▸ B.map_source (by simp [B]))
  refine ⟨(c.trans B.symm).source, (c.trans B.symm).open_source,
    singleton_subset_iff.2 ⟨mem_chart_source _ p, ?_⟩, ballsIn_of_chart ?_ ?_ ?_⟩
  · exact (hB ▸ mem_ball_self hr : c p ∈ B.target)
  · refine ContMDiffOn.comp (t := ball (c p) r) ?_ (contMDiffOn_chart.mono fun x hx => hx.1) ?_
    · exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn
    · exact fun x hx => hB ▸ hx.2
  · exact contMDiffOn_chart_symm.comp OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      fun q _ => hBc q
  · exact eq_univ_of_forall fun q => ⟨by simp [B], hBc q⟩

/-- Smooth spheres near a set of at most one point bound balls. -/
theorem ballsNear_of_subsingleton [Nonempty N] {K : Set N} (hK : K.Subsingleton) : BallsNear K := by
  rcases hK.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  exacts [(ballsNear_singleton (Classical.arbitrary N)).mono (empty_subset _),
    ballsNear_singleton p]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- There are no loops near the empty set. -/
theorem loopsFill_empty : LoopsFill (∅ : Set N) := fun _ _ _ =>
  ⟨∅, isOpen_empty, subset_rfl, fun _ _ h => (h (show (1 : ℂ) ∈ sphere 0 1 by simp)).elim⟩

variable [T2Space N] [CompactSpace N] {F : ℂ × ℝ → N} {Z : Set (ℂ × ℝ)} {a b c d : ℝ} {ρ : ℂ → ℝ}

/-- Loops near the injective image of a compact retract of the space bound singular discs near
it. -/
theorem loopsFill_image (hZ : IsCompact Z) (hF : ContinuousOn F Z) (hi : InjOn F Z)
    {r : ℂ × ℝ → ℂ × ℝ} (hr : Continuous r) (hrZ : ∀ q, r q ∈ Z) (hrr : ∀ q ∈ Z, r q = q) :
    LoopsFill (F '' Z) :=
  loopsFill_of_leftInverse (hZ.image_of_continuousOn hF) (Jordan.continuousOn_invFunOn hZ hF hi)
    (hF.comp_continuous hr hrZ) (fun q => mem_image_of_mem F (hrZ q)) fun x hx => by
      obtain ⟨q, hq, rfl⟩ := hx
      rw [hi.leftInvOn_invFunOn hq, comp_apply, hrr q hq]

/-- If smooth spheres near the images of all fibres of a function bound balls, and loops near the
images of its slabs bound singular discs near them, spheres near the whole image bound balls. -/
theorem ballsNear_image_of_fibres (hZ : IsCompact Z) (hF : ContinuousOn F Z) (hi : InjOn F Z)
    {v : ℂ × ℝ → ℝ} (hv : Continuous v) (hf : ∀ t, BallsNear (F '' (Z ∩ v ⁻¹' {t})))
    (hl : ∀ s t, LoopsFill (F '' (Z ∩ v ⁻¹' Icc s t))) : BallsNear (F '' Z) := by
  have hK := hZ.image_of_continuousOn hF
  obtain ⟨m, hm⟩ := hZ.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    ⟨_, (hv.comp_continuousOn (Jordan.continuousOn_invFunOn hZ hF hi)).domRestrict⟩
  have huF : ∀ q ∈ Z, u (F q) = v q := fun q hq => by
    have := DFunLike.congr_fun hu ⟨F q, mem_image_of_mem F hq⟩
    simpa [hi.leftInvOn_invFunOn hq] using this
  have himage : ∀ T, F '' Z ∩ (fun x => u x + m) ⁻¹' T = F '' (Z ∩ v ⁻¹' ((· + m) ⁻¹' T)) :=
    fun T => by
      ext x
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hx⟩
        exact ⟨q, ⟨hq, by simpa [huF q hq] using hx⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hqv⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by simpa [huF q hq] using hqv⟩
  refine BallsNear.of_fibres hK (u := fun x => u x + m) (b := 2 * m)
    (u.continuous.add continuous_const) ?_ ?_ (fun t => ?_) fun s t _ _ _ => ?_
  · rintro _ ⟨q, hq, rfl⟩
    linarith [huF q hq, neg_le_of_abs_le (hm q hq)]
  · rintro _ ⟨q, hq, rfl⟩
    linarith [huF q hq, le_of_abs_le (hm q hq)]
  · rw [himage, show (· + m) ⁻¹' {t} = {t - m} by ext; exact eq_sub_iff_add_eq.symm]
    exact hf _
  · rw [himage, preimage_add_const_Icc]
    exact hl _ _

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] in
/-- A lens over a rectangle is compact. -/
theorem isCompact_lens (hρ : Continuous ρ) : IsCompact (lens (Icc a b ×ℂ Icc c d) ρ) := by
  have hQ : IsCompact (Icc a b ×ℂ Icc c d) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨m, hm⟩ := hQ.exists_bound_of_continuousOn hρ.continuousOn
  refine (hQ.prod (isCompact_Icc (a := -m) (b := m))).of_isClosed_subset ?_ fun q hq =>
    ⟨hq.1, abs_le.1 (hq.2.trans ((le_abs_self _).trans (hm _ hq.1)))⟩
  exact (hQ.isClosed.preimage continuous_fst).inter
    (isClosed_le continuous_snd.abs (hρ.comp continuous_fst))

/-- Loops near an injective image of a lens over a rectangle bound singular discs near it. -/
theorem loopsFill_image_lens (hρ : Continuous ρ) (h0 : ∀ p, 0 ≤ ρ p)
    (hF : ContinuousOn F (lens (Icc a b ×ℂ Icc c d) ρ))
    (hi : InjOn F (lens (Icc a b ×ℂ Icc c d) ρ)) :
    LoopsFill (F '' lens (Icc a b ×ℂ Icc c d) ρ) := by
  by_cases h : a ≤ b ∧ c ≤ d
  swap
  · rw [show lens (Icc a b ×ℂ Icc c d) ρ = ∅ from eq_empty_of_forall_notMem fun q hq => h
      ⟨hq.1.1.1.trans hq.1.1.2, hq.1.2.1.trans hq.1.2.2⟩, image_empty]
    exact loopsFill_empty
  -- the retraction moves every coordinate to the nearest point allowed
  let π : ℂ → ℂ := fun p => ⟨max a (min b p.re), max c (min d p.im)⟩
  have hπ : Continuous π := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.max (continuous_const.min Complex.continuous_re)).prodMk
      (continuous_const.max (continuous_const.min Complex.continuous_im)))
  refine loopsFill_image (isCompact_lens hρ) hF hi
    (r := fun q => (π q.1, max (-ρ (π q.1)) (min (ρ (π q.1)) q.2))) (by fun_prop)
    (fun q => ⟨⟨⟨le_max_left _ _, max_le h.1 (min_le_left _ _)⟩,
      le_max_left _ _, max_le h.2 (min_le_left _ _)⟩, ?_⟩) fun q hq => ?_
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith [h0 (π q.1)]) (min_le_left _ _)⟩
  · have hq1 : π q.1 = q.1 := Complex.ext (by simp [π, hq.1.1.1, hq.1.1.2])
      (by simp [π, hq.1.2.1, hq.1.2.2])
    have := abs_le.1 hq.2
    exact Prod.ext hq1 (by simp [hq1, this.1, this.2])

/-- Smooth spheres near the image of a segment in a fibre of the projection bound balls. -/
private theorem ballsNear_image_segment (hρ : Continuous ρ) (hab : b ≤ a) (hcd : d ≤ c)
    (hF : ContinuousOn F (lens (Icc a b ×ℂ Icc c d) ρ))
    (hi : InjOn F (lens (Icc a b ×ℂ Icc c d) ρ)) :
    BallsNear (F '' lens (Icc a b ×ℂ Icc c d) ρ) := by
  have : Nonempty N := ⟨F 0⟩
  have heq : ∀ q ∈ lens (Icc a b ×ℂ Icc c d) ρ, ∀ q' ∈ lens (Icc a b ×ℂ Icc c d) ρ, q.1 = q'.1 :=
    fun q hq q' hq' => Complex.ext
      (subsingleton_Icc_of_ge hab hq.1.1 hq'.1.1) (subsingleton_Icc_of_ge hcd hq.1.2 hq'.1.2)
  refine ballsNear_image_of_fibres (isCompact_lens hρ) hF hi continuous_snd (fun t => ?_)
    fun s t => ?_
  · refine ballsNear_of_subsingleton (Subsingleton.image (fun q hq q' hq' => ?_) F)
    exact Prod.ext (heq q hq.1 q' hq'.1) (hq.2.trans hq'.2.symm)
  rcases (lens (Icc a b ×ℂ Icc c d) ρ ∩ Prod.snd ⁻¹' Icc s t).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, image_empty]
    exact loopsFill_empty
  have hp2 := abs_le.1 hp.1.2
  refine loopsFill_image ((isCompact_lens hρ).inter_right (isClosed_Icc.preimage continuous_snd))
    (hF.mono inter_subset_left) (hi.mono inter_subset_left)
    (r := fun q => (p.1, max (max s (-ρ p.1)) (min (min t (ρ p.1)) q.2))) (by fun_prop)
    (fun q => ⟨⟨hp.1.1, abs_le.2 ⟨?_, ?_⟩⟩, ?_, ?_⟩) fun q hq => ?_
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact max_le (max_le (hp.2.1.trans hp2.2) (by linarith))
      ((min_le_left _ _).trans (min_le_right _ _))
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact max_le (max_le (hp.2.1.trans hp.2.2) (hp2.1.trans hp.2.2))
      ((min_le_left _ _).trans (min_le_left _ _))
  · have h1 := heq q hq.1 p hp.1
    have h2 := abs_le.1 hq.1.2
    rw [h1] at h2
    exact Prod.ext h1.symm (by simp [hq.2.1, hq.2.2, h2.1, h2.2])

/-- Smooth spheres near the image of the part of a lens over a vertical segment bound balls. -/
private theorem ballsNear_image_strip (hρ : Continuous ρ) (h0 : ∀ p, 0 ≤ ρ p) (hab : b ≤ a)
    (hF : ContinuousOn F (lens (Icc a b ×ℂ Icc c d) ρ))
    (hi : InjOn F (lens (Icc a b ×ℂ Icc c d) ρ)) :
    BallsNear (F '' lens (Icc a b ×ℂ Icc c d) ρ) := by
  have him : ∀ s t, lens (Icc a b ×ℂ Icc c d) ρ ∩ (fun q => q.1.im) ⁻¹' Icc s t =
      lens (Icc a b ×ℂ Icc (max c s) (min d t)) ρ := fun s t => by
    ext q
    simp only [lens, mem_inter_iff, mem_ofPred_eq, Complex.mem_reProdIm, mem_preimage, mem_Icc,
      max_le_iff, le_min_iff]
    tauto
  have hsub : ∀ s t, lens (Icc a b ×ℂ Icc (max c s) (min d t)) ρ ⊆ lens (Icc a b ×ℂ Icc c d) ρ :=
    fun s t => him s t ▸ inter_subset_left
  refine ballsNear_image_of_fibres (isCompact_lens hρ) hF hi (v := fun q => q.1.im)
    (Complex.continuous_im.comp continuous_fst) (fun t => ?_) fun s t => ?_
  · rw [← Icc_self t, him]
    exact ballsNear_image_segment hρ hab ((min_le_right _ _).trans (le_max_right _ _))
      (hF.mono (hsub t t)) (hi.mono (hsub t t))
  · rw [him]
    exact loopsFill_image_lens hρ h0 (hF.mono (hsub s t)) (hi.mono (hsub s t))

/-- Smooth spheres near an injective image of a lens over a rectangle bound balls. -/
theorem ballsNear_image_lens (hρ : Continuous ρ) (h0 : ∀ p, 0 ≤ ρ p)
    (hF : ContinuousOn F (lens (Icc a b ×ℂ Icc c d) ρ))
    (hi : InjOn F (lens (Icc a b ×ℂ Icc c d) ρ)) :
    BallsNear (F '' lens (Icc a b ×ℂ Icc c d) ρ) := by
  have hre : ∀ s t, lens (Icc a b ×ℂ Icc c d) ρ ∩ (fun q => q.1.re) ⁻¹' Icc s t =
      lens (Icc (max a s) (min b t) ×ℂ Icc c d) ρ := fun s t => by
    ext q
    simp only [lens, mem_inter_iff, mem_ofPred_eq, Complex.mem_reProdIm, mem_preimage, mem_Icc,
      max_le_iff, le_min_iff]
    tauto
  have hsub : ∀ s t, lens (Icc (max a s) (min b t) ×ℂ Icc c d) ρ ⊆ lens (Icc a b ×ℂ Icc c d) ρ :=
    fun s t => hre s t ▸ inter_subset_left
  refine ballsNear_image_of_fibres (isCompact_lens hρ) hF hi (v := fun q => q.1.re)
    (Complex.continuous_re.comp continuous_fst) (fun t => ?_) fun s t => ?_
  · rw [← Icc_self t, hre]
    exact ballsNear_image_strip hρ h0 ((min_le_right _ _).trans (le_max_right _ _))
      (hF.mono (hsub t t)) (hi.mono (hsub t t))
  · rw [hre]
    exact loopsFill_image_lens hρ h0 (hF.mono (hsub s t)) (hi.mono (hsub s t))

end FurtherProofs.NearSpheres
