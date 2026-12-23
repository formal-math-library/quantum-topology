/-
Fans which start in another chart.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedRadial
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendCutFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.PinnedFields
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StartIsotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.StraightPath

/-!
# Fans which start in another chart

The fan of a handlebody starts at a zero of the combing, in a ball of a chart. The zero does not
depend on the chart. Let a framing have the form of a presented framing in one chart, and let it be
joined to a framing which has a fan in another chart, by framings which are the same on the surface.
Then it has a fan up to homotopy in the first chart: an isotopy exchanges the balls of the charts.

## Main results

* `FurtherProofs.KuperbergFramed.IsSidePinned.centre_eq`: the zero.
* `FurtherProofs.KuperbergFramed.HasLooseFan.of_chart`: the fan.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (modelCombing)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ δ' : ℝ} {g : ℕ}
  {α β γ : Fin g → Circle → M} {χ χ' : VecThree → M}
  {F F' : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- At the centre of the ball in which the fan starts, the framing is normal to the surface and
points to the side of the fan. -/
theorem IsSidePinned.isCombingZero_centre (hF : IsSidePinned h σ γ χ δ F) (hFo : IsFraming o F)
    (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ) :
    IsCombingZero F h (χ !₂[0, σ / 2, 0]) ∧ 0 < σ * frameGradient F h (χ !₂[0, σ / 2, 0]) 0 := by
  set c : VecThree := !₂[0, σ / 2, 0]
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hv : c ∈ startBall σ := Metric.mem_closedBall_self (by norm_num)
  have hm : modelCombing c = (σ / 2) • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [modelCombing, c]
    linear_combination hσ2 / 4
  obtain ⟨a, ha, he⟩ := hF.model c hv
  obtain ⟨h1, h2⟩ := (frameColumn_apply_zero_iff hFo hχ ha he
    fun i hi => hF.vertical c hv (by simp [c]) i hi).2 (by simp [hm])
  have h3 : (EuclideanSpace.single 0 1 : VecThree) = (a * (σ / 2)) • frameColumn F χ 2 c := by
    ext i
    rw [single_eq_sum_frameColumn he, hm, Fin.sum_univ_three]
    simp [mul_assoc]
  have h4 := inner_frameColumn_two_pos hFo hh hχ (v := c) (by simp [c])
    (hreg _ ((apply_eq_zero_iff_of_isSurfaceChart hχ c).2 (by simp [c])))
  have h5 : frameGradient F h (χ c) 0 =
      a * (σ / 2) * inner ℝ (frameColumn F χ 2 c) (gradVec F h (χ c)) := by
    rw [← real_inner_smul_left, ← h3]
    simp [EuclideanSpace.inner_single_left, gradVec_apply]
  refine ⟨isCombingZero_of_frameColumn_eq_zero hFo hh hχ (by simp [c]) h1 h2, ?_⟩
  have h6 : σ * (a * (σ / 2) * inner ℝ (frameColumn F χ 2 c) (gradVec F h (χ c))) =
      a / 2 * inner ℝ (frameColumn F χ 2 c) (gradVec F h (χ c)) := by
    linear_combination a / 2 * inner ℝ (frameColumn F χ 2 c) (gradVec F h (χ c)) * hσ2
  rw [h5, h6]
  positivity

/-- The zeros of the combing on the side of the fan are the base points of the circles and this
centre. -/
theorem IsSidePinned.eq_centre (hF : IsSidePinned h σ γ χ δ F) (hFo : IsFraming o F)
    (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : IsSurfaceChart o h χ) {p : M}
    (hp : h p = 0) (hz : IsCombingZero F h p) (hpos : 0 < σ * frameGradient F h p 0) :
    p = χ !₂[0, σ / 2, 0] ∨ ∃ j, p = γ j 1 := by
  rcases hF.mem p hp hz hpos with ⟨j, rfl⟩ | ⟨v, hv, rfl⟩
  · exact .inr ⟨j, rfl⟩
  · have hv2 := (apply_eq_zero_iff_of_isSurfaceChart hχ v).1 hp
    obtain ⟨h1, h2⟩ :=
      hF.modelCombing_eq_zero hFo hχ hh hv hv2 hz (right_ne_zero_of_mul hpos.ne')
    exact .inl (congrArg χ (eq_center_of_modelCombing hσ hv hv2 h1 h2))

/-- **The zero at which the fan starts** is the same in two charts, for framings which are the same
on the surface. -/
theorem IsSidePinned.centre_eq (hF : IsSidePinned h σ γ χ δ F) (hF' : IsSidePinned h σ γ χ' δ' F')
    (hFo : IsFraming o F) (hFo' : IsFraming o F') (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hχ' : IsSurfaceChart o h χ')
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z) (hFF' : ∀ p, h p = 0 → F' p = F p) :
    χ' !₂[0, σ / 2, 0] = χ !₂[0, σ / 2, 0] := by
  have h0 : h (χ !₂[0, σ / 2, 0]) = 0 := (apply_eq_zero_iff_of_isSurfaceChart hχ _).2 (by simp)
  have h1 := hF.isCombingZero_centre hFo hσ hh hreg hχ
  have h2 (i) : frameGradient F h (χ !₂[0, σ / 2, 0]) i =
      frameGradient F' h (χ !₂[0, σ / 2, 0]) i := by
    rw [frameGradient, frameGradient, hFF' _ h0]
  simp only [IsCombingZero, h2] at h1
  refine ((hF'.eq_centre hFo' hσ hh hχ' h0 h1.1 h1.2).resolve_right ?_).symm
  rintro ⟨j, hj⟩
  exact hoff _ (norm_le_one_of_mem_startBall hσ (Metric.mem_closedBall_self (by norm_num))) j 1 hj

/-- A diffeomorphism which keeps the circles and the two sides carries a fan to one which starts in
another chart. -/
theorem HasLooseFan.map_chart (hF : HasLooseFan o h σ γ χ' F) (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hγ : ∀ j, h (γ j 1) = 0) (E : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hE : o.Preserves o E)
    (hEs : ∀ p, SignType.sign (h (E p)) = SignType.sign (h p)) (hEγ : ∀ j z, E (γ j z) = γ j z)
    (hEχ : ∀ᶠ v in 𝓝ˢ (startBall σ), E (χ' v) = χ v) :
    HasLooseFan o h σ γ χ (mapFraming E (by simp) F) := by
  have hEs' (p) : SignType.sign (h p) = SignType.sign (h (E.symm p)) := by
    have h1 := hEs (E.symm p)
    rwa [E.apply_symm_apply] at h1
  have H : HasSameSides (𝓡 3) (fun p => h (E.symm p)) h := by
    refine hasSameSides_of_sign (hh.comp E.symm.contMDiff) (fun p hp h0 => ?_) hh hreg hEs'
    refine hreg _ hp (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, rfl⟩ := (IsPresentedFraming.bijective_mfderiv_diffeomorph E.symm p).2 w
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun p => h (E.symm p)) p =
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (E.symm p)).comp (mfderiv (𝓡 3) (𝓡 3) E.symm p) :=
      mfderiv_comp p (hh.mdifferentiableAt (by simp))
        (E.symm.contMDiff.mdifferentiableAt (by simp))
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h1.symm.trans h0)
  have h1 := hF.map_diffeomorph E hE (G := mapFraming E (by simp) F) fun p v => mapFraming_apply ..
  simp only [hEγ] at h1
  exact (H.hasLooseFan (fun j => by rw [← sign_eq_zero_iff, ← hEs', hγ, sign_zero]) hσ
    h1).congr_startBall (hEχ.mono fun v => Eq.symm)

/-- **A fan which starts in another chart** gives a fan up to homotopy, of a framing which is the
same on the surface. -/
theorem HasLooseFan.of_chart [T2Space M] [CompactSpace M] (hF' : HasLooseFan o h σ γ χ' F')
    (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hγ : ∀ j, Continuous (γ j))
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hχ' : IsSurfaceChart o h χ') (hoff' : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ' v ≠ γ j z) (hδ : 0 < δ)
    {K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hK : Continuous fun q : (unitInterval × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hKf : ∀ t, IsFraming o (K t)) (hK0 : IsSidePinned h σ γ χ δ (K 0)) (hK1 : K 1 = F')
    (hKs : ∀ t p, h p = 0 → K t p = F' p) : HasLooseFan o h σ γ χ (K 0) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hFo, δ₁, hδ₁, hF⟩ := hF'.exists_isSidePinned
  have hγ0 (j z) : h (γ j z) = 0 := by
    obtain ⟨_, _, -, hΘ⟩ := hF'
    exact eq_zero_of_isFan hσ0 hΘ j z
  have hc := hK0.centre_eq hF (hKf 0) hFo hσ hh hreg hχ hχ' hoff fun p hp => (hKs 0 p hp).symm
  -- the isotopy which exchanges the balls
  have hdisj {χ : VecThree → M} (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z) (v : VecThree)
      (hv : ‖v‖ ≤ 1) : χ v ∉ ⋃ j, range (γ j) := fun hz => by
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 hz
    exact hoff v hv j z hz.symm
  obtain ⟨Φ, hΦ, hΦ0, hΦc, hΦs, hΦZ, hΦχ⟩ := exists_isotopy_startBall hσ hχ hχ' hc
    (isClosed_iUnion_of_finite fun j => (isCompact_range (hγ j)).isClosed) (hdisj hoff)
    (hdisj hoff')
  have hside (t : ℝ) (p : M) := side_iff_of_sign_eq (hΦs t p)
  have hΦγ (j z) : ∀ᶠ p in 𝓝 (γ j z), ∀ t, Φ t p = p :=
    hΦZ.filter_mono (nhds_le_nhdsSet (mem_iUnion.2 ⟨j, mem_range_self z⟩))
  have hpres (t : ℝ) : o.Preserves o (Φ t) :=
    o.preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext hΦ0) t
  -- the path of framings
  let L : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    mapFraming (Φ t) (by simp) (K t)
  have hLs (t : unitInterval) {p : M} (hp : h p = 0) :
      L t p = mapFraming (Φ t) (by simp) F' p := by
    obtain ⟨y, rfl⟩ : ∃ y, Φ t y = p := (Φ t).surjective p
    have hy : h y = 0 := le_antisymm ((hside t y).1.1 hp.le) ((hside t y).2.1 hp.ge)
    exact LinearEquiv.ext fun v => by rw [mapFraming_apply, mapFraming_apply, hKs t y hy]
  have hLγ (t j z) : L t (γ j z) = F' (γ j z) :=
    (mapFraming_of_eventuallyEq _ ((hΦγ j z).mono fun p hp => hp t)).trans (hKs t _ (hγ0 j z))
  have hL0 : L 0 = K 0 := funext fun p => mapFraming_of_eventuallyEq _ (Eventually.of_forall hΦ0)
  have hL1 : L 1 = mapFraming (Φ 1) (by simp) F' := hK1 ▸ rfl
  have hfan : HasLooseFan o h σ γ χ (L 1) := hL1 ▸ hF'.map_chart hσ hh hreg (fun j => hγ0 j 1)
    (Φ 1) (hpres 1) (hΦs 1) (fun j z => (hΦγ j z).self_of_nhds 1) hΦχ
  obtain ⟨-, δ₂, hδ₂, hL1p⟩ := hfan.exists_isSidePinned
  have hL0p : IsSidePinned h σ γ χ δ (L 0) := by rwa [hL0]
  -- the zeros of the combing rest
  have hiff (t : unitInterval) {p : M} (hp : h p = 0) :
      (IsCombingZero (L t) h (Φ t p) ∧ 0 < σ * frameGradient (L t) h (Φ t p) 0) ↔
        IsCombingZero F' h p ∧ 0 < σ * frameGradient F' h p 0 := by
    obtain ⟨r, hr, e⟩ := exists_frameGradient_mapFraming (F := F') hh hreg (Φ t) (hside t) hp
    have e' (i) : frameGradient (L t) h (Φ t p) i = r * frameGradient F' h p i := by
      rw [← e, frameGradient, frameGradient,
        hLs t (le_antisymm ((hside t p).1.2 hp.le) ((hside t p).2.2 hp.ge))]
    simp only [IsCombingZero, e', mul_left_comm σ, mul_eq_zero, hr.ne', false_or,
      mul_pos_iff_of_pos_left hr]
  rw [← hL0]
  refine hfan.of_isSideHomotopic (isSideHomotopic_of_path hσ hh hreg hγ hγ0 hχ hoff
    (lt_min (lt_min hδ hδ₂) hδ₁) (continuous_mapFraming_family hΦ hK)
    (fun t => (hKf t).map_diffeomorph (Φ t) (hpres t) fun p v => mapFraming_apply ..)
    (hL0p.anti ((min_le_left _ _).trans (min_le_left _ _)))
    (hL1p.anti ((min_le_left _ _).trans (min_le_right _ _)))
    (fun t j => ?_) (fun t j τ hτ => ?_) (fun t p hp hz hpos => ?_) (fun t => ?_) ?_).symm
  · have h1 := (hiff t (hγ0 j 1)).2 (hF.zero j)
    rwa [(hΦγ j 1).self_of_nhds] at h1
  · rw [frameVelocity_congr (F := F') EventuallyEq.rfl (hLγ t j _),
      frameVelocity_congr (F := F') EventuallyEq.rfl (hLγ t j _)]
    exact hF.leaves j τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
  · obtain ⟨y, rfl⟩ : ∃ y, Φ t y = p := (Φ t).surjective p
    have hy : h y = 0 := le_antisymm ((hside t y).1.1 hp.le) ((hside t y).2.1 hp.ge)
    obtain ⟨h1, h2⟩ := (hiff t hy).1 ⟨hz, hpos⟩
    rcases hF.eq_centre hFo hσ hh hχ' hy h1 h2 with rfl | ⟨j, rfl⟩
    · exact .inl (by rw [hc, hΦc])
    · exact .inr ⟨j, (hΦγ j 1).self_of_nhds t⟩
  · have h1 := (hiff t ((apply_eq_zero_iff_of_isSurfaceChart hχ' _).2 (by simp))).2
      (hF.isCombingZero_centre hFo hσ hh hreg hχ')
    rwa [hc, hΦc] at h1
  · filter_upwards [eventually_ne_radial hσ hh hχ hχ' hc hF hΦ hΦc hΦs
      (G := fun t => mapFraming (Φ t) (by simp) F') fun t p v => mapFraming_apply ..]
      with v hv hv2 hvP t a b
    have h1 := hLs t ((apply_eq_zero_iff_of_isSurfaceChart hχ v).2 hv2)
    have h2 : gradVec (L t) h (χ v) = gradVec (mapFraming (Φ t) (by simp) F') h (χ v) := by
      ext i
      rw [gradVec_apply, gradVec_apply, frameGradient, frameGradient, h1]
    have h3 := hv hv2 hvP t t.2 a b
    rw [← h1, ← h2] at h3
    exact h3

/-- A framing is led to given values in the unit ball of a chart which straightens a surface, and is
kept on the surface, if it has these values there. -/
theorem exists_framingPath_ball [T2Space M] (hχ : IsSurfaceChart o h χ) (hF : IsFraming o F)
    (hF' : IsFraming o F') (hFF' : ∀ p, h p = 0 → F' p = F p) :
    ∃ K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (Continuous fun q : (unitInterval × M) × VecThree =>
        (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) ∧ (∀ t, IsFraming o (K t)) ∧
      (∀ t p, h p = 0 → K t p = F' p) ∧ K 1 = F' ∧ ∀ v, ‖v‖ ≤ 1 → K 0 (χ v) = F (χ v) := by
  obtain ⟨c, hc, hc0, hch, hcχ⟩ := exists_compression hχ
  -- the ratio of the two framings, first at the point on its way to the surface
  let k : unitInterval → M → EndThree := fun t p =>
    frameRatio F' F (c (t, p)) * frameRatio F F' (c (1, p))
  have hk : Continuous fun q : unitInterval × M => k q.1 q.2 :=
    ((continuous_frameRatio_of_isFraming hF' hF).comp (hc.comp (by fun_prop))).mul
      ((continuous_frameRatio_of_isFraming hF hF').comp (hc.comp (by fun_prop)))
  have hdet (t p) : 0 < (k t p).det := by
    have h1 : (k t p).det = (frameRatio F' F (c (t, p))).det * (frameRatio F F' (c (1, p))).det :=
      LinearMap.det_comp _ _
    exact h1 ▸ mul_pos (det_frameRatio_pos (hF'.2 _) (hF.2 _))
      (det_frameRatio_pos (hF.2 _) (hF'.2 _))
  have hinv (p) : frameRatio F' F p * frameRatio F F' p = 1 := by
    ext1 v
    change frameRatio F' F p (frameRatio F F' p v) = v
    rw [frameRatio_apply, frameRatio_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  refine ⟨fun t => frameMul F' (k t), continuous_frameMul_family hF' hk hdet, fun t =>
    isFraming_frameMul hF' (hk.comp (Continuous.prodMk_right t)) (hdet t), fun t p hp =>
      frameMul_eq_self ?_, funext fun p => frameMul_eq_self (hinv _), fun v hv => ?_⟩
  · simp only [k, hch _ p hp, hinv]
  · have h1 : h (c (1, χ v)) = 0 := by
      rw [hcχ 1 v hv, apply_eq_zero_iff_of_isSurfaceChart hχ]
      simp
    refine LinearEquiv.ext fun w => ?_
    rw [frameMul_apply F' _ (bijective_of_det_pos (hdet 0 (χ v)))]
    change F' (χ v) (frameRatio F' F (c ((0 : unitInterval), χ v)) (frameRatio F F'
      (c (1, χ v)) w)) = _
    rw [frameRatio_apply, frameRatio_apply, hFF' _ h1, LinearEquiv.symm_apply_apply,
      Icc.coe_zero, hc0, LinearEquiv.apply_symm_apply]

/-- **The chart of a presented framing can be changed** by a homotopy of the framing, if the diagram
presents a framing in the new chart which is the same on the surface. -/
theorem IsLooselyPresented.exists_chart [T2Space M] [CompactSpace M]
    (hF : IsLooselyPresented o F h α β χ) (hF' : IsLooselyPresented o F' h α β χ')
    (hα : ∀ i, Continuous (α i)) (hβ : ∀ j, Continuous (β j)) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hFF' : ∀ p, h p = 0 → F' p = F p) :
    ∃ N, IsLooselyPresented o N h α β χ ∧ FramingHomotopic o N F' ∧ ∀ p, h p = 0 → N p = F p := by
  obtain ⟨K, hK, hKf, hKs, hK1, hKχ⟩ := exists_framingPath_ball hF.chart
    hF.upper.exists_isSidePinned.1 hF'.upper.exists_isSidePinned.1 hFF'
  have hKF (p) (hp : h p = 0) : K 0 p = F p := (hKs 0 p hp).trans (hFF' p hp)
  have key {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {γ : Fin g → Circle → M} (hγ : ∀ j, Continuous (γ j))
      (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z) (hoff' : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ' v ≠ γ j z)
      (h1 : HasLooseFan o h σ γ χ F) (h2 : HasLooseFan o h σ γ χ' F') :
      HasLooseFan o h σ γ χ (K 0) := by
    obtain ⟨-, δ, hδ, hFp⟩ := h1.exists_isSidePinned
    have hγ0 (j z) : h (γ j z) = 0 := by
      obtain ⟨_, _, -, hΘ⟩ := h1
      exact eq_zero_of_isFan (by rcases hσ with rfl | rfl <;> norm_num) hΘ j z
    refine h2.of_chart hσ hh hreg hγ hF.chart hoff hF'.chart hoff' hδ hK hKf
      (hFp.congr_surface hγ0 hσ fun p hp => ?_) hK1 hKs
    rcases hp with hp | ⟨v, hv | hv, rfl⟩
    exacts [hKF p hp, hKχ v (norm_le_one_of_mem_startBall (.inl rfl) hv),
      hKχ v (norm_le_one_of_mem_startBall (.inr rfl) hv)]
  exact ⟨K 0, ⟨hF.chart, hF.off,
    key (.inr rfl) hα (fun v hv i z => (hF.off v hv i z).1) (fun v hv i z => (hF'.off v hv i z).1)
      hF.lower hF'.lower,
    key (.inl rfl) hβ (fun v hv j z => (hF.off v hv j z).2) (fun v hv j z => (hF'.off v hv j z).2)
      hF.upper hF'.upper⟩, ⟨K, hK, hKf, rfl, hK1⟩, hKF⟩

end FurtherProofs.KuperbergFramed
