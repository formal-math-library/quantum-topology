import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.SideTransport
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.LineTurns

/-!
# The turns beside a circle that bounds a disc

Let a circle of the surface bound a disc in a part `K` of the manifold where the map lifts to
spinors, and let the lift turn by sides along the lines at height `d` of a band.  Each line at a
height `e₀ ≥ d`, up to which the map is the field of the surface, bounds a disc in `K`, and a
tangent field without zeros on the band turns on it by the opposite of the side times the sign of
the field in the band, less `τ` times the turns of the velocity of the circle against it.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.continuousOn_bandDeriv_div`: the velocities
  against the field.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_disc_bandLine`: the turns. -/

open Set Function Filter Metric Bundle FloerAnalysis FloerAnalysis.SpinClass FloerAnalysis.Isotopy
  EulerVect PoleDegree HeegaardFloer

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {Γ : ℝ × ℝ → S}

/-- **The ratio of a vector of band coordinates and a field is continuous.** -/
theorem continuousOn_bandDeriv_div (hΓ : IsBand Γ) {Y : S → ℂ} {O : Set S}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source ∩ O))
    (hY0 : ∀ p ∈ O, Y p ≠ 0) (v : ℝ × ℝ) :
    ContinuousOn (fun p => bandDeriv Γ p v / Y (Γ p)) (Γ ⁻¹' O) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  intro p₀ (hp₀ : Γ p₀ ∈ O)
  set ψ := chartAt ℂ (Γ p₀)
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (Γ p₀)
  set U : Set (ℝ × ℝ) := Γ ⁻¹' ψ.source
  have hUo : IsOpen U := ψ.open_source.preimage hΓ.contMDiff.continuous
  have hd : ∀ p ∈ U, deriv (ψ ∘ (chartAt ℂ (Γ p)).symm) (chartAt ℂ (Γ p) (Γ p)) ≠ 0 := fun p hp =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ (mem_chart_source ℂ _) hp
  have hfd : ∀ p ∈ U, fderiv ℝ (ψ ∘ Γ) p v =
      deriv (ψ ∘ (chartAt ℂ (Γ p)).symm) (chartAt ℂ (Γ p) (Γ p)) * bandDeriv Γ p v := fun p hp => by
    have h := ((ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas (Γ p)) hψ
      (mem_chart_source ℂ _) hp).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p
        (hΓ.hasFDerivAt_bandDeriv p)
    have e : ψ ∘ Γ =ᶠ[𝓝 p] (ψ ∘ (chartAt ℂ (Γ p)).symm) ∘ (chartAt ℂ (Γ p) ∘ Γ) := by
      filter_upwards [((chartAt ℂ (Γ p)).open_source.preimage hΓ.contMDiff.continuous).mem_nhds
        (mem_chart_source ℂ (Γ p))] with q hq
      simp only [comp_apply]
      rw [(chartAt ℂ (Γ p)).left_inv hq]
    rw [(h.congr_of_eventuallyEq e).fderiv]
    simp [mul_comm, ψ]
  have hc : ContinuousOn (fun p => fderiv ℝ (ψ ∘ Γ) p v) U := by
    have h : ContDiffOn ℝ ∞ (ψ ∘ Γ) U := contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := Γ p₀)).comp hΓ.contMDiff.contMDiffOn
        subset_rfl)
    exact (h.continuousOn_fderiv_of_isOpen hUo (by simp)).clm_apply continuousOn_const
  have hmain : ContinuousOn (fun p => bandDeriv Γ p v / Y (Γ p)) (U ∩ Γ ⁻¹' O) := by
    refine ((hc.mono inter_subset_left).div ((hY ψ hψ).comp hΓ.contMDiff.continuous.continuousOn
      fun p hp => ⟨hp.1, hp.2⟩) fun p hp => mul_ne_zero (hd p hp.1) (hY0 _ hp.2)).congr
        fun p hp => ?_
    simp only [Pi.div_apply, comp_apply, TransverseField.component]
    rw [hfd p hp.1, mul_div_mul_left _ _ (hd p hp.1)]
  exact (hmain p₀ ⟨mem_chart_source ℂ _, hp₀⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds (mem_chart_source ℂ _)))
      self_mem_nhdsWithin)

/-- **The turns of the velocities of parallel lines** against a field without zeros between them. -/
theorem winds_bandDeriv_div (hΓ : IsBand Γ) {Y : S → ℂ} {O : Set S}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source ∩ O))
    (hY0 : ∀ p ∈ O, Y p ≠ 0) {e₀ : ℝ} (he : 0 ≤ e₀) (he₀ : e₀ < 1)
    (hO : ∀ t y, |y| ≤ e₀ → Γ (t, y) ∈ O) {s : ℤ} (hs : s = 1 ∨ s = -1) {T : ℤ}
    (hT : Winds (fun t => bandDeriv Γ (t, 0) (1, 0) / Y (Γ (t, 0))) T) :
    Winds (fun t => bandDeriv Γ (t, (s : ℝ) * e₀) (1, 0) / Y (Γ (t, (s : ℝ) * e₀))) T := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hy : ∀ ρ ∈ Icc (0 : ℝ) 1, |ρ * ((s : ℝ) * e₀)| ≤ e₀ := fun ρ hρ => by
    rcases hs with rfl | rfl <;> simp [abs_mul, abs_of_nonneg hρ.1, abs_of_nonneg he] <;>
      nlinarith [hρ.2]
  have h := winds_of_homotopy (n := T) (G := fun ρ t =>
      bandDeriv Γ (t, ρ * ((s : ℝ) * e₀)) (1, 0) / Y (Γ (t, ρ * ((s : ℝ) * e₀))))
    ((continuousOn_bandDeriv_div hΓ hY hY0 (1, 0)).comp
      (f := fun q : ℝ × ℝ => (q.2, q.1 * ((s : ℝ) * e₀))) (by fun_prop)
      fun q hq => hO _ _ (hy _ hq.1))
    (fun ρ hρ t => div_ne_zero (fun e => by
      simpa using congrArg Prod.fst (IsBand.bandDeriv_injective hΓ
        (p := (t, ρ * ((s : ℝ) * e₀))) ((hy ρ hρ).trans_lt he₀) (e.trans (map_zero _).symm)))
      (hY0 _ (hO _ _ (hy ρ hρ))))
    (fun ρ _ t => by
      have e := hΓ.bandDeriv_periodic_int 1 t (ρ * ((s : ℝ) * e₀))
      simp only [Int.cast_one, one_mul] at e
      simp only [hΓ.periodic, e])
    (by simpa using hT)
  simpa using h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : S → M} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- The velocity of a line is nowhere along the field of the surface. -/
theorem bandVel_ne_smul (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {w : ∀ q : M, TangentSpace (𝓡 3) q}
    {τ : ℤ} (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    (hΓ : IsBand Γ) {p : ℝ × ℝ} (hp : |p.2| < 1) (c : ℝ) :
    bandVel ι L Γ p (1, 0) ≠ c • L (ι (Γ p)) (w (ι (Γ p))) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  refine ne_smul_of_triple_ne_zero (Y := bandVel ι L Γ p (0, 1)) ?_ c
  rw [triple_bandVel hι]
  refine mul_ne_zero (IsBand.im_conj_mul_ne_zero hΓ hp (by norm_num)) fun h0 => ?_
  have := hsign (Γ p) _ (mem_chart_target ℂ _)
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

/-- The turns along the line at `e₀` are those along the line at `d`. -/
theorem winds_bandVel_line (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ}
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    (hΓ : IsBand Γ) {K : Set M} (hιK : range ι ⊆ K) {n : M → ℝ × ℂ} {r : M → ℂ × ℂ}
    (hr : ContinuousOn r K) (hrp : ∀ q ∈ K, IsSpinor (n q) (r q) ∧ r q ≠ 0) {ξ : ℤ} {d e₀ : ℝ}
    (hd : 0 < d) (hde : d ≤ e₀) (he₀ : e₀ < 1) (hside : HasSideTurns ι L Γ ξ d r) {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (hgood : ∀ t, ∀ e ∈ Icc d e₀, n (ι (Γ (t, s * e))) = L _ (w (ι (Γ (t, s * e))))) :
    Winds (fun t => normal (r (ι (Γ (t, (s : ℝ) * e₀))))
      (bandVel ι L Γ (t, (s : ℝ) * e₀) (1, 0))) (-(s * ξ)) := by
  have hmemK : ∀ q, ι (Γ q) ∈ K := fun q => hιK (mem_range_self _)
  have hf : Continuous fun q : ℝ × ℝ => ((q.2, (s : ℝ) * ((1 - q.1) * d + q.1 * e₀)) : ℝ × ℝ) := by
    fun_prop
  have h := winds_of_homotopy (n := -(s * ξ)) (G := fun ρ t =>
      normal (r (ι (Γ (t, (s : ℝ) * ((1 - ρ) * d + ρ * e₀)))))
        (bandVel ι L Γ (t, (s : ℝ) * ((1 - ρ) * d + ρ * e₀)) (1, 0)))
    (Continuous.comp' (g := fun q : (ℂ × ℂ) × (ℝ × ℂ) => normal q.1 q.2) continuous_normal
      ((hr.comp_continuous (hι.continuous.comp (hΓ.contMDiff.continuous.comp hf))
        fun q => hmemK _).prodMk ((continuous_bandVel hι hLc hΓ).comp
          (hf.prodMk continuous_const)))).continuousOn
    (fun ρ hρ t => ?_)
    (fun ρ _ t => by
      have hv := bandVel_periodic (ι := ι) (L := L) hΓ
        (p := (t, (s : ℝ) * ((1 - ρ) * d + ρ * e₀))) 1 (1, 0)
      simp only [Int.cast_one, one_mul] at hv
      simp only [hΓ.periodic, hv])
    (by simpa using hside s hs)
  · simpa using h
  · have he : (1 - ρ) * d + ρ * e₀ ∈ Icc d e₀ :=
      ⟨by nlinarith [hρ.1], by nlinarith [hρ.2]⟩
    have hse : |(s : ℝ) * ((1 - ρ) * d + ρ * e₀)| < 1 := by
      rw [abs_lt]
      rcases hs with rfl | rfl <;> push_cast <;> constructor <;> linarith [he.1, he.2]
    obtain ⟨h1, h2⟩ := hrp _ (hmemK (t, (s : ℝ) * ((1 - ρ) * d + ρ * e₀)))
    rw [hgood t _ he] at h1
    refine normal_ne_zero (fun e0 => ?_) h1 h2 fun c => bandVel_ne_smul hι hsign hΓ hse c
    have h := hsign (Γ (t, (s : ℝ) * ((1 - ρ) * d + ρ * e₀))) _ (mem_chart_target ℂ _)
    rw [surfaceTriple, (chartAt ℂ _).left_inv (mem_chart_source ℂ _), e0] at h
    simp [triple] at h

/-- **The turns on the disc of a line beside a circle.** -/
theorem exists_disc_bandLine (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {w : ∀ q : M, TangentSpace (𝓡 3) q} {τ : ℤ} (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u)
    (hΓ : IsBand Γ) {K : Set M} (hιK : range ι ⊆ K) {D : ℂ → M}
    (hD : ContinuousOn D (closedBall 0 1)) (hDK : MapsTo D (closedBall 0 1) K)
    (hDrim : ∀ θ, D (rim θ) = ι (Γ (θ, 0))) {n : M → ℝ × ℂ} {r : M → ℂ × ℂ}
    (hr : ContinuousOn r K) (hrp : ∀ q ∈ K, IsSpinor (n q) (r q) ∧ r q ≠ 0) {ξ : ℤ} {d e₀ : ℝ}
    (hd : 0 < d) (hde : d ≤ e₀) (he₀ : e₀ < 1) (hside : HasSideTurns ι L Γ ξ d r) {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (hgood : ∀ t, ∀ e ∈ Icc d e₀, n (ι (Γ (t, s * e))) = L _ (w (ι (Γ (t, s * e)))))
    {Y : S → ℂ} {O : Set S} (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (TransverseField.component Y φ) (φ.source ∩ O))
    (hY0 : ∀ p ∈ O, Y p ≠ 0) (hO : ∀ t y, |y| ≤ e₀ → Γ (t, y) ∈ O) {T : ℤ}
    (hT : Winds (fun t => bandDeriv Γ (t, 0) (1, 0) / Y (Γ (t, 0))) T) :
    ∃ (d' : C(closedBall (0 : ℂ) 1, M)) (sd : closedBall (0 : ℂ) 1 → ℂ × ℂ),
      (∀ θ, d' (discRim (Circle.exp θ)) = ι (Γ (θ, s * e₀))) ∧ Continuous sd ∧
      (∀ a, IsSpinor (n (d' a)) (sd a) ∧ sd a ≠ 0) ∧
      Winds (fun θ => normal (sd (discRim (Circle.exp θ)))
        (tangentValue ι L Y (Γ (θ, s * e₀)))) (-(s * ξ) - τ * T) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨D', hD'c, hD'K, hD'⟩ := exists_disc_of_band hι hιK hΓ continuous_const
    (fun _ => rfl) hD hDK hDrim ((s : ℝ) * e₀)
  have hmemK : ∀ q, ι (Γ q) ∈ K := fun q => hιK (mem_range_self _)
  have hrc : Continuous fun t => r (ι (Γ (t, (s : ℝ) * e₀))) :=
    hr.comp_continuous (hι.continuous.comp (hΓ.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))) fun t => hιK (mem_range_self _)
  have hmove := winds_bandVel_line hι hLc hsign hΓ hιK hr hrp hd hde he₀ hside hs hgood
  -- the turns of the velocity against the field
  have hTe := winds_bandDeriv_div hΓ hY hY0 (hd.trans_le hde).le he₀ hO hs hT
  -- the disc
  refine ⟨⟨fun a => D' a, hD'c.domRestrict⟩, fun a => r (D' a),
    fun θ => ?_, hr.comp_continuous hD'c.domRestrict (fun a => hD'K a.2),
    fun a => hrp _ (hD'K a.2), ?_⟩
  · show D' ((discRim (Circle.exp θ) : ℂ)) = _
    rw [show ((discRim (Circle.exp θ) : closedBall (0 : ℂ) 1) : ℂ) = rim θ by
      simp [discRim, rim, Circle.coe_exp], hD']
  have hrim : ∀ θ, D' ((discRim (Circle.exp θ) : closedBall (0 : ℂ) 1) : ℂ) =
      ι (Γ (θ, s * e₀)) := fun θ => by
    rw [show ((discRim (Circle.exp θ) : closedBall (0 : ℂ) 1) : ℂ) = rim θ by
      simp [discRim, rim, Circle.coe_exp], hD']
  simp only [hrim]
  have hline : Continuous fun t : ℝ => Γ (t, (s : ℝ) * e₀) :=
    hΓ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hper : Periodic (fun t : ℝ => Γ (t, (s : ℝ) * e₀)) (2 * π) := fun t => hΓ.periodic _ _
  have hv0 : ∀ t, bandDeriv Γ (t, (s : ℝ) * e₀) (1, 0) ≠ 0 := fun t e => by
    have hse : |(s : ℝ) * e₀| < 1 := by
      rcases hs with rfl | rfl <;> simpa [abs_of_pos (hd.trans_le hde)] using he₀
    simpa using congrArg Prod.fst (IsBand.bandDeriv_injective hΓ
      (p := (t, (s : ℝ) * e₀)) hse (e.trans (map_zero _).symm))
  have hvc : ∀ v : ℝ × ℝ, Continuous fun t : ℝ => bandVel ι L Γ (t, (s : ℝ) * e₀) v := fun v =>
    (continuous_bandVel hι hLc hΓ).comp (f := fun t : ℝ => ((t, (s : ℝ) * e₀), v))
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have hdiv : Continuous fun t : ℝ =>
      bandDeriv Γ (t, (s : ℝ) * e₀) (1, 0) / Y (Γ (t, (s : ℝ) * e₀)) :=
    (continuousOn_bandDeriv_div hΓ hY hY0 (1, 0)).comp_continuous
      (f := fun t : ℝ => (t, (s : ℝ) * e₀)) (by fun_prop) fun t => hO _ _ (by
        rcases hs with rfl | rfl <;> simp [abs_of_pos (hd.trans_le hde)])
  refine winds_tangentValue hι hτ hsign hper (v := fun t => bandDeriv Γ (t, (s : ℝ) * e₀) (1, 0))
    (fun t => ?_) hv0 hrc (fun t => by simp only [hΓ.periodic]) (fun t => ?_) (hvc (1, 0)) ?_
    hdiv hTe hmove
  · have e := hΓ.bandDeriv_periodic_int 1 t ((s : ℝ) * e₀)
    simp only [Int.cast_one, one_mul] at e
    simp only [e]
  · rw [← hgood t e₀ ⟨hde, le_rfl⟩]
    exact hrp _ (hιK (mem_range_self _))
  · have hd' : ∀ t, Y (Γ (t, (s : ℝ) * e₀)) ≠ 0 := fun t => hY0 _ (hO _ _ (by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (hd.trans_le hde)]))
    have hdiv' : Continuous fun t : ℝ =>
        bandDeriv Γ (t, (s : ℝ) * e₀) (0, 1) / Y (Γ (t, (s : ℝ) * e₀)) :=
      (continuousOn_bandDeriv_div hΓ hY hY0 (0, 1)).comp_continuous
        (f := fun t : ℝ => (t, (s : ℝ) * e₀)) (by fun_prop) fun t => hO _ _ (by
          rcases hs with rfl | rfl <;> simp [abs_of_pos (hd.trans_le hde)])
    set q : ℝ → ℂ := fun t =>
      bandDeriv Γ (t, (s : ℝ) * e₀) (0, 1) / bandDeriv Γ (t, (s : ℝ) * e₀) (1, 0) with hq
    have hqc : Continuous q := (hdiv'.div hdiv fun t => div_ne_zero (hv0 t) (hd' t)).congr
      fun t => by simp only [hq, Pi.div_apply]; field_simp [hd' t]
    have hqim : ∀ t, (q t).im ≠ 0 := fun t h0 => by
      have hse : |(s : ℝ) * e₀| < 1 := by
        rcases hs with rfl | rfl <;> simpa [abs_of_pos (hd.trans_le hde)] using he₀
      refine IsBand.im_conj_mul_ne_zero hΓ (p := (t, (s : ℝ) * e₀)) hse (v := (1, 0)) (w := (0, 1))
        (by norm_num) ?_
      have e : bandDeriv Γ (t, (s : ℝ) * e₀) (0, 1) =
          q t * bandDeriv Γ (t, (s : ℝ) * e₀) (1, 0) := by
        simp only [hq]; rw [div_mul_cancel₀ _ (hv0 t)]
      rw [e, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, mul_comm, Complex.im_ofReal_mul, h0,
        mul_zero]
    refine (((Complex.continuous_im.comp hqc).inv₀ hqim).smul
      ((hvc (0, 1)).sub ((Complex.continuous_re.comp hqc).smul (hvc (1, 0))))).congr fun t => ?_
    set v := bandDeriv Γ (t, (s : ℝ) * e₀) (1, 0) with hvdef
    have e : bandDeriv Γ (t, (s : ℝ) * e₀) (0, 1) = q t * v := by
      simp only [hq, hvdef]; rw [div_mul_cancel₀ _ (hv0 t)]
    have ev : Complex.I * v =
        (q t).im⁻¹ • (bandDeriv Γ (t, (s : ℝ) * e₀) (0, 1) - (q t).re • v) := by
      rw [e, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
        eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.2 (hqim t))]
      linear_combination v * Complex.re_add_im (q t)
    set K : ℂ →ₗ[ℝ] ℝ × ℂ := (L (ι (Γ (t, (s : ℝ) * e₀)))).comp
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι (Γ (t, (s : ℝ) * e₀))).toLinearMap
    show (q t).im⁻¹ • (K (bandDeriv Γ (t, (s : ℝ) * e₀) (0, 1)) - (q t).re • K v) =
      K (Complex.I * v)
    rw [ev, map_smul, map_sub, map_smul]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
