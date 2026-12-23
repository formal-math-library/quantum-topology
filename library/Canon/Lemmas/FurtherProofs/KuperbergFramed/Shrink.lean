/-
Framed Heegaard diagrams in a smaller chart around the singular point.
-/
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.PlaneIsotopy.Radial
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedFraming
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SideFunction

/-!
# Smaller charts around the singular point

A framing which is presented by a Heegaard diagram has a prescribed form in a ball around the
singular point of the combing. An isotopy that shrinks this ball carries the framing to a homotopic
one, which has this form in the smaller ball.

## Main results

* `exists_chartShrink`: the isotopy.
* `IsLooseElement.exists_isotopy`: the chart can be moved by an isotopy which keeps the diagram.
* `IsLooseElement.exists_shrink`: the ball can be made smaller by a homotopy of the framing.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Kuperberg Manifold
open IsPresentedFraming (modelCombing)
open scoped Manifold ContDiff Topology

universe v u

namespace FurtherProofs.KuperbergFramed

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {χ : V → M}

/-- **Shrinking a ball in a chart.** There is an isotopy which moves the points of the chart along
their rays, keeps all points off the ball of radius `R` and multiplies the ball of radius `r` by
`c`. -/
theorem exists_chartShrink (hχ : IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ χ) (hinj : Function.Injective χ)
    {c r R : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) (hrR : r < R) :
    ∃ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧
      (∀ x, Ψ 0 x = x) ∧ (∀ t, ∀ x ∉ χ '' closedBall 0 R, Ψ t x = x) ∧
      (∀ t q, ∃ a : ℝ, 0 < a ∧ Ψ t (χ q) = χ (a • q)) ∧
      ∀ q, ‖q‖ ≤ r → Ψ 1 (χ q) = χ (c • q) := by
  have hsq : r ^ 2 < R ^ 2 := pow_lt_pow_left₀ hrR hr.le two_ne_zero
  have hinv := Function.leftInverse_invFun hinj
  set f : ℝ × V → V := fun q => PlaneIsotopy.radialFactor c r R q.1 (‖q.2‖ ^ 2) • q.2
  have hfid : ∀ t, ∀ q ∉ closedBall (0 : V) R, f (t, q) = q := fun t q hq => by
    rw [mem_closedBall_zero_iff, not_le] at hq
    simp only [f]
    rw [PlaneIsotopy.radialFactor_of_le hsq t (pow_le_pow_left₀ (hr.le.trans hrR.le) hq.le 2),
      one_smul]
  obtain ⟨Ψ, hΨ, hΨf⟩ := exists_diffeomorph_implant (I := I) (V := ℝ) (g := Function.invFun χ)
    hχ.contMDiff hχ.isOpen_range hinv
    (fun x hx => contMDiffAt_invFun_of_isLocalDiffeomorph hχ hinj hx) (isCompact_closedBall 0 R)
    (h := f) (PlaneIsotopy.contDiff_radialFactor_smul c r R) hfid fun t => by
      have hs : ContDiff ℝ ∞ fun q => f (t, q) :=
        (PlaneIsotopy.contDiff_radialFactor_smul c r R).comp (contDiff_const.prodMk contDiff_id)
      have hb : Function.Bijective fun q => f (t, q) :=
        ⟨PlaneIsotopy.radial_injective hc (PlaneIsotopy.monotone_radialFactor hc1 hsq t)
          (PlaneIsotopy.le_radialFactor hc1 t), PlaneIsotopy.radial_surjective hc
          (PlaneIsotopy.continuous_radialFactor c r R t) (PlaneIsotopy.le_radialFactor hc1 t)⟩
      exact ⟨_, PlaneIsotopy.contDiff_symm_of_bijective hs hb fun x =>
        PlaneIsotopy.exists_equiv_hasFDerivAt_of_le hc
          (hs.differentiable (by simp) x).hasFDerivAt fun y z =>
            PlaneIsotopy.le_norm_radial_sub (PlaneIsotopy.monotone_radialFactor hc1 hsq t)
              (PlaneIsotopy.le_radialFactor hc1 t) z y,
        (Equiv.ofBijective _ hb).symm_apply_apply, (Equiv.ofBijective _ hb).apply_symm_apply⟩
  refine ⟨Ψ, hΨ, fun x => ?_, fun t x hx => ?_, fun t q => ?_, fun q hq => ?_⟩
  · by_cases hx : x ∈ range χ
    · obtain ⟨q, rfl⟩ := hx
      rw [hΨf, implant_apply hinv]
      simp only [f, PlaneIsotopy.radialFactor_zero, one_smul]
    · rw [hΨf, implant_of_notMem _ hx]
  · rw [hΨf, implant_of_notMem_image hinv (hfid t) hx]
  · refine ⟨_, hc.trans_le (PlaneIsotopy.le_radialFactor (r := r) (R := R) hc1 t (‖q‖ ^ 2)), ?_⟩
    rw [hΨf, implant_apply hinv]
  · rw [hΨf, implant_apply hinv]
    simp only [f]
    rw [PlaneIsotopy.radialFactor_one_of_le hsq (pow_le_pow_left₀ (norm_nonneg q) hq 2)]

end Isotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β γ : Fin g → Circle → M} {χ χ' : EuclideanSpace ℝ (Fin 3) → M} {σ δ : ℝ}

/-- The form of a framing at the points where it is normal to the surface depends on the chart near
the ball in which the fan starts only. -/
theorem IsSidePinned.congr_startBall (hF : IsSidePinned h σ γ χ δ F)
    (hχ : ∀ᶠ v in 𝓝ˢ (startBall σ), χ' v = χ v) : IsSidePinned h σ γ χ' δ F := by
  have hnear : ∀ v ∈ startBall σ, χ' =ᶠ[𝓝 v] χ := fun v hv => hχ.filter_mono (nhds_le_nhdsSet hv)
  refine ⟨hF.zero, hF.leaves, fun v hv => ?_, fun v hv hv2 i hi => ?_, ?_⟩
  · obtain ⟨c, hc, e⟩ := hF.model v hv
    have hv' := hnear v hv
    have key : ∀ q, q = χ v → (F q (EuclideanSpace.single 0 1) : EuclideanSpace ℝ (Fin 3)) =
        F (χ v) (EuclideanSpace.single 0 1) := by
      rintro _ rfl
      rfl
    exact ⟨c, hc, (key _ hv'.eq_of_nhds).trans (e.trans (congrArg
      (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => c • L (modelCombing v))
      hv'.mfderiv_eq).symm)⟩
  · have hv' := hnear v hv
    have key : ∀ q, q = χ v → ∀ w : EuclideanSpace ℝ (Fin 3),
        (F q).symm w = (F (χ v)).symm w := by
      rintro _ rfl w
      rfl
    have h1 : ∀ w, (F (χ' v)).symm (mfderiv (𝓡 3) (𝓡 3) χ' v w) =
        (F (χ v)).symm (mfderiv (𝓡 3) (𝓡 3) χ v w) := fun w =>
      (key _ hv'.eq_of_nhds _).trans (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) => (F (χ v)).symm (L w)) hv'.mfderiv_eq)
    exact (congrArg₂ (inner ℝ) (h1 _) (h1 _)).trans (hF.vertical v hv hv2 i hi)
  · have : χ' '' startBall σ = χ '' startBall σ := image_congr fun v hv => (hnear v hv).eq_of_nhds
    simpa only [sideZeros, this] using hF.mem

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Fans up to homotopy depend on the chart near the ball in which they start only. -/
theorem HasLooseFan.congr_startBall (hF : HasLooseFan o h σ γ χ F)
    (hχ : ∀ᶠ v in 𝓝ˢ (startBall σ), χ' v = χ v) : HasLooseFan o h σ γ χ' F := by
  obtain ⟨G, Θ, ⟨δ, hδ, K, hK, hK0, hK1, hp⟩, h1, h2, h3, h4, h5, h6, h7⟩ := hF
  exact ⟨G, Θ, ⟨δ, hδ, K, hK, hK0, hK1, fun t => ⟨(hp t).1, (hp t).2.congr_startBall hχ⟩⟩, h1, h2,
    h3, h4, h5, fun v hv hv2 => (h6 v hv hv2).trans
      (hχ.self_of_nhdsSet _ (add_fanInversion_mem_startBall hv2)).symm, h7⟩

/-- So they depend on the chart near the unit ball only. -/
theorem HasLooseFan.congr_chart (hσ : σ = 1 ∨ σ = -1) (hF : HasLooseFan o h σ γ χ F)
    (hχ : ∀ᶠ v in 𝓝ˢ (closedBall 0 1), χ' v = χ v) : HasLooseFan o h σ γ χ' F :=
  hF.congr_startBall (hχ.filter_mono (nhdsSet_mono fun _ hv =>
    mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall hσ hv)))

/-- A smaller chart of the same kind. -/
theorem isSurfaceChart_comp_smul (hχ : IsSurfaceChart o h χ) {r : ℝ} (hr : 0 < r) :
    IsSurfaceChart o h fun v => χ (r • v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun v : EuclideanSpace ℝ (Fin 3) => r • v :=
    (contDiff_const_smul r).contMDiff
  refine ⟨h1.comp hs, h2.comp (smul_right_injective _ hr.ne'), fun v => ?_, fun v => ?_⟩
  · refine Manifold.Orientation.PreservesAt.comp (h3 (r • v))
      (Orientation.euclidean_preserves_of_det_pos
        (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')) ?_ v)
      (h1.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    have e : ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin 3))
        (Units.mk0 r hr.ne')).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) =
          r • LinearMap.id := LinearMap.ext fun v => rfl
    rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos hr _
  · rw [h4, PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos hr, one_mul]

variable [T2Space M] {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {z : End (𝟙_ C)}

/-- A homotopic framing is presented by the same diagram in a chart moved by an isotopy which keeps
the circles and the two sides of the surface, with the same scalar. -/
theorem IsLooseElement.exists_isotopy (hF : IsLooseElement P o F h α β χ z)
    {Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ψ p.1 p.2)
    (h0 : ∀ p, Ψ 0 p = p) (hfix : ∀ i z, Ψ 1 (α i z) = α i z ∧ Ψ 1 (β i z) = β i z)
    (hside : ∀ p, SignType.sign (h (Ψ 1 p)) = SignType.sign (h p)) (hχ' : IsSurfaceChart o h χ')
    (he : ∀ᶠ v in 𝓝ˢ (closedBall 0 1), χ' v = Ψ 1 (χ v)) :
    ∃ G, FramingHomotopic o F G ∧ IsLooseElement P o G h α β χ' z := by
  obtain ⟨θl, ϑl, ψl, θu, ϑu, ψu, hc, -⟩ := hF.2
  obtain ⟨G, hG⟩ := exists_frame_map_diffeomorph (Ψ 1) F
  refine ⟨G, framingHomotopic_of_family hΨ h0 hc.isFraming hG, ?_⟩
  have h1 := hF.map_diffeomorph (Ψ 1)
    (Orientation.preserves_of_diffeomorph_family _ Ψ hΨ (Diffeomorph.ext h0) 1) hG
  simp only [hfix] at h1
  have h2 := h1.congr_sides hc.contMDiff (fun p hp h0 => ?_) fun p => ?_
  · refine ⟨⟨hχ', fun v hv => ?_, h2.1.lower.congr_chart (.inr rfl) he,
      h2.1.upper.congr_chart (.inl rfl) he⟩, h2.2⟩
    rw [he.self_of_nhdsSet v (mem_closedBall_zero_iff.2 hv)]
    exact h2.1.off v hv
  · obtain ⟨i, hi⟩ := hc.regular p hp
    exact hi (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L _) h0)
  · have := hside ((Ψ 1).symm p)
    rwa [Diffeomorph.apply_symm_apply] at this

/-- **The ball around the singular point can be made smaller.** A homotopic framing is presented by
the same diagram in the smaller chart, with the same scalar. -/
theorem IsLooseElement.exists_shrink (hF : IsLooseElement P o F h α β χ z) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : ∃ G, FramingHomotopic o F G ∧
      IsLooseElement P o G h α β (fun v => χ (r • v)) z := by
  obtain ⟨θl, ϑl, ψl, θu, ϑu, ψu, hc, -⟩ := hF.2
  obtain ⟨hχs, hχi, hχo, hχh⟩ := hF.1.chart
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ := hχo.isLocalDiffeomorph hχs
  -- a larger ball off the circles
  obtain ⟨R, hR, hoff⟩ : ∃ R > 1, ∀ v, ‖v‖ ≤ R → ∀ (i : Fin g) (z : Circle),
      χ v ≠ α i z ∧ χ v ≠ β i z := by
    have hU : IsOpen (χ ⁻¹' ((⋃ i, range (α i)) ∪ ⋃ i, range (β i))ᶜ) :=
      ((isClosed_iUnion_of_finite fun i => (isCompact_range
        (hc.isHeegaardDiagram.lower_isEmbedding i).continuous).isClosed).union
        (isClosed_iUnion_of_finite fun i => (isCompact_range
          (hc.isHeegaardDiagram.upper_isEmbedding i).continuous).isClosed)).isOpen_compl.preimage
            hχs.continuous
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
      |>.exists_cthickening_subset_open hU fun v hv => by
        simp only [mem_preimage, mem_compl_iff, mem_union, mem_iUnion, mem_range, not_or,
          not_exists]
        exact ⟨fun i z e => (hF.1.off v (mem_closedBall_zero_iff.1 hv) i z).1 e.symm,
          fun i z e => (hF.1.off v (mem_closedBall_zero_iff.1 hv) i z).2 e.symm⟩
    rw [cthickening_closedBall hδ.le zero_le_one] at hsub
    refine ⟨δ + 1, by linarith, fun v hv i z => ?_⟩
    have := hsub (mem_closedBall_zero_iff.2 hv)
    simp only [mem_preimage, mem_compl_iff, mem_union, mem_iUnion, mem_range, not_or, not_exists]
      at this
    exact ⟨fun e => this.1 i z e.symm, fun e => this.2 i z e.symm⟩
  obtain ⟨r', hr', hr'R⟩ := exists_between hR
  obtain ⟨Ψ, hΨ, h0, hfix, hray, hin⟩ :=
    exists_chartShrink hloc hχi hr hr1 (zero_lt_one.trans hr') hr'R
  refine hF.exists_isotopy hΨ h0 (fun i z =>
    ⟨hfix 1 _ fun ⟨v, hv, e⟩ => (hoff v (mem_closedBall_zero_iff.1 hv) i z).1 e,
      hfix 1 _ fun ⟨v, hv, e⟩ => (hoff v (mem_closedBall_zero_iff.1 hv) i z).2 e⟩) (fun p => ?_)
    (isSurfaceChart_comp_smul hF.1.chart hr) ?_
  · by_cases hp : p ∈ χ '' closedBall 0 R
    · obtain ⟨v, -, rfl⟩ := hp
      obtain ⟨a, ha, e⟩ := hray 1 v
      rw [e, hχh, hχh, PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos ha, one_mul]
    · rw [hfix 1 p hp]
  · filter_upwards [isOpen_ball.mem_nhdsSet.2 (closedBall_subset_ball hr')] with v hv
    exact (hin v (mem_ball_zero_iff.1 hv).le).symm

end FurtherProofs.KuperbergFramed
