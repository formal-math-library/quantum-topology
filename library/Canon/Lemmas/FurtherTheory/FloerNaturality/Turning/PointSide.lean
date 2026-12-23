/-
Sides of a three-manifold through a fixed point and the isotopies that fix the point.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Turning.Factor
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ

/-!
# Sides through a fixed point

Open sets of a closed three-manifold which are near a point `w` the lower side of a level of a
function without critical point there are sides through `w`. An isotopy which fixes `w` carries any
of them to one with a given germ at `w`, and an isotopy fixing `w` which carries a side to one with
the same germ ends in the composite of an isotopy at rest near `w` and one that keeps the side.

## Main results

* `FurtherTheory.FloerNaturality.exists_isIsotopyOn_turning`: any side is turned to a given germ;
* `FurtherTheory.FloerNaturality.IsIsotopyOn.exists_factor_of_function`: isotopies that keep the
  sign of a function near the point;
* `FurtherTheory.FloerNaturality.IsIsotopyOn.exists_factor_of_side`: isotopies between sides with
  the same germ.
-/

noncomputable section

open Set Filter Function Module Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace FurtherTheory.FloerNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {w : M}
  {f g : M → ℝ}

/-- A function without critical point at `w` is, up to a constant, the first coordinate of a chart
centred at `w`. -/
theorem exists_centred_chart (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f w ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, w ∈ φ.source ∧ φ w = 0 ∧
      ∀ x ∈ φ.source, φ x 0 = f x - f w := by
  obtain ⟨φ, hφ, hw, -, hφf⟩ := exists_mem_maximalAtlas_of_mfderiv_ne_zero isOpen_univ
    (mem_univ w) hf.contMDiffOn hfw
  refine ⟨φ.trans (Homeomorph.addRight (-φ w)).toOpenPartialHomeomorph,
    StructureGroupoid.trans_mem_maximalAtlas hφ (addRight_mem_contDiffGroupoid ∞ _), by simpa,
      by simp, fun x hx => ?_⟩
  have hx' : x ∈ φ.source := by simpa using hx
  show (φ x + -φ w) 0 = _
  rw [PiLp.add_apply, PiLp.neg_apply, hφf x hx', hφf w hw, sub_eq_add_neg]

/-- The reflection of the second coordinate keeps the first one and has determinant `-1`. -/
theorem exists_flip : ∃ R : E3 ≃L[ℝ] E3, (∀ y, R y 0 = y 0) ∧ (R : E3 →L[ℝ] E3).det = -1 := by
  let v : E3 := EuclideanSpace.single 1 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrArg (fun y : E3 => y 1) h
  refine ⟨(ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv, fun y => ?_, ?_⟩
  · show (ℝ ∙ v)ᗮ.reflection y 0 = y 0
    rw [reflection_orthogonal_eq]
    simp [v]
  · have h := (ℝ ∙ v)ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h
    exact h

/-- Two functions without critical point at `w` are first coordinates of charts centred at `w` with
a transition of positive determinant. -/
theorem exists_centred_charts (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f w ≠ 0) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g w ≠ 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M,
      (w ∈ φ.source ∧ φ w = 0 ∧ ∀ x ∈ φ.source, φ x 0 = f x - f w) ∧
      (w ∈ ψ.source ∧ ψ w = 0 ∧ ∀ x ∈ ψ.source, ψ x 0 = g x - g w) ∧
      0 < (fderiv ℝ (fun y => ψ (φ.symm y)) 0).det := by
  obtain ⟨φ, hφ, hφw, hφ0, hφf⟩ := exists_centred_chart hf hfw
  obtain ⟨ψ, hψ, hψw, hψ0, hψg⟩ := exists_centred_chart hg hgw
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ.symm 0 :=
    isLocalDiffeomorphAt_chart_symm hφ (hφ0 ▸ φ.map_source hφw)
  have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (φ.symm 0) :=
    (partialDiffeomorphOfChartSymm ψ hψ).symm.isLocalDiffeomorphAt _ _ _
      (by rw [← hφ0, φ.left_inv hφw]; exact hψw)
  have h3 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun y => ψ (φ.symm y)) 0 :=
    IsLocalDiffeomorphAt.comp (𝓡 3) E3 h1 h2
  have hD : (fderiv ℝ (fun y => ψ (φ.symm y)) 0).det ≠ 0 := by
    rw [← mfderiv_eq_fderiv, ← h3.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (LinearEquiv.isUnit_det'
      (h3.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv).ne_zero
  rcases hD.lt_or_gt with hneg | hpos
  · obtain ⟨R, hR, hRd⟩ := exists_flip
    refine ⟨φ, hφ, _, trans_continuousLinearEquiv_mem_maximalAtlas hψ R, ⟨hφw, hφ0, hφf⟩,
      ⟨by simpa, by simp [hψ0], fun x hx => ?_⟩, ?_⟩
    · have hx' : x ∈ ψ.source := by simpa using hx
      exact (hR (ψ x)).trans (hψg x hx')
    · have h4 : DifferentiableAt ℝ (fun y => ψ (φ.symm y)) 0 :=
        (h3.mdifferentiableAt (by simp)).differentiableAt
      have h5 : fderiv ℝ (fun y => (ψ.trans R.toHomeomorph.toOpenPartialHomeomorph) (φ.symm y)) 0 =
          (R : E3 →L[ℝ] E3).comp (fderiv ℝ (fun y => ψ (φ.symm y)) 0) :=
        ((R : E3 →L[ℝ] E3).hasFDerivAt.comp (0 : E3) h4.hasFDerivAt).fderiv
      rw [h5]
      have h6 : ((R : E3 →L[ℝ] E3).comp (fderiv ℝ (fun y => ψ (φ.symm y)) 0)).det =
          (R : E3 →L[ℝ] E3).det * (fderiv ℝ (fun y => ψ (φ.symm y)) 0).det := LinearMap.det_comp _ _
      rw [h6, hRd]
      linarith
  · exact ⟨φ, hφ, ψ, hψ, ⟨hφw, hφ0, hφf⟩, ⟨hψw, hψ0, hψg⟩, hpos⟩

variable [T2Space M] {P : Set M}

/-- **Turning a side to a given germ.** For two functions without critical point at `w` there is an
isotopy fixing `w`, supported near `w`, whose end carries the one to the other near `w`. -/
theorem exists_isIsotopyOn_turning (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f w ≠ 0) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g w ≠ 0) (hP : ∀ᶠ x in 𝓝 w, x ∈ P → x = w) {O : Set M}
    (hO : O ∈ 𝓝 w) :
    ∃ B : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, ∃ L ⊆ O, IsCompact L ∧ IsIsotopyOn L (insert w P) B ∧
      ∀ᶠ x in 𝓝 w, f (B 1 x) - f w = g x - g w := by
  obtain ⟨φ, hφ, ψ, hψ, ⟨hφw, hφ0, hφf⟩, ⟨hψw, hψ0, hψg⟩, hdet⟩ :=
    exists_centred_charts hf hfw hg hgw
  have h0t : (0 : E3) ∈ φ.target := hφ0 ▸ φ.map_source hφw
  have hφs : φ.symm 0 = w := by rw [← hφ0, φ.left_inv hφw]
  have hφc : Tendsto φ.symm (𝓝 0) (𝓝 w) := hφs ▸ (φ.symm.continuousAt h0t).tendsto
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff_ball.1 ((φ.open_target.eventually_mem h0t).and
    ((hφc.eventually hO).and (hφc.eventually hP)))
  have hW : IsOpen (φ.target ∩ φ.symm ⁻¹' ψ.source) := φ.symm.isOpen_inter_preimage ψ.open_source
  obtain ⟨Θ, hΘ, hΘ0, hnear⟩ := exists_supportedFamily_germ hW
    ⟨h0t, by rw [mem_preimage, hφs]; exact hψw⟩
    (contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hψ).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono inter_subset_left) fun y hy => hy.2))
    (by rw [comp_apply, hφs, hψ0]) hdet hr
  obtain ⟨B, L, hLV, hL, hB, hBΘ⟩ :=
    exists_isIsotopyOn_implant hφ hΘ Metric.isOpen_ball fun y hy => (hrV y hy).1
  have hBw : ∀ t, B t w = w := fun t => by
    have h := hBΘ t 0 (Metric.mem_ball_self hr)
    rwa [hΘ0, hφs] at h
  refine ⟨B, L, fun x hx => ?_, hL,
    ⟨hB.contMDiff, hB.apply_zero, hB.eq_of_notMem, fun t x hx => ?_⟩, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hLV hx
    exact (hrV z hz).2.1
  · by_cases hxV : x ∈ φ.symm '' Metric.ball 0 r
    · have h1 : x = w := hx.elim id fun hx => by
        obtain ⟨z, hz, rfl⟩ := hxV
        exact (hrV z hz).2.2 hx
      rw [h1, hBw]
    · exact hB.eq_of_notMem t x fun h => hxV (hLV h)
  · have hc : Tendsto φ (𝓝 w) (𝓝 0) := hφ0 ▸ (φ.continuousAt hφw).tendsto
    filter_upwards [φ.open_source.mem_nhds hφw, ψ.open_source.mem_nhds hψw,
      hc.eventually (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hr)),
      hc.eventually hnear] with x h1 h2 h3 h4
    have h5 := hBΘ 1 _ h3
    have h6 := (hrV _ (hΘ.mapsTo 1 h3)).1
    rw [φ.left_inv h1] at h5
    rw [h5, ← hφf _ (φ.map_target h6), φ.right_inv h6, h4, comp_apply, φ.left_inv h1, hψg x h2]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- An isotopy supported in a set keeps it. -/
theorem IsIsotopyOn.mem_of_mem {L : Set M} {B : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hB : IsIsotopyOn L P B)
    (t : ℝ) {x : M} (hx : x ∈ L) : B t x ∈ L := by
  by_contra h
  have h1 := (B t).injective (hB.eq_of_notMem t _ h)
  exact h (h1.symm ▸ hx)

/-- **Isotopies that keep the side of a function.** An isotopy fixing `w` whose end keeps near `w`
the side `k < 0` of a function without critical point at `w` ends in the composite of the ends of an
isotopy at rest near `w` and of one supported near `w` which keeps the sign of `k`. -/
theorem IsIsotopyOn.exists_factor_of_function {k : M → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hk0 : k w = 0) (hkw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k w ≠ 0) (hwP : w ∈ P)
    (hP : ∀ᶠ x in 𝓝 w, x ∈ P → x = w) {Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΨ : IsIsotopyOn univ P Ψ)
    (hΨk : ∀ᶠ x in 𝓝 w, (k (Ψ 1 x) < 0 ↔ k x < 0)) {O : Set M} (hO : O ∈ 𝓝 w) :
    ∃ A B : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsIsotopyOn univ P A ∧ (∀ᶠ x in 𝓝 w, ∀ t, A t x = x) ∧
      (∃ L ⊆ O, IsCompact L ∧ IsIsotopyOn L P B) ∧
      (∀ t x, SignType.sign (k (B t x)) = SignType.sign (k x)) ∧ ∀ x, Ψ 1 x = B 1 (A 1 x) := by
  obtain ⟨φ, hφ, hφw, hφ0, hφk⟩ := exists_centred_chart hk hkw
  let e : E3 := EuclideanSpace.single 0 1
  have he : ∀ x ∈ φ.source, ⟪e, φ x⟫ = k x := fun x hx => by
    rw [← sub_zero (k x), ← hk0, ← hφk x hx]
    simp [e, EuclideanSpace.inner_single_left]
  have hΨc : Tendsto (Ψ 1) (𝓝 w) (𝓝 w) :=
    (Ψ 1).continuous.tendsto' _ _ (hΨ.eq_of_mem 1 w hwP)
  obtain ⟨A, B, hA, hAw, ⟨L, hLO, hL, hB⟩, hBs, hAB⟩ := hΨ.exists_factor (e := e)
    (by simp) hφ hφw hφ0 (by simp [e]) hwP hP (by
      filter_upwards [φ.open_source.mem_nhds hφw, hΨc.eventually (φ.open_source.eventually_mem hφw),
        hΨk] with x h1 h2 h3
      rwa [he _ h1, he _ h2])
    (inter_mem hO (φ.open_source.mem_nhds hφw))
  refine ⟨A, B, hA, hAw, ⟨L, fun x hx => (hLO hx).1, hL, hB⟩, fun t x => ?_, hAB⟩
  by_cases hx : x ∈ L
  · rw [← he _ (hLO hx).2, ← he _ (hLO (hB.mem_of_mem t hx)).2, hBs t x (hLO hx).2]
  · rw [hB.eq_of_notMem t x hx]

/-- **Isotopies between sides with the same germ.** An isotopy fixing `w` which carries the side `U`
to `V`, both the same lower side of a function near `w`, ends in the composite of the ends of an
isotopy at rest near `w` and of one which keeps `V`. -/
theorem IsIsotopyOn.exists_factor_of_side (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hf0 : f w = 0)
    (hfw : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f w ≠ 0) (hwP : w ∈ P) (hP : ∀ᶠ x in 𝓝 w, x ∈ P → x = w)
    {Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hΨ : IsIsotopyOn univ P Ψ) {U V : Set M} (hUV : Ψ 1 '' U = V)
    (hU : ∀ᶠ x in 𝓝 w, (x ∈ U ↔ f x < 0)) (hV : ∀ᶠ x in 𝓝 w, (x ∈ V ↔ f x < 0))
    {O : Set M} (hO : O ∈ 𝓝 w) :
    ∃ A B : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsIsotopyOn univ P A ∧ (∀ᶠ x in 𝓝 w, ∀ t, A t x = x) ∧
      (∃ L ⊆ O, IsCompact L ∧ IsIsotopyOn L P B) ∧ (∀ t, B t '' V = V) ∧
      ∀ x, Ψ 1 x = B 1 (A 1 x) := by
  have hΨc : Tendsto (Ψ 1) (𝓝 w) (𝓝 w) :=
    (Ψ 1).continuous.tendsto' _ _ (hΨ.eq_of_mem 1 w hwP)
  obtain ⟨A, B, hA, hAw, ⟨L, hLO, hL, hB⟩, hBs, hAB⟩ := hΨ.exists_factor_of_function hf hf0 hfw hwP
    hP (by
      filter_upwards [hU, hΨc.eventually hV] with x h1 h2
      rw [← h1, ← h2, ← hUV]
      exact (Ψ 1).injective.mem_set_image) (inter_mem hO hV)
  refine ⟨A, B, hA, hAw, ⟨L, fun x hx => (hLO hx).1, hL, hB⟩, fun t => ?_, hAB⟩
  have hmem : ∀ x, B t x ∈ V ↔ x ∈ V := fun x => by
    by_cases hx : x ∈ L
    · have h2 : x ∈ V ↔ f x < 0 := (hLO hx).2
      have h3 : B t x ∈ V ↔ f (B t x) < 0 := (hLO (hB.mem_of_mem t hx)).2
      rw [h2, h3, ← sign_eq_neg_one_iff, hBs t x, sign_eq_neg_one_iff]
    · rw [hB.eq_of_notMem t x hx]
  ext y
  refine ⟨?_, fun hy => ⟨(B t).symm y, (hmem _).1 (by rwa [(B t).apply_symm_apply]),
    (B t).apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact (hmem x).2 hx

end FurtherTheory.FloerNaturality

end
