/-
Circles that cross a sphere once.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.TubeGerm
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.ArcKnot
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SpherePole

/-!
# Circles dual to a sphere

If the complement of a sphere is path-connected then some circle crosses the sphere once.

## Main results

* `InstantonKnot.IsSphereShell.exists_isDualTube`: the circle and its tube.
-/

open Set Filter Topology Function Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The tube of width `ρ` about the line through the pole. -/
def poleTube (ρ : ℝ) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ * p.2.re, ρ * p.2.im, 1 + p.1]

/-- The tube about the line through the pole is smooth. -/
theorem contDiff_poleTube (ρ : ℝ) : ContDiff ℝ ∞ (poleTube ρ) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)
  · exact contDiff_const.add contDiff_fst

/-- The tube about the line through the pole preserves orientation. -/
theorem preservesAt_poleTube {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.euclidean 3) (poleTube ρ) p := by
  let L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘L
    .pi ![ρ • Complex.reCLM ∘L .snd ℝ ℝ ℂ, ρ • Complex.imCLM ∘L .snd ℝ ℝ ℂ, .fst ℝ ℝ ℂ]
  have hL : poleTube ρ = fun q => EuclideanSpace.single 2 1 + L q := by
    ext q i
    fin_cases i <;> simp [poleTube, L]
  have hd : fderiv ℝ (poleTube ρ) p = L := by
    rw [hL]
    exact (L.hasFDerivAt.const_add _).fderiv
  have key : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i =>
      fderiv ℝ (poleTube ρ) p (Manifold3.realComplexBasis i) := by
    rw [hd, Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, L, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, hρ]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    (Manifold3.realComplexBasis : Module.Basis (Fin 3) ℝ (ℝ × ℂ))
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :
      Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) Manifold3.stdOrientationRealComplex_eq
    (Module.Basis.orientation_reindex ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm ?_
  rwa [mfderiv_eq_fderiv]

/-- The distance of the tube from the sphere. -/
theorem abs_norm_poleTube_sub_one_le {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (w : ℂ) :
    |‖poleTube ρ (t, w)‖ - 1| ≤ |t| + ρ * ‖w‖ := by
  have h1 : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [← h1]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
  have h2 : (ρ * ‖w‖) ^ 2 = (ρ * w.re) ^ 2 + (ρ * w.im) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [poleTube, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [sq_abs t, mul_nonneg (abs_nonneg t) (mul_nonneg hρ.le (norm_nonneg w))]

/-- The tube meets the sphere on its axis at the pole only. -/
theorem norm_poleTube_zero (ρ : ℝ) {t : ℝ} (ht : |t| < 1) : ‖poleTube ρ (t, 0)‖ = 1 + t := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [poleTube, Real.sqrt_sq_eq_abs, abs_of_pos (show 0 < 1 + t by linarith [(abs_lt.1 ht).1])]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {β : EuclideanSpace ℝ (Fin 3) → Y}
  {δ : ℝ}

/-- In the manifold the tube preserves orientation. -/
theorem IsSphereShell.preservesAt_poleTube (hβ : IsSphereShell o β δ) {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ × ℂ} (hp : |‖poleTube ρ p‖ - 1| < δ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      o (β ∘ poleTube ρ) p :=
  Manifold.Orientation.PreservesAt.comp (hβ.preservesAt _ hp)
    (InstantonKnot.preservesAt_poleTube hρ p)
    ((hβ.isLocalDiffeomorphAt _ hp).contMDiffAt.mdifferentiableAt (by simp))
    ((contDiff_poleTube ρ).differentiable (by simp) p).mdifferentiableAt

/-- In the manifold the tube is smooth. -/
theorem IsSphereShell.contMDiffAt_poleTube (hβ : IsSphereShell o β δ) (ρ : ℝ) {p : ℝ × ℂ}
    (hp : |‖poleTube ρ p‖ - 1| < δ) : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (β ∘ poleTube ρ) p :=
  (hβ.isLocalDiffeomorphAt _ hp).contMDiffAt.comp p (contDiff_poleTube ρ).contMDiff.contMDiffAt

variable [T2Space Y]

/-- **A knot that crosses the sphere at the pole**, along a line that misses some curves. -/
theorem IsSphereShell.exists_knot_pole (hβ : IsSphereShell o β δ) {G : Set Y} (hG : IsOpen G)
    (hGc : IsPathConnected G) (hGβ : ∀ x, |‖x‖ - 1| < δ → (β x ∈ G ↔ ‖x‖ ≠ 1)) {η : Y → ℂ}
    (hη : Continuous η) (hη1 : ∀ y, ‖η y‖ = 1) {γ : Circle → Y} (hγ : Continuous γ)
    (hγG : ∀ z, γ z ∈ G)
    (hγη : SameClassOn univ (fun z : Circle => (z : ℂ)) fun z => η (γ z)) {n : ℕ}
    {f : Fin n → ℝ → Y} (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f j))
    (hβf : ∀ s, |s| < δ → ∀ j t, β (poleTube 1 (s, 0)) ≠ f j t) :
    ∃ K : Link (𝓡 3) Y 1, (∀ t, |t| ≤ δ / 4 → K 0 t = β (poleTube 1 (t, 0))) ∧
      (∀ t, t ≠ 0 → |t| ≤ Real.pi → K 0 t ∈ G) ∧ (∀ j s t, K 0 t ≠ f j s) ∧
        ∃ g : ℝ → ℝ, Continuous g ∧ g.Periodic (2 * Real.pi) ∧
          ∀ t, η (K 0 t) = Complex.exp (g t * Complex.I) := by
  have hδ := hβ.pos
  have hδ1 := hβ.lt_one
  have hpi := Real.pi_pos
  have hn (r : ℝ) (hr : |r| < δ) : |‖poleTube 1 (r, 0)‖ - 1| < δ := by
    rwa [norm_poleTube_zero 1 (hr.trans hδ1), add_sub_cancel_left]
  -- the arc
  let u (s : ℝ) : ℝ := projIcc (-(δ / 2)) (δ / 2) (by linarith) (2 * Real.pi * s)
  have hu (s : ℝ) : |u s| < δ :=
    (abs_le.2 (projIcc (-(δ / 2)) (δ / 2) (by linarith) _).2).trans_lt (by linarith)
  have hβc : ContinuousOn β {x | |‖x‖ - 1| < δ} := fun x hx =>
    (hβ.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt
  let α : C(ℝ, Y) := ⟨fun s => β (poleTube 1 (u s, 0)), hβc.comp_continuous
    ((contDiff_poleTube 1).continuous.comp (by fun_prop)) fun s => hn _ (hu s)⟩
  let ℓ : ℝ →L[ℝ] ℝ × ℂ := (2 * Real.pi) • .inl ℝ ℝ ℂ
  have hℓ (s : ℝ) : ℓ s = (2 * Real.pi * s, 0) := by simp [ℓ]
  have hℓi : Injective ℓ := fun s t h => by simpa [hℓ, hpi.ne'] using h
  have hs {s : ℝ} (h : |s| ≤ δ / (4 * Real.pi)) : |2 * Real.pi * s| ≤ δ / 2 := by
    rw [le_div_iff₀ (by positivity)] at h
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    linarith
  have hα (s : ℝ) (h : |s| ≤ δ / (4 * Real.pi)) : α s = β (poleTube 1 (ℓ s)) := by
    rw [hℓ]
    exact congrArg (fun r : ℝ => β (poleTube 1 (r, 0)))
      (congrArg Subtype.val (projIcc_of_mem (by linarith) (abs_le.1 (hs h))))
  have hℓn {s : ℝ} (h : |s| ≤ δ / (4 * Real.pi)) : |‖poleTube 1 (ℓ s)‖ - 1| < δ := by
    rw [hℓ]
    exact hn _ ((hs h).trans_lt (by linarith))
  have habs {s : ℝ} (h : s ∈ Ioo (-(δ / (4 * Real.pi))) (δ / (4 * Real.pi))) :
      |s| ≤ δ / (4 * Real.pi) := abs_le.2 ⟨h.1.le, h.2.le⟩
  have hev (s) (h : s ∈ Ioo (-(δ / (4 * Real.pi))) (δ / (4 * Real.pi))) :
      (β ∘ poleTube 1) ∘ ℓ =ᶠ[𝓝 s] α :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h) fun r hr => (hα r (habs hr)).symm
  have hP (s) (h : s ∈ Ioo (-(δ / (4 * Real.pi))) (δ / (4 * Real.pi))) :=
    hβ.contMDiffAt_poleTube 1 (hℓn (habs h))
  have hsm (s) (h : s ∈ Ioo (-(δ / (4 * Real.pi))) (δ / (4 * Real.pi))) :
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ α s :=
    ((hP s h).comp s ℓ.contMDiff.contMDiffAt).congr_of_eventuallyEq (hev s h).symm
  have himm (s) (h : s ∈ Ioo (-(δ / (4 * Real.pi))) (δ / (4 * Real.pi))) :
      Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α s) := by
    obtain ⟨A, hA, -⟩ := hβ.preservesAt_poleTube one_pos (hℓn (habs h))
    have hA' : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (β ∘ poleTube 1) (ℓ s)) :=
      (funext hA : ⇑A = _) ▸ A.injective
    have hℓ' : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ℓ s) := by
      rw [mfderiv_eq_fderiv, ℓ.fderiv]
      exact hℓi
    rw [← (hev s h).mfderiv_eq, mfderiv_comp s ((hP s h).mdifferentiableAt (by simp))
      ℓ.differentiableAt.mdifferentiableAt]
    exact hA'.comp hℓ'
  have hinj : InjOn α (Ioo (-(δ / (4 * Real.pi))) (δ / (4 * Real.pi))) := by
    intro s h t h' e
    rw [hα s (habs h), hα t (habs h')] at e
    have h1 := congrArg (fun x => x 2) (hβ.injOn (hℓn (habs h)) (hℓn (habs h')) e)
    simpa [hℓ, poleTube, hpi.ne'] using h1
  have hαG (s : ℝ) (h0 : s ≠ 0) (h : |s| ≤ δ / (4 * Real.pi)) : α s ∈ G := by
    rw [hα s h, hGβ _ (hℓn h), hℓ, norm_poleTube_zero 1 ((hs h).trans_lt (by linarith))]
    simpa [hpi.ne'] using h0
  obtain ⟨K, hK, hKG, hKf, hKη⟩ := exists_knot_of_arc hG
    (isPathConnected_angleCover hGc hη hη1 hγ hγG hγη) hη hη1 α
    (ρ := δ / (4 * Real.pi)) (by positivity)
    (by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [Real.pi_gt_three]) hsm himm hinj
    hαG f hf fun j s h t => by
      rw [hα s (habs h), hℓ]
      exact hβf _ ((hs (habs h)).trans_lt (by linarith)) j t
  refine ⟨K, fun t ht => ?_, hKG, hKf, hKη⟩
  have h1 : |t / (2 * Real.pi)| ≤ δ / (4 * Real.pi) := by
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [hK t (ht.trans_eq (by field_simp)), hα _ h1, hℓ, mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- A neighbourhood of a compact part of the axis contains a tube. -/
private theorem exists_width {A : Set ℝ} (hA : IsCompact A) {U : Set (ℝ × ℂ)} (hU : IsOpen U)
    (h : ∀ t ∈ A, (t, (0 : ℂ)) ∈ U) : ∃ r > 0, ∀ t ∈ A, ∀ w : ℂ, ‖w‖ < r → (t, w) ∈ U := by
  obtain ⟨u, v, -, hv, hAu, h0v, huv⟩ := generalized_tube_lemma hA isCompact_singleton hU
    (t := {(0 : ℂ)}) (by
      rintro ⟨t, w⟩ ⟨ht, rfl⟩
      exact h t ht)
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  exact ⟨r, hr, fun t ht w hw => huv ⟨hAu ht, hr' (mem_ball_zero_iff.2 hw)⟩⟩

variable [CompactSpace Y]

/-- **A circle that crosses the sphere once.** -/
theorem IsSphereShell.exists_isDualTube (hβ : IsSphereShell o β δ) {G : Set Y} (hG : IsOpen G)
    (hGc : IsPathConnected G) (hGβ : ∀ x, |‖x‖ - 1| < δ → (β x ∈ G ↔ ‖x‖ ≠ 1)) {η : Y → ℂ}
    (hη : Continuous η) (hη1 : ∀ y, ‖η y‖ = 1) {γ : Circle → Y} (hγ : Continuous γ)
    (hγG : ∀ z, γ z ∈ G)
    (hγη : SameClassOn univ (fun z : Circle => (z : ℂ)) fun z => η (γ z)) {n : ℕ}
    (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯) :
    ∃ (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (K : Link (𝓡 3) Y 1)
      (T : Tube K) (ε ρ : ℝ), IsSphereShell o (β ∘ R) δ ∧ T.PreservesOrientation o ∧
      IsDualTube (β ∘ R) T δ ε ρ ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ 2 → T 0 p ∈ G ∪ β '' Metric.sphere 0 1) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ ≤ 2 → ∀ k, T 0 p ∉ range (c k)) ∧
      ∃ g : ℝ → ℝ, Continuous g ∧ g.Periodic (2 * Real.pi) ∧
        ∀ t, η (K 0 t) = Complex.exp (g t * Complex.I) := by
  have hf (j : Fin n) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => c j (Circle.exp t) :=
    (c j).contMDiff.comp contMDiff_circleExp
  obtain ⟨R, hR, hRc⟩ := hβ.exists_rotation hf
  have hS : (β ∘ R) '' Metric.sphere 0 1 = β '' Metric.sphere 0 1 := by
    rw [image_comp, R.image_sphere, map_zero]
  have hRG (x) (hx : |‖x‖ - 1| < δ) : (β ∘ R) x ∈ G ↔ ‖x‖ ≠ 1 := by
    rw [← R.norm_map x] at hx ⊢
    exact hGβ _ hx
  rw [← hS]
  have hRc' (s : ℝ) (hs : |s| < δ) (j t) : (β ∘ R) (poleTube 1 (s, 0)) ≠ c j (Circle.exp t) := by
    simpa [poleTube] using hRc s hs j t
  refine ⟨R, ?_⟩
  generalize β ∘ R = β at hR hRG hRc'
  obtain ⟨K, hK, hKG, hKc, hKη⟩ := hR.exists_knot_pole hG hGc hRG hη hη1 hγ hγG hγη hf hRc'
  have hδ := hR.pos
  have hδ1 := hR.lt_one
  have h0 : |‖poleTube 1 0‖ - 1| < δ := by
    have h1 := norm_poleTube_zero 1 (t := 0) (by simp)
    change |‖poleTube 1 (0, 0)‖ - 1| < δ
    rwa [h1, add_zero, sub_self, abs_zero]
  obtain ⟨A, hA, -⟩ := hR.preservesAt_poleTube one_pos h0
  have hnear : ∀ᶠ p in 𝓝 0, |‖poleTube 1 p‖ - 1| < δ :=
    (isOpen_lt ((contDiff_poleTube 1).continuous.norm.sub continuous_const).abs
      continuous_const).mem_nhds h0
  have hPK : ∀ᶠ t in 𝓝 (0 : ℝ), (β ∘ poleTube 1) (t, 0) = K 0 t := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show 0 < δ / 4 by linarith)] with t ht
    exact (hK t (by simpa using ht)).symm
  obtain ⟨T, hT, hTP⟩ := K.exists_tube_eventuallyEq o
    (hnear.mono fun p hp => hR.contMDiffAt_poleTube 1 hp) ((funext hA : ⇑A = _) ▸ A.bijective) hPK
    (hR.preservesAt_poleTube one_pos h0)
  have hTc : Continuous (T 0) := (T.contMDiff_self 0).continuous
  obtain ⟨r, hr, hTr⟩ := Metric.eventually_nhds_iff_ball.1 hTP
  -- the length of the straight part
  obtain ⟨ε, hε, hεδ, hεr⟩ : ∃ ε > 0, 2 * ε ≤ δ ∧ ε < r :=
    ⟨min (δ / 2) (r / 2), by positivity, by linarith [min_le_left (δ / 2) (r / 2)],
      by linarith [min_le_right (δ / 2) (r / 2)]⟩
  -- the width
  obtain ⟨r₁, hr₁, h₁⟩ := exists_width (A := {t | ε ≤ |t| ∧ |t| ≤ Real.pi})
    (isCompact_Icc.of_isClosed_subset (isClosed_le continuous_const continuous_abs |>.inter
      (isClosed_le continuous_abs continuous_const)) fun t ht => abs_le.1 ht.2)
    (hG.preimage hTc) fun t ht => by
      rw [mem_preimage, T.core]
      exact hKG t (abs_pos.1 (hε.trans_le ht.1)) ht.2
  obtain ⟨r₂, hr₂, h₂⟩ := exists_width (A := Icc (-Real.pi) Real.pi) isCompact_Icc
    ((isClosed_iUnion_of_finite fun k => (isCompact_range (c k).contMDiff.continuous).isClosed
      ).isOpen_compl.preimage hTc) fun t _ => by
      rw [mem_preimage, T.core, mem_compl_iff, mem_iUnion]
      rintro ⟨k, z, hz⟩
      exact hKc k (Complex.arg z) t (by rw [Circle.exp_arg, hz])
  obtain ⟨ρ, hρ, hρε, hρ₁, hρ₂⟩ : ∃ ρ > 0, 2 * ρ < ε ∧ 2 * ρ < r₁ ∧ 2 * ρ < r₂ := by
    refine ⟨min ε (min r₁ r₂) / 4, by positivity, ?_⟩
    have h3 := min_le_left ε (min r₁ r₂)
    have h4 := (min_le_right ε (min r₁ r₂)).trans (min_le_left r₁ r₂)
    have h5 := (min_le_right ε (min r₁ r₂)).trans (min_le_right r₁ r₂)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hw {w : ℂ} (h : ‖w‖ ≤ 2) : ‖(ρ : ℂ) * w‖ ≤ 2 * ρ := by
    rw [norm_mul, Complex.norm_of_nonneg hρ.le]
    nlinarith
  have h3 (t : ℝ) (w : ℂ) (ht : |t| ≤ ε) (h : ‖w‖ ≤ 2) :
      T.scale ρ hρ.ne' 0 (t, w) = β (poleTube ρ (t, w)) := by
    rw [T.scale_apply, hTr _ (by
      rw [mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (ht.trans_lt hεr) ((hw h).trans_lt (hρε.trans hεr)))]
    simp [poleTube]
  have h4 (t : ℝ) (w : ℂ) (ht : ε ≤ |t|) (ht' : |t| ≤ Real.pi) (h : ‖w‖ ≤ 2) :
      T.scale ρ hρ.ne' 0 (t, w) ∈ G := h₁ t ⟨ht, ht'⟩ _ ((hw h).trans_lt hρ₁)
  have h5 (p : ℝ × ℂ) : ∃ t, |t| ≤ Real.pi ∧
      T.scale ρ hρ.ne' 0 p = T.scale ρ hρ.ne' 0 (t, p.2) := by
    obtain ⟨t, ht, e⟩ := Function.Periodic.exists_mem_Ioc
      (f := fun t => T.scale ρ hρ.ne' 0 (t, p.2)) (fun t => (T.scale ρ hρ.ne').periodic 0 t p.2)
      Real.two_pi_pos p.1 (-Real.pi)
    exact ⟨t, abs_le.2 ⟨ht.1.le, by linarith [ht.2]⟩, e⟩
  refine ⟨K, T.scale ρ hρ.ne', ε, ρ, hR, (Tube.preservesOrientation_iff_forall_exists _ _).2
    fun i => ⟨0, ?_⟩, ⟨hρ, hρε, hεδ, h3, fun t w ht ht' h => ?_⟩, fun p hp => ?_,
    fun p hp k => ?_, hKη⟩
  · have h6 : |‖poleTube ρ 0‖ - 1| < δ :=
      (abs_norm_poleTube_sub_one_le hρ 0 0).trans_lt (by simpa using hδ)
    refine (hR.preservesAt_poleTube hρ h6).congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℂ) hε] with p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hp
    rw [Subsingleton.elim i 0]
    exact (h3 p.1 p.2 hp.1 (by linarith)).symm
  · rintro ⟨x, hx, e⟩
    rw [mem_sphere_zero_iff_norm] at hx
    exact (hRG x (by rwa [hx, sub_self, abs_zero])).1 (e ▸ h4 t w ht ht' h) hx
  · obtain ⟨t, ht, e⟩ := h5 p
    rw [e]
    rcases le_total ε |t| with h | h
    · exact Or.inl (h4 t _ h ht hp)
    · rw [h3 t _ h hp]
      by_cases h6 : ‖poleTube ρ (t, p.2)‖ = 1
      · exact Or.inr ⟨_, mem_sphere_zero_iff_norm.2 h6, rfl⟩
      · refine Or.inl ((hRG _ ((abs_norm_poleTube_sub_one_le hρ t p.2).trans_lt ?_)).2 h6)
        nlinarith
  · obtain ⟨t, ht, e⟩ := h5 p
    rw [e]
    exact fun h => h₂ t (abs_le.1 ht) _ ((hw hp).trans_lt hρ₂) (mem_iUnion.2 ⟨k, h⟩)

end FurtherProofs.InstantonKnot

end
