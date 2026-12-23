/-
Closed surfaces of the three-space, straightened at several levels.
-/
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SpanFlowBox
import Canon.Lemmas.Manifold3.MorsePosition
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface

/-!
# Straightening a surface of the three-space at several levels

A hypersurface of the three-space, given by equations, is a smooth surface in the sense of
flattening charts.  If it is compact and the height, the first coordinate, is regular on it at
finitely many levels, a diffeomorphism of space that preserves the heights makes it near these
levels a product.

## Main results

* `FurtherNotions.IsHypersurface.isSmoothSurface`: flattening charts.
* `FurtherNotions.exists_diffeomorph_levels`: the diffeomorphism.
-/

open Set Function Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions

/-- The preimage of a hypersurface under a submersion is a hypersurface. -/
theorem IsHypersurface.preimage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set F} (hS : IsHypersurface S) {g : E → F}
    (hg : ContDiff ℝ ∞ g) (hd : ∀ x, Surjective (fderiv ℝ g x)) : IsHypersurface (g ⁻¹' S) :=
  fun p hp => by
  obtain ⟨U, f, hU, hpU, hf, hz, hdf⟩ := hS (g p) hp
  refine ⟨g ⁻¹' U, f ∘ g, hU.preimage hg.continuous, hpU,
    hf.comp hg.contDiffOn fun x hx => hx, fun x hx => hz (g x) hx, fun h => hdf ?_⟩
  rw [fderiv_comp p ((hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp))
    (hg.differentiable (by simp) p)] at h
  ext v
  obtain ⟨w, rfl⟩ := hd p v
  exact DFunLike.congr_fun h w

/-- Hypersurfaces of the three-space are smooth surfaces, in the sense of flattening charts. -/
theorem IsHypersurface.isSurfaceAt {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsHypersurface S)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) : Knot.IsSurfaceAt S p := by
  obtain ⟨U, f, hU, hpU, hf, hz, hdf⟩ := hS p hp
  refine Knot.isSurfaceAt_of_levelSet hU hpU (contMDiffOn_iff_contDiffOn.2 hf)
    (by rwa [mfderiv_eq_fderiv]) ?_
  ext x
  exact and_congr_left fun hx => hz x hx

/-- Hypersurfaces of the three-space are smooth surfaces. -/
theorem IsHypersurface.isSmoothSurface {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsHypersurface S) : Manifold3.IsSmoothSurface S := fun p hp => by
  obtain ⟨φ, hφ, hpφ, himg⟩ := hS.isSurfaceAt hp
  let σ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 2)).toContinuousLinearEquiv
  have hσ : ∀ y, σ y 2 = y 0 := fun y => by
    simp [σ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  let e := φ.trans σ.toHomeomorph.toOpenPartialHomeomorph
  have he : e.source = φ.source := by simp [e]
  have het : ∀ y, y ∈ e.target ↔ σ.symm y ∈ φ.target := fun y => by simp [e]
  refine ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, ?_, ?_⟩, ?_, Subset.antisymm ?_ ?_⟩
  · exact σ.contDiff.contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hφ).mono he.subset)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp σ.symm.contDiff.contMDiff.contMDiffOn
      fun y hy => (het y).1 hy
  · exact he.superset hpφ
  · rintro _ ⟨x, ⟨hx, hxS⟩, rfl⟩
    refine ⟨e.map_source hx, fun i hi => ?_⟩
    obtain rfl : i = 2 := by fin_cases i <;> simp_all
    exact (hσ (φ x)).trans (himg.subset ⟨x, ⟨he.subset hx, hxS⟩, rfl⟩).2
  · rintro y ⟨hy, hy2⟩
    have h1 := hσ (σ.symm y)
    rw [σ.apply_symm_apply] at h1
    obtain ⟨x, ⟨hx, hxS⟩, hxy⟩ := himg.superset ⟨(het y).1 hy, h1.symm.trans (hy2 2 le_rfl)⟩
    refine ⟨x, ⟨he.superset hx, hxS⟩, ?_⟩
    show σ (φ x) = y
    rw [hxy, σ.apply_symm_apply]

/-- At a regular point of the height a surface has a velocity that is not horizontal. -/
theorem exists_isVelocityIn {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : Manifold3.IsSmoothSurface S) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S)
    (hr : Manifold3.IsHeightRegular S p) : ∃ w, Knot.IsVelocityIn S p w ∧ w 0 ≠ 0 := by
  obtain ⟨-, P, U, hP, ⟨y, hy, rfl⟩, -⟩ := hS.exists_graphParam hp
  have hPy := (hP.contDiffOn.contDiffAt (hP.isOpen.mem_nhds hy)).differentiableAt (by simp)
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun w => P w 0) y v ≠ 0 := by
    by_contra! h
    exact hr.fderiv_ne_zero hP hy (ContinuousLinearMap.ext h)
  have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hline.continuousAt.preimage_mem_nhds
    (by simpa using hP.isOpen.mem_nhds hy))
  refine ⟨fderiv ℝ P y v, ⟨fun s => P (y + min s (ε / 2) • v),
    by simp [min_eq_left (half_pos hε).le], fun s hs => ?_, ?_⟩,
    ?_⟩
  · refine hP.mem (hεU ?_)
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (le_min hs (by linarith))]
    exact (min_le_right _ _).trans_lt (by linarith)
  · have h1 : HasDerivAt (fun s : ℝ => P (y + s • v)) (fderiv ℝ P y v) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ hline
      simpa using hPy.hasFDerivAt
    refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Iio_mem_nhds (half_pos hε)] with s hs
    rw [min_eq_left (le_of_lt hs)]
  · rwa [Manifold3.fderiv_apply_zero hPy] at hv

/-- The differentials of a diffeomorphism are bijective. -/
theorem bijective_fderiv_diffeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃ₘ[ℝ] F) (x : E) :
    Bijective (fderiv ℝ Φ x) := by
  rw [← mfderiv_eq_fderiv]
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- Regularity of the height depends only on the surface near the point. -/
theorem isHeightRegular_of_eventually {S S' : Set (EuclideanSpace ℝ (Fin 3))}
    {p : EuclideanSpace ℝ (Fin 3)} (hr : Manifold3.IsHeightRegular S p)
    (h : ∀ᶠ q in 𝓝 p, q ∈ S' → q ∈ S) : Manifold3.IsHeightRegular S' p := fun α z hα hi hS hz => by
  subst hz
  exact hr α z hα hi ((hS.and (hα.continuousAt.eventually h)).mono fun _ hw => hw.2 hw.1) rfl

/-- **Straightening a surface at several levels.**  If the height is regular on a compact surface at
finitely many levels, a diffeomorphism which preserves the heights, and the points away from these
levels, makes the surface near them a product. -/
theorem exists_diffeomorph_levels {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsHypersurface S)
    (hc : IsCompact S) (A : Finset ℝ) {η : ℝ} (hη : 0 < η)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → 2 * η ≤ |a - a'|)
    (hr : ∀ p ∈ S, p 0 ∈ A → Manifold3.IsHeightRegular S p) :
    ∃ ε > 0, ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (∀ p, Φ p 0 = p 0) ∧ (∀ p, (∀ a ∈ A, η ≤ |p 0 - a|) → Φ p = p) ∧
      ∀ a ∈ A, ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε →
        (p ∈ Φ '' S ↔ !₂[a, p 1, p 2] ∈ S) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_pos, Diffeomorph.refl _ _ _, fun _ => rfl, fun _ _ => rfl, by simp⟩
  | insert a A ha ih =>
    obtain ⟨ε, hε, Φ, hΦ0, hΦ, hΦA⟩ := ih
      (fun b hb b' hb' => hA b (Finset.mem_insert_of_mem hb) b' (Finset.mem_insert_of_mem hb'))
      fun p hp hpA => hr p hp (Finset.mem_insert_of_mem hpA)
    have hdist : ∀ b ∈ A, ∀ t : ℝ, |t - a| < η → η ≤ |t - b| := fun b hb t ht => by
      have h1 := hA a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
        fun h => ha (h ▸ hb)
      have h2 := abs_sub_le a t b
      rw [abs_sub_comm a t] at h2
      linarith
    -- near the new level the surface has not moved
    have hfix : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < η → (p ∈ Φ '' S ↔ p ∈ S) := by
      intro p hp
      have h1 : Φ p ∈ Φ '' S ↔ p ∈ S := Φ.injective.mem_set_image
      rwa [hΦ p fun b hb => hdist b hb _ hp] at h1
    have hΦS : Φ '' S = Φ.symm ⁻¹' S := Φ.toEquiv.image_eq_preimage_symm S
    have hF : IsHypersurface (Φ '' S) := by
      rw [hΦS]
      exact hS.preimage (contMDiff_iff_contDiff.1 Φ.symm.contMDiff) fun x =>
        (bijective_fderiv_diffeomorph Φ.symm x).2
    have hopen : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = a →
        ∀ᶠ q in 𝓝 p, |q 0 - a| < η := fun p hp =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [hp] using hη)
    obtain ⟨ε', hε', Ψ, -, hΨ0, -, hΨ, hΨF, -⟩ :=
      Knot.exists_diffeomorph_product_of_transverse (F := Φ '' S) (C := ∅) (a := a) hη
        ((hc.image Φ.continuous).inter_right (isClosed_le (by fun_prop) continuous_const))
        isClosed_empty (empty_subset _) (fun p hp _ => hF.isSurfaceAt hp.1) (fun p hp => hp.elim)
        (fun p hp hpa => exists_isVelocityIn hF.isSmoothSurface hp.1
          (isHeightRegular_of_eventually (hr p ((hfix p (by simpa [hpa] using hη)).1 hp.1)
            (by simp [hpa])) ((hopen p hpa).mono fun q hq => (hfix q hq).1)))
        fun p hp => hp.elim
    refine ⟨min (min ε ε') η, lt_min (lt_min hε hε') hη, Φ.trans Ψ, fun p => (hΨ0 _).trans (hΦ0 p),
      fun p hp => ?_, fun b hb p hp => ?_⟩
    · show Ψ (Φ p) = p
      rw [hΦ p fun b hb => hp b (Finset.mem_insert_of_mem hb),
        hΨ p (hp a (Finset.mem_insert_self _ _))]
    · have hcomp : (Φ.trans Ψ) '' S = Ψ '' (Φ '' S) := image_comp Ψ Φ S
      rw [hcomp]
      rw [lt_min_iff, lt_min_iff] at hp
      rcases Finset.mem_insert.1 hb with rfl | hbA
      · have h1 := Set.ext_iff.1 hΨF p
        simp only [mem_inter_iff, mem_ofPred_eq, hp.1.2, and_true, true_and] at h1
        rw [h1, hfix _ (by simpa using hη)]
      · have h2 : η ≤ |p 0 - a| := by
          by_contra h3
          exact not_lt.2 (hdist b hbA _ (not_le.1 h3)) hp.2
        have h1 : Ψ p ∈ Ψ '' (Φ '' S) ↔ p ∈ Φ '' S := Ψ.injective.mem_set_image
        rw [hΨ p h2] at h1
        rw [h1, hΦA b hbA p hp.1.1]

end FurtherNotions
