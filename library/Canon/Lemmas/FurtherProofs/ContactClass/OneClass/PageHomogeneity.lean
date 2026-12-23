/-
Isotopies inside the pages of an open book that carry a point of a page to another.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.PageIsotopy

/-!
# Pages are homogeneous

Two points of a connected open part of a page are exchanged by an isotopy of the manifold that
keeps all pages, fixes the binding and moves no point far from the part.

## Main results

* `FurtherProofs.ContactClass.exists_pagePatch`: smooth coordinates of a page near a point.
* `FurtherProofs.ContactClass.exists_isotopy_apply_eq_of_page`: the isotopy.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The imaginary part of the angle has no critical points on the page of angle `π`. -/
theorem mfderiv_im_ne_zero {π : M → ℂ} {x : M} (hπ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) π x)
    (h1 : ∀ᶠ y in 𝓝 x, ‖π y‖ = 1) (h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) (hx : π x = -1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (π y).im) x ≠ 0 := by
  intro h
  refine h0 (ContinuousLinearMap.ext fun u => ?_)
  obtain ⟨d, hdu⟩ : ∃ d : ℂ, d = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x u := ⟨_, rfl⟩
  suffices d = 0 from hdu.symm.trans this
  refine Complex.ext ?_ ?_
  · have h3 := mfderiv_comp_apply (g := fun z : ℂ => ‖z‖ ^ 2) (f := π) x
      (differentiableAt_id.norm_sq ℝ).mdifferentiableAt hπ u
    have h4 : (fun z : ℂ => ‖z‖ ^ 2) ∘ π =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [h1] with z hz
      rw [comp_apply, hz, one_pow]
    rw [h4.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, fderiv_norm_sq_apply, hx] at h3
    have h5 : (0 : ℝ) = (2 • innerSL ℝ (-1 : ℂ)) d := by
      rw [hdu]
      exact h3
    simpa [Complex.inner] using h5
  · have h3 := mfderiv_comp_apply (g := Complex.imCLM) (f := π) x
      Complex.imCLM.mdifferentiableAt hπ u
    rw [Complex.imCLM.mfderiv_eq] at h3
    rw [hdu]
    exact h3.symm.trans (DFunLike.congr_fun h u)

/-- The plane `y₀ = 0` in three-space. -/
private def slice : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[0, p.1, p.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

private theorem slice_apply (p : ℝ × ℝ) : slice p = !₂[0, p.1, p.2] := rfl

private theorem slice_coord {y : EuclideanSpace ℝ (Fin 3)} (h : y 0 = 0) :
    slice (y 1, y 2) = y := by
  rw [slice_apply]
  ext i
  fin_cases i <;> simp [h]

private theorem slice_injective : Injective slice := fun p q h => by
  rw [slice_apply, slice_apply] at h
  exact Prod.ext (by simpa using congrArg (· 1) h) (by simpa using congrArg (· 2) h)

variable [IsManifold (𝓡 3) ∞ M]

/-- **Coordinates of a page.**  Near each of its points, the page of angle `π` is a plane patch. -/
theorem exists_pagePatch {B : Set M} (hB : IsClosed B) {π : M → ℂ}
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {x : M} (hx : x ∉ B) (hπ : π x = -1) {N : Set M}
    (hN : N ∈ 𝓝 x) :
    ∃ (f : ℝ × ℝ → M) (R : Set (ℝ × ℝ)), IsOpen R ∧ IsPreconnected R ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f R ∧
      (∀ p ∈ R, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p)) ∧ InjOn f R ∧
      (∀ p ∈ R, π (f p) = -1 ∧ f p ∉ B) ∧ f '' R ⊆ N ∧ x ∈ f '' R ∧
      ∀ᶠ y in 𝓝 x, π y = -1 → y ∈ f '' R := by
  let U : Set M := (Bᶜ ∩ {x | (π x).re < 0}) ∩ interior N
  have hU : IsOpen U := (ContinuousOn.isOpen_inter_preimage
    (fun x hx => (hsm x hx).1.continuousAt.continuousWithinAt) hB.isOpen_compl
      (isOpen_lt Complex.continuous_re continuous_const)).inter isOpen_interior
  have hxU : x ∈ U := ⟨⟨hx, by simp [hπ]⟩, mem_interior_iff_mem_nhds.2 hN⟩
  have hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (π x).im) U := fun x hx =>
    (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp x (hsm x hx.1.1).1).contMDiffWithinAt
  obtain ⟨φ, hφ, hxφ, hφU, hφ0⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero hU hxU hs
    (mfderiv_im_ne_zero ((hsm x hx).1.mdifferentiableAt (by simp)) (eventually_of_mem
      (hB.isOpen_compl.mem_nhds hx) fun y hy => (hsm y hy).2.1) (hsm x hx).2.2 hπ)
  have hO : IsOpen (slice ⁻¹' φ.target) := φ.open_target.preimage slice.continuous
  have hsl : ∀ y ∈ φ.source, π y = -1 → slice (φ y 1, φ y 2) = φ y := fun y hy hy1 =>
    slice_coord ((hφ0 y hy).trans (by simp [hy1]))
  have hx0 : (φ x 1, φ x 2) ∈ slice ⁻¹' φ.target := by
    rw [mem_preimage, hsl x hxφ hπ]
    exact φ.map_source hxφ
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hx0
  let f : ℝ × ℝ → M := fun p => φ.symm (slice p)
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f (slice ⁻¹' φ.target) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp slice.contMDiff.contMDiffOn fun p hp => hp
  have hmem : ∀ p ∈ slice ⁻¹' φ.target, f p ∈ U := fun p hp => hφU (φ.map_target hp)
  have hev : ∀ᶠ y in 𝓝 x, π y = -1 → y ∈ f '' Metric.ball (φ x 1, φ x 2) r := by
    have hc : ContinuousAt (fun y => (φ y 1, φ y 2)) x := by
      have := φ.continuousAt hxφ
      fun_prop
    filter_upwards [φ.open_source.mem_nhds hxφ, hc.eventually (Metric.ball_mem_nhds _ hr)]
      with y hy hyr hy1
    exact ⟨_, hyr, (congrArg φ.symm (hsl y hy hy1)).trans (φ.left_inv hy)⟩
  refine ⟨f, Metric.ball (φ x 1, φ x 2) r, Metric.isOpen_ball, (convex_ball _ _).isPreconnected,
    hf.mono hrO, fun p hp => ?_, fun p hp q hq h => ?_, fun p hp => ?_, ?_, hev.self_of_nhds hπ,
    hev⟩
  · have h1 : φ ∘ f =ᶠ[𝓝 p] slice := by
      filter_upwards [hO.mem_nhds (hrO hp)] with q hq
      exact φ.right_inv hq
    have h2 := mfderiv_comp p ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds (φ.map_target (hrO hp))) |>.mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hO.mem_nhds (hrO hp))).mdifferentiableAt (by simp))
    rw [h1.mfderiv_eq, slice.mfderiv_eq] at h2
    refine .of_comp (f := mfderiv (𝓡 3) (𝓡 3) φ (f p)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← h2]
    exact slice_injective
  · exact slice_injective (φ.symm.injOn (hrO hp) (hrO hq) h)
  · have h1 := hmem p (hrO hp)
    have h2 : (π (f p)).im = 0 := by
      rw [← hφ0 _ (φ.map_target (hrO hp))]
      show φ (φ.symm (slice p)) 0 = 0
      rw [φ.right_inv (hrO hp), slice_apply]
      rfl
    refine ⟨Complex.ext ?_ (by simpa using h2), h1.1.1⟩
    have h3 := (hsm _ h1.1.1).2.1
    rw [← Complex.re_add_im (π (f p)), h2, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg h1.1.2] at h3
    simp only [Complex.neg_re, Complex.one_re]
    linarith
  · rintro _ ⟨p, hp, rfl⟩
    exact interior_subset (hmem p (hrO hp)).2

variable [T2Space M] [CompactSpace M]

/-- **Pages are homogeneous.**  Two points of a connected open part of the page of angle `π` are
exchanged by an isotopy that keeps every page, fixes the binding and rests off the part. -/
theorem exists_isotopy_apply_eq_of_page {B : Set M} (hB : IsClosed B) {π : M → ℂ}
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {N : Set M} (hN : IsOpen N)
    (hc : IsPreconnected (({q | π q = -1} \ B) ∩ N)) {x y : M} (hx : x ∈ ({q | π q = -1} \ B) ∩ N)
    (hy : y ∈ ({q | π q = -1} \ B) ∩ N) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ z ∉ N, ψ t z = z) ∧ (∀ t, ∀ z ∈ B, ψ t z = z) ∧
      (∀ t, ∀ z ∉ B, ψ t z ∉ B ∧ π (ψ t z) = π z) ∧ ψ 1 x = y := by
  refine hc.induction₂' (fun x y => ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
    Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ∀ z ∉ N, ψ t z = z) ∧
      (∀ t, ∀ z ∈ B, ψ t z = z) ∧ (∀ t, ∀ z ∉ B, ψ t z ∉ B ∧ π (ψ t z) = π z) ∧ ψ 1 x = y)
    (fun a ha => ?_) ?_ hx hy
  · obtain ⟨f, R, hR, hRc, hf, hf', hi, hpage, hRN, ⟨p, hp, rfl⟩, hev⟩ :=
      exists_pagePatch hB hsm ha.1.2 ha.1.1 (hN.mem_nhds ha.2)
    have key : ∀ p ∈ R, ∀ q ∈ R, ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
        Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ∀ z ∉ N, ψ t z = z) ∧
          (∀ t, ∀ z ∈ B, ψ t z = z) ∧ (∀ t, ∀ z ∉ B, ψ t z ∉ B ∧ π (ψ t z) = π z) ∧
            ψ 1 (f p) = f q := fun p hp q hq => by
      obtain ⟨Θ, hΘ, rfl⟩ := Manifold.exists_isSupportedFamily_apply_eq hR hRc hp hq
      obtain ⟨C, hC, hCR, hΘC⟩ := hΘ.2.2.2
      obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_isotopy_of_page hB hsm (ι := Unit)
        (f := fun _ => f) hR (fun _ => hf) (fun _ => hf') (fun _ => hi) (fun _ => hpage)
        (fun i j h => absurd (Subsingleton.elim i j) h) hC hCR hΘ.1 hΘ.2.1 hΘ.bijective
        hΘ.bijective_fderiv hΘC hN fun _ => (image_mono hCR).trans hRN
      exact ⟨ψ, h1, h2, h3, h4, h5 () p hp⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with b hb hb'
    obtain ⟨q, hq, rfl⟩ := hb hb'.1.1
    exact ⟨key p hp q hq, key q hq p hp⟩
  · rintro a b c - - - ⟨ψ, ⟨hψ, hψ0, -⟩, hψN, hψB, hψπ, rfl⟩ ⟨φ, ⟨hφ, hφ0, -⟩, hφN, hφB, hφπ, rfl⟩
    refine ⟨fun t => (ψ t).trans (φ t), ⟨hφ.comp (contMDiff_fst.prodMk hψ), ?_, univ,
      isCompact_univ, fun t x hx => absurd trivial hx⟩, fun t x hx => ?_, fun t x hx => ?_,
      fun t x hx => ?_, rfl⟩
    · show (ψ 0).trans (φ 0) = _
      rw [hψ0, hφ0]
      rfl
    · simp [hψN t x hx, hφN t x hx]
    · simp [hψB t x hx, hφB t x hx]
    · obtain ⟨h1, h2⟩ := hψπ t x hx
      obtain ⟨h3, h4⟩ := hφπ t _ h1
      exact ⟨h3, h4.trans h2⟩

end FurtherProofs.ContactClass
