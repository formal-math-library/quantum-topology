import Canon.Manifold.Intersection
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Planar
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Transversal
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Circles transverse to a curve in a surface

The proofs call the circle of radius `r` of a coordinate patch of a surface transverse to a set `C`
when the derivative of the radius along `C` is not zero at their common points.  The official notion
is that of two transverse maps.  In the plane of the patch the two agree, for every patch, every set
`C` and every radius `r ≥ 0`; for `r < 0` there is no circle, and every set is transverse to it.

## Main results

* `Published2.Links.TransverseCircle.isTransversal_iff`: for a smooth curve `C`, the circle is
  transverse to `C` exactly when the inclusions of the two curves are transverse maps.
* `Published2.Links.TransverseCircle.isTransversal_iff_arcs`: for every set `C`, the circle is
  transverse to `C` exactly when it is transverse to each smooth arc of `C`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module Canon

namespace Published2.Links.TransverseCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]

/-- The circle of radius `r` has a derivative at `w`, whose image consists of the vectors orthogonal
to `w` if `r ≠ 0`. -/
theorem exists_hasMFDerivAt_circle (r : ℝ) (w : Circle) :
    ∃ D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ,
      HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (r : ℂ) * w) w ((r : ℂ) • D) ∧
        ∀ x, (∃ v, D v = x) ↔ inner ℝ (w : ℂ) x = 0 := by
  have := finrank_real_complex_fact'
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) w
  have hcoe : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle ↦ (w : ℂ)) w D :=
    (contMDiff_coe_sphere (E := ℂ) (m := 1) w).mdifferentiableAt (by simp) |>.hasMFDerivAt
  refine ⟨D, ((r : ℂ) • (1 : ℂ →L[ℝ] ℂ)).hasFDerivAt.hasMFDerivAt.comp w hcoe, fun x ↦ ?_⟩
  have hrange : LinearMap.range (D : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℂ) = (ℝ ∙ (w : ℂ))ᗮ :=
    range_mvfderiv_subtypeVal (E := ℂ) (n := 1) w
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right, ← hrange]
  rfl

/-- A curve is transverse to the circle of radius `r` at a common point exactly when some tangent
vector of it there is not orthogonal to the radius. -/
theorem surjective_sumDeriv_iff (hE : finrank ℝ E = 1) {j : A → ℂ} {a : A} {J : E →L[ℝ] ℂ}
    (hJ : HasMFDerivAt I 𝓘(ℝ, ℂ) j a J) (r : ℝ) (w : Circle) :
    Surjective (Manifold.sumDeriv I (𝓡 1) 𝓘(ℝ, ℂ) j (fun w : Circle ↦ (r : ℂ) * w) a w) ↔
      ∃ u, inner ℝ ((r : ℂ) * w) (J u) ≠ 0 := by
  obtain ⟨D, hD, hrange⟩ := exists_hasMFDerivAt_circle r w
  have happly : ∀ p, Manifold.sumDeriv I (𝓡 1) 𝓘(ℝ, ℂ) j (fun w : Circle ↦ (r : ℂ) * w) a w p =
      J p.1 + (r : ℂ) * D p.2 := fun p ↦ by
    rw [Manifold.sumDeriv, hJ.mfderiv, hD.mfderiv]
    rfl
  have hw : inner ℝ (w : ℂ) (w : ℂ) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, Circle.norm_coe, one_pow]
  have hinner : ∀ x : ℂ, inner ℝ ((r : ℂ) * w) x = r * inner ℝ (w : ℂ) x := fun x ↦ by
    rw [← Complex.real_smul, real_inner_smul_left]
  simp only [hinner, mul_ne_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨u, hr, hu⟩ x ↦ ?_⟩
  · have hr : r ≠ 0 := by
      rintro rfl
      have hsurj : Surjective J := fun x ↦ by
        obtain ⟨p, hp⟩ := h x
        exact ⟨p.1, by simpa using (happly p).symm.trans hp⟩
      have := LinearMap.finrank_le_finrank_of_surjective (f := (J : E →ₗ[ℝ] ℂ)) hsurj
      simp [hE] at this
    obtain ⟨p, hp⟩ := h w
    refine ⟨p.1, hr, fun h0 ↦ zero_ne_one (α := ℝ) ?_⟩
    have h1 := congrArg (inner ℝ (w : ℂ)) ((happly p).symm.trans hp)
    rwa [hw, inner_add_right, h0, ← Complex.real_smul, real_inner_smul_right,
      (hrange _).1 ⟨_, rfl⟩, mul_zero, add_zero] at h1
  · set c := inner ℝ (w : ℂ) x / inner ℝ (w : ℂ) (J u)
    obtain ⟨v, hv⟩ := (hrange (x - J (c • u))).2 (by
      rw [map_smul, inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hu, sub_self])
    refine ⟨(c • u, r⁻¹ • v), ?_⟩
    rw [happly, map_smul D, ← Complex.real_smul, smul_inv_smul₀ hr, hv, add_sub_cancel]

/-- The derivative of the squared distance from the origin along the real axis of a map. -/
theorem hasDerivAt_normSq {ψ : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {t : ℝ} (h : HasFDerivAt ψ L (t : ℂ)) :
    HasDerivAt (fun s : ℝ ↦ Complex.normSq (ψ s)) (2 * inner ℝ (ψ t) (L 1)) t := by
  simp only [Complex.normSq_eq_norm_sq]
  exact (h.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt).norm_sq

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S C : Set V}
  {φ : SurfacePatch S} {r : ℝ}

/-- The circle of radius `r` of a patch is transverse to `C` exactly when no arc of `C` in the plane
of the patch is orthogonal to the radius at a point of the circle. -/
theorem isTransversal_iff_plane :
    IsTransversal C φ r ↔ ∀ ψ : ℂ → ℂ, IsPlaneEmbedding ψ → (∀ z, φ (ψ z) ∈ C ↔ z.im = 0) →
      ∀ t : ℝ, ‖ψ t‖ = r → inner ℝ (ψ t) (fderiv ℝ ψ t 1) ≠ 0 := by
  refine ⟨fun h ψ hψ hC t ht h0 ↦ ?_, fun h x hx χ hχ0 hχ h0 ↦ ?_⟩
  · have hadd : IsPlaneEmbedding fun z ↦ z + t :=
      .of_leftInverse (g := fun z ↦ z - t) (contDiff_id.add contDiff_const)
        (fun _ ↦ differentiableAt_id.sub_const _) fun _ ↦ add_sub_cancel_right _ _
    refine h (φ (ψ t)) ⟨(hC t).2 (Complex.ofReal_im t), mem_image_of_mem _ (by simpa using ht)⟩
      (φ.comp (hψ.comp hadd)) (by simp) (.of_forall fun z ↦ by simp [hC]) ?_
    have hrad : radiusSq φ (φ.comp (hψ.comp hadd)) =
        fun s ↦ Complex.normSq (ψ ((s + t : ℝ) : ℂ)) := by
      ext s
      simp [radiusSq, φ.inv_apply]
    rw [hrad, deriv_comp_add_const (fun s : ℝ ↦ Complex.normSq (ψ s)), zero_add,
      (hasDerivAt_normSq (hψ.contDiff.differentiable (by simp) t).hasFDerivAt).deriv, h0, mul_zero]
  · obtain ⟨w, hw, rfl⟩ := hx.2
    obtain ⟨U, hU, hUo, hU0⟩ := _root_.mem_nhds_iff.1 hχ
    obtain ⟨W, hW, hWU⟩ := χ.exists_open_image U hUo
    have hN : χ '' U ∩ range φ ∈ 𝓝[S] χ 0 := by
      refine inter_mem ?_ (φ.range_mem_nhdsWithin ⟨w, hχ0.symm⟩)
      rw [hWU]
      exact inter_mem_nhdsWithin S (hW.mem_nhds (hWU.subset ⟨0, hU0, rfl⟩).2)
    obtain ⟨ε, -, θ, hθ, hθ0, -, hθN, hθc⟩ := χ.exists_shrink hN
    have hmem : ∀ z, (χ ∘ θ) z ∈ range φ := fun z ↦ (hθN ⟨_, mem_range_self z, rfl⟩).2
    have hsmooth : ContDiff ℝ ∞ (χ ∘ θ) := χ.contDiff.comp hθ.contDiff
    have hψ : IsPlaneEmbedding (φ.inv ∘ χ ∘ θ) :=
      { contDiff := contDiff_iff_contDiffAt.2 fun z ↦
          φ.contDiffAt_inv_comp hsmooth.contDiffAt (.of_forall hmem)
        injective := fun y z hyz ↦ (χ.comp hθ).injective <|
          (φ.apply_inv (hmem y)).symm.trans ((congrArg φ hyz).trans (φ.apply_inv (hmem z)))
        injective_fderiv := fun z ↦ φ.injective_fderiv_inv_comp hsmooth.contDiffAt
          (.of_forall hmem) ((χ.comp hθ).injective_fderiv z) }
    have hC : ∀ z, φ ((φ.inv ∘ χ ∘ θ) z) ∈ C ↔ z.im = 0 := fun z ↦ by
      obtain ⟨y, hy, hyz⟩ := (hθN ⟨_, mem_range_self z, rfl⟩).1
      obtain ⟨c, hc, hcz⟩ := hθc z
      have hz : χ (θ z) ∈ C ↔ (θ z).im = 0 := hU (χ.injective hyz ▸ hy)
      rw [Function.comp_apply, φ.apply_inv (hmem z), Function.comp_apply, hz, hcz, Complex.smul_im,
        smul_eq_mul, mul_eq_zero, or_iff_right hc.ne']
    have hdθ := (hθ.contDiff.differentiable (by simp) 0).hasFDerivAt
    have hreal : (fderiv ℝ θ 0 1).im = 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (θ t).im) (fderiv ℝ θ 0 1).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (HasFDerivAt.comp_hasDerivAt (l := θ) (0 : ℝ) (by simpa using hdθ)
            Complex.ofRealCLM.hasDerivAt)
      refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (.of_forall ?_))
      intro t
      obtain ⟨c, -, hc⟩ := hθc t
      simp [hc]
    have hd := ((φ.contDiffAt_inv_comp χ.contDiff.contDiffAt
      ((χ.isOpen_preimage_range φ).mem_nhds ⟨w, hχ0.symm⟩)).differentiableAt (by simp)).hasFDerivAt
    refine h _ hψ hC 0 ?_ ?_
    · simpa [hθ0, hχ0, φ.inv_apply] using hw
    · have hcomp : fderiv ℝ (φ.inv ∘ χ ∘ θ) 0 1 =
          (fderiv ℝ θ 0 1).re • fderiv ℝ (φ.inv ∘ χ) 0 1 := by
        rw [← Function.comp_assoc, fderiv_comp 0 (by rw [hθ0]; exact hd.differentiableAt)
          hdθ.differentiableAt, hθ0, ContinuousLinearMap.comp_apply, ← map_smul]
        exact congrArg _ (Complex.ext (by simp) (by simp [hreal]))
      have h1 := (hasDerivAt_normSq (t := 0) (by simpa using hd)).deriv.symm.trans h0
      rw [Complex.ofReal_zero, hcomp, real_inner_smul_right, Function.comp_apply,
        Function.comp_apply, hθ0]
      simpa using Or.inr (mul_eq_zero.1 h1)

omit [FiniteDimensional ℝ V] in
/-- The points at distance `r` from the origin are the multiples by `r` of the points of the unit
circle. -/
theorem norm_eq_iff_exists_circle (hr : 0 ≤ r) {z : ℂ} : ‖z‖ = r ↔ ∃ w : Circle, z = r * w := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨Circle.exp z.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
  · rintro ⟨w, rfl⟩
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- **The circle of radius `r` of a patch is transverse to `C` exactly when every arc of `C` in the
plane of the patch is transverse to it**, for every set `C`: an arc is the real axis of a coordinate
patch `ψ` of the plane in which `C` is the real axis. -/
theorem isTransversal_iff_arcs (hr : 0 ≤ r) :
    IsTransversal C φ r ↔ ∀ ψ : ℂ → ℂ, IsPlaneEmbedding ψ → (∀ z, φ (ψ z) ∈ C ↔ z.im = 0) →
      Manifold.Transverse 𝓘(ℝ, ℝ) (𝓡 1) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ ψ t) fun w : Circle ↦ (r : ℂ) * w := by
  rw [isTransversal_iff_plane]
  have key : ∀ ψ : ℂ → ℂ, IsPlaneEmbedding ψ → ∀ (t : ℝ) (w : Circle), ψ t = r * w →
      (Surjective (Manifold.sumDeriv 𝓘(ℝ, ℝ) (𝓡 1) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ ψ t)
        (fun w : Circle ↦ (r : ℂ) * w) t w) ↔ inner ℝ (ψ t) (fderiv ℝ ψ t 1) ≠ 0) :=
    fun ψ hψ t w h ↦ by
      refine (surjective_sumDeriv_iff (finrank_self ℝ) ((hψ.contDiff.differentiable (by simp)
        t).hasFDerivAt.comp t Complex.ofRealCLM.hasFDerivAt).hasMFDerivAt r w).trans ?_
      rw [← h]
      refine ⟨fun ⟨u, hu⟩ h0 ↦ hu ?_, fun h0 ↦ ⟨1, by simpa using h0⟩⟩
      rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ← mul_one (u : ℂ),
        ← Complex.real_smul, map_smul, real_inner_smul_right, h0, mul_zero]
  refine ⟨fun h ψ hψ hC t w htw ↦ (key ψ hψ t w htw).2 (h ψ hψ hC t ?_), fun h ψ hψ hC t ht ↦ ?_⟩
  · exact (norm_eq_iff_exists_circle hr).2 ⟨w, htw⟩
  · obtain ⟨w, hw⟩ := (norm_eq_iff_exists_circle hr).1 ht
    exact (key ψ hψ t w hw).1 (h ψ hψ hC t w hw)

omit [FiniteDimensional ℝ E] in
/-- The tangent vectors of a curve with image in the real axis of a plane embedding are multiples of
the tangent vector of the axis. -/
theorem exists_eq_smul {j : A → ℂ} {a : A} {J : E →L[ℝ] ℂ} (hJ : HasMFDerivAt I 𝓘(ℝ, ℂ) j a J)
    {ψ : ℂ → ℂ} (hψ : IsPlaneEmbedding ψ) (hj : ∀ z, ψ z ∈ range j ↔ z.im = 0) {t : ℂ}
    (ht : ψ t = j a) (u : E) : ∃ s : ℝ, J u = s • fderiv ℝ ψ t 1 := by
  obtain ⟨G, hG, hGψ⟩ :=
    exists_contDiffAt_leftInverse hψ.contDiff.contDiffAt (hψ.injective_fderiv t)
  have him : ∀ᶠ y in 𝓝 (j a), y ∈ range j → (G y).im = 0 := by
    rw [← ht, ← map_nhds_of_injective_fderiv hψ.contDiff.contDiffAt (hψ.injective_fderiv t),
      eventually_map]
    filter_upwards [hGψ] with z hz hzj
    rw [hz, (hj z).1 hzj]
  have hGd : HasFDerivAt G (fderiv ℝ G (ψ t)) (ψ t) := (hG.differentiableAt (by simp)).hasFDerivAt
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ t) t := (hψ.contDiff.differentiable (by simp) t).hasFDerivAt
  have hG' : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun a' ↦ (G (j a')).im) a
      (Complex.imCLM.comp ((fderiv ℝ G (ψ t)).comp J)) := by
    have hGj : HasFDerivAt G (fderiv ℝ G (ψ t)) (j a) := by rwa [← ht]
    exact Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp a (hGj.hasMFDerivAt.comp a hJ)
  have h0 := hasMFDerivAt_unique hG' ((hasMFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq
    ((hJ.continuousAt.eventually him).mono fun a' h ↦ h (mem_range_self a')))
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ t : ℂ →ₗ[ℝ] ℂ))).1
    (hψ.injective_fderiv t) (J u)
  have hv' : fderiv ℝ ψ t v = J u := hv
  have hGv : fderiv ℝ G (ψ t) (J u) = v := by
    rw [← hv', ← ContinuousLinearMap.comp_apply,
      (hGd.comp t hψd).unique ((hasFDerivAt_id t).congr_of_eventuallyEq hGψ)]
    rfl
  have hvim : v.im = 0 := by
    rw [← hGv]
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L u) h0
  refine ⟨v.re, ?_⟩
  rw [← hv', ← map_smul]
  exact congrArg _ (Complex.ext (by simp) (by simp [hvim]))

/-- The plane embeds into every neighbourhood of the origin by positive multiples. -/
theorem exists_planeEmbedding_subset {N : Set ℂ} (hN : N ∈ 𝓝 0) :
    ∃ θ : ℂ → ℂ, IsPlaneEmbedding θ ∧ θ 0 = 0 ∧ (∀ z, θ z ∈ N) ∧
      ∀ z, ∃ c > (0 : ℝ), θ z = c • z := by
  let P : SurfacePatch (univ : Set ℂ) :=
    { toFun := id
      contDiff := contDiff_id
      injective := injective_id
      injective_fderiv := fun z ↦ by rw [fderiv_id]; exact injective_id
      mem := mem_univ
      exists_open_image := fun U hU ↦ ⟨U, hU, by simp⟩ }
  obtain ⟨ε, -, θ, hθ, h0, -, hN, hc⟩ := P.exists_shrink (by rwa [nhdsWithin_univ])
  exact ⟨θ, hθ, h0, fun z ↦ hN ⟨_, mem_range_self z, rfl⟩, hc⟩

/-- Every point of a smooth curve in the plane lies on an arc of the curve. -/
theorem exists_arc [I.Boundaryless] (hE : finrank ℝ E = 1) {j : A → ℂ}
    (hj : Manifold.IsSmoothEmbedding I 𝓘(ℝ, ℂ) ∞ j) (a : A) :
    ∃ ψ : ℂ → ℂ, IsPlaneEmbedding ψ ∧ (∀ z, ψ z ∈ range j ↔ z.im = 0) ∧
      ∃ β : ℝ → A, MDifferentiableAt 𝓘(ℝ, ℝ) I β 0 ∧ β 0 = a ∧ ∀ t : ℝ, j (β t) = ψ t := by
  have h := hj.isImmersion.isImmersionAt a
  set d := h.domChart
  set k := h.codChart
  have hfd : FiniteDimensional ℝ h.complement :=
    .of_injective (h.equiv.toLinearMap.comp (LinearMap.inr ℝ E h.complement))
      (h.equiv.injective.comp (Prod.mk_right_injective 0))
  have hF : finrank ℝ h.complement = 1 := by
    have h2 := h.equiv.toLinearEquiv.finrank_eq
    rw [finrank_prod, hE, Complex.finrank_real_complex] at h2
    omega
  let ℓ : ℝ ≃L[ℝ] E := .ofFinrankEq ((finrank_self ℝ).trans hE.symm)
  let m : ℝ ≃L[ℝ] h.complement := .ofFinrankEq ((finrank_self ℝ).trans hF.symm)
  let Λ : ℂ ≃L[ℝ] ℂ := Complex.equivRealProdCLM.trans ((ℓ.prodCongr m).trans h.equiv)
  set e := d.extend I
  have he : e a ∈ e.target := e.map_source (by rw [d.extend_source]; exact h.mem_domChart_source)
  have hchart : ∀ p ∈ e.target, j (e.symm p) ∈ k.source ∧ k (j (e.symm p)) = h.equiv (p, 0) :=
    fun p hp ↦ ⟨h.source_subset_preimage_source (d.extend_source (I := I) ▸ e.map_target hp),
      h.writtenInCharts hp⟩
  have hka : k (j a) = h.equiv (e a, 0) := by
    have := (hchart _ he).2
    rwa [e.left_inv (by rw [d.extend_source]; exact h.mem_domChart_source)] at this
  let F : ℂ → ℂ := fun z ↦ k.symm (k (j a) + Λ z)
  have hja : j a ∈ k.source := h.mem_codChart_source
  have hF0 : F 0 = j a := by
    simp [F, k.left_inv hja]
  have hcont : Continuous fun z ↦ k (j a) + Λ z := continuous_const.add Λ.continuous
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), k (j a) + Λ z ∈ k.target :=
    hcont.continuousAt.eventually (k.open_target.mem_nhds (by simpa using k.map_source hja))
  have hcont' : Continuous fun z : ℂ ↦ e a + ℓ z.re := by fun_prop
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), e a + ℓ z.re ∈ e.target :=
    hcont'.continuousAt.eventually
      (d.isOpen_extend_target.mem_nhds (by
        beta_reduce
        rwa [Complex.zero_re, map_zero, add_zero]))
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ a', j a' = F z → a' ∈ d.source := by
    have hs := d.open_source.mem_nhds h.mem_domChart_source
    rw [hj.isEmbedding.isInducing.nhds_eq_comap, mem_comap] at hs
    obtain ⟨O, hO, hOs⟩ := hs
    have hFc : ContinuousAt F 0 :=
      ContinuousAt.comp (by simpa using k.continuousAt_symm (k.map_source hja)) hcont.continuousAt
    filter_upwards [hFc.eventually (by rwa [hF0])] with z hz a' ha'
    exact hOs (show j a' ∈ O from ha' ▸ hz)
  obtain ⟨θ, hθ, hθ0, hθN, hθc⟩ := exists_planeEmbedding_subset (h1.and (h2.and h3))
  have him : ∀ z, (θ z).im = 0 ↔ z.im = 0 := fun z ↦ by
    obtain ⟨c, hc, hcz⟩ := hθc z
    rw [hcz, Complex.smul_im, smul_eq_mul, mul_eq_zero, or_iff_right hc.ne']
  have hreal : ∀ z : ℂ, z.im = 0 → j (e.symm (e a + ℓ (θ z).re)) = F (θ z) := fun z hz ↦ by
    obtain ⟨hs, hk⟩ := hchart _ (hθN z).2.1
    have hΛ : Λ (θ z) = h.equiv (ℓ (θ z).re, 0) := by
      rw [← map_zero m, ← (him z).2 hz]
      rfl
    rw [← k.left_inv hs, hk]
    simp only [F, hka, hΛ, ← map_add, Prod.mk_add_mk, add_zero]
  refine ⟨F ∘ θ, ?_, fun z ↦ ⟨?_, fun hz ↦ ⟨_, hreal z hz⟩⟩, fun t ↦ e.symm (e a + ℓ (θ t).re), ?_,
    ?_, fun t ↦ hreal t (Complex.ofReal_im t)⟩
  · have hk : ContDiffOn ℝ ∞ k k.source :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
    have hk' : ContDiffOn ℝ ∞ k.symm k.target := contMDiffOn_iff_contDiffOn.1
      (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
    have hinv : ∀ z, Λ.symm (k ((F ∘ θ) z) - k (j a)) = θ z := fun z ↦ by
      rw [comp_apply, k.right_inv (hθN z).1, add_sub_cancel_left, Λ.symm_apply_apply]
    refine .of_leftInverse (g := invFun θ ∘ fun y ↦ Λ.symm (k y - k (j a)))
      (contDiff_iff_contDiffAt.2 fun z ↦ ?_) (fun z ↦ ?_) fun z ↦ ?_
    · exact ContDiffAt.comp (f := fun z ↦ k (j a) + Λ (θ z)) z
        (hk'.contDiffAt (k.open_target.mem_nhds (hθN z).1))
        (contDiff_const.add (Λ.contDiff.comp hθ.contDiff)).contDiffAt
    · refine DifferentiableAt.comp _ ?_ ?_
      · rw [hinv]
        exact (hθ.contDiffAt_invFun z).differentiableAt (by simp)
      · exact Λ.symm.differentiableAt.comp _ (((hk.contDiffAt (k.open_source.mem_nhds
          (k.map_target (hθN z).1))).differentiableAt (by simp)).sub_const _)
    · rw [comp_apply, hinv, leftInverse_invFun hθ.injective]
  · rintro ⟨a', ha'⟩
    have hs : a' ∈ e.source := d.extend_source (I := I) ▸ (hθN z).2.2 a' ha'
    have h4 := (hchart _ (e.map_source hs)).2
    rw [e.left_inv hs, ha', comp_apply, k.right_inv (hθN z).1, hka] at h4
    have h5 : h.equiv ((e a, 0) + (ℓ (θ z).re, m (θ z).im)) = h.equiv (e a', 0) := by
      rw [map_add]
      exact h4
    have h6 := congrArg Prod.snd (h.equiv.injective h5)
    rw [← him, ← m.map_eq_zero_iff]
    simpa using h6
  · have hθr : DifferentiableAt ℝ (fun t : ℝ ↦ e a + ℓ (θ t).re) 0 :=
      (ℓ.differentiableAt.comp (0 : ℝ) (Complex.reCLM.differentiableAt.comp (0 : ℝ)
        ((hθ.contDiff.differentiable (by simp) _).comp (0 : ℝ)
          Complex.ofRealCLM.differentiableAt))).const_add _
    have he' : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e a + ℓ (θ ((0 : ℝ) : ℂ)).re) :=
      ((contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).contMDiffAt (by
        rw [← d.extend_target']
        exact d.isOpen_extend_target.mem_nhds (hθN _).2.1)).mdifferentiableAt (by simp)
    exact he'.comp (0 : ℝ) hθr.mdifferentiableAt
  · show e.symm (e a + ℓ (θ ((0 : ℝ) : ℂ)).re) = a
    rw [Complex.ofReal_zero, hθ0, Complex.zero_re, map_zero, add_zero, e.left_inv]
    exact d.extend_source (I := I) ▸ h.mem_domChart_source

omit [FiniteDimensional ℝ V] in
/-- There is no circle of negative radius, and every set is transverse to it. -/
theorem isTransversal_of_neg (hr : r < 0) : IsTransversal C φ r := fun _ hx ↦ by
  rw [sphere_eq_empty_of_neg hr, image_empty, inter_empty] at hx
  exact hx.elim

/-- **The circle of radius `r` of a patch is transverse to a smooth curve `C` exactly when the
inclusions of the curve and of the circle in the plane of the patch are transverse.** -/
theorem isTransversal_iff [I.Boundaryless] (hE : finrank ℝ E = 1) {j : A → ℂ}
    (hj : Manifold.IsSmoothEmbedding I 𝓘(ℝ, ℂ) ∞ j) (hC : range j = φ ⁻¹' C) (hr : 0 ≤ r) :
    IsTransversal C φ r ↔
      Manifold.Transverse I (𝓡 1) 𝓘(ℝ, ℂ) j fun w : Circle ↦ (r : ℂ) * w := by
  have hdiff : ∀ a, ∃ J : E →L[ℝ] ℂ, HasMFDerivAt I 𝓘(ℝ, ℂ) j a J := fun a ↦
    ⟨_, ((hj.contMDiff a).mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hmem : ∀ z, z ∈ range j ↔ φ z ∈ C := fun z ↦ by rw [hC]; rfl
  rw [isTransversal_iff_plane]
  refine ⟨fun h a w haw ↦ ?_, fun h ψ hψ hψC t ht ↦ ?_⟩
  · obtain ⟨J, hJ⟩ := hdiff a
    obtain ⟨ψ, hψ, hψj, β, hβ, hβ0, hβψ⟩ := exists_arc hE hj a
    rw [surjective_sumDeriv_iff hE hJ, ← show j a = r * w from haw]
    have hj0 : j a = ψ (0 : ℝ) := by rw [← hβψ, hβ0]
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (j ∘ β) 0 (J.comp (mfderiv 𝓘(ℝ, ℝ) I β 0)) :=
      HasMFDerivAt.comp 0 (by rwa [hβ0]) hβ.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (j ∘ β) 0
        ((fderiv ℝ ψ (0 : ℝ)).comp Complex.ofRealCLM) := by
      rw [show j ∘ β = ψ ∘ Complex.ofReal from funext hβψ]
      exact ((hψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp (0 : ℝ)
        Complex.ofRealCLM.hasFDerivAt).hasMFDerivAt
    refine ⟨mfderiv 𝓘(ℝ, ℝ) I β 0 (1 : ℝ), ?_⟩
    have h3 : J (mfderiv 𝓘(ℝ, ℝ) I β 0 (1 : ℝ)) = fderiv ℝ ψ (0 : ℝ) ((1 : ℝ) : ℂ) :=
      congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L 1) (hasMFDerivAt_unique h1 h2)
    rw [h3, hj0, Complex.ofReal_one]
    exact h ψ hψ (fun z ↦ (hmem _).symm.trans (hψj z)) 0
      ((norm_eq_iff_exists_circle hr).2 ⟨w, hj0 ▸ haw⟩)
  · obtain ⟨w, hw⟩ := (norm_eq_iff_exists_circle hr).1 ht
    obtain ⟨a, ha⟩ := (hmem _).2 ((hψC t).2 (Complex.ofReal_im t))
    obtain ⟨J, hJ⟩ := hdiff a
    obtain ⟨u, hu⟩ := (surjective_sumDeriv_iff hE hJ r w).1 (h a w (ha.trans hw))
    obtain ⟨s, hs⟩ := exists_eq_smul hJ hψ (fun z ↦ (hmem _).trans (hψC z)) ha.symm u
    rw [← hw, hs, real_inner_smul_right] at hu
    exact right_ne_zero_of_mul hu

end Published2.Links.TransverseCircle
