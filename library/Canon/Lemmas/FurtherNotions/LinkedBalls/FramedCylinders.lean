/-
Framed cylinders over linked balls.
-/
import Canon.Lemmas.FloerLinks.Ball.Coordinate
import Canon.Lemmas.FoamCategories.Ball.Framing
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.FramingField
import Canon.Lemmas.FurtherNotions.LinkedBalls.Cylinders

/-!
# Framed cylinders over linked balls

A framing of the link of a linked ball, scaled with the radius, frames the cylinder over the link.

## Main results

* `FurtherNotions.LinkedBalls.exists_framed_isCylinder`: every linked ball with a framed link has a
  framed cylinder.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function Metric Manifold FoamCat FloerLinks.LinkedBall

noncomputable section

namespace FurtherNotions.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- In a coordinate the vectors tangent to the boundary are orthogonal to the radius. -/
theorem inner_tangentMap_eq_zero {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {κ : W → E4} {φ : E4 → W}
    (hκ : IsCoordinate κ φ) {x : W} {v : TangentSpace (𝓡∂ 4) x}
    (hv : v ∈ boundaryTangentSpace (𝓡∂ 4) x) :
    ⟪κ x, (mfderiv (𝓡∂ 4) (𝓡 4) κ x v : E4)⟫ = 0 := by
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ h1 h2 => ?_) (fun c a _ h1 => ?_) hv
  · rintro _ ⟨ε, hε, p, hp, hpb, rfl, rfl⟩
    have h0 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
    have hpd := (hp.contMDiffAt h0).mdifferentiableAt (by simp)
    let D : ℝ →L[ℝ] E4 :=
      (mfderiv (𝓡∂ 4) (𝓡 4) κ (p 0)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) p 0)
    have h1 : HasFDerivAt (κ ∘ p) D 0 := hasMFDerivAt_iff_hasFDerivAt.1
      (((hκ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) hpd.hasMFDerivAt)
    have h2 := h1.hasDerivAt.norm_sq
    have h3 : HasDerivAt (fun t => ‖(κ ∘ p) t‖ ^ 2) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [h0] with t ht
        rw [comp_apply, (hκ.norm_eq_one_iff _).2 (hpb t ht), one_pow])
    exact (mul_eq_zero.1 (h2.unique h3)).resolve_left two_ne_zero
  · rw [map_zero]
    exact inner_zero_right _
  · rw [map_add]
    exact (inner_add_right _ _ _).trans (by rw [h1, h2, add_zero])
  · rw [map_smul]
    exact (inner_smul_right _ _ _).trans (by rw [h1, mul_zero])

/-- At a point of a surface a coordinate carries some frame, and the velocities of all curves in the
surface through the point, to one plane. -/
theorem exists_plane {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {κ : W → E4} {φ : E4 → W} (hκ : IsCoordinate κ φ)
    {S : OrientedSurface (𝓡∂ 4) W} {x : W} (hx : x ∈ S.carrier) :
    ∃ (P : Submodule ℝ E4) (u v : TangentSpace (𝓡∂ 4) x), Module.finrank ℝ P ≤ 2 ∧
      ((⟨x, u⟩, ⟨x, v⟩) : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) ∈ S.frames ∧
      (∀ a b : ℝ, (mfderiv (𝓡∂ 4) (𝓡 4) κ x (a • u + b • v) : E4) ∈ P) ∧
      ∀ (γ : ℝ → E4) (w : E4) (T : Set ℝ) (t : ℝ), UniqueDiffWithinAt ℝ T t → t ∈ T →
        HasDerivWithinAt γ w T t → MapsTo γ T (κ '' S.carrier) → γ t = κ x → w ∈ P := by
  obtain ⟨M, _, _, _, _, _, o, ι, hι, hinj, hd, h1, -, h3⟩ := S.exists_parametrization'
  obtain ⟨s, rfl⟩ := h1.le hx
  have hκd := (hκ.contMDiff (ι s)).mdifferentiableAt (by simp)
  have hιd := (hι s).mdifferentiableAt (by simp)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E4 :=
    (mfderiv (𝓡∂ 4) (𝓡 4) κ (ι s)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s)
  have hA : mfderiv (𝓡∂ 2) (𝓡 4) (κ ∘ ι) s = A := mfderiv_comp s hκd hιd
  have hAi : Injective A := (hκ.bijective_mfderiv _).1.comp (hd s)
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) s) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let b := _root_.Orientation.someBasis (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s))
    ((Fintype.card_fin 2).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
  refine ⟨LinearMap.range A.toLinearMap, _, _, ?_,
    h3.ge ⟨s, b, _root_.Orientation.someBasis_orientation _ _, rfl⟩, fun a c => ?_,
    fun γ w T t hT ht hγ hsub hm => ?_⟩
  · exact (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace_fin
  · refine ⟨a • b 0 + c • b 1, ?_⟩
    exact congrArg (mfderiv (𝓡∂ 4) (𝓡 4) κ (ι s)) ((map_add _ _ _).trans
      (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)))
  · obtain ⟨z, hz⟩ := mem_range_mfderiv_of_hasDerivWithinAt (f := κ ∘ ι) (m := s)
      (hκ.contMDiff.comp hι).continuous (hκ.injective.comp hinj)
      ((hκ.contMDiff.comp hι s).mdifferentiableAt (by simp)) (hA ▸ hAi) hT ht hγ
      (fun r hr => by
        obtain ⟨y, hy, e⟩ := hsub hr
        obtain ⟨s', rfl⟩ := h1.le hy
        exact ⟨s', e⟩) hm.symm
    exact ⟨z, (DFunLike.congr_fun hA z).symm.trans hz⟩

/-- In a plane that contains a vector, the vectors orthogonal to it are proportional. -/
theorem exists_eq_smul_of_mem_plane {P : Submodule ℝ E4} (hP : Module.finrank ℝ P ≤ 2)
    {q r n : E4} (hq : q ∈ P) (hr : r ∈ P) (hn : n ∈ P) (hq0 : q ≠ 0) (hr0 : r ≠ 0)
    (hqr : ⟪q, r⟫ = 0) (hqn : ⟪q, n⟫ = 0) : ∃ a : ℝ, n = a • r := by
  by_contra! hne
  have hli : LinearIndependent ℝ ![q, r, n] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hg
    have h0 : g 0 = 0 := by
      have h := congrArg (fun z => ⟪q, z⟫) hg
      simp only [inner_add_right, inner_smul_right, hqr, hqn, mul_zero, add_zero,
        inner_zero_right] at h
      exact (mul_eq_zero.1 h).resolve_right (inner_self_ne_zero.2 hq0)
    rw [h0, zero_smul, zero_add] at hg
    have h2 : g 2 = 0 := by
      by_contra h2
      refine hne (-(g 2)⁻¹ * g 1) ?_
      rw [mul_smul, eq_neg_of_add_eq_zero_left hg, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ h2]
    rw [h2, zero_smul, add_zero] at hg
    intro k
    fin_cases k
    exacts [h0, (smul_eq_zero.1 hg).resolve_right hr0, h2]
  have h3 : Submodule.span ℝ (range ![q, r, n]) ≤ P := Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    fin_cases k
    exacts [hq, hr, hn])
  have := Submodule.finrank_mono h3
  rw [finrank_span_eq_card hli, Fintype.card_fin] at this
  omega

/-- **Every linked ball with a framed link has a framed cylinder.** -/
theorem exists_framed_isCylinder {X : BallLink} {N : Set (TangentBundle (𝓡∂ 4) X.space)}
    (hN : X.IsFraming N) :
    ∃ c : BallCobordism X X true, c.inner = N ∧ c.outer = N ∧ IsCylinder c := by
  obtain ⟨φ, L, f, hφ, -, hf, hfc⟩ := exists_isStandard_cylinder X
  obtain ⟨κ, hκ⟩ := exists_isCoordinate_of_parametrization hφ
  have hmem := mem_surface_iff_of_isCobordismInCoordinates hfc
  obtain ⟨K, hK, hKN⟩ := hN.1
  -- the ball shrunk by a factor
  let σ : ℝ → X.space → X.space := fun ρ x => φ (ρ • κ x)
  have hball : ∀ (x : X.space) {ρ : ℝ}, ρ ∈ Icc (0 : ℝ) 1 → ρ • κ x ∈ closedBall (0 : E4) 1 :=
    fun x ρ hρ => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.1]
      exact mul_le_one₀ hρ.2 (norm_nonneg _) (hκ.norm_le x)
  have hσ : ∀ {ρ : ℝ}, ρ ∈ Icc (0 : ℝ) 1 → ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (σ ρ) := fun {ρ} hρ =>
    hκ.contMDiffOn.comp_contMDiff ((contDiff_const_smul ρ).contMDiff.comp hκ.contMDiff)
      fun x => hball x hρ
  have hκσ : ∀ (x : X.space) {ρ : ℝ}, ρ ∈ Icc (0 : ℝ) 1 → κ (σ ρ x) = ρ • κ x :=
    fun x ρ hρ => hκ.right_inv _ (hball x hρ)
  have hI : ∀ {ρ : ℝ}, ρ ∈ Icc (1 / 2 : ℝ) 1 → ρ ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨by linarith [h.1], h.2⟩
  have hl1 : ∀ x ∈ X.link.carrier, ‖κ x‖ = 1 := fun x hx =>
    (hκ.norm_eq_one_iff x).2 (X.link_subset_boundary' hx)
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hκφ : ∀ p : sphere (0 : E4) 1, κ (φ (((1 + 1) / 2 : ℝ) • (p : E4))) = p := fun p => by
    rw [show ((1 + 1) / 2 : ℝ) = 1 by norm_num, one_smul]
    exact hκ.right_inv _ (sphere_subset_closedBall p.2)
  have hsurf : ∀ z ∈ f.surface.carrier, ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, ∃ x ∈ X.link.carrier,
      σ ρ x = z := fun z hz => by
    obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hfc.1.2.2.2.1.ge (f.surface_subset' hz)
    exact ⟨(1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, _, (hmem p ht).1 hz,
      congrArg (fun x => φ (((1 + t) / 2) • x)) (hκφ p)⟩
  have hsurf' : ∀ x ∈ X.link.carrier, ∀ {ρ : ℝ}, ρ ∈ Icc (1 / 2 : ℝ) 1 →
      σ ρ x ∈ f.surface.carrier := fun x hx ρ hρ => by
    have h : φ (((1 + (2 * ρ - 1)) / 2) • κ x) ∈ f.surface.carrier :=
      (hmem ⟨κ x, mem_sphere_zero_iff_norm.2 (hl1 x hx)⟩ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩).2
        (by
          show φ (((1 + 1) / 2 : ℝ) • κ x) ∈ _
          rwa [show ((1 + 1) / 2 : ℝ) = 1 by norm_num, one_smul, hκ.left_inv])
    rwa [show (1 + (2 * ρ - 1)) / 2 = ρ by ring] at h
  -- the framing of the link, carried along
  let F : Set (TangentBundle (𝓡∂ 4) X.space) :=
    {p | ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, p ∈ tangentMap (𝓡∂ 4) (𝓡∂ 4) (σ ρ) '' N}
  obtain ⟨S, hS1, -, hS2, hS3⟩ := FurtherTheorems.LinksInSpheres.exists_surface_of_forall_along
    (F := f.surface) (N := F)
    (by
      rintro _ ⟨ρ, hρ, v, hv, rfl⟩ _ ⟨ρ', hρ', v', hv', rfl⟩ e
      have e1 := congrArg κ (show σ ρ v.proj = σ ρ' v'.proj from e)
      rw [hκσ _ (hI hρ), hκσ _ (hI hρ')] at e1
      have h1 := hl1 _ (hN.bijOn.mapsTo hv)
      have h1' := hl1 _ (hN.bijOn.mapsTo hv')
      have e2 := congrArg norm e1
      rw [norm_smul, norm_smul, h1, h1', mul_one, mul_one, Real.norm_of_nonneg (hI hρ).1,
        Real.norm_of_nonneg (hI hρ').1] at e2
      subst e2
      rw [hN.bijOn.injOn hv hv' (hκ.injective (smul_right_injective E4
        (by linarith [hρ.1] : ρ ≠ 0) e1))])
    (by
      rintro _ ⟨ρ, hρ, v, hv, rfl⟩
      have hρ0 : ρ ≠ 0 := by linarith [hρ.1]
      have hx := hN.bijOn.mapsTo hv
      obtain ⟨P, u, w, hP, huw, hPuw, hPγ⟩ := exists_plane hκ (hsurf' _ hx hρ)
      refine ⟨u, w, huw, fun a b hab => ?_⟩
      obtain ⟨n, L', ν, -, -, hproj, hoff, htan, hfr⟩ := K.exists_parametrization'
      obtain ⟨i, t, hit⟩ := hfr.le (hKN.ge hv)
      have hLx : L' i t = v.proj := by rw [hit, hproj]
      have hLl : ∀ s, L' i s ∈ X.link.carrier := fun s =>
        hK.le ⟨_, htan.ge ⟨i, s, 1, one_pos, rfl⟩, rfl⟩
      have hκd := (hκ.contMDiff (L' i t)).mdifferentiableAt (by simp)
      have hLd := (L'.contMDiff i t).mdifferentiableAt (by simp)
      have hc : ContDiff ℝ ∞ (κ ∘ L' i) := (hκ.contMDiff.comp (L'.contMDiff i)).contDiff
      have hcd := (hc.differentiable (by simp) t).hasDerivAt
      have hr : deriv (κ ∘ L' i) t =
          mfderiv (𝓡∂ 4) (𝓡 4) κ (L' i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (L' i) t (1 : ℝ)) := by
        rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
        exact DFunLike.congr_fun (mfderiv_comp t hκd hLd) (1 : ℝ)
      have hq0 : κ v.proj ≠ 0 := fun h0 => by
        have := hl1 _ hx
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      have hr0 : deriv (κ ∘ L' i) t ≠ 0 := fun h0 => L'.mfderiv_ne_zero i t
        (ContinuousLinearMap.ext_ring ((hκ.bijective_mfderiv _).1
          ((hr.symm.trans h0).trans (map_zero _).symm)))
      have hqr : ⟪κ v.proj, deriv (κ ∘ L' i) t⟫ = 0 := by
        have h1 := hcd.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
          (.of_forall fun s => (congrArg (· ^ 2) (hl1 _ (hLl s))).trans (one_pow 2)))
        rw [← hLx]
        exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
      have hσd : (mfderiv (𝓡∂ 4) (𝓡 4) κ (σ ρ v.proj)
          (mfderiv (𝓡∂ 4) (𝓡∂ 4) (σ ρ) v.proj v.2) : E4) =
            ρ • (mfderiv (𝓡∂ 4) (𝓡 4) κ v.proj v.2 : E4) := by
        have e : κ ∘ σ ρ = ρ • κ := funext fun x => hκσ x (hI hρ)
        have h1 := mfderiv_comp v.proj ((hκ.contMDiff (σ ρ v.proj)).mdifferentiableAt (by simp))
          ((hσ (hI hρ) v.proj).mdifferentiableAt (by simp))
        rw [e, (((hκ.contMDiff v.proj).mdifferentiableAt
          (by simp)).hasMFDerivAt.const_smul ρ).mfderiv] at h1
        exact (DFunLike.congr_fun h1 v.2).symm
      obtain ⟨a', ha'⟩ := exists_eq_smul_of_mem_plane hP
        (hPγ (fun s => s • κ v.proj) (κ v.proj) (Icc (1 / 2) 1) ρ
          (uniqueDiffOn_Icc (by norm_num) ρ hρ) hρ
          (by simpa using (hasDerivWithinAt_id ρ (Icc (1 / 2) 1)).smul_const (κ v.proj))
          (fun s hs => ⟨_, hsurf' _ hx hs, hκσ _ (hI hs)⟩) (hκσ _ (hI hρ)).symm)
        ((P.smul_mem_iff hρ0).1 (hPγ (fun s => ρ • κ (L' i s)) (ρ • deriv (κ ∘ L' i) t) univ t
          uniqueDiffWithinAt_univ (mem_univ _) (hcd.const_smul ρ).hasDerivWithinAt
          (fun s _ => ⟨_, hsurf' _ (hLl s) hρ, hκσ _ (hI hρ)⟩) (by rw [hκσ _ (hI hρ), hLx])))
        ((P.smul_mem_iff hρ0).1 (hσd ▸ (show (mfderiv (𝓡∂ 4) (𝓡 4) κ (σ ρ v.proj)
          (tangentMap (𝓡∂ 4) (𝓡∂ 4) (σ ρ) v).2 : E4) ∈ P from hab ▸ hPuw a b)))
        hq0 hr0 hqr (inner_tangentMap_eq_zero hκ (hN.2 v hv))
      refine hoff i t a' (hit.symm.trans (hκ.injective_tangentMap
        (Bundle.TotalSpace.ext (congrArg κ hLx.symm) (heq_of_eq ?_))))
      refine ha'.trans ?_
      rw [hr]
      exact (map_smul _ _ _).symm)
    (fun {T} _ _ _ ι hι hιS s₀ => by
      have hdata : ∀ s, ‖κ (ι s)‖ ∈ Icc (1 / 2 : ℝ) 1 ∧
          φ (‖κ (ι s)‖⁻¹ • κ (ι s)) ∈ X.link.carrier := fun s => by
        obtain ⟨ρ, hρ, x, hx, e⟩ := hsurf _ (hιS s)
        have hn : ‖κ (ι s)‖ = ρ := by
          rw [← e, hκσ _ (hI hρ), norm_smul, hl1 x hx, mul_one, Real.norm_of_nonneg (hI hρ).1]
        refine ⟨hn ▸ hρ, ?_⟩
        rwa [hn, ← e, hκσ _ (hI hρ), inv_smul_smul₀ (by linarith [hρ.1] : ρ ≠ 0), hκ.left_inv]
      have h0 : ∀ s, κ (ι s) ≠ 0 := fun s h => by
        have := (hdata s).1.1
        rw [h, norm_zero] at this
        norm_num at this
      have hκι : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ fun s => κ (ι s) := hκ.contMDiff.comp hι
      have hnorm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun s => ‖κ (ι s)‖ := fun s =>
        (contDiffAt_norm ℝ (h0 s)).contMDiffAt.comp s (hκι s)
      have hunit : ∀ s, ‖κ (ι s)‖⁻¹ • κ (ι s) ∈ closedBall (0 : E4) 1 := fun s =>
        mem_closedBall_zero_iff.2 (norm_smul_inv_norm (𝕜 := ℝ) (h0 s)).le
      have hg : ∀ x : E4, x ≠ 0 → ContDiffAt ℝ ∞ (fun x : E4 => ‖x‖⁻¹ • x) x := fun x hx =>
        ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id
      have hy : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ fun s => φ (‖κ (ι s)‖⁻¹ • κ (ι s)) :=
        hκ.contMDiffOn.comp_contMDiff (fun s => ContMDiffAt.comp (g := fun x : E4 => ‖x‖⁻¹ • x)
          (f := fun s => κ (ι s)) s (hg _ (h0 s)).contMDiffAt (hκι s)) hunit
      obtain ⟨Ψ, hΨ, hev⟩ := FurtherTheorems.LinksInSpheres.exists_framing_along (q₀ := s₀) K
        (.of_forall fun s => ⟨hy s, hK.ge (hdata s).2⟩)
      have hβ : ContMDiff ((𝓡∂ 2).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
          fun q : T × X.space => φ (‖κ (ι q.1)‖ • κ q.2) :=
        hκ.contMDiffOn.comp_contMDiff ((hnorm.comp contMDiff_fst).smul
          (hκ.contMDiff.comp contMDiff_snd)) fun q => hball q.2 ⟨norm_nonneg _, hκ.norm_le _⟩
      refine ⟨_, FurtherTheorems.LinksInSpheres.contMDiffAt_tangentMap_prod hβ contMDiffAt_id hΨ, ?_⟩
      filter_upwards [hev] with s hs
      refine ⟨⟨‖κ (ι s)‖, (hdata s).1, Ψ s, hKN.le hs.1, ?_⟩, ?_⟩
      · have h1 := ((hβ (s, (Ψ s).proj)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (Ψ s).proj
          ((hasMFDerivAt_const s (Ψ s).proj).prodMk (hasMFDerivAt_id (Ψ s).proj))
        exact congrArg (Bundle.TotalSpace.mk _) (DFunLike.congr_fun h1.mfderiv (Ψ s).2)
      · show φ (‖κ (ι s)‖ • κ (Ψ s).proj) = ι s
        rw [hs.2, hκ.right_inv _ (hunit s), smul_inv_smul₀ (norm_ne_zero_iff.2 (h0 s)),
          hκ.left_inv])
  have hσN : ∀ {ρ : ℝ}, ρ ∈ Icc (1 / 2 : ℝ) 1 → ∀ v ∈ N, tangentMap (𝓡∂ 4) (𝓡∂ 4) (σ ρ) v ∈ F :=
    fun hρ v hv => ⟨_, hρ, mem_image_of_mem _ hv⟩
  have hsub : tangentMap (𝓡∂ 4) (𝓡∂ 4) f.embedding '' N ∪ N ⊆ F := by
    rintro _ (⟨v, hv, rfl⟩ | hv)
    · have e : f.embedding = σ (1 / 2) := funext fun x => by
        rw [← hκ.left_inv x, hf _ (mem_closedBall_zero_iff.2 (hκ.norm_le x)), hκ.left_inv]
      exact e ▸ hσN ⟨le_rfl, by norm_num⟩ v hv
    · have e : σ 1 = id := funext fun x => by
        show φ ((1 : ℝ) • κ x) = x
        rw [one_smul, hκ.left_inv]
      have h1 := hσN (ρ := 1) ⟨by norm_num, le_rfl⟩ _ hv
      rwa [e, tangentMap_id] at h1
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hfc.1
  refine ⟨{ f with
      inner := N
      outer := N
      framing := F
      isFraming' := ⟨hN, hN, ⟨S, hS1, hS2, hS3⟩, hsub⟩ }, rfl, rfl,
    fun q => φ (((1 + q.2) / 2) • (q.1 : E4)), h1, h2, h3, h4, h5, fun p => ?_,
    fun p t => hmem p, fun v hv t ht => ?_⟩
  · simpa using (hf p (sphere_subset_closedBall p.2)).symm
  · have e : (fun p : sphere (0 : E4) 1 => φ (((1 + t) / 2) • (p : E4))) =
        σ ((1 + t) / 2) ∘ fun p : sphere (0 : E4) 1 => φ (((1 + 1) / 2 : ℝ) • (p : E4)) :=
      funext fun p => congrArg (fun x => φ (((1 + t) / 2) • x)) (hκφ p).symm
    have hd : ContMDiff (𝓡 3) (𝓡∂ 4) ∞
        fun p : sphere (0 : E4) 1 => φ (((1 + 1) / 2 : ℝ) • (p : E4)) :=
      h1.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun p => ⟨mem_univ _, hone⟩
    have ht' : (1 + t) / 2 ∈ Icc (1 / 2 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    show tangentMap (𝓡 3) (𝓡∂ 4) (fun p : sphere (0 : E4) 1 => φ (((1 + t) / 2) • (p : E4))) v ∈ F
    rw [e, tangentMap_comp ((hσ (hI ht')).mdifferentiable (by simp))
      (hd.mdifferentiable (by simp))]
    exact hσN ht' _ hv

end FurtherNotions.LinkedBalls

end
