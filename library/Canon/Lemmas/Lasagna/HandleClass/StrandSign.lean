/-
The orientation of a surface of parallel cores along the rays of a strand, read on the sphere.
-/
import Canon.Lemmas.Lasagna.Decomposition.SurfaceFrames
import Canon.Lemmas.Lasagna.HandleClass.CollarCoord
import Canon.Lemmas.Lasagna.HandleClass.HandleMap
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall

/-!
# The sign of a strand

The surface of a filling with one shrunk 0-handle as ball contains the rays through the points of
the strands of the cable.  At the small sphere the rule for crossings says how these are oriented;
the same orientation then holds along the whole ray, so the reading of the handle reverses
orientation on the rays of the strands directed like the component and preserves it on the others.

## Main results

* `Lasagna.Surface.exists_basis_of_mem_frames`: frames are images of positive bases.
* `Lasagna.IsHandleMaps.preservesAt_handleReading_ray`: the sign along the rays.
-/

open Set Metric Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

/-- A frame of a surface over the image of a point under a parametrisation is the image of a
positive basis at this point. -/
theorem Surface.exists_basis_of_mem_frames {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] (T : Surface I W)
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {oS : Manifold.Orientation (𝓡∂ 2) S} {j : S → W}
    (hfr : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      ((⟨j s, mfderiv (𝓡∂ 2) I j s (b 0)⟩ : TangentBundle I W),
        (⟨j s, mfderiv (𝓡∂ 2) I j s (b 1)⟩ : TangentBundle I W)) ∈ T.frames)
    (s : S) {v : TangentBundle I W × TangentBundle I W} (hv : v ∈ T.frames)
    (hvs : v.1.proj = j s) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
      (mfderiv (𝓡∂ 2) I j s (b 0) : E) = v.1.2 ∧ (mfderiv (𝓡∂ 2) I j s (b 1) : E) = v.2.2 := by
  obtain ⟨S₀, _, _, _, _, _, o₀, i₀, ν, -, hinj₀, -, -, -, -, -, -, hframes, -⟩ :=
    T.exists_parametrization'
  let b₁ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let ba : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
    (b₁ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)).adjustToOrientation
      (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s))
  have hba := hfr s ba (Basis.orientation_adjustToOrientation _ _)
  rw [hframes] at hv hba
  obtain ⟨s₁, ba', hba', hea⟩ := hba
  obtain ⟨s₂, bv, hbv, rfl⟩ := hv
  have hs₁ : j s = i₀ s₁ :=
    congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) hea
  obtain rfl : s₁ = s₂ := hinj₀ (hs₁.symm.trans hvs.symm)
  have hja : ∀ k, (mfderiv (𝓡∂ 2) I j s (ba k) : E) = mfderiv (𝓡∂ 2) I i₀ s₁ (ba' k) :=
    Fin.forall_fin_two.2
      ⟨congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.1.2 : E)) hea,
        congrArg (fun p : TangentBundle I W × TangentBundle I W => (p.2.2 : E)) hea⟩
  let bd : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) := bv.map (ba'.equiv ba (Equiv.refl _))
  have hlin : (mfderiv (𝓡∂ 2) I j s).toLinearMap.comp
      (ba'.equiv ba (Equiv.refl _)).toLinearMap = (mfderiv (𝓡∂ 2) I i₀ s₁).toLinearMap :=
    ba'.ext fun k => ((congrArg _ (ba'.equiv_apply k ba (Equiv.refl _))).trans (hja k) : _)
  refine ⟨bd, ?_,
    (congrArg _ (Basis.map_apply bv _ 0)).trans (LinearMap.congr_fun hlin (bv 0)),
    (congrArg _ (Basis.map_apply bv _ 1)).trans (LinearMap.congr_fun hlin (bv 1))⟩
  rw [show bd.orientation = _root_.Orientation.map (Fin 2)
    (ba'.equiv ba (Equiv.refl _)) bv.orientation from Basis.orientation_map _ _, hbv, ← hba',
    Manifold.orientation_map_eq_of_basis _ ba' ba fun k => ba'.equiv_apply k ba (Equiv.refl _)]
  exact Basis.orientation_adjustToOrientation _ _

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {T : Knot.Tube L}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The rays through the points of the strands of a cable between the radii `r` and `1`. -/
def strandRays (T : Knot.Tube L) (g : EuclideanSpace ℝ (Fin 4) → W)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ) : Set W :=
  {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc r 1,
    x = g (ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))}

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S → W} {r : ℝ} {D : Set W}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The coordinate along a strand.**  A parametrised surface, made of the rays of a cable and of
points of the handles, has near a point of a ray the coordinate `ρ + t i`. -/
theorem IsHandleMaps.exists_strandCoord (h : IsHandleMaps o T g η) (hr : 0 ≤ r)
    (hD : ∀ x ∈ D, ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = x)
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ j) (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 4) j s))
    (hrange : range j = strandRays T g k r ∪ D) (a : Strand k) {w₀ : ℂ}
    (hw : w₀.re ∈ Ioo (0 : ℝ) 1) {s : S}
    (hs : j s = g (w₀.re • (T a.1 (w₀.im, a.point) : EuclideanSpace ℝ (Fin 4)))) :
    ∃ ψ : W → ℂ, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ ψ (j s) ∧ ψ (j s) = w₀ ∧
      Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s) ∧
      (∀ᶠ s' in 𝓝 s, (ψ (j s')).re ∈ Ioo (0 : ℝ) 1 ∧ j s' =
        g ((ψ (j s')).re • (T a.1 ((ψ (j s')).im, a.point) : EuclideanSpace ℝ (Fin 4)))) ∧
      (∀ᶠ w in 𝓝 w₀,
        ψ (g (w.re • (T a.1 (w.im, a.point) : EuclideanSpace ℝ (Fin 4)))) = w) ∧
      ∀ᶠ q in 𝓝 (w₀.re • (T a.1 (w₀.im, a.point) : EuclideanSpace ℝ (Fin 4))),
        q ∈ closedBall 0 1 → (ψ (g q)).re = ‖q‖ := by
  classical
  obtain ⟨Λ, hΛ, hΦ, hleft, hright⟩ := h.exists_collarCoord a.1 hw a.point
  set v₀ := collarPoint w₀ a.point with hv₀
  set x₀ := g (w₀.re • (T a.1 (w₀.im, a.point) : EuclideanSpace ℝ (Fin 4))) with hx₀
  have hΛx : Λ x₀ = v₀ := by
    have := hleft.self_of_nhds
    rwa [cone_collarPoint] at this
  have hv₀0 : v₀ 0 = w₀.re := by simp [v₀, collarPoint]
  have hN : ∀ᶠ x in 𝓝 x₀, g (T.cone a.1 (Λ x)) = x ∧ (Λ x) 0 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ b : Strand k, b.point ≠ a.point → discCoord (Λ x) ≠ b.point := by
    refine hright.and (Eventually.and ?_ (eventually_all.2 fun b => ?_))
    · exact ((PiLp.continuous_apply 2 _ (0 : Fin 4)).continuousAt.comp hΛ.continuousAt)
        |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa [hΛx, hv₀0] using hw))
    · rcases eq_or_ne b.point a.point with e | e
      · exact Eventually.of_forall fun _ h' => absurd e h'
      · refine ((continuous_discCoord.continuousAt.comp hΛ.continuousAt).eventually_ne ?_).mono
          fun _ h' _ => h'
        rw [comp_apply, hΛx, hv₀, discCoord_collarPoint]
        exact e.symm
  have hnorm : ∀ x, (Λ x) 0 ∈ Ioo (0 : ℝ) 1 → ‖T.cone a.1 (Λ x)‖ = (Λ x) 0 := fun x hx => by
    rw [Knot.Tube.cone, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hx.1.le]
  have hdisc : ∀ x ∈ range j, g (T.cone a.1 (Λ x)) = x → (Λ x) 0 ∈ Ioo (0 : ℝ) 1 →
      (∀ b : Strand k, b.point ≠ a.point → discCoord (Λ x) ≠ b.point) →
      discCoord (Λ x) = a.point := by
    intro x hx hgx hIoo hne
    rw [hrange] at hx
    have hcm : T.cone a.1 (Λ x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      mem_closedBall_zero_iff.2 ((hnorm x hIoo).trans_le hIoo.2.le)
    rcases hx with ⟨b, t, ρ, hρ, hb⟩ | hx
    · have e := h.injOn_ball hcm (mem_closedBall_zero_iff.2
        (IsHandleMaps.norm_smul_le_one ⟨hr.trans hρ.1, hρ.2⟩ (T b.1 (t, b.point))))
        (hgx.trans hb)
      have hρ' : (Λ x) 0 = ρ := by
        rw [← hnorm x hIoo, e, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg (hr.trans hρ.1)]
      rw [cone_eq_smul_planeCoord, planeCoord_apply, ← hρ'] at e
      by_contra hc
      have hT := Subtype.ext (smul_right_injective _ hIoo.1.ne' e)
      exact hne b (fun eb => hc ((T.injective hT).2.1.trans eb)) (T.injective hT).2.1
    · obtain ⟨i, q, hq, hqx⟩ := hD x hx
      have := (h.ball_eq_handle_iff (mem_closedBall_zero_iff.1 hcm) hq).1 (hgx.trans hqx.symm)
      have h1 := congrArg norm this.2
      rw [hnorm x hIoo, norm_eq_of_mem_sphere] at h1
      exact absurd h1 hIoo.2.ne
  let ψ : W → ℂ := fun x => planeCoord (Λ x)
  have hψ : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ ψ x₀ :=
    planeCoord.contMDiff.contMDiffAt.comp x₀ hΛ
  have hψx : ψ x₀ = w₀ := by
    show planeCoord (Λ x₀) = w₀
    rw [hΛx, hv₀, planeCoord_collarPoint]
  have hev : ∀ᶠ s' in 𝓝 s, (ψ (j s')).re ∈ Ioo (0 : ℝ) 1 ∧ j s' =
      g ((ψ (j s')).re • (T a.1 ((ψ (j s')).im, a.point) : EuclideanSpace ℝ (Fin 4))) := by
    have hN' : ∀ᶠ x in 𝓝 (j s), g (T.cone a.1 (Λ x)) = x ∧ (Λ x) 0 ∈ Ioo (0 : ℝ) 1 ∧
        ∀ b : Strand k, b.point ≠ a.point → discCoord (Λ x) ≠ b.point := hs ▸ hN
    filter_upwards [(hj s).continuousAt.eventually hN'] with s' hs'
    obtain ⟨hgx, hIoo, hne⟩ := hs'
    refine ⟨by simpa [ψ, planeCoord_apply] using hIoo, ?_⟩
    conv_lhs => rw [← hgx, cone_eq_smul_planeCoord, hdisc _ ⟨s', rfl⟩ hgx hIoo hne]
  refine ⟨ψ, hs ▸ hψ, hs ▸ hψx, ?_, hev, ?_, ?_⟩
  · have hψj : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s :=
      ((hs ▸ hψ : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ ψ (j s)).mdifferentiableAt (by simp)).comp s
        ((hj s).mdifferentiableAt (by simp))
    let σ : ℂ → W := (g ∘ T.cone a.1) ∘ fun w => collarPoint w a.point
    have hσ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) σ ((ψ ∘ j) s) := by
      have e : (ψ ∘ j) s = w₀ := by rw [comp_apply, hs, hψx]
      rw [e]
      exact hΦ.comp w₀ ((contDiff_collarPoint a.point).differentiable (by simp)
        w₀).mdifferentiableAt
    have heq : j =ᶠ[𝓝 s] σ ∘ (ψ ∘ j) := hev.mono fun s' hs' => by
      show j s' = g (T.cone a.1 (collarPoint (ψ (j s')) a.point))
      rw [cone_collarPoint]
      exact hs'.2
    have hc : mfderiv (𝓡∂ 2) (𝓡∂ 4) j s = (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) σ ((ψ ∘ j) s)).comp
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s) :=
      heq.mfderiv_eq.trans (mfderiv_comp s hσ hψj)
    have hi : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s) := by
      refine Function.Injective.of_comp (f := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) σ ((ψ ∘ j) s)) ?_
      have := hd s
      rw [hc] at this
      exact this
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s).toLinearMap)
      ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).trans
        Complex.finrank_real_complex.symm)).1 hi⟩
  · filter_upwards [(contDiff_collarPoint a.point).continuous.continuousAt.eventually hleft]
      with w hw'
    show planeCoord (Λ _) = w
    rw [← cone_collarPoint, hw', planeCoord_collarPoint]
  · refine eventually_nhdsWithin_iff.1 ?_
    have hqm : w₀.re • (T a.1 (w₀.im, a.point) : EuclideanSpace ℝ (Fin 4)) ∈ closedBall 0 1 :=
      mem_closedBall_zero_iff.2 (IsHandleMaps.norm_smul_le_one ⟨hw.1.le, hw.2.le⟩ _)
    filter_upwards [(h.continuousOn_ball _ hqm).eventually hN, self_mem_nhdsWithin]
      with q hq hqb
    obtain ⟨hgx, hIoo, -⟩ := hq
    have e := h.injOn_ball (mem_closedBall_zero_iff.2 ((hnorm _ hIoo).trans_le hIoo.2.le)) hqb hgx
    show (planeCoord (Λ (g q))).re = ‖q‖
    rw [planeCoord_apply, ← congrArg norm e, hnorm _ hIoo]

variable {oS : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S2}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Read by a handle, a surface near a ray of its strand is the collapse of the profile. -/
theorem IsHandleMaps.handleReading_eventuallyEq (h : IsHandleMaps o T g η) (a : Strand k) {c : ℝ}
    (hc : 0 ≤ c) {ψ : W → ℂ} {s : S}
    (hev : ∀ᶠ s' in 𝓝 s, (ψ (j s')).re ∈ Ioo (0 : ℝ) 1 ∧ j s' =
      g ((ψ (j s')).re • (T a.1 ((ψ (j s')).im, a.point) : EuclideanSpace ℝ (Fin 4)))) :
    handleReading T g η a.1 c ∘ j =ᶠ[𝓝 s]
      (planeCollapse ∘ shellPlaneMap a.point c) ∘ (ψ ∘ j) := by
  filter_upwards [hev] with s' hs'
  show handleReading T g η a.1 c (j s') = planeCollapse (shellPlaneMap a.point c (ψ (j s')))
  conv_lhs => rw [hs'.2]
  rw [h.handleReading_cone a.1 hc ⟨hs'.1.1.le, hs'.1.2.le⟩ (Strand.norm_point_lt a).le]
  rfl

/-- At a point of a ray the reading preserves or reverses orientation as the coordinate `ρ + t i`
reverses or preserves it. -/
theorem IsHandleMaps.preservesAt_handleReading_of_coord (h : IsHandleMaps o T g η) (a : Strand k)
    (ho' : ∀ u : ℂ, u ≠ 0 → ‖u‖ < 2 → planeOrientation.PreservesAt o' planeCollapse u)
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ j) {c : ℝ} (hc : 0 ≤ c) {ψ : W → ℂ} {s : S}
    (hψ : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ ψ (j s))
    (hev : ∀ᶠ s' in 𝓝 s, (ψ (j s')).re ∈ Ioo (0 : ℝ) 1 ∧ j s' =
      g ((ψ (j s')).re • (T a.1 ((ψ (j s')).im, a.point) : EuclideanSpace ℝ (Fin 4))))
    (h2 : shellRadius a.point c (ψ (j s)).re < 2) :
    ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (handleReading T g η a.1 c ∘ j) s ∧
      (oS.PreservesAt planeOrientation (ψ ∘ j) s →
        oS.PreservesAt (-o') (handleReading T g η a.1 c ∘ j) s) ∧
      (oS.PreservesAt (-planeOrientation) (ψ ∘ j) s →
        oS.PreservesAt o' (handleReading T g η a.1 c ∘ j) s) := by
  have heq := h.handleReading_eventuallyEq (η := η) a hc hev
  have hre : (ψ (j s)).re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hev.self_of_nhds.1
  have hn := norm_shellPlaneMap (p := a.point) hc hre
  have hne : shellPlaneMap a.point c (ψ (j s)) ≠ 0 :=
    norm_ne_zero_iff.1 (hn ▸ (shellRadius_pos hc hre).ne')
  have hC : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (planeCollapse ∘ shellPlaneMap a.point c) ((ψ ∘ j) s) :=
    (contMDiffAt_planeCollapse hne (hn ▸ h2)).comp ((ψ ∘ j) s)
      (contDiff_shellPlaneMap a.point c).contMDiff.contMDiffAt
  have hψj : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (ψ ∘ j) s := hψ.comp s (hj s)
  have hP : planeOrientation.PreservesAt (-o') (planeCollapse ∘ shellPlaneMap a.point c)
      ((ψ ∘ j) s) :=
    preservesAt_neg_planeCollapse_shellPlaneMap ho' hc (Strand.norm_point_lt a) hre h2
  refine ⟨(hC.comp s hψj).congr_of_eventuallyEq heq, fun hp => ?_, fun hp => ?_⟩
  · exact (hP.comp hp (hC.mdifferentiableAt (by simp))
      (hψj.mdifferentiableAt (by simp))).congr_of_eventuallyEq heq.symm
  · have hP' := hP.neg
    rw [Manifold.Orientation.neg_neg] at hP'
    exact (hP'.comp hp (hC.mdifferentiableAt (by simp))
      (hψj.mdifferentiableAt (by simp))).congr_of_eventuallyEq heq.symm

open scoped Classical in
/-- The orientation of the sphere to which the reading carries the rays of a strand. -/
def Strand.readOrientation (a : Strand k) (o' : Manifold.Orientation (𝓡 2) S2) :
    Manifold.Orientation (𝓡 2) S2 :=
  if a.direction = 1 then -o' else o'

variable [T2Space W]

/-- At the small sphere the coordinate of a ray preserves or reverses orientation as the strand
is directed like or against its component. -/
theorem IsHandleMaps.preservesAt_handleReading_start (h : IsHandleMaps o T g η)
    (ho' : ∀ u : ℂ, u ≠ 0 → ‖u‖ < 2 → planeOrientation.PreservesAt o' planeCollapse u)
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (hball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p))
    (hD : ∀ x ∈ D, ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = x)
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ j)
    (hfr : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      ((⟨j s, mfderiv (𝓡∂ 2) (𝓡∂ 4) j s (b 0)⟩ : TangentBundle (𝓡∂ 4) W),
        (⟨j s, mfderiv (𝓡∂ 2) (𝓡∂ 4) j s (b 1)⟩ : TangentBundle (𝓡∂ 4) W)) ∈ F.surface.frames)
    (hrange : range j = strandRays T g k r ∪ D) (a : Strand k) {s : S}
    (hs : j s = g (r • (T a.1 (0, a.point) : EuclideanSpace ℝ (Fin 4)))) :
    oS.PreservesAt (a.readOrientation o') (handleReading T g η a.1 0 ∘ j) s := by
  set y₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := T a.1 (0, a.point) with hy₀
  have hw : ((r : ℂ)).re ∈ Ioo (0 : ℝ) 1 := by simpa using hr
  obtain ⟨ψ, hψ, hψs, hbij, hev, hleft, hrad⟩ := h.exists_strandCoord hr.1.le hD hj
    (F.surface.injective_mfderiv_of_frames hfr) hrange a hw (s := s) (by simpa using hs)
  simp only [Complex.ofReal_re, Complex.ofReal_im] at hrad
  obtain ⟨U, hUo, hUb, hUs, -, -, -⟩ := (F.ball 0).exists_open'
  have hy₀b : (y₀ : EuclideanSpace ℝ (Fin 4)) ∈ closedBall 0 1 := sphere_subset_closedBall y₀.2
  have hφy : (F.ball 0).toFun y₀ = j s := (hball _ hy₀b).trans hs.symm
  have hψ' : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) ψ ((F.ball 0).toFun y₀) := by
    rw [hφy]; exact hψ.mdifferentiableAt (by simp)
  have hφd : MDifferentiableAt (𝓡 4) (𝓡∂ 4) (F.ball 0).toFun y₀ :=
    (hUs.contMDiffAt (hUo.mem_nhds (hUb hy₀b))).mdifferentiableAt (by simp)
  -- the tangent vector of the strand
  let σ : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := strandCurve T a
  have hσ0 : σ 0 = y₀ := by
    show T a.1 (a.direction * 0, a.point) = y₀
    rw [mul_zero]
  set v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨σ 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) σ 0 (1 : ℝ)⟩
  obtain ⟨av, hav, hmem⟩ := (F.crosses' 0).2.1 v ⟨a, 0, 1, one_pos, rfl⟩
  obtain ⟨b, hb, hb0, hb1⟩ := F.surface.exists_basis_of_mem_frames hfr s hmem
    (show (F.ball 0).toFun (σ 0) = j s by rw [hσ0, hφy])
  have hψj : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s :=
    (hψ.mdifferentiableAt (by simp)).comp s ((hj s).mdifferentiableAt (by simp))
  have hchain : ∀ u, (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s u : ℂ) =
      mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ) ψ (j s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) j s u) := fun u => by
    rw [mfderiv_comp s (hψ.mdifferentiableAt (by simp)) ((hj s).mdifferentiableAt (by simp))]
    rfl
  -- the radial component
  have h0 : ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s (b 0) : ℂ)).re =
      r * inner ℝ (y₀ : EuclideanSpace ℝ (Fin 4)) av := by
    have e1 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s (b 0) : ℂ) =
        fderiv ℝ (ψ ∘ (F.ball 0).toFun) y₀ av := by
      rw [hchain, hb0, ← mfderiv_eq_fderiv, mfderiv_comp (y₀ : EuclideanSpace ℝ (Fin 4)) hψ' hφd,
        hφy]
      show mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ) ψ (j s) (mfderiv (𝓡 4) (𝓡∂ 4) (F.ball 0).toFun (σ 0) av) = _
      rw [hσ0]
      rfl
    have hd : HasFDerivAt (ψ ∘ (F.ball 0).toFun) (fderiv ℝ (ψ ∘ (F.ball 0).toFun) y₀) y₀ :=
      ((hψ'.comp _ hφd).differentiableAt).hasFDerivAt
    have hre : HasFDerivWithinAt (fun q => ((ψ ∘ (F.ball 0).toFun) q).re)
        (Complex.reCLM.comp (fderiv ℝ (ψ ∘ (F.ball 0).toFun) y₀)) (closedBall 0 1)
        (y₀ : EuclideanSpace ℝ (Fin 4)) :=
      (Complex.reCLM.hasFDerivAt.comp _ hd).hasFDerivWithinAt
    have hnorm : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 4) => r * ‖q‖)
        (r • innerSL ℝ (y₀ : EuclideanSpace ℝ (Fin 4))) (closedBall 0 1)
        (y₀ : EuclideanSpace ℝ (Fin 4)) := by
      have hh := ((hasStrictFDerivAt_norm_sq (y₀ : EuclideanSpace ℝ (Fin 4))).hasFDerivAt.sqrt
        (by simp [norm_eq_of_mem_sphere])).const_mul r
      refine (hh.congr_of_eventuallyEq (Eventually.of_forall fun q => by
        simp [Real.sqrt_sq (norm_nonneg q)])).congr_fderiv ?_ |>.hasFDerivWithinAt
      ext u
      simp [norm_eq_of_mem_sphere]
    have hre' : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 4) => r * ‖q‖)
        (Complex.reCLM.comp (fderiv ℝ (ψ ∘ (F.ball 0).toFun) y₀)) (closedBall 0 1)
        (y₀ : EuclideanSpace ℝ (Fin 4)) := by
      have hev' : ∀ᶠ q in 𝓝[closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1]
          (y₀ : EuclideanSpace ℝ (Fin 4)), r * ‖q‖ = ((ψ ∘ (F.ball 0).toFun) q).re := by
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds
          ((continuous_const_smul r).continuousAt.eventually hrad), self_mem_nhdsWithin]
          with q hq hqb
        rw [comp_apply, hball q hqb, hq ?_, norm_smul, Real.norm_of_nonneg hr.1.le]
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
        nlinarith [mem_closedBall_zero_iff.1 hqb, norm_nonneg q, hr.1, hr.2]
      exact hre.congr_of_eventuallyEq hev' (hev'.self_of_nhdsWithin hy₀b)
    have hu := (uniqueDiffOn_convex (convex_closedBall _ _)
      (by simp [interior_closedBall]) _ hy₀b).eq hre' hnorm
    rw [e1]
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => A av) hu
  -- the component along the strand
  have h1 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s (b 1) : ℂ) =
      (a.direction : ℂ) * Complex.I := by
    have hσd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) σ 0 := by
      have := (T.contMDiff_self a.1).comp
        (g := T a.1) (contMDiff_iff_contDiff.2 ((contDiff_const.mul contDiff_id).prodMk
          (contDiff_const (c := a.point))) :
          ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ fun t : ℝ => (a.direction * t, a.point))
      exact (this 0).mdifferentiableAt (by simp)
    have hsph : MDifferentiableAt (𝓡 3) (𝓡∂ 4) (F.ball 0).sphereMap (σ 0) := by
      have hc : MDifferentiableAt (𝓡 3) (𝓡 4)
          (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4)))
          (σ 0) :=
        haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
        (contMDiff_coe_sphere (n := 3) (m := ∞) (σ 0)).mdifferentiableAt (by simp)
      rw [hσ0] at hc ⊢
      exact hφd.comp y₀ hc
    have hψσ : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℂ) ψ ((F.ball 0).sphereMap (σ 0)) := by
      rw [hσ0]; exact hψ'
    have e1 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s (b 1) : ℂ) =
        fderiv ℝ (ψ ∘ ((F.ball 0).sphereMap ∘ σ)) 0 1 := by
      rw [hchain, hb1, ← mfderiv_eq_fderiv, mfderiv_comp (0 : ℝ) hψσ (hsph.comp 0 hσd),
        mfderiv_comp (0 : ℝ) hsph hσd]
      show mfderiv (𝓡∂ 4) 𝓘(ℝ, ℂ) ψ (j s) (mfderiv (𝓡 3) (𝓡∂ 4) (F.ball 0).sphereMap (σ 0)
        ((1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) σ 0 (1 : ℝ))) = _
      rw [one_smul, show j s = (F.ball 0).sphereMap (σ 0) by rw [hσ0]; exact hφy.symm]
      rfl
    let line : ℝ → ℂ := fun t => (r : ℂ) + (a.direction * t : ℝ) * Complex.I
    have hline : HasDerivAt line ((a.direction : ℂ) * Complex.I) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_mul a.direction).ofReal_comp).mul_const
        Complex.I).const_add (r : ℂ)
      simpa [line] using this
    have heq : ψ ∘ ((F.ball 0).sphereMap ∘ σ) =ᶠ[𝓝 0] line := by
      have hline0 : line 0 = (r : ℂ) := by simp [line]
      have := hline.continuousAt.eventually (hline0.symm ▸ hleft)
      filter_upwards [this] with t ht
      show ψ ((F.ball 0).toFun (T a.1 (a.direction * t, a.point) : EuclideanSpace ℝ (Fin 4))) = _
      rw [hball _ (sphere_subset_closedBall (T a.1 _).2)]
      simpa [line] using ht
    rw [e1, heq.fderiv_eq, fderiv_apply_one_eq_deriv, hline.deriv]
  -- the orientation
  have hoS : oS.toFun s = (b.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation := by
    rw [Basis.orientation_reindex, hb, ← finCongr_symm (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)),
      ← _root_.Orientation.reindex_symm,
      Equiv.symm_apply_apply]
  have hoP : planeOrientation.toFun ((ψ ∘ j) s) = (Complex.basisOneI.reindex
      (finCongr Complex.finrank_real_complex.symm)).orientation := by
    rw [Basis.orientation_reindex]
    rfl
  set A : Fin 2 → ℂ := fun i => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (ψ ∘ j) s (b i)
  have hdet : Complex.basisOneI.det A =
      r * inner ℝ (y₀ : EuclideanSpace ℝ (Fin 4)) av * a.direction := by
    have key : ∀ B : Fin 2 → ℂ,
        Complex.basisOneI.det B = (B 0).re * (B 1).im - (B 1).re * (B 0).im := fun B => by
      rw [Basis.det_apply, Matrix.det_fin_two]
      simp [Basis.toMatrix_apply, Complex.coe_basisOneI_repr]
    rw [key, show A 1 = (a.direction : ℂ) * Complex.I from h1, ← h0]
    simp
    exact Or.inl rfl
  have hpos : 0 < r * inner ℝ (y₀ : EuclideanSpace ℝ (Fin 4)) av := by
    refine mul_pos hr.1 ?_
    rw [real_inner_comm, ← hσ0]
    exact hav
  have hrad' : shellRadius a.point 0 (ψ (j s)).re < 2 := by
    rw [hψs, Complex.ofReal_re, shellRadius]
    nlinarith [(Strand.norm_point_lt a), hr.1]
  obtain ⟨-, hplus, hminus⟩ := h.preservesAt_handleReading_of_coord (oS := oS) a ho' hj le_rfl
    hψ hev hrad'
  unfold Strand.readOrientation
  rcases a.direction_eq with hdir | hdir
  · rw [if_pos hdir]
    refine hplus (Manifold.Orientation.preservesAt_of_basis_det_pos
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) Complex.finrank_real_complex b
      Complex.basisOneI hoS hoP ?_)
    show 0 < Complex.basisOneI.det A
    rw [hdet, hdir, mul_one]
    exact hpos
  · rw [if_neg (by rw [hdir]; norm_num)]
    refine hminus (Manifold.Orientation.preservesAt_neg_of_basis_det_neg
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) Complex.finrank_real_complex b
      Complex.basisOneI hoS hoP ?_)
    show Complex.basisOneI.det A < 0
    rw [hdet, hdir, mul_neg_one, neg_neg_iff_pos]
    exact hpos

/-- **The sign along a ray.**  A reading whose profile stays inside the disc carries the surface
at every point of a ray to the orientation of its strand. -/
theorem IsHandleMaps.preservesAt_handleReading_ray [T2Space S] [CompactSpace S]
    (h : IsHandleMaps o T g η)
    (ho' : ∀ u : ℂ, u ≠ 0 → ‖u‖ < 2 → planeOrientation.PreservesAt o' planeCollapse u)
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (hball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p))
    (hD : ∀ x ∈ D, ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = x)
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ j) (hinj : Injective j)
    (hfr : ∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      ((⟨j s, mfderiv (𝓡∂ 2) (𝓡∂ 4) j s (b 0)⟩ : TangentBundle (𝓡∂ 4) W),
        (⟨j s, mfderiv (𝓡∂ 2) (𝓡∂ 4) j s (b 1)⟩ : TangentBundle (𝓡∂ 4) W)) ∈ F.surface.frames)
    (hrange : range j = strandRays T g k r ∪ D) (a : Strand k) {c ρ : ℝ} (hc : 0 ≤ c)
    (hρ : ρ ∈ Ico r 1) (h2 : shellRadius a.point c ρ < 2) {s : S}
    (hs : j s = g (ρ • (T a.1 (0, a.point) : EuclideanSpace ℝ (Fin 4)))) :
    ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (handleReading T g η a.1 c ∘ j) s ∧
      oS.PreservesAt (a.readOrientation o') (handleReading T g η a.1 c ∘ j) s := by
  have hd := F.surface.injective_mfderiv_of_frames hfr
  have hsurj : ∀ τ : Ico r (1 : ℝ), ∃ s' : S,
      j s' = g ((τ : ℝ) • (T a.1 (0, a.point) : EuclideanSpace ℝ (Fin 4))) := fun τ => by
    refine (hrange.symm.subset (Or.inl ⟨a, 0, τ, ⟨τ.2.1, τ.2.2.le⟩, rfl⟩) : _ ∈ range j)
  choose γ hγ using hsurj
  have hγc : Continuous γ := by
    rw [(hj.continuous.isClosedEmbedding hinj).isEmbedding.continuous_iff,
      show j ∘ γ = _ from funext hγ]
    exact h.continuousOn_ball.comp_continuous (by fun_prop) fun τ =>
      mem_closedBall_zero_iff.2 (IsHandleMaps.norm_smul_le_one ⟨hr.1.le.trans τ.2.1, τ.2.2.le⟩ _)
  have hradius : ∀ τ : Ico r (1 : ℝ), shellRadius a.point 0 τ < 2 := fun τ => by
    rw [shellRadius]
    nlinarith [(Strand.norm_point_lt a), hr.1.trans_le τ.2.1]
  -- the facts at one point of the ray, for both readings
  have hpoint : ∀ (τ : Ico r (1 : ℝ)) (c' : ℝ), 0 ≤ c' → shellRadius a.point c' τ < 2 →
      ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (handleReading T g η a.1 c' ∘ j) (γ τ) ∧
      (oS.PreservesAt (a.readOrientation o') (handleReading T g η a.1 c' ∘ j) (γ τ) ∨
        oS.PreservesAt (-a.readOrientation o') (handleReading T g η a.1 c' ∘ j) (γ τ)) ∧
      (oS.PreservesAt (a.readOrientation o') (handleReading T g η a.1 0 ∘ j) (γ τ) →
        oS.PreservesAt (a.readOrientation o') (handleReading T g η a.1 c' ∘ j) (γ τ)) := by
    intro τ c' hc' hR
    have hw : ((τ : ℝ) : ℂ).re ∈ Ioo (0 : ℝ) 1 := by
      simpa using ⟨hr.1.trans_le τ.2.1, τ.2.2⟩
    obtain ⟨ψ, hψ, hψs, hbij, hev, -, -⟩ := h.exists_strandCoord hr.1.le hD hj hd hrange a hw
      (s := γ τ) (by simpa using hγ τ)
    obtain ⟨hsm, hplus, hminus⟩ := h.preservesAt_handleReading_of_coord (oS := oS) a ho' hj hc'
      hψ hev (by rw [hψs]; simpa using hR)
    obtain ⟨-, hplus0, hminus0⟩ := h.preservesAt_handleReading_of_coord (oS := oS) a ho' hj le_rfl
      hψ hev (by rw [hψs]; simpa using hradius τ)
    refine ⟨hsm, ?_, fun h0 => ?_⟩
    · unfold Strand.readOrientation
      rcases oS.preservesAt_or_neg planeOrientation hbij with hp | hp <;> split_ifs with hdir
      · exact Or.inl (hplus hp)
      · exact Or.inr (hplus hp)
      · exact Or.inr (by rw [Manifold.Orientation.neg_neg]; exact hminus hp)
      · exact Or.inl (hminus hp)
    · revert h0
      unfold Strand.readOrientation
      rcases oS.preservesAt_or_neg planeOrientation hbij with hp | hp <;> split_ifs with hdir <;>
        intro h0
      · exact hplus hp
      · exact absurd (hplus0 hp) h0.not_neg
      · exact absurd h0 (hminus0 hp).not_neg
      · exact hminus hp
  -- it does not change along the ray
  set P : Set (Ico r (1 : ℝ)) := {τ |
    oS.PreservesAt (a.readOrientation o') (handleReading T g η a.1 0 ∘ j) (γ τ)}
  have hopen : ∀ o'' : Manifold.Orientation (𝓡 2) S2,
      IsOpen {τ | oS.PreservesAt o'' (handleReading T g η a.1 0 ∘ j) (γ τ)} := fun o'' =>
    isOpen_iff_mem_nhds.2 fun τ hτ => hγc.continuousAt.eventually
      (hτ.eventually ((hpoint τ 0 le_rfl (hradius τ)).1.of_le (by simp)))
  have hcl : IsClosed P := by
    rw [← isOpen_compl_iff, show Pᶜ = {τ | oS.PreservesAt (-a.readOrientation o')
      (handleReading T g η a.1 0 ∘ j) (γ τ)} from Set.ext fun τ =>
        ⟨fun hn => (hpoint τ 0 le_rfl (hradius τ)).2.1.resolve_left hn,
          fun hn hp => hp.not_neg hn⟩]
    exact hopen _
  have : PreconnectedSpace (Ico r (1 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ico
  have hstart : (⟨r, le_rfl, hr.2⟩ : Ico r (1 : ℝ)) ∈ P :=
    h.preservesAt_handleReading_start ho' hr hball hD hj hfr hrange a (hγ _)
  have hall : P = univ := (isClopen_iff.1 ⟨hcl, hopen _⟩).resolve_left
    (nonempty_iff_ne_empty.1 ⟨_, hstart⟩)
  have hsγ : s = γ ⟨ρ, hρ⟩ := hinj (hs.trans (hγ ⟨ρ, hρ⟩).symm)
  subst hsγ
  obtain ⟨hsm, -, htrans⟩ := hpoint ⟨ρ, hρ⟩ c hc h2
  exact ⟨hsm, htrans (hall.symm.subset (mem_univ _))⟩

end Lasagna

end
