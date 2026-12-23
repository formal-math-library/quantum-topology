/-
Maps of the shell and diffeomorphisms of the sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PolarChart
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellMap
import Canon.Lemmas.FloerLinks.BallCoordinates.SphereDet

/-!
# The sphere and the shell

A map of the shell restricts to a positive diffeomorphism of either sphere, and a positive
diffeomorphism of the sphere extends to a map of the shell as the cone over it.

## Main results

* `FloerLinks.Ball.isShellFamily_of_inverse`: a family with a smooth inverse family is one of
  maps of the shell.
* `FloerLinks.Ball.IsShellMap.exists_sphereDiffeo`: the restriction to a sphere.
* `FloerLinks.Ball.isShellMap_coneMap`: the cone over a diffeomorphism of the sphere.
-/

open Set Function Metric Filter Module Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

attribute [local instance] fact_finrank_four

/-- Being a map of the shell depends only on the values near it. -/
theorem IsShellMap.congr {D D' : E₄ → E₄} (hD : IsShellMap D) {W : Set E₄} (hW : IsOpen W)
    (hsW : roundShell ⊆ W) (h : EqOn D' D W) : IsShellMap D' := by
  obtain ⟨V, hV, hsV, hDV⟩ := hD.exists_contDiffOn
  refine ⟨⟨V ∩ W, hV.inter hW, subset_inter hsV hsW,
      (hDV.mono inter_subset_left).congr fun x hx => h hx.2⟩,
    hD.bijOn.congr (h.mono hsW).symm, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [h (hsW hx)]
    exact hD.norm_eq_one_iff x hx
  · rw [h (hsW hx)]
    exact hD.norm_eq_half_iff x hx
  · have he : D' =ᶠ[𝓝 x] D := eventually_of_mem (hW.mem_nhds (hsW hx)) h
    rw [he.fderiv_eq]
    exact hD.det_pos x hx

/-- **Families with inverses.**  A family starting at the identity, smooth off the origin with a
smooth inverse family, which keeps the shell and each of its spheres, is a family of maps of the
shell. -/
theorem isShellFamily_of_inverse {F G : ℝ → E₄ → E₄}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ {0}ᶜ))
    (hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ {0}ᶜ)) (h0 : ∀ x, x ≠ 0 → F 0 x = x)
    (hFne : ∀ u x, x ≠ 0 → F u x ≠ 0) (hGne : ∀ u x, x ≠ 0 → G u x ≠ 0)
    (hGF : ∀ u x, x ≠ 0 → G u (F u x) = x) (hFG : ∀ u x, x ≠ 0 → F u (G u x) = x)
    (hshell : ∀ u x, x ≠ 0 → (F u x ∈ roundShell ↔ x ∈ roundShell))
    (hone : ∀ u x, x ≠ 0 → (‖F u x‖ = 1 ↔ ‖x‖ = 1))
    (hhalf : ∀ u x, x ≠ 0 → (‖F u x‖ = 1 / 2 ↔ ‖x‖ = 1 / 2)) : IsShellFamily F := by
  have hU : IsOpen (univ ×ˢ {0}ᶜ : Set (ℝ × E₄)) := isOpen_univ.prod isOpen_compl_singleton
  have hs : ∀ {H : ℝ → E₄ → E₄}, ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ {0}ᶜ) →
      ∀ u, ContDiffOn ℝ ∞ (H u) {0}ᶜ := fun h u =>
    h.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨mem_univ _, hx⟩
  have hd : ∀ {H : ℝ → E₄ → E₄}, ContDiffOn ℝ ∞ (uncurry H) (univ ×ˢ {0}ᶜ) →
      ∀ u, ∀ x ≠ (0 : E₄), DifferentiableAt ℝ (H u) x := fun h u x hx =>
    ((hs h u).contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  refine ⟨⟨_, hU, fun p hp => ⟨mem_univ _, ne_zero_of_mem_roundShell hp.2⟩, hF⟩, fun u _ => ?_⟩
  refine ⟨⟨_, isOpen_compl_singleton, fun x hx => ne_zero_of_mem_roundShell hx, hs hF u⟩,
    ⟨fun x hx => (hshell u x (ne_zero_of_mem_roundShell hx)).2 hx,
      fun x hx y hy e => by
        rw [← hGF u x (ne_zero_of_mem_roundShell hx), e, hGF u y (ne_zero_of_mem_roundShell hy)],
      fun y hy => ⟨G u y, (hshell u _ (hGne u y (ne_zero_of_mem_roundShell hy))).1
        (by rwa [hFG u y (ne_zero_of_mem_roundShell hy)]), hFG u y (ne_zero_of_mem_roundShell hy)⟩⟩,
    fun x hx => hone u x (ne_zero_of_mem_roundShell hx),
    fun x hx => hhalf u x (ne_zero_of_mem_roundShell hx), fun x hx => ?_⟩
  have hx0 := ne_zero_of_mem_roundShell hx
  -- the Jacobian never vanishes
  have hne : ∀ t, LinearMap.det (fderiv ℝ (F t) x : E₄ →ₗ[ℝ] E₄) ≠ 0 := fun t => by
    have he : G t ∘ F t =ᶠ[𝓝 x] id :=
      eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) fun y hy => hGF t y hy
    have h := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x (hd hG t _ (hFne t x hx0)) (hd hF t x hx0), fderiv_id] at h
    have h' := congrArg (fun L : E₄ →L[ℝ] E₄ => LinearMap.det (L : E₄ →ₗ[ℝ] E₄)) h
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h'
    exact right_ne_zero_of_mul (h'.trans_ne one_ne_zero)
  have hc : Continuous fun t => LinearMap.det (fderiv ℝ (F t) x : E₄ →ₗ[ℝ] E₄) := by
    have e : (fun t => fderiv ℝ (F t) x) = fun t =>
        (fderiv ℝ (uncurry F) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E₄) := funext fun t => by
      have h1 : HasFDerivAt (fun y : E₄ => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E₄) x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      exact (((hF.contDiffAt (hU.mem_nhds
        (show (t, x) ∈ (univ : Set ℝ) ×ˢ ({0}ᶜ : Set E₄) from ⟨mem_univ _, hx0⟩))).differentiableAt
        (by simp)).hasFDerivAt.comp x h1).fderiv
    refine ContinuousLinearMap.continuous_det.comp ?_
    rw [e]
    exact ((hF.continuousOn_fderiv_of_isOpen hU (by simp)).comp_continuous
      (continuous_id.prodMk continuous_const) fun t => ⟨mem_univ _, hx0⟩).clm_comp continuous_const
  have h1 : LinearMap.det (fderiv ℝ (F 0) x : E₄ →ₗ[ℝ] E₄) = 1 := by
    have he : F 0 =ᶠ[𝓝 x] id :=
      eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) fun y hy => h0 y hy
    rw [he.fderiv_eq, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.det_id]
  by_contra hle
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := u) hc.continuousOn
    (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inr ⟨not_lt.1 hle, by rw [h1]; norm_num⟩))
  exact hne t ht

/-- **The restriction to a sphere.**  A map of the shell gives a positive diffeomorphism of the
unit sphere by its values on either of the two spheres. -/
theorem IsShellMap.exists_sphereDiffeo {D : E₄ → E₄} (hD : IsShellMap D) {a : ℝ}
    (ha : a = 1 ∨ a = 1 / 2) :
    ∃ g : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃, (sphereOrientation 3).Preserves (sphereOrientation 3) g ∧
      ∀ p : S₃, D (a • (p : E₄)) = a • (g p : E₄) := by
  obtain ⟨W, hW, hsW, hDW⟩ := hD.exists_contDiffOn
  have ha0 : 0 < a := by rcases ha with rfl | rfl <;> norm_num
  have hnorm : ∀ y : E₄, ‖a • y‖ = a * ‖y‖ := fun y => by
    rw [norm_smul, Real.norm_of_nonneg ha0.le]
  have hmem : ∀ p : S₃, a • (p : E₄) ∈ roundShell ∧ ‖D (a • (p : E₄))‖ = a := fun p => by
    have hn : ‖a • (p : E₄)‖ = a := by rw [hnorm, norm_eq_of_mem_sphere, mul_one]
    have hs : a • (p : E₄) ∈ roundShell := by
      rw [roundShell, mem_ofPred_eq, hn]
      rcases ha with rfl | rfl <;> norm_num
    refine ⟨hs, ?_⟩
    rcases ha with rfl | rfl
    · exact (hD.norm_eq_one_iff _ hs).2 hn
    · exact (hD.norm_eq_half_iff _ hs).2 hn
  set Φ : E₄ → E₄ := fun x => a⁻¹ • D (a • x)
  have hΦn : ∀ x, ‖Φ x‖ = a⁻¹ * ‖D (a • x)‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha0.le)]
  have hΦ1 : ∀ p : S₃, Φ p ∈ sphere (0 : E₄) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, hΦn, (hmem p).2, inv_mul_cancel₀ ha0.ne']
  set g : S₃ → S₃ := fun p => ⟨Φ p, hΦ1 p⟩
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g := by
    have h : ContMDiff (𝓡 3) (𝓡 4) ∞ fun p : S₃ => Φ p :=
      (contMDiff_iff_contDiff.2 (contDiff_id.const_smul a⁻¹)).comp
        (hDW.contMDiffOn.comp_contMDiff
          ((contMDiff_iff_contDiff.2 (contDiff_id.const_smul a)).comp contMDiff_coe_sphere)
          fun p => hsW (hmem p).1)
    exact h.codRestrict_sphere hΦ1
  have hgo : (sphereOrientation 3).Preserves (sphereOrientation 3) g := by
    intro p
    have hd := ((hDW.contDiffAt (hW.mem_nhds (hsW (hmem p).1))).differentiableAt
      (by simp)).hasFDerivAt
    have hΦd : HasFDerivAt Φ (fderiv ℝ D (a • (p : E₄))) p := by
      refine ((hd.comp (p : E₄) ((hasFDerivAt_id (p : E₄)).const_smul a)).const_smul
        a⁻¹).congr_fderiv ?_
      ext1 v
      simp [smul_smul, ha0.ne']
    have hdet := hD.det_pos _ (hmem p).1
    have hbij : Bijective (fderiv ℝ Φ p) := by
      rw [hΦd.fderiv]
      exact ((fderiv ℝ D (a • (p : E₄)) : E₄ →ₗ[ℝ] E₄).equivOfDetNeZero hdet.ne').bijective
    have hs : ∀ y ∈ sphere (0 : E₄) 1, ‖Φ y‖ = 1 := fun y hy =>
      mem_sphere_zero_iff_norm.1 (hΦ1 ⟨y, hy⟩)
    have hside : 0 < ⟪Φ p, fderiv ℝ Φ p p⟫ := by
      have hp : ‖(p : E₄)‖ = 1 := norm_eq_of_mem_sphere p
      rcases ha with rfl | rfl
      · refine LinkedBall.inner_fderiv_self_pos hp hΦd.differentiableAt hbij hs ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show (1 / 2 : ℝ) < ‖(p : E₄)‖ by rw [hp]; norm_num)] with y hy hy1
        have h := (hD.bijOn.mapsTo (show y ∈ roundShell from ⟨le_of_lt hy, hy1⟩)).2
        simpa [hΦn] using h
      · refine LinkedBall.inner_fderiv_self_pos_of_outer hp hΦd.differentiableAt hbij hs ?_
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖(p : E₄)‖ < 2 by rw [hp]; norm_num)] with y hy hy1
        have h := (hD.bijOn.mapsTo (show (1 / 2 : ℝ) • y ∈ roundShell by
          rw [roundShell, mem_ofPred_eq, hnorm]
          constructor <;> linarith)).1
        rw [hΦn]
        linarith
    refine (preservesAt_sphere_iff_det_pos (g := Φ) (fun _ => rfl)
      ((hg p).mdifferentiableAt (by simp)) hΦd.differentiableAt hbij hside).2 ?_
    rw [hΦd.fderiv]
    exact hdet
  have hbij : Bijective g := by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · have e' : Φ p = Φ q := congrArg Subtype.val e
      have := hD.bijOn.injOn (hmem p).1 (hmem q).1
        (smul_right_injective E₄ (inv_ne_zero ha0.ne') e')
      exact Subtype.ext (smul_right_injective E₄ ha0.ne' this)
    · obtain ⟨y, hy, hye⟩ := hD.bijOn.surjOn (hmem q).1
      have hyn : ‖y‖ = a := by
        have hq : ‖D y‖ = a := by rw [hye, hnorm, norm_eq_of_mem_sphere, mul_one]
        rcases ha with rfl | rfl
        · exact (hD.norm_eq_one_iff y hy).1 hq
        · exact (hD.norm_eq_half_iff y hy).1 hq
      refine ⟨⟨a⁻¹ • y, ?_⟩, Subtype.ext ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha0.le), hyn,
          inv_mul_cancel₀ ha0.ne']
      · show a⁻¹ • D (a • a⁻¹ • y) = (q : E₄)
        rw [smul_inv_smul₀ ha0.ne', hye, inv_smul_smul₀ ha0.ne']
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := fun p => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hg y) ?_
    obtain ⟨A, hA, -⟩ := hgo p
    rw [show ⇑(mfderiv (𝓡 3) (𝓡 3) g p) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  refine ⟨hl.diffeomorphOfBijective hbij, hgo, fun p => ?_⟩
  show D (a • (p : E₄)) = a • (a⁻¹ • D (a • (p : E₄)))
  rw [smul_inv_smul₀ ha0.ne']

section Cone

variable {k l : S₃ → S₃}

/-- The cone keeps the norm. -/
theorem norm_coneMap (k : S₃ → S₃) (x : E₄) : ‖coneMap k x‖ = ‖x‖ := by
  rw [coneMap, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

/-- The cone on a positive multiple of a unit vector. -/
theorem coneMap_smul (k : S₃ → S₃) (p : S₃) {a : ℝ} (ha : 0 < a) :
    coneMap k (a • (p : E₄)) = a • (k p : E₄) := by
  rw [coneMap, LinkedBall.radialDir_smul p ha, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg ha.le]

/-- The cone is smooth off the origin. -/
theorem contDiffOn_coneMap (hk : ContMDiff (𝓡 3) (𝓡 3) ∞ k) :
    ContDiffOn ℝ ∞ (coneMap k) {0}ᶜ :=
  ContDiffOn.smul (fun _ hx => (contDiffAt_norm ℝ hx).contDiffWithinAt)
    (contMDiffOn_iff_contDiffOn.1
      ((contMDiff_coe_sphere.comp hk).comp_contMDiffOn LinkedBall.contMDiffOn_radialDir))

/-- The cone over an inverse undoes the cone. -/
theorem coneMap_coneMap (h : ∀ p, l (k p) = p) {x : E₄} (hx : x ≠ 0) :
    coneMap l (coneMap k x) = x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : x = ‖x‖ • (LinkedBall.radialDir x : E₄) := by
    rw [LinkedBall.coe_radialDir hx, smul_inv_smul₀ hn.ne']
  conv_lhs => rw [e, coneMap_smul k _ hn, coneMap_smul l _ hn, h]
  exact e.symm

/-- **The cone over a positive diffeomorphism of the sphere is a map of the shell.** -/
theorem isShellMap_coneMap (k : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃)
    (hk : (sphereOrientation 3).Preserves (sphereOrientation 3) k) : IsShellMap (coneMap k) := by
  have hs := contDiffOn_coneMap k.contMDiff
  have hs' := contDiffOn_coneMap k.symm.contMDiff
  refine ⟨⟨_, isOpen_compl_singleton, fun x hx => ne_zero_of_mem_roundShell hx, hs⟩,
    ⟨fun x hx => by rw [roundShell, mem_ofPred_eq, norm_coneMap]; exact hx, fun x hx y hy e => ?_,
      fun y hy => ⟨coneMap k.symm y, by rw [roundShell, mem_ofPred_eq, norm_coneMap]; exact hy,
        coneMap_coneMap k.apply_symm_apply (ne_zero_of_mem_roundShell hy)⟩⟩,
    fun _ _ => by rw [norm_coneMap], fun _ _ => by rw [norm_coneMap], fun x hx => ?_⟩
  · rw [← coneMap_coneMap k.symm_apply_apply (ne_zero_of_mem_roundShell hx), e,
      coneMap_coneMap k.symm_apply_apply (ne_zero_of_mem_roundShell hy)]
  · have hx0 := ne_zero_of_mem_roundShell hx
    have hd : ∀ {h : E₄ → E₄}, ContDiffOn ℝ ∞ h {0}ᶜ → ∀ y ≠ (0 : E₄), DifferentiableAt ℝ h y :=
      fun h y hy => (h.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
    -- on the unit sphere
    set p := LinkedBall.radialDir x
    have hp0 : (p : E₄) ≠ 0 := ne_zero_of_mem_unit_sphere p
    have hkp : ∀ q : S₃, coneMap k q = (k q : E₄) := fun q => by
      simpa using coneMap_smul k q one_pos
    have hbij : Bijective (fderiv ℝ (coneMap k) p) := by
      have he : coneMap k.symm ∘ coneMap k =ᶠ[𝓝 (p : E₄)] id :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds hp0) fun y hy =>
          coneMap_coneMap k.symm_apply_apply hy
      have h := he.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (hd hs' _ (by rw [hkp]; exact ne_zero_of_mem_unit_sphere _))
        (hd hs _ hp0), fderiv_id] at h
      have hinj : Injective (fderiv ℝ (coneMap k) p) := LeftInverse.injective
        (g := fderiv ℝ (coneMap k.symm) (coneMap k p)) fun v => DFunLike.congr_fun h v
      exact ⟨hinj, (LinearMap.injective_iff_surjective).1 hinj⟩
    have hrad : 0 < ⟪coneMap k p, fderiv ℝ (coneMap k) p p⟫ := by
      have h1 : HasDerivAt (fun s : ℝ => coneMap k (s • (p : E₄))) (k p : E₄) 1 := by
        refine (HasDerivAt.congr_of_eventuallyEq ?_ (f := fun s : ℝ => s • (k p : E₄))
          (eventually_of_mem (Ioi_mem_nhds one_pos) fun s hs => coneMap_smul k p hs))
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const (k p : E₄)
      have h2 : HasDerivAt (fun s : ℝ => coneMap k (s • (p : E₄)))
          (fderiv ℝ (coneMap k) p (p : E₄)) 1 :=
        (hd hs _ hp0).hasFDerivAt.comp_hasDerivAt_of_eq 1
          (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const (p : E₄)) (one_smul ℝ _).symm
      rw [hkp, h2.unique h1, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
    have hdet := (preservesAt_sphere_iff_det_pos (g := coneMap k) (k := k) hkp
      ((k.contMDiff p).mdifferentiableAt (by simp)) (hd hs _ hp0) hbij hrad).1 (hk p)
    -- along the ray
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have e : x = ‖x‖ • (p : E₄) := by rw [LinkedBall.coe_radialDir hx0, smul_inv_smul₀ hr.ne']
    have hscale : fderiv ℝ (coneMap k) (‖x‖ • (p : E₄)) = fderiv ℝ (coneMap k) p := by
      have hev : (fun y => coneMap k (‖x‖ • y)) =ᶠ[𝓝 (p : E₄)] fun y => ‖x‖ • coneMap k y := by
        refine eventually_of_mem (isOpen_compl_singleton.mem_nhds hp0) fun y hy => ?_
        have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
        have ey : y = ‖y‖ • (LinkedBall.radialDir y : E₄) := by
          rw [LinkedBall.coe_radialDir hy, smul_inv_smul₀ hn.ne']
        show coneMap k (‖x‖ • y) = ‖x‖ • coneMap k y
        rw [ey, smul_smul, coneMap_smul k _ (mul_pos hr hn), coneMap_smul k _ hn, smul_smul]
      have h1 := ((hd hs _ (smul_ne_zero hr.ne' hp0)).hasFDerivAt.comp (p : E₄)
        ((hasFDerivAt_id (p : E₄)).const_smul ‖x‖)).congr_of_eventuallyEq hev.symm
      have h2 := h1.unique ((hd hs _ hp0).hasFDerivAt.const_smul ‖x‖)
      refine ContinuousLinearMap.ext fun v => smul_right_injective E₄ hr.ne' ?_
      simpa using DFunLike.congr_fun h2 v
    rw [e, hscale]
    exact hdet

end Cone

end FloerLinks.Ball

end
