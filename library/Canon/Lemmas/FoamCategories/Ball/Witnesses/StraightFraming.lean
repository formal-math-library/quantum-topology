/-
Straightening the framing of a surface near the unit sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.StraightFields
import Canon.Lemmas.FoamCategories.Ball.Witnesses.SphereRetraction
import Canon.Lemmas.Manifold.RetractionTurn
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.FramingField
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.EmbeddedExtension

/-!
# Straight framings near the unit sphere

A surface of four-space that is transverse to the unit sphere is made a cone over its trace near the
sphere.  If it has a framing that is tangent to the sphere along the trace, then an isotopy that
fixes the surface and the sphere also makes the framing straight: along the rays of the cone it is
scaled.

## Main results

* `FoamCat.exists_mem_normal`: framings have a vector at every point.
* `FoamCat.exists_field_of_normal`: framings are restrictions of smooth fields.
* `FoamCat.exists_fderiv_eq_of_mapsTo`: the differentials of a map into a surface.
* `FoamCat.exists_straight_framing`: the isotopy.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Filter Manifold FloerLinks.LinkedBall

noncomputable section

namespace FoamCat

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The framing of a surface has a vector at every point. -/
theorem exists_mem_normal {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] (F : Lasagna.Surface I M) {x : M} (hx : x ∈ F.carrier) :
    ∃ v ∈ F.normal, v.proj = x := by
  obtain ⟨T, _, _, _, _, _, -, ι, ν, -, -, -, -, hν, -, h1, -, -, h4⟩ := F.exists_parametrization'
  rw [h1] at hx
  obtain ⟨s, rfl⟩ := hx
  exact ⟨ν s, h4 ▸ mem_range_self s, hν s⟩

/-- The framing of a surface, carried by an embedding in `ℝ⁴`, is the restriction of a smooth
field. -/
theorem exists_field_of_normal {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    (F : Lasagna.Surface I M) {κ : M → E4} (hκ : ContMDiff I (𝓡 4) ∞ κ) (hi : Injective κ)
    (hd : ∀ x, Injective (mfderiv I (𝓡 4) κ x)) :
    ∃ n : E4 → E4, ContDiff ℝ ∞ n ∧
      ∀ v ∈ F.normal, ((tangentMap I (𝓡 4) κ v).2 : E4) = n (κ v.proj) := by
  obtain ⟨S, _, _, _, _, _, -, ι, ν, hι, hinj, hιd, hν, hproj, -, -, -, -, hn⟩ :=
    F.exists_parametrization'
  have hσ : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ fun s => ((tangentMap I (𝓡 4) κ (ν s)).2 : E4) :=
    (contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4)).comp
      ((hκ.contMDiff_tangentMap le_rfl).comp hν)
  have hed : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡 4) (κ ∘ ι) s) := fun s => by
    rw [mfderiv_comp s ((hκ _).mdifferentiableAt (by simp)) ((hι s).mdifferentiableAt (by simp))]
    exact (hd _).comp (hιd s)
  choose n hns hne using fun i : Fin 4 => FurtherProofs.PropertyP.exists_contMDiff_apply_eq
    (by simp) (hκ.comp hι) (hi.comp hinj) hed
    ((EuclideanSpace.proj i : E4 →L[ℝ] ℝ).contMDiff.comp hσ)
  refine ⟨fun x => WithLp.toLp 2 fun i => n i x, contDiff_euclidean.2 fun i => (hns i).contDiff, ?_⟩
  rw [hn]
  rintro _ ⟨s, rfl⟩
  rw [hproj]
  exact PiLp.ext fun i => (hne i s).symm

/-- A map into a surface has its differentials at fixed points in the tangent plane. -/
theorem exists_fderiv_eq_of_mapsTo {S : OrientedSurface (𝓡 4) E4} {W : Set E4} {P : E4 → E4}
    (hW : IsOpen W) (hP : ContDiffOn ℝ ∞ P W) (h : ∀ x ∈ W, P x ∈ S.carrier) {x : E4} (hx : x ∈ W)
    (hPx : P x = x) {u w : E4}
    (hp : ((⟨x, u⟩, ⟨x, w⟩) : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4) ∈ S.frames)
    (v : E4) : ∃ a b : ℝ, fderiv ℝ P x v = a • u + b • w := by
  obtain ⟨T, _, _, _, _, _, oT, ι, hι, hinj, hd, h1, -, h3⟩ := S.exists_parametrization'
  obtain ⟨Φ, hΦ, hΦP⟩ := FurtherTheorems.LinksInSpheres.exists_contMDiffAt_lift (I := 𝓡 4) (g := P)
    hι hinj hd (by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact ⟨(hP.contDiffAt (hW.mem_nhds hy)).contMDiffAt, h1 ▸ h y hy⟩)
  rw [h3] at hp
  obtain ⟨s, b, -, hb⟩ := hp
  obtain rfl : s = Φ x := hinj ((congrArg (fun q => q.1.proj) hb).symm.trans
    (hPx.symm.trans hΦP.self_of_nhds.symm))
  have hu : u = mfderiv (𝓡∂ 2) (𝓡 4) ι (Φ x) (b 0) := congrArg (fun q => (q.1.2 : E4)) hb
  have hw : w = mfderiv (𝓡∂ 2) (𝓡 4) ι (Φ x) (b 1) := congrArg (fun q => (q.2.2 : E4)) hb
  have e : fderiv ℝ P x v = mfderiv (𝓡∂ 2) (𝓡 4) ι (Φ x) (mfderiv (𝓡 4) (𝓡∂ 2) Φ x v) := by
    rw [← mfderiv_eq_fderiv, ← (show ι ∘ Φ =ᶠ[𝓝 x] P from hΦP).mfderiv_eq]
    exact DFunLike.congr_fun (mfderiv_comp x ((hι _).mdifferentiableAt (by simp))
      (hΦ.mdifferentiableAt (by simp))) v
  set z := mfderiv (𝓡 4) (𝓡∂ 2) Φ x v
  have hz : z = b.repr z 0 • b 0 + b.repr z 1 • b 1 := by
    rw [← Fin.sum_univ_two (f := fun j => b.repr z j • b j), b.sum_repr]
  refine ⟨b.repr z 0, b.repr z 1, e.trans ((congrArg _ hz).trans ?_)⟩
  rw [hu, hw]
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))

/-- **The framing of a cone is made straight** near the unit sphere by an isotopy that fixes the
surface and the sphere. -/
theorem exists_straight_framing {S : OrientedSurface (𝓡 4) E4} {F : Lasagna.Surface (𝓡 4) E4}
    (hFc : F.carrier = S.carrier) (hFf : F.frames = S.frames) {n : ℕ} {c : Fin n → ℝ → E4}
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hper : ∀ i, Periodic (c i) (2 * Real.pi))
    (hne : ∀ i t, deriv (c i) t ≠ 0)
    (hcinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hL : S.carrier ∩ sphere 0 1 = ⋃ i, range (c i)) (hSb : Disjoint S.boundary (sphere 0 1))
    (htr : ∀ x ∈ ⋃ i, range (c i), ∃ p ∈ S.frames, p.1.proj = x ∧ ⟪x, (p.1.2 : E4)⟫ ≠ 0)
    (hNt : ∀ v ∈ F.normal, ‖v.proj‖ = 1 → ⟪v.proj, (v.2 : E4)⟫ = 0) {O : Set E4} (hO : IsOpen O)
    (hSO : sphere (0 : E4) 1 ⊆ O) {R : ℝ → E4 → E4} (hR : IsSupportedFamily O R)
    (hRf : ∀ t, ∀ u ∈ sphere (0 : E4) 1, R t u = u) {a : ℝ} (ha : 0 < a)
    (hcone : ∀ x : E4, |‖x‖ - 1| < a → (x ∈ R 1 '' S.carrier ↔ ‖x‖⁻¹ • x ∈ ⋃ i, range (c i))) :
    ∃ Θ : ℝ → E4 → E4, IsSupportedFamily O Θ ∧
      (∀ t, ∀ x ∈ S.carrier ∪ sphere (0 : E4) 1, Θ t x = x) ∧ ∃ b, 0 < b ∧ b ≤ a ∧
        IsStraight (tangentMap (𝓡 4) (𝓡 4) (fun x => R 1 (Θ 1 x)) '' F.normal) b := by
  set L := ⋃ i, range (c i) with hLdef
  obtain ⟨ν, hν, hνF⟩ := exists_field_of_normal F (κ := id) contMDiff_id injective_id fun x => by
    rw [mfderiv_id]
    exact injective_id
  replace hνF : ∀ v ∈ F.normal, (v.2 : E4) = ν v.proj := fun v hv => by
    have h := hνF v hv
    rwa [tangentMap_id] at h
  have hLS : ∀ x ∈ L, x ∈ S.carrier ∧ ‖x‖ = 1 := fun x hx =>
    ⟨(hL.ge hx).1, mem_sphere_zero_iff_norm.1 (hL.ge hx).2⟩
  have hnor : ∀ x ∈ S.carrier, ∃ v ∈ F.normal, v.proj = x := fun x hx =>
    exists_mem_normal F (hFc.ge hx)
  have hνL : ∀ x ∈ L, ⟪x, ν x⟫ = 0 := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := hnor x (hLS x hx).1
    rw [← hνF v hv]
    exact hNt v hv (hLS _ hx).2
  have hSc : IsCompact S.carrier := by
    obtain ⟨T, _, _, _, _, _, -, ι, hι, -, -, h1, -⟩ := S.exists_parametrization'
    exact h1 ▸ isCompact_range hι.continuous
  have hLc : IsCompact L := hL ▸ hSc.inter_right isClosed_sphere
  obtain ⟨R', hR', hRinv⟩ := hR.exists_inverse
  have hR'f : ∀ t, ∀ u ∈ sphere (0 : E4) 1, R' t u = u := fun t u hu => by
    conv_lhs => rw [← hRf t u hu]
    exact (hRinv t u).1
  -- the straight field
  obtain ⟨χ, hχ, -, hχ1, C, hC, hC0, hχC⟩ := exists_contDiff_eq_one_near
    (isCompact_sphere (0 : E4) 1) isOpen_compl_singleton fun x hx =>
    show x ∈ ({0}ᶜ : Set E4) from fun h => by
      rw [show x = 0 from h] at hx
      simp at hx
  let σ : E4 → E4 := fun y => χ y • ‖y‖ • ν (‖y‖⁻¹ • y)
  have hσ : ContDiff ℝ ∞ σ := contDiff_iff_contDiffAt.2 fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · refine (contDiffAt_const (c := (0 : E4))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hC0 h rfl] with y hy
      simp [σ, hχC y hy]
    · have h := contDiffAt_norm ℝ (n := ∞) hy
      exact hχ.contDiffAt.smul (h.smul (hν.contDiffAt.comp y
        ((h.inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id)))
  let m : E4 → E4 := fun x => fderiv ℝ (R' 1) (R 1 x) (σ (R 1 x))
  have hm : ContDiff ℝ ∞ m :=
    (((hR'.contDiff 1).fderiv_right (by simp)).comp (hR.contDiff 1)).clm_apply
      (hσ.comp (hR.contDiff 1))
  have hσL : ∀ x ∈ L, σ x = ν x := fun x hx => by
    have h := (hLS x hx).2
    simp [σ, hχ1.self_of_nhdsSet x (mem_sphere_zero_iff_norm.2 h), h]
  obtain ⟨W, P, hW, hLW, hP, hPS, hPf, hPL⟩ :=
    exists_retraction_of_transverse hc hper hne hcinj hL hSb htr
  obtain ⟨Θ, hΘ, hΘf, hΘm⟩ := exists_supportedFamily_turning_of_retraction hLc hW hLW hO
    (fun x hx => hSO (mem_sphere_zero_iff_norm.2 (hLS x hx).2)) hP hν.contDiffOn hm.contDiffOn
    hSc.isClosed isClosed_sphere (fun x hx => (hLS x hx).1) hPf hPL (fun x hx => by
      have h := (hLS x hx).2
      simp only [m, hRf 1 x (mem_sphere_zero_iff_norm.2 h), hσL x hx]
      exact (Lasagna.fderiv_eq_self_of_eventually_fix_sphere
        ((hR'.contDiff 1).differentiable (by simp) x) (.of_forall (hR'f 1)) h (hνL x hx)).symm)
    fun x hx hPx => by
      obtain ⟨v, hv, rfl⟩ := hnor x (hLS x hx).1
      obtain ⟨-, u, w, huw, hoff⟩ := FurtherTheorems.LinksInSpheres.eq_and_exists_of_mem_normal hv
      obtain ⟨a, b, hab⟩ := exists_fderiv_eq_of_mapsTo hW hP hPS (hLW hx)
        (hPf _ ⟨(hLS _ hx).1, hLW hx⟩) (hFf.le huw) (ν v.proj)
      exact hoff a b ((hνF v hv).trans (hPx.symm.trans hab))
  obtain ⟨V, hV, hLV, hVm⟩ := eventually_nhdsSet_iff_exists.1 hΘm
  obtain ⟨V', hV', hSV', hVχ⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  obtain ⟨δ, hδ, hδV⟩ := hLc.exists_thickening_subset_open
    ((hV.preimage (hR'.contDiff 1).continuous).inter hV') fun x hx => by
      have h := mem_sphere_zero_iff_norm.2 (hLS x hx).2
      exact ⟨by rw [mem_preimage, hR'f 1 x h]; exact hLV hx, hSV' h⟩
  have key : ∀ v ∈ F.normal, |‖R 1 v.proj‖ - 1| < min (min a δ) 1 →
      ‖R 1 v.proj‖ ≠ 0 ∧ ‖R 1 v.proj‖⁻¹ • R 1 v.proj ∈ L ∧
      tangentMap (𝓡 4) (𝓡 4) (fun x => R 1 (Θ 1 x)) v =
        ⟨R 1 v.proj, ‖R 1 v.proj‖ • ν (‖R 1 v.proj‖⁻¹ • R 1 v.proj)⟩ := by
    rintro ⟨x, w⟩ hv hx
    change |‖R 1 x‖ - 1| < _ at hx
    have hxS : x ∈ S.carrier := hFc.le (F.proj_mem_carrier_of_mem_normal hv)
    have h0 : 0 < ‖R 1 x‖ := by linarith [(abs_lt.1 (hx.trans_le (min_le_right _ _))).1]
    have hu := (hcone _ (hx.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1
      (mem_image_of_mem _ hxS)
    have hxV : R 1 x ∈ R' 1 ⁻¹' V ∩ V' := hδV (mem_thickening_iff.2 ⟨_, hu, by
      have : R 1 x - ‖R 1 x‖⁻¹ • R 1 x = (1 - ‖R 1 x‖⁻¹) • R 1 x := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, ← abs_norm (R 1 x), ← abs_mul, abs_norm,
        sub_mul, one_mul, inv_mul_cancel₀ h0.ne']
      exact hx.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)
    refine ⟨h0.ne', hu, ?_⟩
    have hΘx : Θ 1 x = x := hΘf 1 x (Or.inl hxS)
    have hd : HasFDerivAt (fun x => R 1 (Θ 1 x))
        ((fderiv ℝ (R 1) x).comp (fderiv ℝ (Θ 1) x)) x := by
      have h := ((hR.contDiff 1).differentiable (by simp) (Θ 1 x)).hasFDerivAt.comp x
        ((hΘ.contDiff 1).differentiable (by simp) x).hasFDerivAt
      rwa [hΘx] at h
    have hinv : (fderiv ℝ (R 1) x).comp (fderiv ℝ (R' 1) (R 1 x)) = .id ℝ E4 := by
      have h := ((hR.contDiff 1).differentiable (by simp) (R' 1 (R 1 x))).hasFDerivAt.comp (R 1 x)
        ((hR'.contDiff 1).differentiable (by simp) (R 1 x)).hasFDerivAt
      rw [(hRinv 1 x).1, show R 1 ∘ R' 1 = id from funext fun y => (hRinv 1 y).2] at h
      exact h.unique (hasFDerivAt_id _)
    rw [tangentMap, mfderiv_eq_fderiv]
    refine Bundle.TotalSpace.ext (congrArg (R 1) hΘx) (heq_of_eq ?_)
    change fderiv ℝ (fun x => R 1 (Θ 1 x)) x w = _
    rw [hd.fderiv, show w = ν x from hνF _ hv]
    have h1 := hVm x (by simpa [(hRinv 1 x).1] using hxV.1) hxS
    have h2 := DFunLike.congr_fun hinv (σ (R 1 x))
    rw [ContinuousLinearMap.comp_apply, h1]
    refine h2.trans ?_
    simp [σ, hVχ _ hxV.2]
  refine ⟨Θ, hΘ, hΘf, min (min a δ) 1, by positivity, (min_le_left _ _).trans (min_le_left _ _), ?_⟩
  rintro _ ⟨v, hv, rfl⟩ hx
  have hvx : Θ 1 v.proj = v.proj := hΘf 1 _ (Or.inl (hFc.le (F.proj_mem_carrier_of_mem_normal hv)))
  replace hx : |‖R 1 v.proj‖ - 1| < min (min a δ) 1 := by
    rwa [tangentMap_proj, hvx] at hx
  obtain ⟨h0, hu, e⟩ := key v hv hx
  rw [e]
  have hi : ⟪R 1 v.proj, ν (‖R 1 v.proj‖⁻¹ • R 1 v.proj)⟫ = 0 := by
    have h := hνL _ hu
    rw [real_inner_smul_left] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero h0)
  refine ⟨(real_inner_smul_right _ _ _).trans (by rw [hi, mul_zero]), fun r hr hr1 => ?_⟩
  change |r * ‖R 1 v.proj‖ - 1| < _ at hr1
  have hn : ‖r • R 1 v.proj‖ = r * ‖R 1 v.proj‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hu' : ‖r • R 1 v.proj‖⁻¹ • r • R 1 v.proj = ‖R 1 v.proj‖⁻¹ • R 1 v.proj := by
    rw [hn, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
  obtain ⟨y, hy, hye⟩ := (hcone (r • R 1 v.proj)
    (hn ▸ hr1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2 (hu' ▸ hu)
  obtain ⟨w, hw, rfl⟩ := hnor y hy
  obtain ⟨-, -, e'⟩ := key w hw (by rw [hye, hn]; exact hr1)
  rw [hye, hu', hn, mul_smul] at e'
  exact ⟨w, hw, e'⟩

end FoamCat

end
