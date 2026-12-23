import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.CappedDisc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.PuncturedPlane

/-!
# Discs with one new point

When the disc bounded in the capped surface by a curve contains just one of the two new points,
the disc less this point is an annulus between the curve and the core of the band.  The curve and
the core are then isotopic.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.Capping.exists_isotopy`
-/

noncomputable section

open Set Function Filter Metric Topology Surface Canon

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F}

/-- The values of the surface off the core are no new points. -/
theorem Capping.toFun_ne (K : Capping e) {x : F} (hx : x ∉ core e) (i : Bool) :
    K.toFun x ≠ K.disc i 0 := fun h => by
  refine K.image_toFun.subset ⟨x, hx, rfl⟩ ?_
  cases i
  exacts [.inr h, .inl h]

variable [T2Space F]

/-- A connected set that meets a disc and not its rim lies in the open disc. -/
theorem subset_image_ball {X : Type*} [TopologicalSpace X] [T2Space X] (hX : HasPlaneCharts X)
    {G : ℂ → X} (hG : IsDiscMap G) {C : Set X} (hC : IsPreconnected C)
    (hrim : Disjoint C (G '' sphere 0 1)) {x : X} (hx : x ∈ C) (hxG : x ∈ G '' closedBall 0 1) :
    C ⊆ G '' ball 0 1 := by
  have hball : ∀ y ∈ C, y ∈ G '' closedBall 0 1 → y ∈ G '' ball 0 1 := by
    rintro _ hy ⟨z, hz, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact mem_image_of_mem G (mem_ball_zero_iff.2 h)
    · exact absurd (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h)) (disjoint_left.1 hrim hy)
  exact hC.subset_left_of_subset_union (hG.isOpen_image_ball hX)
    hG.isCompact_image.isClosed.isOpen_compl
    (disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall))
    (fun y hy => (em (y ∈ G '' closedBall 0 1)).imp_left (hball y hy)) ⟨x, hx, hball x hx hxG⟩

/-- A disc with one of the new points lies in a punctured plane of the surface. -/
theorem Capping.exists_puncturedPlane (K : Capping e) (he : IsAnnularBand (𝓡 2) e)
    {G : ℂ → K.surface} (hG : IsDiscMap G) {i : Bool} (hi : K.disc i 0 ∈ G '' closedBall 0 1)
    {W : Set K.surface} (hW : IsOpen W) (hGW : G '' closedBall 0 1 ⊆ W) (hiW : K.disc (!i) 0 ∉ W) :
    ∃ θ : ℂ → F, (∀ z ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ θ z) ∧ InjOn θ {0}ᶜ ∧
      (∀ z ≠ 0, θ z ∉ core e ∧ K.toFun (θ z) ∈ W) ∧
      (∀ x ∉ core e, K.toFun x ∈ G '' closedBall 0 1 → x ∈ θ '' {0}ᶜ) ∧
      ∃ s : ℝ, ∀ t, e (t, s) ∈ θ '' {0}ᶜ := by
  obtain ⟨g, hg, hgK⟩ := K.exists_inverse (isClosed_core he)
  obtain ⟨Ψ, hΨ, hΨs, hΨi, hGΨ, hΨW⟩ := hG.exists_smooth_plane hW hGW
  have hΨd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ Ψ :=
    isLocalDiffeomorph_of_bijective_mfderiv hΨs fun z => ⟨hΨi z,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Ψ z).toLinearMap)
      (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm)).1 (hΨi z)⟩
  obtain ⟨z₀, hz₀⟩ := hGΨ hi
  have hne : ∀ z ≠ 0, ∀ j, Ψ (z₀ + z) ≠ K.disc j 0 := fun z hz j h => by
    rcases Bool.eq_or_eq_not j i with rfl | rfl
    · exact hz (by simpa using hΨ.injective (h.trans hz₀.symm))
    · exact hiW (h ▸ hΨW (mem_range_self _))
  have hmem : ∀ x ∉ core e, K.toFun x ∈ range Ψ → x ∈ (fun z => g (Ψ (z₀ + z))) '' {0}ᶜ := by
    rintro x hx ⟨w, hw⟩
    refine ⟨w - z₀, fun h => K.toFun_ne hx i ?_, ?_⟩
    · rw [← hw, ← hz₀, sub_eq_zero.1 h]
    · simp only [add_sub_cancel, hw, hgK x hx]
  refine ⟨fun z => g (Ψ (z₀ + z)), fun z hz => ?_, fun z hz w hw h => ?_, fun z hz => ?_,
    fun x hx hxG => hmem x hx (hGΨ hxG), ?_⟩
  · let τ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := ⟨Equiv.addLeft z₀,
      (contDiff_const.add contDiff_id).contMDiff, (contDiff_const.add contDiff_id).contMDiff⟩
    exact (τ.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := F)
      ((hΨd (z₀ + z)).comp (K := 𝓡 2) (P := F) (hg _ (hne z hz)).1)
  · have h' := congrArg K.toFun h
    rw [(hg _ (hne z hz)).2.2, (hg _ (hne w hw)).2.2] at h'
    exact add_left_cancel (hΨ.injective h')
  · rw [(hg _ (hne z hz)).2.2]
    exact ⟨(hg _ (hne z hz)).2.1, hΨW (mem_range_self _)⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((K.isLocalDiffeomorph_disc i).contMDiff.continuous.continuousAt.preimage_mem_nhds
        (hΨ.isOpen_range.mem_nhds ⟨z₀, hz₀⟩))
    have hv : ∀ t, K.disc i (turnPolar (t, ε / 2)) ∈ range Ψ := fun t => hball (by
      rw [mem_ball_zero_iff, norm_turnPolar, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have hoff : ∀ {s t : ℝ}, s ≠ 0 → e (t, s) ∉ core e := fun hs ⟨u, hu⟩ =>
      hs (he.injective_mod _ _ hu).1.symm
    cases i
    · exact ⟨-(ε / 2), fun t => hmem _ (hoff (neg_ne_zero.2 (half_pos hε).ne')) (by
        rw [K.toFun_neg t _ (half_pos hε)]
        exact hv t)⟩
    · exact ⟨ε / 2, fun t => hmem _ (hoff (half_pos hε).ne') (by
        rw [K.toFun_pos t _ (half_pos hε)]
        exact hv t)⟩

omit [T2Space F] in
/-- The discs less their centres come from the band less its core. -/
theorem Capping.exists_disc_eq (K : Capping e) (he : IsAnnularBand (𝓡 2) e) (i : Bool)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ q, e q ∉ core e ∧ K.toFun (e q) = K.disc i v := by
  rw [← turnPolar_arg v]
  have hv' := norm_pos_iff.2 hv
  have hoff : ∀ {s t : ℝ}, s ≠ 0 → e (t, s) ∉ core e := fun hs ⟨u, hu⟩ =>
    hs (he.injective_mod _ _ hu).1.symm
  cases i
  exacts [⟨_, hoff (neg_ne_zero.2 hv'.ne'), K.toFun_neg _ _ hv'⟩,
    ⟨_, hoff hv'.ne', K.toFun_pos _ _ hv'⟩]

omit [T2Space F] in
/-- The surface is open in the capped one. -/
theorem Capping.isOpen_image (K : Capping e) {V : Set F} (hV : IsOpen V) (hVe : V ⊆ (core e)ᶜ) :
    IsOpen (K.toFun '' V) := isOpen_iff_mem_nhds.2 (by
  rintro _ ⟨x, hx, rfl⟩
  rw [← (K.isLocalDiffeomorphAt_toFun x (hVe hx)).map_nhds_eq']
  exact image_mem_map (hV.mem_nhds hx))

variable [IsManifold (𝓡 2) ∞ F]

/-- A curve that bounds in the capped surface a disc with one of the new points is isotopic to the
core of the band. -/
theorem Capping.exists_isotopy (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    (K : Capping e) (he : IsAnnularBand (𝓡 2) e) (heU : range e ⊆ U)
    {a : SimpleClosedCurve (𝓡 2) F} (haU : a.range ⊆ U) (hae : Disjoint a.range (core e))
    (hab : IsHomotopicTo a (he.parallel 0)) (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z)
    (hO : HasOtherCurves U a) {G : ℂ → K.surface} (hG : IsDiscMap G)
    (hGs : G '' sphere 0 1 = K.toFun '' a.range) {i : Bool} (hi : K.disc i 0 ∈ G '' closedBall 0 1)
    (hi' : K.disc (!i) 0 ∉ G '' closedBall 0 1) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' a.range = (he.parallel 0).range := by
  have hcU : core e ⊆ U := fun x ⟨t, ht⟩ => heU ⟨_, ht⟩
  have hac : ∀ t, a t ∉ core e := fun t => disjoint_left.1 hae ⟨t, rfl⟩
  have haD : ∀ t, K.toFun (a t) ∈ G '' closedBall 0 1 := fun t =>
    image_mono sphere_subset_closedBall (hGs ▸ mem_image_of_mem _ ⟨t, rfl⟩)
  -- the disc lies over the open set
  have key : ∀ x ∉ U, K.toFun x ∉ G '' closedBall 0 1 := by
    intro x hx hxD
    obtain ⟨k, hxk, hkU, hk, hka⟩ := hO x hx
    have hkU' : ∀ t, k t ∉ U := fun t => disjoint_left.1 hkU ⟨t, rfl⟩
    have hkc : ∀ t, k t ∉ core e := fun t h => hkU' t (hcU h)
    have hkD : ∀ t, K.toFun (k t) ∈ G '' closedBall 0 1 := fun t => by
      refine image_mono ball_subset_closedBall (subset_image_ball
        hasPlaneCharts_of_chartedSpace_euclidean hG (C := range fun t => K.toFun (k t))
        (isPreconnected_range (continuous_iff_continuousAt.2 fun t =>
          (K.isLocalDiffeomorphAt_toFun _ (hkc t)).contMDiffAt.continuousAt.comp
            k.contMDiff_toFun.continuous.continuousAt)) ?_ (x := K.toFun x) ?_ hxD ⟨t, rfl⟩)
      · rw [hGs]
        refine disjoint_left.2 ?_
        rintro _ ⟨t, rfl⟩ ⟨_, ⟨u, rfl⟩, hu⟩
        exact hkU' t (K.injOn_toFun (hac u) (hkc t) hu ▸ haU ⟨u, rfl⟩)
      · obtain ⟨u, rfl⟩ := hxk
        exact ⟨u, rfl⟩
    obtain ⟨θ, hθ, hθi, -, hθD, -⟩ := K.exists_puncturedPlane he hG hi
      (W := {K.disc (!i) 0}ᶜ) isOpen_compl_singleton (fun y hy h => hi' (h ▸ hy)) fun h => h rfl
    obtain ⟨h₁, hh₁, him₁⟩ := exists_isotopy_circle o hθ hθi isOpen_univ (subset_univ _)
      (fun t => hθD _ (hac t) (haD t)) hn
    obtain ⟨h₂, hh₂, him₂⟩ := exists_isotopy_circle o hθ hθi isOpen_univ (subset_univ _)
      (fun t => hθD _ (hkc t) (hkD t)) hk
    obtain ⟨g, hg, hgl, -⟩ := hh₂.exists_inverse
    refine hka (isHomotopicTo_of_isotopy (hh₁.comp hg) ?_)
    rw [← him₁, ← him₂, image_comp, hgl.image_image]
  -- a punctured plane in the open set round the disc
  set W : Set K.surface := (K.toFun '' (U ∩ (core e)ᶜ) ∪ ⋃ j, range (K.disc j)) ∩ {K.disc (!i) 0}ᶜ
  have hW : IsOpen W := ((K.isOpen_image (hU.inter (isClosed_core he).isOpen_compl)
    inter_subset_right).union (isOpen_iUnion fun j =>
      (K.isLocalDiffeomorph_disc j).isOpen_range)).inter isOpen_compl_singleton
  obtain ⟨θ, hθ, hθi, hθW, hθD, s, hs⟩ := K.exists_puncturedPlane he hG hi hW (fun y hy => by
    refine ⟨?_, fun h => hi' (h ▸ hy)⟩
    by_cases hy0 : y ∈ ({K.disc true 0, K.disc false 0} : Set K.surface)
    · rcases hy0 with rfl | rfl
      exacts [.inr (mem_iUnion.2 ⟨true, 0, rfl⟩), .inr (mem_iUnion.2 ⟨false, 0, rfl⟩)]
    · obtain ⟨x, hx, rfl⟩ := K.image_toFun.superset hy0
      exact .inl ⟨x, ⟨by_contra fun hxU => key x hxU hy, hx⟩, rfl⟩) fun h => h.2 rfl
  have hθU : θ '' {0}ᶜ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hzc, (⟨x, hx, hxz⟩ | h), -⟩ := hθW z hz
    · exact K.injOn_toFun hx.2 hzc hxz ▸ hx.1
    · obtain ⟨j, v, hv⟩ := mem_iUnion.1 h
      obtain ⟨q, hqc, hq⟩ := K.exists_disc_eq he j (v := v) fun h =>
        K.toFun_ne hzc j (by rw [← hv, h])
      exact K.injOn_toFun hqc hzc (hq.trans hv) ▸ heU ⟨q, rfl⟩
  obtain ⟨h₁, hh₁, him₁⟩ := exists_isotopy_circle o hθ hθi hU hθU
    (fun t => hθD _ (hac t) (haD t)) hn
  obtain ⟨h₃, hh₃, hp⟩ := exists_isIsotopicToIdIn_parallel o hU he heU s 0
  have him₃ : h₃ '' (he.parallel s).range = (he.parallel 0).range := by
    rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hp)
  obtain ⟨h₂, hh₂, him₂⟩ := exists_isotopy_circle o hθ hθi hU hθU (γ := he.parallel s) hs
    (((isHomotopicTo_of_isotopy hh₃ him₃).trans hab.symm).not_null hn)
  obtain ⟨g, hg, hgl, -⟩ := hh₁.exists_inverse
  refine ⟨h₃ ∘ h₂ ∘ g, hh₃.comp (hh₂.comp hg), ?_⟩
  rw [image_comp, image_comp, ← him₁, hgl.image_image, him₂, him₃]

end FurtherProofs.DInvariant.CurveIsotopy
