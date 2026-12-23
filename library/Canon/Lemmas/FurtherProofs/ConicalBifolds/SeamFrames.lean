/-
Coordinates in which the radial data of a seam are standard.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.RadialCoordinates
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SmoothRoot

/-!
# Coordinates of a seam for given radial data

A radial vector field about a seam is linear in some model of the seam, which still carries the seam
and the three half-planes to the standard ones.  A linear change of the normal spaces then makes the
given inner products standard.

## Main results

* `FoamBifolds.IsRadialData.exists_isSeamModel`: models of the seam in which the field is linear.
* `FoamBifolds.IsRadialData.exists_isNormalFrame`: coordinates in which radial data are standard.
* `FoamBifolds.IsNormalFrame.translate`: they are coordinates at all points of the seam near by.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace FoamBifolds

variable {S Z : Set SpaceTime} {z : SpaceTime} {E : SpaceTime → SpaceTime}
  {G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {ψ : SpaceTime → SpaceTime}
  {m : ℝ → Fin 3 → Space}

/-- Coordinates at a point of a seam are coordinates at the points of the seam near it. -/
theorem IsNormalFrame.translate (h : IsNormalFrame S Z E G ψ m) : ∀ᶠ s in 𝓝 (0 : ℝ),
    IsNormalFrame S Z E G (fun q => ψ (q + (s, 0))) fun t => m (t + s) := by
  have hi : Tendsto (fun s : ℝ => ((s, 0) : SpaceTime)) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
  have hq (s : ℝ) : Tendsto (fun q : SpaceTime => q + (s, 0)) (𝓝 0) (𝓝 (s, 0)) :=
    (continuous_id.add continuous_const).tendsto' _ _ (zero_add _)
  have ht (s : ℝ) : Tendsto (fun t : ℝ => t + s) (𝓝 0) (𝓝 s) :=
    (continuous_id.add continuous_const).tendsto' _ _ (zero_add _)
  obtain ⟨Φ, h0, hΦ⟩ := h.isLocalDiffeomorphAt
  filter_upwards [hi.eventually (Φ.open_source.mem_nhds h0), h.directions.eventually_nhds,
    hi.eventually h.mem_iff.eventually_nhds, hi.eventually h.radial.eventually_nhds,
    h.inner.eventually_nhds] with s h1 h2 h3 h4 h5
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · let τ : SpaceTime ≃ₘ^∞⟮𝓘(ℝ, SpaceTime), 𝓘(ℝ, SpaceTime)⟯ SpaceTime :=
      ⟨Equiv.addRight ((s, 0) : SpaceTime), (contDiff_id.add contDiff_const).contMDiff,
        (contDiff_id.add contDiff_const).contMDiff⟩
    refine (τ.isLocalDiffeomorph 0).comp (g := ψ) _ _ ⟨Φ, ?_, hΦ⟩
    rwa [show τ 0 = (s, 0) from zero_add _]
  · filter_upwards [(ht s).eventually h2] with t h6
    exact ⟨h6.1.comp t (by fun_prop), h6.2⟩
  · filter_upwards [(hq s).eventually h3] with q h6
    simpa using h6
  · filter_upwards [(hq s).eventually h4] with q h6
    rw [fderiv_comp_add_right]
    simpa using h6
  · filter_upwards [(ht s).eventually h5] with t h6
    simpa [fderiv_comp_add_right] using h6

/-- Vectors which are tangent to the three half-planes at points off the seam. -/
theorem exists_eq_smul_of_isTangentAt {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0)
    (hd' : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) {q v : SpaceTime} {i : Fin 3} {c : ℝ}
    (hc : 0 < c) (hq : q.2 = c • d i) (hv : IsTangentAt {q : SpaceTime | q.2 ∈ rays d} q v) :
    ∃ c : ℝ, v.2 = c • d i := by
  let t := ⟪d i, v.2⟫ / ‖d i‖ ^ 2
  let g : SpaceTime →L[ℝ] ℝ := innerSL ℝ (v.2 - t • d i) ∘L .snd ℝ ℝ Space
  have h0 : ⟪v.2 - t • d i, d i⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hd i))), real_inner_comm, sub_self]
  have h1 : ∀ᶠ x : SpaceTime in 𝓝 q, ∀ j, j ≠ i → ¬ SameRay ℝ x.2 (d j) := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact .of_forall fun x h => (h hj).elim
    have h2 : IsOpen {x : SpaceTime | ¬ SameRay ℝ x.2 (d j)} := by
      simp only [sameRay_iff_norm_add]
      exact (isOpen_ne_fun (by fun_prop) (by fun_prop))
    filter_upwards [h2.mem_nhds fun h => hd' i j (Ne.symm hj) (by
      simpa [hq, inv_smul_smul₀ hc.ne'] using h.nonneg_smul_left (inv_nonneg.2 hc.le))]
      with x hx _ using hx
  have h2 := hv g g.contDiff.contDiffAt (by
    filter_upwards [h1] with x hx ⟨j, c, hc, hj⟩
    obtain rfl : j = i := by
      by_contra hji
      exact hx j hji (hj ▸ SameRay.sameRay_nonneg_smul_left _ hc)
    show ⟪v.2 - t • d j, x.2⟫ = 0
    rw [hj, real_inner_smul_right, h0, mul_zero])
  rw [g.fderiv] at h2
  have h3 : ⟪v.2 - t • d i, v.2 - t • d i⟫ = 0 := by
    rw [inner_sub_right _ v.2, real_inner_smul_right, h0, mul_zero, sub_zero]
    exact h2
  exact ⟨t, sub_eq_zero.1 (inner_self_eq_zero.1 h3)⟩

/-- **Radial fields along a seam are linear** in some model of the seam. -/
theorem IsRadialData.exists_isSeamModel (h : IsRadialData S Z E G z) (hz : IsSeamAt S Z z) :
    ∃ (κ l : SpaceTime → SpaceTime) (d : Fin 3 → Space), κ z = 0 ∧ (∀ i, d i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧ ∀ᶠ p in 𝓝 z, IsSeamModel S Z κ l d p ∧
        E p = fderiv ℝ l (κ p) (0, (κ p).2) := by
  obtain ⟨κ, l, d, hκz, hd, hd', hk⟩ := hz.exists_isSeamModel
  have hκ := hk.self_of_nhds
  have hl0 : l 0 = z := hκz ▸ hκ.apply_eq
  let X (q : SpaceTime) : SpaceTime := fderiv ℝ κ (l q) (E (l q))
  have hkq : ∀ᶠ q in 𝓝 (0 : SpaceTime), κ (l q) = q ∧ IsSeamModel S Z κ l d (l q) ∧
      IsRadialData S Z E G (l q) := hκz ▸ hκ.eventually_inverse (hk.and h.eventually)
  have hi : Tendsto (fun s : ℝ => ((s, 0) : SpaceTime)) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
  have hX0 {q : SpaceTime} (h1 : κ (l q) = q) (h2 : IsSeamModel S Z κ l d (l q))
      (h3 : IsRadialData S Z E G (l q)) (hq : q.2 = 0) : l q ∈ Z ∧ E (l q) = 0 := by
    have hZ : l q ∈ Z := h2.mem_iff.self_of_nhds.2.2 (by rw [h1, hq])
    exact ⟨hZ, (h3.eq_zero.self_of_nhds hZ).1⟩
  have hX : IsRadialAt X 0 := by
    rw [← hl0] at h
    refine h.isRadialAt (k := κ) ?_ (hl0.symm ▸ hκ.left_inv) ?_
    · filter_upwards [hkq] with q ⟨h1, h2, _⟩
      have h3 := h2.contDiffAt_inverse
      have h4 := h2.fderiv_fderiv_inverse
      rw [h1] at h3 h4
      exact ⟨h3, h2.contDiffAt, h1, h4⟩
    · filter_upwards [hkq] with q ⟨h1, h2, _⟩
      rw [h2.mem_iff.self_of_nhds.2, h1]
  obtain ⟨e, he⟩ := exists_isLinearisationAt isCompact_singleton (X := X) (K := {0}) fun p hp => by
    rwa [mem_singleton_iff.1 hp]
  have he := he 0 rfl
  have hray (i : Fin 3) : ∀ᶠ q : SpaceTime in 𝓝 0,
      (∃ c : ℝ, 0 ≤ c ∧ (e q).2 = c • d i) ↔ ∃ c : ℝ, 0 ≤ c ∧ q.2 = c • d i := by
    refine he.eventually_mem_ray_iff hX (hd i) ?_
    filter_upwards [hkq] with q ⟨h1, h2, h3⟩ ⟨c, hc, hq⟩
    obtain rfl | hc := hc.eq_or_lt
    · rw [zero_smul] at hq
      exact ⟨0, by simp [X, (hX0 h1 h2 h3 hq).2]⟩
    · have h4 := (h3.isTangentAt.self_of_nhds (h2.mem_iff.self_of_nhds.1.2 (by
        rw [h1]
        exact ⟨i, c, hc.le, hq⟩))).map (S' := {q : SpaceTime | q.2 ∈ rays d}) h2.contDiffAt
          (h2.mem_iff.mono fun x hx => hx.1.1)
      rw [h1] at h4
      exact exists_eq_smul_of_isTangentAt hd hd' hc hq h4
  have hx (x : Space) : (∀ i, ∃ c : ℝ, 0 ≤ c ∧ x = c • d i) ↔ x = 0 := by
    refine ⟨fun h1 => by_contra fun hx => hd' 0 1 (by simp) ?_,
      fun h1 i => ⟨0, le_rfl, by simp [h1]⟩⟩
    have h2 (i : Fin 3) : SameRay ℝ x (d i) := by
      obtain ⟨c, hc, h3⟩ := h1 i
      exact h3 ▸ SameRay.sameRay_nonneg_smul_left _ hc
    exact (h2 0).symm.trans (h2 1) fun h => (hx h).elim
  have hray' : ∀ᶠ q : SpaceTime in 𝓝 0, ((e q).2 ∈ rays d ↔ q.2 ∈ rays d) ∧
      ((e q).2 = 0 ↔ q.2 = 0) := by
    filter_upwards [eventually_all.2 hray] with q hq
    exact ⟨exists_congr hq, (hx _).symm.trans ((forall_congr' hq).trans (hx _))⟩
  have hed := he.isLocalDiffeomorphAt
  have hu : ∃ u : SpaceTime → SpaceTime, IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ u
      (e 0) ∧ u (e 0) = 0 ∧ ∀ᶠ q in 𝓝 (e 0), e (u q) = q :=
    ⟨hed.localInverse, hed.localInverse_isLocalDiffeomorphAt,
      hed.localInverse_left_inv hed.localInverse_mem_target, hed.localInverse_eventuallyEq_right⟩
  rw [show e 0 = κ z from he.2.self_of_nhds.1.trans hκz.symm] at hu
  obtain ⟨u, hu, hu0, heu⟩ := hu
  have hu := hκ.isLocalDiffeomorphAt.comp (g := u) _ _ hu
  have hut : Tendsto (u ∘ κ) (𝓝 z) (𝓝 0) := by
    simpa only [ContinuousAt, Function.comp_apply, hu0] using hu.contMDiffAt.continuousAt
  have heu := hκ.contDiffAt.continuousAt.eventually heu
  refine ⟨u ∘ κ, l ∘ e, d, hu0, hd, hd', ?_⟩
  obtain ⟨Φ, hzΦ, hΦ⟩ := hu
  have hB : ∀ᶠ x in 𝓝 z, l (e (u (κ x))) = x := by
    filter_upwards [heu, hκ.left_inv] with x h1 h2
    rw [h1, h2]
  have hC : ∀ᶠ x in 𝓝 z, (x ∈ S ↔ (u (κ x)).2 ∈ rays d) ∧ (x ∈ Z ↔ (u (κ x)).2 = 0) := by
    filter_upwards [heu, hκ.mem_iff, hut.eventually hray'] with x h1 h2 h3
    simp only [Function.comp_apply, h1] at h3
    exact ⟨h2.1.trans h3.1, h2.2.trans h3.2⟩
  filter_upwards [Φ.open_source.mem_nhds hzΦ, hB.eventually_nhds, hC.eventually_nhds, hk, heu,
    hut.eventually he.1] with p h1 h2 h3 h4 h5 h6
  refine ⟨⟨⟨Φ, h1, hΦ⟩, h2, h3⟩, ?_⟩
  have h7 : DifferentiableAt ℝ l (e ((u ∘ κ) p)) := by
    rw [Function.comp_apply, h5]
    exact h4.contDiffAt_inverse.differentiableAt (by simp)
  rw [fderiv_comp _ h7 (h6.1.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, h6.2,
    Function.comp_apply, h5]
  simp only [X]
  rw [h4.apply_eq, h4.fderiv_fderiv]

/-- Radial data are standard in suitable coordinates. -/
theorem IsRadialData.exists_isNormalFrame (h : IsRadialData S Z E G z) (hz : IsSeamAt S Z z) :
    ∃ ψ m, ψ 0 = z ∧ IsNormalFrame S Z E G ψ m := by
  obtain ⟨κ, l, d, hκz, hd, hd', hk⟩ := h.exists_isSeamModel hz
  have hκ := hk.self_of_nhds.1
  have hl0 : l 0 = z := hκz ▸ hκ.apply_eq
  have hkq : ∀ᶠ q in 𝓝 (0 : SpaceTime), κ (l q) = q ∧ (IsSeamModel S Z κ l d (l q) ∧
      E (l q) = fderiv ℝ l (κ (l q)) (0, (κ (l q)).2)) ∧ IsRadialData S Z E G (l q) :=
    hκz ▸ hκ.eventually_inverse (hk.and h.eventually)
  have hi : Tendsto (fun s : ℝ => ((s, 0) : SpaceTime)) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
  obtain ⟨F, hF⟩ := exists_smooth_root
  let B (s : ℝ) : Space →L[ℝ] SpaceTime := fderiv ℝ l (s, 0) ∘L .inr ℝ ℝ Space
  let Γ (s : ℝ) : Space →L[ℝ] Space →L[ℝ] ℝ := (G (l (s, 0))).bilinearComp (B s) (B s)
  let T (s : ℝ) : Space →L[ℝ] Space := F (Γ s)
  have hT : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ T s ∧ (∀ v w, ⟪T s v, T s w⟫ = Γ s v w) ∧
      ∃ e : Space ≃L[ℝ] Space, T s = e := by
    filter_upwards [hi.eventually hkq] with s ⟨h1, ⟨h2, h3⟩, h4⟩
    have hZ : l (s, 0) ∈ Z := h2.mem_iff.self_of_nhds.2.2 (by rw [h1])
    obtain ⟨h5, h6⟩ := h4.inner.self_of_nhds hZ
    have hl := h2.contDiffAt_inverse
    have h7 (v : Space) := h2.fderiv_fderiv_inverse (0, v)
    rw [h1] at hl h7
    have hs : ContDiffAt ℝ ∞ (fun s : ℝ => ((s, 0) : SpaceTime)) s := by fun_prop
    have hΓ : ContDiffAt ℝ ∞ Γ s := contDiffAt_bilinearComp
      (h4.smooth.self_of_nhds.2.comp s (hl.comp s hs))
        (((hl.fderiv_right (by simp)).comp s hs).clm_comp contDiffAt_const)
    have h8 (v : Space) (hv : v ≠ 0) : 0 < Γ s v v := by
      refine (h6 (B s v)).1.lt_of_ne' fun h => hv ?_
      have h9 := (h2.isTangentAt_iff hZ).1 ((h6 (B s v)).2.1 h)
      exact (congrArg Prod.snd (h7 v)).symm.trans h9
    obtain ⟨hF1, hF2⟩ := hF (Γ s) (fun v w => h5 _ _) h8
    have h9 : Function.Injective (T s) := (injective_iff_map_eq_zero _).2 fun v hv => by
      by_contra h
      have h10 := h8 v h
      rw [← hF2, show F (Γ s) v = 0 from hv, inner_zero_left] at h10
      exact h10.false
    exact ⟨hF1.comp s hΓ, hF2, (LinearEquiv.ofInjectiveEndo (T s : Space →ₗ[ℝ] Space)
      h9).toContinuousLinearEquiv, rfl⟩
  let R (s : ℝ) : Space →L[ℝ] Space := (T s).inverse
  have hR : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ R s ∧ (∀ v, T s (R s v) = v) ∧
      ∀ v, R s (T s v) = v := by
    filter_upwards [hT] with s ⟨h1, _, e, he⟩
    have h2 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
    rw [← he] at h2
    refine ⟨h2.comp s h1, fun v => ?_, fun v => ?_⟩ <;> simp [R, he]
  let θ (q : SpaceTime) : SpaceTime := (q.1, R q.1 q.2)
  let m (s : ℝ) (i : Fin 3) : Space := ‖T s (d i)‖⁻¹ • T s (d i)
  have hθ0 : θ 0 = 0 := by simp [θ]
  have hfst : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have hθ : ∀ᶠ q in 𝓝 (0 : SpaceTime), ContDiffAt ℝ ∞ θ q ∧
      ∀ v, fderiv ℝ θ q v = (v.1, R q.1 v.2 + fderiv ℝ R q.1 v.1 q.2) := by
    filter_upwards [hfst.eventually hR] with q ⟨h1, _, _⟩
    refine ⟨contDiffAt_fst.prodMk ((h1.comp q contDiffAt_fst).clm_apply contDiffAt_snd),
      fun v => ?_⟩
    have h2 := hasFDerivAt_fst.prodMk (((h1.differentiableAt (by simp)).hasFDerivAt.comp q
      hasFDerivAt_fst).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
    exact DFunLike.congr_fun h2.fderiv v
  have hθd : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ θ 0 := by
    obtain ⟨-, h1, h2⟩ := hR.self_of_nhds
    have h3 : Function.Bijective (fderiv ℝ θ 0) := Function.bijective_iff_has_inverse.2
      ⟨fun v => (v.1, T 0 v.2), fun v => by simp [hθ.self_of_nhds.2, h1],
        fun v => by simp [hθ.self_of_nhds.2, h2]⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (hθ.mono fun q hq => hq.1.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    exact h3
  have hθt : Tendsto θ (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, hθ0] using hθd.contMDiffAt.continuousAt
  have hT0 {s : ℝ} (hs : ∀ v, R s (T s v) = v) (i : Fin 3) : T s (d i) ≠ 0 := fun h => hd i (by
    rw [← hs (d i), h, map_zero])
  refine ⟨l ∘ θ, m, by rw [Function.comp_apply, hθ0, hl0], ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · have h1 := hκ.isLocalDiffeomorphAt_inverse
    rw [hκz, ← hθ0] at h1
    exact hθd.comp (g := l) _ _ h1
  · filter_upwards [hR, hT] with s ⟨_, _, h1⟩ ⟨h2, _, _⟩
    refine ⟨contDiffAt_pi.2 fun i => ?_, fun i => norm_smul_inv_norm (hT0 h1 i),
      fun i j hij h => ?_⟩
    · have h3 : ContDiffAt ℝ ∞ (fun s => T s (d i)) s := h2.clm_apply contDiffAt_const
      exact ((h3.norm ℝ (hT0 h1 i)).inv (norm_ne_zero_iff.2 (hT0 h1 i))).smul h3
    · have h3 := congrArg (R s) h
      simp only [m, map_smul, h1] at h3
      exact hd' i j hij (.inr (.inr ⟨_, _, inv_pos.2 (norm_pos_iff.2 (hT0 h1 i)),
        inv_pos.2 (norm_pos_iff.2 (hT0 h1 j)), h3⟩))
  · filter_upwards [hθt.eventually hkq, hfst.eventually hR] with q ⟨h1, ⟨h2, _⟩, _⟩ ⟨_, h3, h4⟩
    have h5 := h2.mem_iff.self_of_nhds
    rw [h1] at h5
    refine ⟨h5.1.trans (exists_congr fun i => ⟨?_, ?_⟩), h5.2.trans ⟨fun h => ?_, fun h => ?_⟩⟩
    · rintro ⟨t, ht, h⟩
      refine ⟨t * ‖T q.1 (d i)‖, by positivity, ?_⟩
      rw [← h3 q.2, show R q.1 q.2 = t • d i from h, map_smul, mul_smul,
        smul_inv_smul₀ (norm_ne_zero_iff.2 (hT0 h4 i))]
    · rintro ⟨t, ht, h⟩
      refine ⟨t * ‖T q.1 (d i)‖⁻¹, by positivity, ?_⟩
      simp only [θ, h, m, map_smul, h4, mul_smul]
    · rw [← h3 q.2, show R q.1 q.2 = 0 from h, map_zero]
    · simp [θ, h]
  · filter_upwards [hθt.eventually hkq, hθ] with q ⟨h1, ⟨h2, h3⟩, _⟩ ⟨h4, h5⟩
    rw [h1] at h3
    have h6 := h2.contDiffAt_inverse.differentiableAt (by simp)
    rw [h1] at h6
    rw [Function.comp_apply, h3, fderiv_comp _ h6 (h4.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, h5]
    simp [θ]
  · filter_upwards [hi.eventually hkq, hi.eventually hθ, hT, hR] with s ⟨h1, ⟨h2, _⟩, _⟩ ⟨h3, h4⟩
      ⟨_, h5, _⟩ ⟨_, h6, _⟩ v w
    have h7 := h2.contDiffAt_inverse.differentiableAt (by simp)
    rw [h1] at h7
    have h8 : θ (s, 0) = (s, 0) := by simp [θ]
    have h9 (v : Space) : fderiv ℝ (l ∘ θ) (s, 0) (0, v) = B s (R s v) := by
      rw [← h8] at h7
      rw [fderiv_comp (s, (0 : Space)) h7 (h3.differentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, h4, h8]
      simp [B]
    rw [h9, h9, Function.comp_apply, h8]
    exact (h5 _ _).symm.trans (by rw [h6, h6])

end FoamBifolds
