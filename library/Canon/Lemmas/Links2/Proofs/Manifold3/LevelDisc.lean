/-
Level discs are the transverse compressing discs of a side.
-/
import Canon.Bridge.Proofs.CassonGordon.Discs
import Canon.Bridge.Proofs.Waldhausen.Sweep.Endpoint
import Canon.Lemmas.Links2.Proofs.Manifold3.DiscThickening
import Canon.Lemmas.Links2.Proofs.Manifold3.LevelDiscSmooth

/-!
# Level discs and compressing discs

The proof of Waldhausen's theorem uses discs in the side `0 ≤ H` of a regular function that are
topologically embedded and cut out of the side by a transverse function.  Their images are the
compressing discs of the part `h = 0` of the surface that lie in the side, meet the surface there
only, and are transverse to it.

## Main results

* `Published2.Links.Manifold3.exists_levelDisc_iff_isCompressingDisc`
-/

open Set Metric Filter Function Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold3

/-- A function that is nonnegative on the closed unit disc, zero on its circle and has a nonzero
derivative at a point of the circle is negative near the point outside the disc. -/
theorem eventually_neg_outside {ψ : ℂ → ℝ} {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (hψ : ContDiffAt ℝ 1 ψ z) (h0 : ∀ w ∈ sphere (0 : ℂ) 1, ψ w = 0)
    (hpos : ∀ w ∈ closedBall (0 : ℂ) 1, 0 ≤ ψ w) (hd : fderiv ℝ ψ z ≠ 0) :
    ∀ᶠ w in 𝓝 z, 1 < ‖w‖ → ψ w < 0 := by
  have hdz := hψ.differentiableAt one_ne_zero
  have hzc := sphere_subset_closedBall hz
  set L := fderiv ℝ ψ z
  have hL : L z < 0 := by
    refine lt_of_le_of_ne ?_ (WaldhausenSphere.Sweep.fderiv_radial_ne_zero hz hdz h0 hd)
    have hmin : IsLocalMinOn ψ (closedBall 0 1) z := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [h0 z hz]
      exact hpos w hw
    have h1 := hmin.hasFDerivWithinAt_nonneg hdz.hasFDerivAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset (x := z) (y := -z) (by
        rw [add_neg_cancel]
        exact (convex_closedBall _ _).segment_subset hzc (mem_closedBall_self zero_le_one)))
    rw [map_neg] at h1
    linarith
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hdir : Tendsto (fun w : ℂ => ‖w‖⁻¹ • w) (𝓝 z) (𝓝 z) := by
    have h1 : ContinuousAt (fun w : ℂ => ‖w‖⁻¹ • w) z :=
      (continuousAt_id.norm.inv₀ (by simp [hz1])).smul continuousAt_id
    simpa [ContinuousAt, hz1] using h1
  filter_upwards [(tendsto_id.prodMk_nhds hdir).eventually
    ((hψ.hasStrictFDerivAt one_ne_zero).isLittleO.def (show 0 < -L z / 4 by linarith)),
    (L.continuous.continuousAt.tendsto.comp hdir).eventually_lt_const
      (show L z < L z / 2 by linarith)] with w hw hLw hw1
  have hw0 : ‖w‖ ≠ 0 := by linarith
  have hsub : w - ‖w‖⁻¹ • w = (‖w‖ - 1) • (‖w‖⁻¹ • w) := by
    rw [sub_smul, smul_inv_smul₀ hw0, one_smul]
  have hn : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0]
  simp only [id, h0 _ (mem_sphere_zero_iff_norm.2 hn), hsub, map_smul, norm_smul, hn,
    Real.norm_eq_abs, abs_of_pos (sub_pos.2 hw1), comp_apply, smul_eq_mul] at hw hLw
  have h2 := (abs_le.1 hw).2
  nlinarith [sub_pos.2 hw1]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
  [IsManifold (𝓡 3) ∞ N] {H h : N → ℝ} {U : Set N}

/-- A smoothly embedded closed disc of a side that meets the surface along its boundary circle,
transversally, is a level disc. -/
theorem exists_levelDisc_of_smooth (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) {f : ℂ → N} {O : Set ℂ}
    (hO : IsOpen O) (hBO : closedBall (0 : ℂ) 1 ⊆ O) (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f O)
    (hi : InjOn f (closedBall 0 1))
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, H (f z) = 0 ↔ ‖z‖ = 1)
    (hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ H (f z))
    (htr : ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ (H ∘ f) z ≠ 0)
    (hrim : MapsTo f (sphere 0 1) {x | h x = 0 ∧ x ∈ U})
    (hno : ¬ ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) {x | h x = 0} ∧ EqOn F f (sphere 0 1)) :
    ∃ D : WaldhausenSphere.LevelDisc H h U, D.toFun = f := by
  obtain ⟨Φ, hKs, hΦ, hΦ', hΦ0⟩ := exists_discThickening hO hBO hf hi hd
  have hsrc : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℝ)) ∈ Φ.source := fun z hz => hKs ⟨hz, rfl⟩
  have hΦf : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = f z := fun z hz => hΦ0 z (hsrc z hz)
  have hψ : ContDiffOn ℝ ∞ (H ∘ f) O := (hH.comp_contMDiffOn hf).contDiffOn
  set cut : N → ℝ := fun y => (Φ.symm y).2
  have hcut : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ cut Φ.target :=
    contDiff_snd.contMDiff.comp_contMDiffOn hΦ'
  set A : Set ℂ := interior {z | 1 < ‖z‖ → H (f z) < 0}
  have hA : closedBall (0 : ℂ) 1 ⊆ A := fun z hz => mem_interior_iff_mem_nhds.2 <| by
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)] with w hw hw1
      exact absurd (mem_ball_zero_iff.1 hw) hw1.not_gt
    · exact eventually_neg_outside (mem_sphere_zero_iff_norm.2 h1)
        ((hψ.contDiffAt (hO.mem_nhds (hBO hz))).of_le (by simp))
        (fun w hw => (h0 w (sphere_subset_closedBall hw)).2 (mem_sphere_zero_iff_norm.1 hw)) hpos
        (htr z (mem_sphere_zero_iff_norm.2 h1))
  -- the differential of the cutting function on the disc
  have hΦz : ∀ z ∈ closedBall (0 : ℂ) 1, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (z, 0) :=
    fun z hz => (hΦ.contMDiffAt (Φ.open_source.mem_nhds (hsrc z hz))).mdifferentiableAt (by simp)
  have hnormal : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : ℂ × ℝ,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) cut (f z) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (z, 0) v) = v.2 := by
    intro z hz v
    have hs := hsrc z hz
    have h1 : cut ∘ Φ =ᶠ[𝓝 (z, 0)] Prod.snd := by
      filter_upwards [Φ.open_source.mem_nhds hs] with p hp using congrArg Prod.snd (Φ.left_inv hp)
    have h2 := mfderiv_comp (z, (0 : ℝ)) ((hcut.contMDiffAt (Φ.open_target.mem_nhds
      (Φ.map_source hs))).mdifferentiableAt (by simp)) (hΦz z hz)
    rw [← hΦf z hz]
    exact DFunLike.congr_fun (h2.symm.trans (h1.mfderiv_eq.trans
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (z, (0 : ℝ)))).hasMFDerivAt.mfderiv)) v
  have hH' : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : ℂ,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (f z) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (z, 0) (v, 0)) =
        fderiv ℝ (H ∘ f) z v := by
    intro z hz v
    have hι : Continuous fun w : ℂ => (w, (0 : ℝ)) := by fun_prop
    have h1 : H ∘ f =ᶠ[𝓝 z] (H ∘ Φ) ∘ fun w => (w, 0) := by
      filter_upwards [hι.continuousAt.preimage_mem_nhds
        (Φ.open_source.mem_nhds (hsrc z hz))] with w hw using (congrArg H (hΦ0 w hw)).symm
    let T : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (z, 0)
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (Φ (z, 0))
    have h2 : HasFDerivAt (H ∘ Φ) (B.comp T) (z, 0) :=
      ((hH.mdifferentiableAt (by simp)).hasMFDerivAt.comp (z, (0 : ℝ))
        (hΦz z hz).hasMFDerivAt).hasFDerivAt
    rw [h1.fderiv_eq, (h2.comp z (hasFDerivAt_prodMk_left z (0 : ℝ))).fderiv, ← hΦf z hz]
    rfl
  have hsymm : ∀ z ∈ closedBall (0 : ℂ) 1, Φ.symm (f z) = (z, 0) := fun z hz => by
    rw [← hΦf z hz, Φ.left_inv (hsrc z hz)]
  refine ⟨{
    toFun := f
    domain := Φ.target ∩ Φ.symm ⁻¹' (Prod.fst ⁻¹' A)
    cut := cut
    isOpen_domain := Φ.isOpen_inter_preimage_symm (isOpen_interior.preimage continuous_fst)
    contMDiffOn := hcut.mono inter_subset_left
    continuousOn := hf.continuousOn.mono hBO
    injOn := hi
    image_eq := ?_
    eq_zero_iff := h0
    mfderiv_cut := ?_
    mfderiv_pair := ?_
    mapsTo_rim := hrim
    not_exists_disc := hno }, rfl⟩
  · refine Subset.antisymm ?_ fun y ⟨⟨hy, hyA⟩, hcy, hHy⟩ => ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨hΦf z hz ▸ Φ.map_source (hsrc z hz), ?_⟩, ?_, hpos z hz⟩
      · rw [mem_preimage, hsymm z hz]
        exact hA hz
      · simp only [cut, hsymm z hz]
    · have hp : Φ.symm y = ((Φ.symm y).1, 0) := Prod.ext rfl hcy
      have hfy : f (Φ.symm y).1 = y := by
        rw [← hΦ0 _ (hp ▸ Φ.map_target hy), ← hp, Φ.right_inv hy]
      refine ⟨(Φ.symm y).1, mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => ?_), hfy⟩
      exact (interior_subset hyA h1).not_ge (hfy.symm ▸ hHy)
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (z, 0) (0, 1), by
      rw [hnormal z hz]
      exact one_ne_zero (α := ℝ)⟩
  · rintro _ ⟨z, hz, rfl⟩ hz0
    obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ (H ∘ f) z a ≠ 0 := by
      by_contra! hall
      exact htr z (mem_sphere_zero_iff_norm.2 ((h0 z hz).1 hz0)) (ContinuousLinearMap.ext hall)
    let T : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Φ (z, 0)
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (f z)
    have hBT : ∀ v, B (T (v, 0)) = fderiv ℝ (H ∘ f) z v := hH' z hz
    set c := B (T (0, 1)) / fderiv ℝ (H ∘ f) z a
    refine ⟨T ((-c) • a, 1), ?_, ?_⟩
    · have hv : (((-c) • a, 1) : ℂ × ℝ) = ((-c) • a, 0) + (0, 1) := by simp
      show B (T ((-c) • a, 1)) = 0
      rw [hv, map_add, map_add, hBT, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ ha,
        neg_add_cancel]
    · exact (hnormal z hz _).trans_ne (one_ne_zero (α := ℝ))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A curve that bounds a disc in a set bounds one in any part of it that contains the curve and is
closed, as is the rest. -/
theorem boundsDisk_of_isClosed {S T C : Set N} (hTS : T ⊆ S) (hT : IsClosed T)
    (hST : IsClosed (S \ T)) (hC : C ⊆ T) (hb : Surface.BoundsDisk (X := ↥S) (Subtype.val ⁻¹' C)) :
    Surface.BoundsDisk (X := ↥T) (Subtype.val ⁻¹' C) := by
  obtain ⟨g, hg, hgC⟩ := hb
  have hgT : ∀ p, (g p : N) ∈ T := fun p => by
    have hr : IsPreconnected (range fun p => (g p : N)) := by
      have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
      exact isPreconnected_range (continuous_subtype_val.comp hg.continuous)
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hr _ _ hT hST ?_
      (eq_empty_of_forall_notMem fun x hx => hx.2.2.2 hx.2.1)).resolve_right (fun h1 => ?_)
        (mem_range_self p)
    · rintro _ ⟨q, rfl⟩
      exact (em ((g q : N) ∈ T)).imp id fun h2 => ⟨(g q).2, h2⟩
    · have hq : g ⟨1, by simp⟩ ∈ (Subtype.val ⁻¹' C : Set S) :=
        hgC.subset ⟨⟨1, by simp⟩, by simp, rfl⟩
      exact (h1 (mem_range_self _)).2 (hC hq)
  refine ⟨fun p => ⟨g p, hgT p⟩, (IsEmbedding.subtypeVal.comp hg).codRestrict _ hgT, ?_⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hgC.subset ⟨p, hp, rfl⟩
  · intro hx
    obtain ⟨p, hp, e⟩ := hgC.superset (show (⟨x, hTS x.2⟩ : S) ∈ Subtype.val ⁻¹' C from hx)
    have h1 : (g p : N) = x := congrArg Subtype.val e
    exact ⟨p, hp, Subtype.ext h1⟩

/-- **Level discs.**  Let `h = 0` be a part of the regular zero set of `H` that is closed, as is the
rest.  The images of the level discs of `h` in `U` are the compressing discs of `h = 0` that lie in
`0 ≤ H`, meet the zeros of `H` only in `U` and in `h = 0`, and are transverse to them: at no point
of the boundary circle the function `H` is, on the disc, of smaller order than the distance. -/
theorem exists_levelDisc_iff_isCompressingDisc (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0) (hh : Continuous h)
    (hsub : ∀ x, h x = 0 → H x = 0) (hclosed : IsClosed {x | H x = 0 ∧ h x ≠ 0}) {E : Set N} :
    (∃ D : WaldhausenSphere.LevelDisc H h U, D.toFun '' closedBall 0 1 = E) ↔
      Manifold3.IsCompressingDisc {x | h x = 0} E ∧ E ⊆ {x | 0 ≤ H x} ∧
        ∀ x ∈ E, H x = 0 → h x = 0 ∧ x ∈ U ∧
          ¬ H =o[𝓝[E] x] fun y => extChartAt (𝓡 3) x y - extChartAt (𝓡 3) x x := by
  have key : ∀ {f : ℂ → N} {O : Set ℂ}, IsOpen O → closedBall 0 1 ⊆ O →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f O → InjOn f (closedBall 0 1) →
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) →
      ∀ z ∈ closedBall (0 : ℂ) 1, H (f z) = 0 → (H =o[𝓝[f '' closedBall 0 1] (f z)]
        (fun y => extChartAt (𝓡 3) (f z) y - extChartAt (𝓡 3) (f z) (f z)) ↔
          fderiv ℝ (H ∘ f) z = 0) := fun {f O} hO hBO hf hi hd z hz h0 =>
    isLittleO_disc_iff hz (hf.continuousOn.mono hBO) hi
      ((hf.contMDiffAt (hO.mem_nhds (hBO hz))).mdifferentiableAt (by simp)) (hd z hz)
      ((hH.contMDiffAt.comp z (hf.contMDiffAt (hO.mem_nhds (hBO hz)))).contDiffAt.differentiableAt
        (by simp)) h0
  constructor
  · rintro ⟨D, rfl⟩
    obtain ⟨f, O, hO, hBO, hf, hi, hd, hE, h0, htr⟩ :=
      exists_levelDisc_parametrisation D hH hreg
    have hmem : ∀ y ∈ D.toFun '' closedBall 0 1, H y = 0 → h y = 0 ∧ y ∈ U := by
      rintro _ ⟨w, hw, rfl⟩ hw0
      exact D.mapsTo_rim (mem_sphere_zero_iff_norm.2 ((D.eq_zero_iff w hw).1 hw0))
    refine ⟨⟨⟨f, ⟨O, hO, hBO, hf⟩, hi, hd, hE, ?_⟩, fun hb => ?_⟩,
      fun y hy => (D.image_eq.subset hy).2.2, fun y hy hy0 => ?_⟩
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        have hz' := hE.subset (mem_image_of_mem f (sphere_subset_closedBall hz))
        exact ⟨hz', (hmem _ hz' ((h0 z (sphere_subset_closedBall hz)).2
          (mem_sphere_zero_iff_norm.1 hz))).1⟩
      · rintro y ⟨hy, hhy⟩
        obtain ⟨z, hz, rfl⟩ := hE.superset hy
        exact ⟨z, mem_sphere_zero_iff_norm.2 ((h0 z hz).1 (hsub _ hhy)), rfl⟩
    · exact D.not_exists_disc (CassonGordon.exists_disc_of_boundsDisk hb
        (D.continuousOn.mono sphere_subset_closedBall)
        (fun z hz => mem_image_of_mem _ (sphere_subset_closedBall hz))
        fun z hz => (D.mapsTo_rim hz).1)
    · obtain ⟨h1, h2⟩ := hmem y hy hy0
      obtain ⟨z, hz, rfl⟩ := hE.superset hy
      exact ⟨h1, h2, fun h3 => htr z (mem_sphere_zero_iff_norm.2 ((h0 z hz).1 hy0))
        ((key hO hBO hf hi hd z hz hy0).1 (hE.symm ▸ h3))⟩
  · rintro ⟨⟨⟨f, ⟨O, hO, hBO, hf⟩, hi, hd, rfl, hrim⟩, hno⟩, hpos, hmem⟩
    have hrim' : ∀ z ∈ sphere (0 : ℂ) 1, h (f z) = 0 := fun z hz =>
      (hrim.subset (mem_image_of_mem f hz)).2
    have h0 : ∀ z ∈ closedBall (0 : ℂ) 1, H (f z) = 0 ↔ ‖z‖ = 1 := fun z hz => by
      refine ⟨fun hz0 => ?_, fun hz1 => hsub _ (hrim' z (mem_sphere_zero_iff_norm.2 hz1))⟩
      obtain ⟨w, hw, e⟩ := hrim.superset
        ⟨mem_image_of_mem f hz, (hmem _ (mem_image_of_mem f hz) hz0).1⟩
      exact hi (sphere_subset_closedBall hw) hz e ▸ mem_sphere_zero_iff_norm.1 hw
    have hno' : ¬ ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
        MapsTo F (closedBall 0 1) {x | h x = 0} ∧ EqOn F f (sphere 0 1) := by
      rintro ⟨F, hF, hFh, hFf⟩
      have hb := CassonGordon.boundsDisk_of_disc hH hreg hF (fun z hz => hsub _ (hFh hz))
        fun z hz w hw e => hi (sphere_subset_closedBall hz) (sphere_subset_closedBall hw) (by
          rwa [hFf hz, hFf hw] at e)
      have hb' := boundsDisk_of_isClosed (T := {x | h x = 0}) hsub
        (isClosed_eq hh continuous_const) hclosed (by
          rintro _ ⟨z, hz, rfl⟩
          exact hFh (sphere_subset_closedBall hz)) hb
      rw [hFf.image_eq, hrim, preimage_inter, Subtype.coe_preimage_self, inter_univ] at hb'
      exact hno hb'
    obtain ⟨D, hD⟩ := exists_levelDisc_of_smooth (h := h) (U := U) hH hO hBO hf hi hd h0
      (fun z hz => hpos (mem_image_of_mem f hz)) (fun z hz hz' => by
        have hzc := sphere_subset_closedBall hz
        have hz0 := (h0 z hzc).2 (mem_sphere_zero_iff_norm.1 hz)
        exact (hmem _ (mem_image_of_mem f hzc) hz0).2.2 ((key hO hBO hf hi hd z hzc hz0).2 hz'))
      (fun z hz => ⟨hrim' z hz, (hmem _ (mem_image_of_mem f (sphere_subset_closedBall hz))
        (hsub _ (hrim' z hz))).2.1⟩) hno'
    exact ⟨D, by rw [hD]⟩

end Published2.Links.Manifold3
