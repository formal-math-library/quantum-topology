/-
Radial data along the seams of a foam are unique up to homeomorphism.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.MarkedSurface.Moves.ChartHomeomorph
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FrameChange
import Canon.Lemmas.FurtherProofs.ConicalBifolds.RadialModel
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamCover
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamFrames
import Canon.Lemmas.FurtherProofs.ConicalBifolds.StraightSeam

/-!
# Seams are unique

Two radial data along a seam which agree off a compact set differ by a homeomorphism which lifts to
the coordinates of the data.  Near one point this is known for the model of the seam.  Data which
differ on a union of two open sets are joined by data which differ on one of them, so a compact set
is covered by and by.

## Main result

* `FoamBifolds.exists_homeomorph_isFoldMap`: the homeomorphism.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace FoamBifolds

variable {S Z K O : Set SpaceTime} {z : SpaceTime} {E E' E'' : SpaceTime → SpaceTime}
  {G G' G'' : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {ψ ψ' : SpaceTime → SpaceTime}
  {m m' : ℝ → Fin 3 → Space}

/-- Coordinates for radial data are only seen near the point. -/
theorem IsNormalFrame.congr (h : IsNormalFrame S Z E G ψ m)
    (hE : ∀ᶠ p in 𝓝 (ψ 0), E' p = E p ∧ G' p = G p) : IsNormalFrame S Z E' G' ψ m := by
  have h1 := h.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually hE
  have h2 : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  refine ⟨h.toIsSeamFrame, ?_, ?_⟩
  · filter_upwards [h.radial, h1] with q h3 h4 using h4.1.trans h3
  · filter_upwards [h.inner, h2.eventually h1] with s h3 h4
    rwa [h4.2]

/-- The homeomorphism `H` moves only points of `K` and `O` off the seam `Z`, it keeps `S`, and it
lifts to the coordinates of two radial data. -/
private def IsMove (S Z K O : Set SpaceTime) (E : SpaceTime → SpaceTime)
    (G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (E' : SpaceTime → SpaceTime)
    (G' : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (H : SpaceTime ≃ₜ SpaceTime) : Prop :=
  (∀ x, H x ∈ S ↔ x ∈ S) ∧ (∀ x, x ∉ O ∩ K → H x = x) ∧
    (∀ x ∉ Z, IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ H x) ∧
      ∀ z ∈ Z ∩ K, H z = z ∧ ∀ ψ m ψ' m', ψ 0 = z → ψ' 0 = z → IsNormalFrame S Z E G ψ m →
        IsNormalFrame S Z E' G' ψ' m' → IsFoldMap H ψ m ψ' m'

private theorem isMove_refl (hE : ∀ z ∈ Z ∩ K, ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p) :
    IsMove S Z K O E G E' G' (.refl _) :=
  ⟨fun _ => .rfl, fun _ _ => rfl,
    fun x _ => (Diffeomorph.refl 𝓘(ℝ, SpaceTime) SpaceTime ∞).isLocalDiffeomorph x,
    fun z hz => ⟨rfl, fun _ _ _ _ h h' hψ hψ' =>
      (hψ.congr (h.symm ▸ hE z hz)).isFoldMap_id hψ' (h.trans h'.symm)⟩⟩

private theorem IsMove.trans {H H' : SpaceTime ≃ₜ SpaceTime} (h : IsMove S Z K O E G E' G' H)
    (h' : IsMove S Z K O E' G' E'' G'' H') (hs : ∀ z ∈ Z ∩ K, IsSeamAt S Z z)
    (hE : ∀ z ∈ Z ∩ K, IsRadialData S Z E' G' z) :
    IsMove S Z K O E G E'' G'' (H.trans H') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h1', h2', h3', h4'⟩ := h'
  refine ⟨fun x => (h1' _).trans (h1 x), fun x hx => ?_, fun x hx => ?_, fun z hz => ⟨?_, ?_⟩⟩
  · rw [Homeomorph.trans_apply, h2 x hx, h2' x hx]
  · refine (h3 x hx).comp (g := H') _ _ (h3' _ fun h5 => hx ?_)
    have h6 : H (H x) = H x := by
      by_cases h6 : H x ∈ K
      exacts [(h4 _ ⟨h5, h6⟩).1, h2 _ fun h7 => h6 h7.2]
    rwa [← H.injective h6]
  · rw [Homeomorph.trans_apply, (h4 z hz).1, (h4' z hz).1]
  · intro ψ m ψ' m' h5 h6 h7 h8
    obtain ⟨ψ₁, m₁, h9, h10⟩ := (hE z hz).exists_isNormalFrame (hs z hz)
    exact ((h4 z hz).2 ψ m ψ₁ m₁ h5 h9 h7 h10).trans ((h4' z hz).2 ψ₁ m₁ ψ' m' h9 h6 h10 h8)

/-- All pairs of radial data which differ only at points of `W` differ by a homeomorphism. -/
private def IsGood (S Z K O W : Set SpaceTime) : Prop :=
  ∀ E G E' G', (∀ z ∈ Z ∩ K, IsRadialData S Z E G z) → (∀ z ∈ Z ∩ K, IsRadialData S Z E' G' z) →
    (∀ z ∈ Z ∩ K, z ∉ W → ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p) →
      ∃ H, IsMove S Z K O E G E' G' H

private theorem IsGood.union {W W' : Set SpaceTime} (hZ : IsClosed Z) (hK : IsCompact K)
    (hs : ∀ z ∈ Z ∩ K, IsSeamAt S Z z) (hW : IsOpen W) (hW' : IsOpen W') (h : IsGood S Z K O W)
    (h' : IsGood S Z K O W') : IsGood S Z K O (W ∪ W') := by
  intro E G E' G' hE hE' he
  have h1 : IsClosed {z | ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p}ᶜ :=
    (isOpen_setOfPred_eventually_nhds).isClosed_compl
  obtain ⟨χ, hχ, hχI, hχ1, C, hC, hCW, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (A := Z ∩ K ∩ ({z | ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p}ᶜ \ W'))
    ((hK.inter_left hZ).inter_right (h1.sdiff hW')) hW fun z hz =>
      (by_contra fun h2 => hz.2.1 (he z hz.1 fun h3 => h3.elim h2 hz.2.2))
  have h2 : ∀ z ∈ Z ∩ K, IsRadialData S Z (fun p => E p + χ p • (E' p - E p))
      (fun p => G p + χ p • (G' p - G p)) z := fun z hz =>
    (hE z hz).convex (hE' z hz) (.of_forall fun p => ⟨hχ.contDiffAt, hχI p⟩)
  obtain ⟨H, hH⟩ := h E G _ _ hE h2 fun z hz hzW => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h3 => hzW (hCW h3)] with p hp
    simp [hχ0 p hp]
  obtain ⟨H', hH'⟩ := h' _ _ E' G' h2 hE' fun z hz hzW => by
    by_cases h3 : ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p
    · filter_upwards [h3] with p hp
      simp [hp]
    · filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) z ⟨hz, h3, hzW⟩] with p hp
      simp [hp]
  exact ⟨_, hH.trans hH' hs h2⟩

private theorem exists_isGood (hz : IsSeamAt S Z z) (hK : z ∈ interior K) (hO : IsOpen O)
    (hzO : z ∈ O) : ∃ W, IsOpen W ∧ z ∈ W ∧ IsGood S Z K O W := by
  obtain ⟨κ, l, d, hκz, hd, hd', hk⟩ := hz.exists_isSeamModel
  obtain ⟨Ω, hΩ, hΩo, hzΩ⟩ := mem_nhds_iff.1
    (inter_mem hk (inter_mem (hO.mem_nhds hzO) (isOpen_interior.mem_nhds hK)))
  have hm {x} (hx : x ∈ Ω) : IsSeamModel S Z κ l d x := (hΩ hx).1
  let e : OpenPartialHomeomorph SpaceTime SpaceTime :=
    { toFun := κ
      invFun := l
      source := Ω
      target := κ '' Ω
      map_source' := fun x hx => mem_image_of_mem κ hx
      map_target' := by
        rintro _ ⟨x, hx, rfl⟩
        rwa [(hm hx).apply_eq]
      left_inv' := fun x hx => (hm hx).apply_eq
      right_inv' := by
        rintro _ ⟨x, hx, rfl⟩
        rw [(hm hx).apply_eq]
      open_source := hΩo
      open_target := isOpen_iff_mem_nhds.2 <| by
        rintro _ ⟨x, hx, rfl⟩
        rw [← (hm hx).isLocalDiffeomorphAt.map_nhds_eq']
        exact image_mem_map (hΩo.mem_nhds hx)
      continuousOn_toFun := fun x hx => (hm hx).contDiffAt.continuousAt.continuousWithinAt
      continuousOn_invFun := by
        rintro _ ⟨x, hx, rfl⟩
        exact (hm hx).contDiffAt_inverse.continuousAt.continuousWithinAt }
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (e.open_target.mem_nhds (⟨z, hzΩ, hκz⟩ : 0 ∈ e.target))
  refine ⟨Ω ∩ κ ⁻¹' Metric.ball 0 (r / 2), e.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hzΩ, by simpa [hκz] using hr⟩, fun E G E' G' hE hE' he => ?_⟩
  have hpt {s : ℝ} (hs : s ∈ Icc (-(r / 2)) (r / 2)) :
      (s, (0 : Space)) ∈ Metric.closedBall (0 : SpaceTime) (r / 2) := by
    simpa [Prod.norm_def, abs_le, hr.le] using hs
  have hst {s : ℝ} (hs : s ∈ Icc (-(r / 2)) (r / 2)) : ∃ x ∈ Ω, κ x = (s, 0) ∧ x ∈ Z ∩ K := by
    obtain ⟨x, hx, h1⟩ := hrt (Metric.closedBall_subset_closedBall (half_le_self hr.le) (hpt hs))
    exact ⟨x, hx, h1, (hm hx).mem_iff.self_of_nhds.2.2 (h1 ▸ rfl), interior_subset (hΩ hx).2.2⟩
  have hend {s : ℝ} (hs : |s| = r / 2) : ∀ᶠ q in 𝓝 (s, 0),
      pushField κ l E' q = pushField κ l E q ∧ pushForm l G' q = pushForm l G q := by
    obtain ⟨x, hx, hxs, hxZ⟩ := hst (abs_le.1 hs.le)
    rw [← hxs]
    filter_upwards [(hm hx).eventually_inverse (he x hxZ fun h => by
      have h1 := h.2
      simp [hxs, Prod.norm_def, hs] at h1)] with q hq
    simp [pushField, pushForm, hq.2.1, hq.2.2]
  obtain ⟨H₀, h1, h2, h3, h4⟩ := exists_homeomorph_isFoldMap_of_flat (S := {q | q.2 ∈ rays d})
    (Z := {q | q.2 = 0}) (O := Metric.ball 0 r) (a := -(r / 2)) (b := r / 2) hd hd' rfl rfl
    Metric.isOpen_ball (E := pushField κ l E) (G := pushForm l G) (E' := pushField κ l E')
    (G' := pushForm l G') (by
      rintro ⟨s, y⟩ ⟨hs, rfl : y = 0⟩
      exact Metric.closedBall_subset_ball (half_lt_self hr) (hpt hs))
    (fun s hs => by
      obtain ⟨x, hx, hxs, hxZ⟩ := hst hs
      exact hxs ▸ (hm hx).isRadialData (hE x hxZ))
    (fun s hs => by
      obtain ⟨x, hx, hxs, hxZ⟩ := hst hs
      exact hxs ▸ (hm hx).isRadialData (hE' x hxZ))
    (hend (by rw [abs_neg, abs_of_pos (half_pos hr)])) (hend (abs_of_pos (half_pos hr)))
  let K₀ : Set SpaceTime := Metric.closedBall 0 r ∩ Icc (-(r / 2)) (r / 2) ×ˢ univ
  have hK₀ : IsCompact K₀ :=
    (isCompact_closedBall 0 r).inter_right (isClosed_Icc.prod isClosed_univ)
  have hKe : K₀ ⊆ e.target := inter_subset_left.trans hrt
  obtain ⟨H, h6, h5⟩ := MarkedSurface.exists_homeomorph_implant_of_chart e hK₀ hKe H₀ fun y hy =>
    h2 y fun h => hy ⟨Metric.ball_subset_closedBall h.1, h.2⟩
  have h5 {x} (hx : x ∈ Ω) : κ (H x) = H₀ (κ x) ∧ H x ∈ Ω := (h5 x hx).symm
  have h7 {x} (hx : x ∉ Ω) : H x = x := h6 x (by
    rintro ⟨y, hy, rfl⟩
    exact hx (e.map_target (hKe hy)))
  have h8 {x} (hx : x ∉ e.symm '' K₀) : ∀ᶠ y in 𝓝 x, H y = y := by
    filter_upwards [(hK₀.image_of_continuousOn
      (e.continuousOn_symm.mono hKe)).isClosed.isOpen_compl.mem_nhds hx] with y hy using h6 y hy
  refine ⟨H, fun x => ?_, fun x hx => h7 fun h => hx ⟨(hΩ h).2.1, interior_subset (hΩ h).2.2⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ Ω
    · rw [(hm (h5 hx).2).mem_iff.self_of_nhds.1, (hm hx).mem_iff.self_of_nhds.1, (h5 hx).1]
      exact h1 (κ x)
    · rw [h7 hx]
  · by_cases hxΩ : x ∈ Ω
    · have h9 := (hm (h5 hxΩ).2).isLocalDiffeomorphAt_inverse
      rw [(h5 hxΩ).1] at h9
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (((hm hxΩ).isLocalDiffeomorphAt.comp (g := H₀) _ _
          (h3 _ fun h => hx ((hm hxΩ).mem_iff.self_of_nhds.2.2 h))).comp (g := l) _ _ h9) ?_
      filter_upwards [hΩo.mem_nhds hxΩ] with y hy
      rw [Function.comp_apply, Function.comp_apply, ← (h5 hy).1, (hm (h5 hy).2).apply_eq]
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl 𝓘(ℝ, SpaceTime) SpaceTime ∞).isLocalDiffeomorph x)
        ((h8 ?_).mono fun y hy => hy.symm)
      rintro ⟨y, hy, rfl⟩
      exact hxΩ (e.map_target (hKe hy))
  · by_cases hxe : x ∈ e.symm '' K₀
    · obtain ⟨y, hy, hyx⟩ := hxe
      have hxΩ : x ∈ Ω := hyx ▸ e.map_target (hKe hy)
      have hκx : κ x = y := hyx ▸ e.right_inv (hKe hy)
      have hy0 : y = (y.1, 0) :=
        Prod.ext rfl (hκx ▸ (hm hxΩ).mem_iff.self_of_nhds.2.1 hx.1)
      obtain ⟨h9, h10⟩ := h4 y.1 hy.2.1
      refine ⟨e.injOn (h5 hxΩ).2 hxΩ ((h5 hxΩ).1.trans ?_), fun ψ m ψ' m' h h' hψ hψ' => ?_⟩
      · rw [hκx, hy0, h9, ← hy0, ← hκx]
        rfl
      obtain ⟨g, hg0, hg, hc⟩ := h10 (κ ∘ ψ) m (κ ∘ ψ') m'
        (by rw [Function.comp_apply, h, hκx, ← hy0]) (by rw [Function.comp_apply, h', hκx, ← hy0])
        ((h.symm ▸ hm hxΩ : IsSeamModel S Z κ l d (ψ 0)).isNormalFrame hψ)
        ((h'.symm ▸ hm hxΩ : IsSeamModel S Z κ l d (ψ' 0)).isNormalFrame hψ')
      refine ⟨g, hg0, hg, ?_⟩
      have h11 : Tendsto g (𝓝 0) (𝓝 0) := by
        simpa only [ContinuousAt, hg0] using hg.contMDiffAt.continuousAt
      filter_upwards [hc, hψ.tendsto_seamChart.eventually (hΩo.mem_nhds (h.symm ▸ hxΩ)),
        (hψ'.tendsto_seamChart.comp h11).eventually (hΩo.mem_nhds (h'.symm ▸ hxΩ))]
        with q h12 h13 h14
      exact e.injOn h14 (h5 h13).2 (h12.trans (h5 h13).1.symm)
    · refine ⟨(h8 hxe).self_of_nhds, fun ψ m ψ' m' h h' hψ hψ' => ?_⟩
      have h9 := he x hx fun ⟨hxΩ, h9⟩ => hxe ⟨κ x, ⟨?_, ?_, trivial⟩, (hm hxΩ).apply_eq⟩
      · obtain ⟨g, hg0, hg, hc⟩ := (hψ.congr (h.symm ▸ h9)).isFoldMap_id hψ' (h.trans h'.symm)
        refine ⟨g, hg0, hg, ?_⟩
        filter_upwards [hc, hψ.tendsto_seamChart.eventually (h.symm ▸ h8 hxe)] with q h10 h11
        exact h10.trans h11.symm
      · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hr.le) h9)
      · exact abs_le.1 ((norm_fst_le _).trans (mem_ball_zero_iff.1 h9).le)

/-- **Seams are unique.**  Two radial data which agree off a compact set differ by a homeomorphism
which moves only points near the seam and keeps `S`. -/
theorem exists_homeomorph_isFoldMap (hZ : IsClosed Z) (hK : IsCompact K) (hO : IsOpen O)
    (hKO : Z ∩ K ⊆ O) (hs : ∀ z ∈ Z ∩ K, IsSeamAt S Z z)
    (h : ∀ z ∈ Z ∩ K, IsRadialData S Z E G z) (h' : ∀ z ∈ Z ∩ K, IsRadialData S Z E' G' z)
    (hE : ∀ z ∈ Z ∩ frontier K, ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p) :
    ∃ H : SpaceTime ≃ₜ SpaceTime, (∀ x, H x ∈ S ↔ x ∈ S) ∧ (∀ x, x ∉ O ∩ K → H x = x) ∧
      (∀ x ∉ Z, IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ H x) ∧
      ∀ z ∈ Z ∩ K, H z = z ∧ ∀ ψ m ψ' m', ψ 0 = z → ψ' 0 = z → IsNormalFrame S Z E G ψ m →
        IsNormalFrame S Z E' G' ψ' m' → IsFoldMap H ψ m ψ' m' := by
  have h1 : IsClosed {z | ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p}ᶜ :=
    (isOpen_setOfPred_eventually_nhds).isClosed_compl
  obtain ⟨W, -, hW, h2⟩ := ((hK.inter_left hZ).inter_right h1).induction_on
    (p := fun T => ∃ W, IsOpen W ∧ T ⊆ W ∧ IsGood S Z K O W)
    ⟨∅, isOpen_empty, subset_rfl, fun E G E' G' _ _ he =>
      ⟨_, isMove_refl fun z hz => he z hz (notMem_empty z)⟩⟩
    (fun T T' hT ⟨W, hW, h1, h2⟩ => ⟨W, hW, hT.trans h1, h2⟩)
    (fun T T' ⟨W, hW, h1, h2⟩ ⟨W', hW', h1', h2'⟩ => ⟨W ∪ W', hW.union hW',
      union_subset_union h1 h1', h2.union hZ hK hs hW hW' h2'⟩) fun z hz => by
      have h2 : z ∈ interior K :=
        by_contra fun h2 => hz.2 (hE z ⟨hz.1.1, subset_closure hz.1.2, h2⟩)
      obtain ⟨W, hW, hzW, h3⟩ := exists_isGood (hs z hz.1) h2 hO (hKO hz.1)
      exact ⟨W, nhdsWithin_le_nhds (hW.mem_nhds hzW), W, hW, subset_rfl, h3⟩
  exact h2 E G E' G' h h' fun z hz hzW => by_contra fun h3 => hzW (hW ⟨hz, h3⟩)

end FoamBifolds
