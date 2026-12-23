/-
Lemmas only: every link has an exterior with a meridian sheet.
-/
import Canon.Bridge.Proofs.TuraevViro.TubesExterior
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceAngle
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExterior
import Canon.Lemmas.Knot.GreatCircleFix
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.GeneralPosition

/-!
# The exterior of a link with a meridian sheet exists

For tubes adapted to a disc coordinate of the link, the angle of the coordinate is made a sheet
of the exterior by a turn that vanishes in the tubes of radius two, so that it remains the angle
of the discs near the edge.

## Main results

* `FloerLinks.Detection.exists_isLinkExterior`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FloerLinks.Detection

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A function on the sphere whose restriction to a disc of a tube is regular is regular. -/
theorem surjective_mfderiv_of_disc (T : Knot.Tube L) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : SphereThree → V} {i : Fin n} {z : Circle} {w : ℂ} {D : ℂ →L[ℝ] V}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g)
    (hD : HasFDerivAt (fun v => g (T.circleTube i (z, v))) D w) (hDs : Surjective D) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g (T.circleTube i (z, w))) := fun y => by
  obtain ⟨v, hv⟩ := hDs y
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => T.circleTube i (z, v)) w :=
    ((T.isLocalDiffeomorph_circleTube i).contMDiff.mdifferentiableAt (by simp)).comp w
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h := mfderiv_comp w (hg.mdifferentiableAt (by simp)) hc
  rw [show g ∘ (fun v : ℂ => T.circleTube i (z, v)) = fun v => g (T.circleTube i (z, v)) from rfl,
    hD.hasMFDerivAt.mfderiv] at h
  exact ⟨_, (congrArg (fun A => A v) h).symm.trans hv⟩

/-- Where a map is the angle of a disc of a tube, its imaginary part is regular at a positive real
place. -/
theorem mfderiv_im_ne_zero_of_angle (T : Knot.Tube L) {φ : SphereThree → ℂ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {i : Fin n} {z : Circle} {r : ℝ} (hr : 0 < r)
    (hev : ∀ᶠ v in 𝓝 (r : ℂ), φ (T.circleTube i (z, v)) = v / (‖v‖ : ℂ)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) (T.circleTube i (z, (r : ℂ))) ≠ 0 := fun h0 => by
  have hn : HasFDerivAt (fun v : ℂ => ‖v‖⁻¹) (fderiv ℝ (fun v : ℂ => ‖v‖⁻¹) r) (r : ℂ) :=
    (((contDiffAt_norm ℝ (n := 1) (by exact_mod_cast hr.ne')).differentiableAt one_ne_zero).inv
      (by simp [hr.ne'])).hasFDerivAt
  have hd : HasFDerivAt (fun v : ℂ => v.im / ‖v‖) (r⁻¹ • Complex.imCLM) (r : ℂ) := by
    refine (Complex.imCLM.hasFDerivAt.mul hn).congr_fderiv ?_
    ext v
    simp [abs_of_pos hr]
  obtain ⟨v, hv⟩ := surjective_mfderiv_of_disc T (Complex.imCLM.contDiff.contMDiff.comp hφ)
    (hd.congr_of_eventuallyEq (hev.mono fun v hv => by
      show (φ (T.circleTube i (z, v))).im = _
      rw [hv, Complex.div_ofReal_im]))
    (fun y => ⟨⟨0, r * y⟩, by simp [hr.ne']⟩) (1 : ℝ)
  have h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ φ) (T.circleTube i (z, (r : ℂ))) = 0 := h0
  rw [h] at hv
  exact zero_ne_one' ℝ hv

/-- At the unit torus a height that is the squared radius less one and a map that is the angle of
the discs are transverse. -/
theorem surjective_mfderiv_height_im (T : Knot.Tube L) {E : Piece SphereThree}
    {φ : SphereThree → ℂ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hH : ∀ i z, ∀ w : ℂ, ‖w‖ < 2 → E.height (T.circleTube i (z, w)) = ‖w‖ ^ 2 - 1)
    {i : Fin n} {z : Circle}
    (hev : ∀ᶠ v in 𝓝 (1 : ℂ), φ (T.circleTube i (z, v)) = v / (‖v‖ : ℂ)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (E.height y, (φ y).im))
      (T.circleTube i (z, 1))) := by
  have hd : HasFDerivAt (fun v : ℂ => (‖v‖ ^ 2 - 1, v.im / ‖v‖))
      (((2 : ℝ) • Complex.reCLM).prod Complex.imCLM) (1 : ℂ) := by
    have h1 : HasFDerivAt (fun v : ℂ => ‖v‖ ^ 2 - 1) ((2 : ℝ) • Complex.reCLM) (1 : ℂ) := by
      refine ((hasStrictFDerivAt_norm_sq (1 : ℂ)).hasFDerivAt.sub_const 1).congr_fderiv ?_
      ext v
      simp [Complex.inner, two_mul]
    have hn : HasFDerivAt (fun v : ℂ => ‖v‖⁻¹) (fderiv ℝ (fun v : ℂ => ‖v‖⁻¹) 1) (1 : ℂ) :=
      (((contDiffAt_norm ℝ one_ne_zero).differentiableAt one_ne_zero).inv (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun v : ℂ => v.im / ‖v‖) Complex.imCLM (1 : ℂ) := by
      refine (Complex.imCLM.hasFDerivAt.mul hn).congr_fderiv ?_
      ext v
      simp
    exact h1.prodMk h2
  refine surjective_mfderiv_of_disc T
    (E.isCompactSide.contMDiff.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp hφ))
    (hd.congr_of_eventuallyEq ?_) fun y => ⟨⟨y.1 / 2, y.2⟩, ?_⟩
  · filter_upwards [hev, (isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(1 : ℂ)‖ < 2 by norm_num)] with v hv hv2
    show (E.height (T.circleTube i (z, v)), (φ (T.circleTube i (z, v))).im) = _
    rw [hH i z v hv2, hv, Complex.div_ofReal_im]
  · simp
    ring_nf

/-- A smooth map of the plane that is the angle where the norm is at least a half. -/
theorem exists_contDiff_angle :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ ∀ v : ℂ, 1 / 2 ≤ ‖v‖ → g v = v / (‖v‖ : ℂ) := by
  let η : ℝ → ℝ := fun s => Real.smoothTransition (8 * s - 1)
  have hden : ∀ v : ℂ, 0 < ‖v‖ ^ 2 + (1 - η (‖v‖ ^ 2)) := fun v => by
    rcases (sq_nonneg ‖v‖).eq_or_lt with h | h
    · rw [← h]
      norm_num [η, Real.smoothTransition.zero_of_nonpos]
    · exact add_pos_of_pos_of_nonneg h (sub_nonneg.2 (Real.smoothTransition.le_one _))
  refine ⟨fun v => (√(‖v‖ ^ 2 + (1 - η (‖v‖ ^ 2))))⁻¹ • v, ?_, fun v hv => ?_⟩
  · have hn : ContDiff ℝ ∞ fun v : ℂ => ‖v‖ ^ 2 := contDiff_norm_sq ℝ
    exact (((hn.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hn).sub contDiff_const)))).sqrt fun v => (hden v).ne').inv fun v =>
        (Real.sqrt_pos.2 (hden v)).ne').smul contDiff_id
  · show (√(‖v‖ ^ 2 + (1 - η (‖v‖ ^ 2))))⁻¹ • v = _
    rw [show η (‖v‖ ^ 2) = 1 from Real.smoothTransition.one_of_one_le (by nlinarith), sub_self,
      add_zero, Real.sqrt_sq (norm_nonneg v), Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]

/-- The exterior of the tubes of a link as a piece with nothing to fill and the whole edge in
`R₊`. -/
theorem exists_exteriorPiece (T : Knot.Tube L) :
    ∃ E : Piece SphereThree, E.side = (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧
      (∀ i z, ∀ w : ℂ, ‖w‖ < 2 → E.height (T.circleTube i (z, w)) = ‖w‖ ^ 2 - 1) ∧
      (∀ x, (∀ i, x ∉ T.circleTube i '' (univ ×ˢ ball 0 2)) → 1 ≤ E.height x) ∧
      (∀ x, E.sign x = 2) ∧ E.filled = ∅ := by
  classical
  let ψ : ℂ → ℝ := fun w => (‖w‖ ^ 2 - 2) * (1 - Real.smoothTransition (‖w‖ ^ 2 - 4))
  have hψ : ContDiff ℝ ∞ ψ := ((contDiff_norm_sq ℝ).sub contDiff_const).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_norm_sq ℝ).sub contDiff_const)))
  have hψ0 : ∀ p ∉ (univ ×ˢ closedBall 0 3 : Set (Circle × ℂ)), ψ p.2 = 0 := fun p hp => by
    have h3 : 3 < ‖p.2‖ := by simpa using hp
    simp [ψ, Real.smoothTransition.one_of_one_le (show 1 ≤ ‖p.2‖ ^ 2 - 4 by nlinarith)]
  let H : SphereThree → ℝ := fun x =>
    1 + ∑ i, extend (T.circleTube i) (fun p : Circle × ℂ => ψ p.2) (0 : SphereThree → ℝ) x
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    contMDiff_const.add (ContMDiff.sum fun i _ => Manifold.contMDiff_extend_zero
      (T.isLocalDiffeomorph_circleTube i) (T.injective_circleTube i)
      (hψ.contMDiff.comp contMDiff_snd) (isCompact_univ.prod (isCompact_closedBall _ _)) hψ0)
  have hHT : ∀ i p, H (T.circleTube i p) = 1 + ψ p.2 := fun i p => by
    refine congrArg (1 + ·) ((Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans
      ((T.injective_circleTube i).extend_apply _ _ p))
    exact extend_apply' _ _ _ fun h =>
      disjoint_left.1 (T.disjoint_range_circleTube hj) h (mem_range_self p)
  have hψ2 : ∀ w : ℂ, ‖w‖ < 2 → 1 + ψ w = ‖w‖ ^ 2 - 1 := fun w hw => by
    simp [ψ, Real.smoothTransition.zero_of_nonpos
      (show ‖w‖ ^ 2 - 4 ≤ 0 by nlinarith [norm_nonneg w])]
    ring
  have hout : ∀ x, (∀ i, x ∉ T.circleTube i '' (univ ×ˢ ball 0 2)) → 1 ≤ H x := fun x hx => by
    by_cases h : ∃ i, x ∈ range (T.circleTube i)
    · obtain ⟨i, p, rfl⟩ := h
      have hp : 2 ≤ ‖p.2‖ :=
        not_lt.1 fun h => hx i ⟨p, ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩
      rw [hHT]
      exact le_add_of_nonneg_right <| mul_nonneg (by nlinarith)
        (sub_nonneg.2 (Real.smoothTransition.le_one _))
    · push Not at h
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by
        rw [extend_apply' _ _ _ fun hh => h i hh, Pi.zero_apply])
  have hside : {x | 0 ≤ H x} = (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ := by
    refine Set.ext fun x => ⟨fun (h : 0 ≤ H x) hx => ?_, fun h => ?_⟩
    · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hx
      rw [mem_ball_zero_iff] at hp
      rw [hHT, hψ2 _ (by linarith)] at h
      nlinarith [norm_nonneg p.2]
    · by_cases hx : ∃ i, x ∈ T.circleTube i '' (univ ×ˢ ball 0 2)
      · obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := hx
        show 0 ≤ H (T.circleTube i p)
        rw [hHT, hψ2 _ (mem_ball_zero_iff.1 hp)]
        nlinarith [not_lt.1 fun h' =>
          h (mem_iUnion.2 ⟨i, p, ⟨trivial, mem_ball_zero_iff.2 h'⟩, rfl⟩)]
      · push Not at hx
        exact zero_le_one.trans (hout x hx)
  have hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0 := fun x hx h0 => by
    obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : ∃ i, x ∈ T.circleTube i '' (univ ×ˢ ball 0 2) := by
      by_contra! h
      linarith [hout x h]
    rw [mem_ball_zero_iff] at hw
    rw [hHT, hψ2 _ hw] at hx
    have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    have hD : HasFDerivAt (fun v => H (T.circleTube i (z, v))) ((2 : ℝ) • innerSL ℝ w) w := by
      have h : HasFDerivAt (fun v : ℂ => ‖v‖ ^ 2 - 1) ((2 : ℝ) • innerSL ℝ w) w := by
        simpa [two_smul] using (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const 1
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with v hv
      rw [hHT, hψ2 _ hv]
    obtain ⟨v, hv⟩ := surjective_mfderiv_of_disc T hH hD (fun y => ⟨(y / 2) • w, by
      show (2 : ℝ) • (inner ℝ w ((y / 2) • w)) = y
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw1, smul_eq_mul]
      ring⟩) (1 : ℝ)
    rw [h0] at hv
    exact zero_ne_one' ℝ hv
  have hconn : IsConnected {x | 0 ≤ H x} := by
    have he : (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1)) = T.openTube :=
      iUnion_congr fun i => by
        conv_rhs => rw [← T.circleTube_comp_exp i, image_comp, prodMap_image_prod, image_id,
          image_univ, Circle.exp_surjective.range_eq]
    rw [hside, he]
    exact isConnected_iff_connectedSpace.2
      (have := T.pathConnectedSpace_linkExterior; inferInstanceAs (ConnectedSpace T.exterior))
  exact ⟨{
      height := H
      sign := fun _ => 2
      filled := ∅
      isCompactSide := ⟨hH, hreg, (isClosed_le continuous_const hH.continuous).isCompact⟩
      contMDiff_sign := contMDiff_const
      transverse := fun _ _ h => absurd h (by norm_num)
      isConnected := hconn
      filled_subset := empty_subset _
      filled_components := fun _ h => absurd h (notMem_empty _) },
    hside, fun i z w hw => (hHT i (z, w)).trans (hψ2 w hw), hout, fun _ => rfl, rfl⟩

/-- **The exterior of a link with a meridian sheet exists.** -/
theorem exists_isLinkExterior
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ (T : Knot.Tube L) (E : Piece SphereThree) (φ : SphereThree → ℂ),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        IsLinkExterior L T.circleTube E φ := by
  classical
  obtain ⟨T, Φ, hT, hΦ, hΦT, hΦ1⟩ := exists_discCoordinate L
  obtain ⟨g, hg, hgv⟩ := exists_contDiff_angle
  obtain ⟨E, hside, hheight, hone, hsign, hfill⟩ := exists_exteriorPiece T
  obtain ⟨E₂, hside₂, hheight₂, hone₂, hsign₂, hfill₂⟩ :=
    exists_exteriorPiece (T.scale 2 two_ne_zero)
  set T₂ := T.scale 2 two_ne_zero
  have hT₂ : ∀ i z (v : ℂ), T₂.circleTube i (z, v) = T.circleTube i (z, 2 * v) := fun _ _ _ => by
    simp [T₂, Knot.Tube.circleTube, Knot.Tube.scale_apply]
  have hn2 : ∀ v : ℂ, ‖(2 : ℂ) * v‖ = 2 * ‖v‖ := fun v => by
    rw [norm_mul, Complex.norm_two]
  set φ₀ : SphereThree → ℂ := g ∘ Φ
  have hφ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ₀ := hg.contMDiff.comp hΦ
  have hband : ∀ i z, ∀ w : ℂ, 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 9 / 4 →
      φ₀ (T.circleTube i (z, w)) = w / (‖w‖ : ℂ) := fun i z w h1 h2 => by
    show g (Φ _) = _
    rw [hΦT i z w h2, hgv w h1]
  have hsub : ∀ x, 0 ≤ E₂.height x → x ∉ ⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1) :=
    fun x hx h => by
      obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
      refine hside₂.subset hx (mem_iUnion.2 ⟨i, (z, w / 2), ⟨trivial, ?_⟩, ?_⟩)
      · rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_div, Complex.norm_two]
        linarith
      · rw [hT₂, mul_div_cancel₀ _ two_ne_zero]
  have hnorm : ∀ x, x ∉ ⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1) → ‖φ₀ x‖ = 1 := fun x hx => by
    have h1 := hΦ1 x hx
    show ‖g (Φ x)‖ = 1
    rw [hgv _ (by linarith), norm_div, Complex.norm_real, norm_norm,
      div_self (by linarith : ‖Φ x‖ ≠ 0)]
  obtain ⟨d, hd, hd0, hturn⟩ := E₂.exists_isSheet_turn hφ₀ (fun x hx => hnorm x (hsub x hx))
    (fun x hx h1 => by
      obtain ⟨i, ⟨z, v⟩, ⟨-, hv⟩, rfl⟩ : ∃ i, x ∈ T₂.circleTube i '' (univ ×ˢ ball 0 2) := by
        by_contra! h
        linarith [hone₂ x h]
      rw [mem_ball_zero_iff] at hv
      rw [hheight₂ i z v hv] at hx
      have hv1 : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
      have he : ∀ u : ℂ, 1 / 2 < ‖u‖ → ‖u‖ < 9 / 8 →
          φ₀ (T₂.circleTube i (z, u)) = u / (‖u‖ : ℂ) := fun u h1 h2 => by
        rw [hT₂, hband i z _ (by rw [hn2]; linarith) (by rw [hn2]; linarith), hn2,
          Complex.ofReal_mul, Complex.ofReal_ofNat, mul_div_mul_left _ _ two_ne_zero]
      obtain rfl : v = 1 := by
        rw [he v (by linarith) (by linarith), hv1, Complex.ofReal_one, div_one] at h1
        exact h1
      refine surjective_mfderiv_height_im T₂ hφ₀ hheight₂ ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show (1 / 2 : ℝ) < ‖(1 : ℂ)‖ by norm_num), (isOpen_lt continuous_norm
          continuous_const).mem_nhds (show ‖(1 : ℂ)‖ < 9 / 8 by norm_num)] with u h1 h2
      exact he u h1 h2)
    (fun x _ h => absurd ((hsign₂ x).symm.trans h) two_ne_zero)
    (fun x h => absurd (hfill₂ ▸ h) (notMem_empty x))
  -- the turn, cut off inside the tubes of radius two
  set d' : SphereThree → ℝ := fun x => if 0 ≤ E₂.height x then d x else 0
  have hd'0 : ∀ x, E₂.height x ≤ 0 → d' =ᶠ[𝓝 x] 0 := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · filter_upwards [(isOpen_lt E₂.continuous_height continuous_const).mem_nhds h] with y hy
      exact if_neg hy.not_ge
    · filter_upwards [hd0 x h] with y hy
      show ite _ _ _ = (0 : ℝ)
      rw [hy]
      exact ite_self _
  have hd'1 : ∀ x, 0 < E₂.height x → d' =ᶠ[𝓝 x] d := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const E₂.continuous_height).mem_nhds hx] with y hy
    exact if_pos (le_of_lt hy)
  have hd' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d' := fun x => (lt_or_ge 0 (E₂.height x)).elim
    (fun h => (hd x).congr_of_eventuallyEq (hd'1 x h))
    fun h => contMDiffAt_const.congr_of_eventuallyEq (hd'0 x h)
  set φ : SphereThree → ℂ := fun x => φ₀ x * (Circle.exp (2 * π * d' x) : ℂ)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ := by
    have he : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * ((Circle.exp (2 * π * p.2) : Circle) : ℂ) := by
      simp only [Circle.coe_exp]
      exact contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_snd)).mul contDiff_const).cexp
    exact he.contMDiff.comp (hφ₀.prodMk_space hd')
  have hlow : ∀ x, E₂.height x ≤ 0 → φ =ᶠ[𝓝 x] φ₀ := fun x hx => (hd'0 x hx).mono fun y hy => by
    show φ₀ y * (Circle.exp (2 * π * d' y) : ℂ) = φ₀ y
    rw [show d' y = 0 from hy]
    simp
  -- the tubes of radius two are below the second exterior
  have hlow2 : ∀ i z, ∀ w : ℂ, ‖w‖ ≤ 2 → E₂.height (T.circleTube i (z, w)) ≤ 0 :=
    fun i z w hw => by
      have e : T.circleTube i (z, w) = T₂.circleTube i (z, w / 2) := by
        rw [hT₂, mul_div_cancel₀ _ two_ne_zero]
      have h2 : ‖w / 2‖ = ‖w‖ / 2 := by rw [norm_div, Complex.norm_two]
      rw [e, hheight₂ i z _ (by linarith), h2]
      nlinarith [norm_nonneg w]
  have hsmall : ∀ x ∈ E.side, E₂.height x ≤ 0 →
      ∃ i z w, x = T.circleTube i (z, w) ∧ 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 := fun x hx hle => by
    obtain ⟨i, ⟨z, v⟩, ⟨-, hv⟩, rfl⟩ : ∃ i, x ∈ T₂.circleTube i '' (univ ×ˢ ball 0 2) := by
      by_contra! h
      linarith [hone₂ x h]
    rw [mem_ball_zero_iff] at hv
    rw [hheight₂ i z v hv] at hle
    refine ⟨i, z, 2 * v, hT₂ i z v, not_lt.1 fun h => hside.subset hx
      (mem_iUnion.2 ⟨i, (z, 2 * v), ⟨trivial, mem_ball_zero_iff.2 h⟩, (hT₂ i z v).symm⟩), ?_⟩
    rw [hn2]
    nlinarith [norm_nonneg v]
  have hangle : ∀ i z, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ ≤ 2 →
      φ (T.circleTube i (z, w)) = w / (‖w‖ : ℂ) := fun i z w h1 h2 => by
    rw [(hlow _ (hlow2 i z w h2)).self_of_nhds, hband i z w h1.le (by linarith)]
  have hev : ∀ i z (w : ℂ), 1 / 2 < ‖w‖ → ‖w‖ ≤ 2 →
      ∀ᶠ v in 𝓝 w, φ (T.circleTube i (z, v)) = v / (‖v‖ : ℂ) := fun i z w h1 h2 => by
    have hc : Continuous fun v : ℂ => T.circleTube i (z, v) :=
      (T.isOpenEmbedding_circleTube i).continuous.comp (by fun_prop)
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hlow _ (hlow2 i z w h2)),
      (isOpen_lt continuous_const continuous_norm).mem_nhds h1,
      (isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖w‖ < 9 / 4 by linarith)] with v hv hv1 hv2
    exact (show φ (T.circleTube i (z, v)) = _ from hv).trans
      (hband i z v (le_of_lt hv1) (le_of_lt hv2))
  have hreal : ∀ i z (w : ℂ), 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → φ (T.circleTube i (z, w)) = 1 →
      w = (‖w‖ : ℂ) := fun i z w h1 h2 h => by
    rw [hangle i z w (by linarith) h2, div_eq_one_iff_eq (by
      exact_mod_cast (zero_lt_one.trans_le h1).ne')] at h
    exact h
  refine ⟨T, E, φ, hT, fun i => T.isOpenEmbedding_circleTube i,
    fun i => T.isLocalDiffeomorph_circleTube i, fun i j h => T.disjoint_range_circleTube h,
    T.range_circleTube_core, hside, hheight, hone, hsign, hfill,
    ⟨hφ, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_,
      fun x _ h => absurd ((hsign x).symm.trans h) two_ne_zero,
      fun x h => absurd (hfill ▸ h) (notMem_empty x)⟩,
    fun i z w h1 h2 => hangle i z w h1 h2.le⟩
  · show ‖φ₀ x * _‖ = 1
    rw [norm_mul, Circle.norm_coe, mul_one, hnorm x (hside.subset hx)]
  · rcases lt_or_ge 0 (E₂.height x) with hpos | hle
    · have hev' : φ =ᶠ[𝓝 x] fun y => φ₀ y * (Circle.exp (2 * π * d y) : ℂ) :=
        (hd'1 x hpos).mono fun y hy => by
          show φ₀ y * (Circle.exp (2 * π * d' y) : ℂ) = _
          rw [hy]
      rw [show (fun y => (φ y).im) = Complex.im ∘ φ from rfl,
        (hev'.fun_comp Complex.im).mfderiv_eq]
      exact hturn.regular x hpos.le (hev'.self_of_nhds.symm.trans h1)
    · obtain ⟨i, z, w, rfl, hw1, hw2⟩ := hsmall x hx hle
      have hw := hreal i z w hw1 hw2 h1
      rw [hw]
      refine mfderiv_im_ne_zero_of_angle T hφ (zero_lt_one.trans_le hw1) ?_
      rw [← hw]
      exact hev i z w (by linarith) hw2
  · obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : ∃ i, x ∈ T.circleTube i '' (univ ×ˢ ball 0 2) := by
      by_contra! h
      linarith [hone x h]
    rw [mem_ball_zero_iff] at hw
    rw [hheight i z w hw] at hx
    have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    obtain rfl : w = 1 := by
      rw [hreal i z w hw1.ge hw.le h1, hw1, Complex.ofReal_one]
    exact surjective_mfderiv_height_im T hφ hheight (hev i z 1 (by norm_num) hw.le)

end FloerLinks.Detection

end
