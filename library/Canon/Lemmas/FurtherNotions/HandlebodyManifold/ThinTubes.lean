/-
Thin half tubes in a 4-manifold with boundary.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.AttachmentMap
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OpenHandle
import Canon.Lemmas.FieldTheoryResults.RTDefect.LineSqueeze

/-!
# Thin half tubes

Half tubes can be squeezed into every neighbourhood of their bands `S¹ × [-1, 1]`, and 2-handles
attached along the old half tubes are also attached along the new ones.

## Main results

* `FurtherNotions.RelativeHandlebody.IsHalfTubeFamily.exists_thin`: thin half tubes.
* `FurtherNotions.RelativeHandlebody.IsTwoHandleAttachment.exists_handles`: the attachment of 2-handles
  depends only on the half tubes near their cores.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The line is squeezed into a bounded segment, and the points up to the distance `c` stay
fixed. -/
theorem exists_lineSqueeze {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ y, 0 < deriv σ y) ∧ (∀ y, |σ y| < c + η) ∧
      ∀ y, |y| ≤ c → σ y = y := by
  obtain ⟨f, hf, hfd, hfm, hfe⟩ := FieldTheoryResults.RTDefect.exists_squeeze (l := -c) (r := c)
    (by linarith) (show 0 < η / (2 * c) by positivity)
  have hσ (y) : HasDerivAt (fun y => 2 * c * f y - c) (2 * c * deriv f y) y :=
    ((hf.differentiable (by simp) y).hasDerivAt.const_mul _).sub_const c
  have e : 2 * c * (η / (2 * c)) = η := by field_simp
  refine ⟨fun y => 2 * c * f y - c, (contDiff_const.mul hf).sub contDiff_const, fun y => ?_,
    fun y => abs_lt.2 ⟨?_, ?_⟩, fun y hy => ?_⟩
  · rw [(hσ y).deriv]
    exact mul_pos (by positivity) (hfd y)
  · have := mul_lt_mul_of_pos_left (hfm y).1 (show 0 < 2 * c by positivity)
    linarith
  · have := mul_lt_mul_of_pos_left (hfm y).2 (show 0 < 2 * c by positivity)
    linarith
  · simp only [hfe y (abs_le.1 hy)]
    field_simp
    ring

/-- The half-space is squeezed into a neighbourhood of a segment in its boundary, which stays
fixed. -/
theorem exists_segmentSqueeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ : EuclideanHalfSpace 3 → EuclideanHalfSpace 3,
      IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ κ ∧ Injective κ ∧ (∃ ε > 0, ∀ w, ‖w.1‖ < ε → κ w = w) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, κ ⟨!₂[0, t, 0], le_rfl⟩ = ⟨!₂[0, t, 0], le_rfl⟩) ∧
      ∀ w, ∃ t ∈ Icc (-1 : ℝ) 1, dist (κ w).1 !₂[0, t, 0] < δ := by
  obtain ⟨a, ha, had, haδ, ha1⟩ := exists_lineSqueeze (show 0 < δ / 4 by positivity)
    (show 0 < δ / 4 by positivity)
  obtain ⟨b, hb, hbd, hbδ, hb1⟩ := exists_lineSqueeze one_pos (show 0 < δ / 2 by positivity)
  have ha0 : a 0 = 0 := ha1 0 (by rw [abs_zero]; positivity)
  have han : ∀ {y}, 0 ≤ y → 0 ≤ a y := fun hy => ha0 ▸ (strictMono_of_deriv_pos had).monotone hy
  have han' : ∀ {y}, y ∈ range a → 0 ≤ y → 0 ≤ invFun a y := by
    rintro _ ⟨y, rfl⟩ hy
    rw [MonotoneInterpolation.invFun_apply had]
    by_contra h
    exact absurd hy (not_le.2 (ha0 ▸ strictMono_of_deriv_pos had (not_le.1 h)))
  let κ : EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := fun w =>
    ⟨!₂[a (w.1 0), b (w.1 1), a (w.1 2)], han w.2⟩
  let κ' : EuclideanHalfSpace 3 → EuclideanHalfSpace 3 := fun w =>
    ⟨!₂[|invFun a (w.1 0)|, invFun b (w.1 1), invFun a (w.1 2)], abs_nonneg _⟩
  let V : Set (EuclideanHalfSpace 3) := {w | w.1 0 ∈ range a ∧ w.1 1 ∈ range b ∧ w.1 2 ∈ range a}
  have hl : ∀ w, κ' (κ w) = w := fun w => Subtype.ext (by
    ext i
    fin_cases i
    · show |invFun a (a (w.1 0))| = w.1 0
      rw [MonotoneInterpolation.invFun_apply had, abs_of_nonneg w.2]
    · exact MonotoneInterpolation.invFun_apply hbd _
    · exact MonotoneInterpolation.invFun_apply had _)
  have hV : IsOpen V := by
    have hc : ∀ i : Fin 3, Continuous fun w : EuclideanHalfSpace 3 => w.1 i := fun i =>
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    exact ((MonotoneInterpolation.isOpen_range_of_deriv_pos ha had).preimage (hc 0)).inter
      (((MonotoneInterpolation.isOpen_range_of_deriv_pos hb hbd).preimage (hc 1)).inter
        ((MonotoneInterpolation.isOpen_range_of_deriv_pos ha had).preimage (hc 2)))
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine ⟨κ, fun w => ⟨{
      toFun := κ
      invFun := κ'
      source := univ
      target := V
      map_source' := fun w _ => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun w _ => hl w
      right_inv' := fun w hw => ?_
      open_source := isOpen_univ
      open_target := hV
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }, mem_univ _, fun _ _ => rfl⟩, LeftInverse.injective hl,
    ⟨min (δ / 4) 1, by positivity, fun w hw => ?_⟩, fun t ht => ?_, fun w => ?_⟩
  · refine Subtype.ext ?_
    ext i
    fin_cases i
    · show a |invFun a (w.1 0)| = w.1 0
      rw [abs_of_nonneg (han' hw.1 w.2), MonotoneInterpolation.apply_invFun hw.1]
    · exact MonotoneInterpolation.apply_invFun hw.2.1
    · exact MonotoneInterpolation.apply_invFun hw.2.2
  · refine (isSmoothDomain_halfSpace.contMDiff_of_comp (ContDiff.contMDiff (f := fun y :
      EuclideanSpace ℝ (Fin 3) => !₂[a (y 0), b (y 1), a (y 2)]) ?_ |>.comp
        contMDiff_val_halfSpace)).contMDiffOn
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact ha.comp (hp 0)
    · exact hb.comp (hp 1)
    · exact ha.comp (hp 2)
  · intro w hw
    have hc : ∀ {σ : ℝ → ℝ}, ContDiff ℝ ∞ σ → (∀ y, 0 < deriv σ y) → ∀ i : Fin 3,
        w.1 i ∈ range σ → ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 3) => invFun σ (y i)) w.1 :=
      fun {σ} hσ hσd i hi => ContDiffAt.comp (g := invFun σ) w.1
        ((MonotoneInterpolation.contDiffOn_invFun hσ hσd).contDiffAt
          ((MonotoneInterpolation.isOpen_range_of_deriv_pos hσ hσd).mem_nhds hi)) (hp i).contDiffAt
    refine (contMDiffAt_of_ambient (F := fun y => !₂[invFun a (y 0), invFun b (y 1),
      invFun a (y 2)]) ?_ ?_).contMDiffWithinAt
    · rw [contDiffAt_euclidean]
      intro i
      fin_cases i
      · exact hc ha had 0 hw.1
      · exact hc hb hbd 1 hw.2.1
      · exact hc ha had 2 hw.2.2
    · filter_upwards [hV.mem_nhds hw] with z hz
      show !₂[|invFun a (z.1 0)|, invFun b (z.1 1), invFun a (z.1 2)] = _
      rw [abs_of_nonneg (han' hz.1 z.2)]
  · have h1 : ∀ i, |w.1 i| < min (δ / 4) 1 := fun i => (PiLp.norm_apply_le w.1 i).trans_lt hw
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact ha1 _ ((h1 0).le.trans (min_le_left _ _))
    · exact hb1 _ ((h1 1).le.trans (min_le_right _ _))
    · exact ha1 _ ((h1 2).le.trans (min_le_left _ _))
  · refine Subtype.ext ?_
    ext i
    fin_cases i
    · exact ha0
    · exact hb1 t (abs_le.2 ht)
    · exact ha0
  · obtain ⟨t, ht, hbt⟩ : ∃ t ∈ Icc (-1 : ℝ) 1, |b (w.1 1) - t| < δ / 2 := by
      have h1 := abs_lt.1 (hbδ (w.1 1))
      rcases le_total (b (w.1 1)) (-1) with h2 | h2
      · exact ⟨-1, by norm_num, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      rcases le_total (b (w.1 1)) 1 with h3 | h3
      · exact ⟨_, ⟨h2, h3⟩, by rw [sub_self, abs_zero]; positivity⟩
      · exact ⟨1, by norm_num, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    refine ⟨t, ht, ?_⟩
    have hsq : ∀ {x : ℝ}, |x| < δ / 2 → x ^ 2 < (δ / 2) ^ 2 := fun h => sq_lt_sq.2 (by
      rwa [abs_of_pos (show 0 < δ / 2 by positivity)])
    have h1 := hsq ((haδ (w.1 0)).trans_eq (by ring))
    have h2 := hsq hbt
    have h3 := hsq ((haδ (w.1 2)).trans_eq (by ring))
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
    show (a (w.1 0) - 0) ^ 2 + (b (w.1 1) - t) ^ 2 + (a (w.1 2) - 0) ^ 2 < δ ^ 2
    rw [sub_zero, sub_zero]
    nlinarith

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X] {n : ℕ}
  {T T' : Fin n → Circle × EuclideanHalfSpace 3 → B} {f : B → X}
  {h : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X}

/-- **Thin half tubes.**  Half tubes can be squeezed into every neighbourhood of their bands. -/
theorem IsHalfTubeFamily.exists_thin (hT : IsHalfTubeFamily T) {U : Set B} (hU : IsOpen U)
    (hTU : ∀ i u, ∀ t ∈ Icc (-1 : ℝ) 1, T i (u, ⟨!₂[0, t, 0], le_rfl⟩) ∈ U) :
    ∃ T' : Fin n → Circle × EuclideanHalfSpace 3 → B, IsHalfTubeFamily T' ∧
      (∀ i, ∃ ε > 0, ∀ u w, ‖w.1‖ < ε → T' i (u, w) = T i (u, w)) ∧
      (∀ i u, ∀ t ∈ Icc (-1 : ℝ) 1,
        T' i (u, ⟨!₂[0, t, 0], le_rfl⟩) = T i (u, ⟨!₂[0, t, 0], le_rfl⟩)) ∧
      ∀ i p, T' i p ∈ U := by
  have key : ∀ i, ∃ δ > 0, ∀ (u : Circle) (w : EuclideanHalfSpace 3), ∀ t ∈ Icc (-1 : ℝ) 1,
      dist w.1 !₂[0, t, 0] < δ → T i (u, w) ∈ U := fun i => by
    have hι : IsInducing (Prod.map id Subtype.val :
      Circle × EuclideanHalfSpace 3 → Circle × EuclideanSpace ℝ (Fin 3)) :=
      IsInducing.id.prodMap IsInducing.subtypeVal
    obtain ⟨O, hO, e⟩ :=
      hι.isOpen_iff.1 (hU.preimage (hT.isLocalDiffeomorph i).contMDiff.continuous)
    let γ : Circle × ℝ → Circle × EuclideanSpace ℝ (Fin 3) := fun p => (p.1, !₂[0, p.2, 0])
    have hγ : Continuous γ := by
      refine continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
      fin_cases j
      · exact continuous_const
      · exact continuous_snd
      · exact continuous_const
    have hK : IsCompact (γ '' (univ ×ˢ Icc (-1) 1)) := (isCompact_univ.prod isCompact_Icc).image hγ
    obtain ⟨δ, hδ, h⟩ := hK.exists_thickening_subset_open hO (by
      rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      exact e.ge (hTU i u t ht : (u, (⟨!₂[0, t, 0], le_rfl⟩ : EuclideanHalfSpace 3)) ∈ _))
    refine ⟨δ, hδ, fun u w t ht hw => e.le ?_⟩
    refine h (mem_thickening_iff.2 ⟨γ (u, t), ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩, ?_⟩)
    simpa [γ, Prod.dist_eq, hδ] using hw
  choose δ hδ hδU using key
  choose κ hκ hκi hκ0 hκ1 hκδ using fun i => exists_segmentSqueeze (hδ i)
  refine ⟨fun i => T i ∘ Prod.map id (κ i), ⟨fun i => ?_, fun i j p q e => ?_⟩, fun i => ?_,
    fun i u t ht => ?_, fun i p => ?_⟩
  · have h := IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph (hκ i)
    exact fun p => (h p).comp _ _ (hT.isLocalDiffeomorph i _)
  · obtain ⟨rfl, e'⟩ := hT.injective _ _ _ _ e
    exact ⟨rfl, (injective_id.prodMap (hκi i)) e'⟩
  · obtain ⟨ε, hε, h⟩ := hκ0 i
    exact ⟨ε, hε, fun u w hw => congrArg (fun w => T i (u, w)) (h w hw)⟩
  · exact congrArg (fun w => T i (u, w)) (hκ1 i t ht)
  · obtain ⟨t, ht, h⟩ := hκδ i p.2
    exact hδU i _ _ t ht h

/-- The attachment of 2-handles depends only on the half tubes near their cores. -/
theorem IsTwoHandleAttachment.exists_handles (hX : IsTwoHandleAttachment T f h)
    (hT' : IsHalfTubeFamily T')
    (he : ∀ i, ∃ ε > 0, ∀ u w, ‖w.1‖ < ε → T' i (u, w) = T i (u, w)) :
    ∃ h', IsTwoHandleAttachment T' f h' := by
  classical
  have hc : attachingCircles T' = attachingCircles T := by
    ext x
    refine exists_congr fun i => exists_congr fun u => ?_
    obtain ⟨ε, hε, e⟩ := he i
    rw [e u ⟨0, le_rfl⟩ (by rwa [norm_zero])]
  let g : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X := fun i p =>
    f (T' i (toTube (handleDiffeomorph p)))
  let h' : Fin n → ℂ × Kirby.UnknotZeroTrace.Disc → X := fun i p =>
    if p.1 = 0 then h i p else g i p
  have h0 : ∀ i v, h' i (0, v) = h i (0, v) := fun i v => if_pos rfl
  have hn : ∀ i p, p.1 ≠ 0 → T' i (toTube (handleDiffeomorph p)) ∉ attachingCircles T :=
    fun i p hp => by
      rw [← hc]
      exact hT'.apply_mem_attachingCircles_iff.not.2 (bowl_ne_zero (norm_ne_zero_iff.2 hp) _)
  refine ⟨h', ⟨fun x hx => hX.isLocalDiffeomorphAt x (hc ▸ hx), hc ▸ hX.injOn, fun i p => ?_,
    fun i u r v hr => ?_, fun i j v w e => hX.cocore_injective i j v w (by rwa [h0, h0] at e), ?_⟩⟩
  · by_cases hp : p.1 = 0
    · obtain ⟨ε, hε, e⟩ := he i
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hX.handle_isLocalDiffeomorph i p) ?_
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds
        (show ‖p.1‖ < ε by rwa [hp, norm_zero])] with q hq
      by_cases hq0 : q.1 = 0
      · exact (if_pos hq0).symm
      · have h1 := hX.handle_eq i (Complex.circleArg q.1) ‖q.1‖ q.2 (norm_pos_iff.2 hq0)
        rw [Complex.norm_mul_circleArg] at h1
        refine (h1.trans (congrArg f (e _ _ ?_).symm)).trans (if_neg hq0).symm
        rw [norm_bowl, abs_norm]
        exact hq
    · have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) (𝓡∂ 4) ∞ (g i) p :=
        (((handleDiffeomorph.isLocalDiffeomorph p).comp _ _
          (isLocalDiffeomorphAt_toTube (p := handleDiffeomorph p) hp)).comp _ _
            (hT'.isLocalDiffeomorph i _)).comp _ _ (hX.isLocalDiffeomorphAt _ (hn i p hp))
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
      filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp] with q hq
      exact (if_neg hq).symm
  · have hu : (r * u : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') u.coe_ne_zero
    refine (if_neg hu).trans (congrArg (fun q => f (T' i q)) (Prod.ext
      (Complex.circleArg_ofReal_mul_coe hr u) ?_))
    show bowl ‖(r : ℂ) * u‖ v.val = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  · rw [hc, hX.compl_image]
    simp only [h0]

end FurtherNotions.RelativeHandlebody

end
