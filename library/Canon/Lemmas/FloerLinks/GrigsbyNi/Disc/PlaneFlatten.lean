/-
A plane of space standard outside a disc is the image of the standard plane under a
diffeomorphism with compact support.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.SphereFromPlane
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Port.Knot.Alexander.Sphere
import Canon.Lemmas.Port.Knot.Alexander.SphereGerm

/-!
# Flattening a plane

By Alexander's theorem the inverted plane is the image of the round sphere, and the germ of the
diffeomorphism at the pole is undone by one keeping the sphere.  Cutting off far away and inverting
again gives a diffeomorphism with compact support that carries the horizontal plane onto the given
one.

## Main results

* `FloerLinks.GrigsbyNi.exists_diffeomorph_image_plane`
* `FloerLinks.GrigsbyNi.exists_diffeomorph_image_plane_of_isRoundable`
-/

open Set Metric Topology Filter Function Bornology
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Port.Alexander

/-- The reversal of the height. -/
def flipHeight : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (ContinuousLinearEquiv.neg ℝ)).toDiffeomorph

/-- The reversal negates the height. -/
theorem flipHeight_apply (p : ℂ × ℝ) : flipHeight p = (p.1, -p.2) := rfl

/-- The reversal keeps the square norm. -/
theorem sqNorm_flipHeight (p : ℂ × ℝ) : sqNorm (flipHeight p) = sqNorm p := by
  simp [flipHeight_apply, sqNorm]

/-- Reversing twice. -/
theorem flipHeight_flipHeight (p : ℂ × ℝ) : flipHeight (flipHeight p) = p := by
  simp [flipHeight_apply]

/-- The round ball is convex. -/
theorem convex_roundBall : Convex ℝ roundBall := by
  intro x (hx : sqNorm x < 1) y (hy : sqNorm y < 1) a b ha hb hab
  show sqNorm (a • x + b • y) < 1
  simp only [sqNorm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  have h1 : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : a * b * (‖x.1‖ - ‖y.1‖) ^ 2 + a * b * (x.2 - y.2) ^ 2 ≥ 0 := by positivity
  obtain rfl : b = 1 - a := by linarith
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]

/-- **The sides agree near the pole.**  If near the pole a sphere agrees with the round one and
the ray below the pole misses it, the inside of the round ball near the pole is inside it. -/
theorem inter_roundBall_subset_image {Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2)
    (hagree : ∀ p ∈ ball south δ, p ∈ Φ '' roundSphere ↔ sqNorm p = 1)
    (hray : ∀ s : ℝ, s < -1 → ((0 : ℂ), s) ∉ Φ '' roundSphere) :
    ball south δ ∩ roundBall ⊆ Φ '' roundBall := by
  -- the ray is outside
  have hR : (fun s : ℝ => ((0 : ℂ), s)) '' Iio (-1) ⊆ Φ '' roundExterior := by
    refine (subset_inside_or_outside (isPreconnected_Iio.image _ (by fun_prop)) ?_).resolve_left
      fun hin => ?_
    · exact disjoint_left.2 fun p ⟨s, hs, e⟩ hp => hray s hs (by simp only at e; rwa [e])
    · have hb : IsBounded (Φ '' roundBall) :=
        ((isBounded_roundBall.isCompact_closure).image Φ.continuous).isBounded.subset
          (image_mono subset_closure)
      obtain ⟨C, hC⟩ := (hb.subset hin).exists_norm_le
      have := hC ((0 : ℂ), -|C| - 2) ⟨-|C| - 2, by simp; linarith [abs_nonneg C], rfl⟩
      rw [Prod.norm_def] at this
      simp only [norm_zero, Real.norm_eq_abs] at this
      have h2 := (le_max_right _ _).trans this
      rw [abs_le] at h2
      linarith [le_abs_self C]
  have hball : ∀ p ∈ ball south δ, ‖p.1‖ < δ ∧ |p.2 + 1| < δ := fun p hp => by
    rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp
    simpa [south, Real.norm_eq_abs] using hp
  -- the exterior near the pole is joined to the ray
  have hext : ∀ q ∈ ball south δ, 1 < sqNorm q → q ∈ Φ '' roundExterior := by
    intro q hq hq1
    obtain ⟨hq1', hq2⟩ := hball q hq
    set t := min q.2 (-1 - δ / 2)
    have ht : t < -1 := (min_le_right _ _).trans_lt (by linarith)
    have htδ : |t + 1| < δ := by
      rw [abs_lt] at hq2 ⊢
      exact ⟨by rcases min_choice q.2 (-1 - δ / 2) with e | e <;> simp only [t, e] <;> linarith,
        by linarith⟩
    have hA : (q.1, t) ∈ ball south δ := by
      rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
      simpa [south, Real.norm_eq_abs] using And.intro hq1' htδ
    have hB : ((0 : ℂ), t) ∈ ball south δ := by
      rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff]
      simpa [south, Real.norm_eq_abs] using And.intro hδ htδ
    set Y := segment ℝ q (q.1, t) ∪ segment ℝ (q.1, t) ((0 : ℂ), t) ∪
      (fun s : ℝ => ((0 : ℂ), s)) '' Iio (-1) with hY
    have hYp : IsPreconnected Y :=
      ((convex_segment q (q.1, t)).isPreconnected.union (q.1, t) (right_mem_segment ℝ _ _)
        (left_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected).union ((0 : ℂ), t)
          (Or.inr (right_mem_segment ℝ _ _)) ⟨t, ht, rfl⟩
          (isPreconnected_Iio.image _ (by fun_prop))
    have hYd : Disjoint Y (Φ '' roundSphere) := by
      refine disjoint_left.2 ?_
      rintro p ((hp | hp) | ⟨s, hs, rfl⟩) hpS
      · have hpb := (convex_ball south δ).segment_subset hq hA hp
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
        have e : a • q + b • (q.1, t) = (q.1, a * q.2 + b * t) := by
          refine Prod.ext ?_ rfl
          show a • q.1 + b • q.1 = q.1
          rw [← add_smul, hab, one_smul]
        rw [e] at hpb hpS
        have h1 : a * q.2 + b * t ≤ q.2 := by
          rw [show a = 1 - b by linarith]
          nlinarith [min_le_left q.2 (-1 - δ / 2)]
        have h2 : q.2 < 0 := by
          rw [abs_lt] at hq2
          linarith
        have h3 : sqNorm (q.1, a * q.2 + b * t) = 1 := (hagree _ hpb).1 hpS
        simp only [sqNorm] at h3 hq1
        nlinarith
      · have hpb := (convex_ball south δ).segment_subset hA hB hp
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
        have h3 := (hagree _ hpb).1 hpS
        have e : (a • (q.1, t) + b • ((0 : ℂ), t) : ℂ × ℝ).2 = t := by
          simp [← add_mul, hab]
        rw [sqNorm, e] at h3
        nlinarith [sq_nonneg ‖(a • (q.1, t) + b • ((0 : ℂ), t) : ℂ × ℝ).1‖]
      · exact hray s hs hpS
    rcases subset_inside_or_outside hYp hYd with h | h
    · obtain ⟨x, hx, hxe⟩ := h (Or.inr ⟨t, ht, rfl⟩)
      obtain ⟨y, hy, hye⟩ := hR ⟨t, ht, rfl⟩
      rw [← hye] at hxe
      exact absurd (show sqNorm y < 1 from Φ.injective hxe ▸ hx) (not_lt.2 (le_of_lt hy))
    · exact h (Or.inl (Or.inl (left_mem_segment ℝ _ _)))
  refine (subset_inside_or_outside ((convex_ball south δ).inter convex_roundBall).isPreconnected
    (disjoint_left.2 fun p hp hpS => (show sqNorm p < 1 from hp.2).ne
      ((hagree p hp.1).1 hpS))).resolve_right fun hout => ?_
  -- otherwise no point near the pole would be inside
  obtain ⟨x, hx, hxs⟩ := (hagree south (mem_ball_self hδ)).2 (by simp [sqNorm, south])
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Φ ((1 - ε) • x) ∈ ball south δ ∧ ε < 1 :=
    ((((Φ.continuous.comp (by fun_prop : Continuous fun ε : ℝ => (1 - ε) • x)).tendsto' 0 south
      (by simp [hxs])).eventually_mem (ball_mem_nhds south hδ)).and
        (eventually_lt_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hεb, hε1⟩, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hin : sqNorm ((1 - ε) • x) < 1 := by
    have hx' : ‖x.1‖ ^ 2 + x.2 ^ 2 = 1 := hx
    have e : sqNorm ((1 - ε) • x) = (1 - ε) ^ 2 * (‖x.1‖ ^ 2 + x.2 ^ 2) := by
      simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    rw [e, hx', mul_one]
    nlinarith [show 0 < ε from hε0]
  rcases lt_trichotomy (sqNorm (Φ ((1 - ε) • x))) 1 with h | h | h
  · obtain ⟨y, hy, hye⟩ := hout ⟨hεb, h⟩
    exact absurd (Φ.injective hye ▸ hy : 1 < sqNorm ((1 - ε) • x)) hin.not_gt
  · obtain ⟨y, hy, hye⟩ := (hagree _ hεb).2 h
    exact hin.ne (Φ.injective hye ▸ hy)
  · obtain ⟨y, hy, hye⟩ := hext _ hεb h
    exact absurd (Φ.injective hye ▸ hy : 1 < sqNorm ((1 - ε) • x)) hin.not_gt

/-- A diffeomorphism fixed near the pole agrees on the ball of square radius four with one of
compact support. -/
theorem exists_compact_support_eqOn (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))
    (hΨ : ∀ᶠ p in 𝓝 south, Ψ p = p) :
    ∃ (Ψ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (C : Set (ℂ × ℝ)), IsCompact C ∧ (∀ p ∉ C, Ψ' p = p) ∧
      ∀ p, sqNorm p ≤ 4 → Ψ' p = Ψ p := by
  let M : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℝ) two_ne_zero)).toContinuousLinearEquiv.trans
      Port.Knot.cylCoord
  have hM : ∀ x, M x = Port.Knot.cylCoord ((2 : ℝ) • x) := fun x => rfl
  let f₀ := (M.toDiffeomorph.trans Ψ).trans M.symm.toDiffeomorph
  have hfi : ∀ x, Injective (fderiv ℝ f₀ x) := fun x => by
    have h := ((f₀.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp x
      (f₀.contDiff.differentiable (by simp) x).hasFDerivAt)
    rw [show ⇑f₀.symm ∘ ⇑f₀ = id from funext f₀.symm_apply_apply] at h
    exact LeftInverse.injective fun v => DFunLike.congr_fun (h.unique (hasFDerivAt_id x)) v
  have hne : ∀ x, (fderiv ℝ f₀ x).det ≠ 0 := fun x h0 => by
    have h' : LinearMap.det (fderiv ℝ f₀ x).toLinearMap = 0 := h0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at h'
    exact h' (LinearMap.ker_eq_bot.2 (hfi x))
  have hx₀ : fderiv ℝ f₀ (M.symm south) = ContinuousLinearMap.id ℝ _ := by
    have hev : ⇑f₀ =ᶠ[𝓝 (M.symm south)] id := by
      have ht : Tendsto M (𝓝 (M.symm south)) (𝓝 south) :=
        M.continuous.tendsto' _ _ (M.apply_symm_apply south)
      filter_upwards [ht.eventually hΨ] with y hy
      show M.symm (Ψ (M y)) = y
      rw [hy, M.symm_apply_apply]
    rw [hev.fderiv_eq, fderiv_id]
  have hdet : 0 < (fderiv ℝ f₀ 0).det := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne 0).symm
    have hc : Continuous fun x => (fderiv ℝ f₀ x).det :=
      ContinuousLinearMap.continuous_det.comp (f₀.contDiff.continuous_fderiv (by simp))
    obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ 0)
      (mem_univ (M.symm south)) hc.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨hlt.le, by rw [hx₀]; simp [ContinuousLinearMap.det]⟩)
    exact hne x hx
  obtain ⟨g, C, hC, hgC, hg⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
    isOpen_univ (subset_univ _) f₀.contDiff.contDiffOn f₀.injective.injOn
    (fun x _ => ⟨hfi x,
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ f₀ x).toLinearMap)).1 (hfi x)⟩) hdet
  refine ⟨(M.symm.toDiffeomorph.trans g).trans M.toDiffeomorph, M '' C, hC.image M.continuous,
    fun p hp => ?_, fun p hp => ?_⟩
  · show M (g (M.symm p)) = p
    rw [hgC _ fun h => hp ⟨_, h, M.apply_symm_apply p⟩, M.apply_symm_apply]
  · show M (g (M.symm p)) = Ψ p
    rw [hg _ (mem_closedBall_zero_iff.2 ?_)]
    · show M (M.symm (Ψ (M (M.symm p)))) = Ψ p
      rw [M.apply_symm_apply, M.apply_symm_apply]
    · have h1 := Port.Knot.sqNorm_cylCoord ((2 : ℝ) • M.symm p)
      rw [← hM, M.apply_symm_apply, norm_smul, mul_pow, Real.norm_two] at h1
      nlinarith [norm_nonneg (M.symm p)]

/-- A closed surface above height `-1/2` that is horizontal outside a ball and inverts to a
roundable sphere is the image of the horizontal plane. -/
theorem exists_diffeomorph_image_plane_of_isRoundable {P : Set (ℂ × ℝ)}
    (hS : IsRoundable (insert south (southInversion '' P))) (hP : IsClosed P) {R : ℝ}
    (hR : ∀ p : ℂ × ℝ, R ≤ ‖p‖ → (p ∈ P ↔ p.2 = 0)) (hlow : ∀ p ∈ P, -(1 / 2) ≤ p.2) :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), G '' (univ ×ˢ {0}) = P ∧
      ∃ K, IsCompact K ∧ ∀ p ∉ K, G p = p := by
  obtain ⟨Φ, hΦ⟩ := hS
  -- the compact part away from the pole
  have hcs : ∀ p ∈ P, p ≠ south := fun p hp e => by
    have := hlow p hp
    rw [e] at this
    norm_num [south] at this
  set K₀ := southInversion '' (P ∩ closedBall 0 R ∪ closedBall (0 : ℂ) R ×ˢ {(0 : ℝ)}) with hK₀
  have hK₀c : IsClosed K₀ := by
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn
      (((isCompact_closedBall _ _).inter_left hP).union
        ((isCompact_closedBall _ _).prod isCompact_singleton)) fun p hp =>
      (contDiffAt_southInversion ?_).continuousAt.continuousWithinAt)
    rcases hp with hp | hp
    · exact hcs p hp.1
    · exact (southInversion_mem_roundSphere hp.2).1
  have hsK : south ∉ K₀ := by
    rintro ⟨p, hp, he⟩
    have hps : p = south := injective_southInversion (he.trans southInversion_south.symm)
    subst hps
    rcases hp with hp | hp
    · exact hcs south hp.1 rfl
    · exact (southInversion_mem_roundSphere hp.2).1 rfl
  obtain ⟨δ₀, hδ₀, hδ₀K⟩ := Metric.isOpen_iff.1 hK₀c.isOpen_compl south hsK
  set δ := min δ₀ (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hagree : ∀ p ∈ ball south δ, p ∈ Φ '' roundSphere ↔ sqNorm p = 1 := by
    intro p hp
    have hpK : p ∉ K₀ := hδ₀K (ball_subset_ball (min_le_left _ _) hp)
    rw [hΦ]
    constructor
    · rintro (rfl | ⟨q, hq, rfl⟩)
      · exact south_mem_roundSphere
      · rcases le_or_gt R ‖q‖ with hq' | hq'
        · exact (southInversion_mem_roundSphere ((hR q hq').1 hq)).2
        · exact absurd ⟨q, Or.inl ⟨hq, mem_closedBall_zero_iff.2 hq'.le⟩, rfl⟩ hpK
    · intro h1
      rcases eq_or_ne p south with rfl | hps
      · exact Or.inl rfl
      have he : (southInversion p).2 = 0 := (southInversion_snd_eq_zero_iff hps).2 h1
      rcases le_or_gt R ‖southInversion p‖ with hz | hz
      · exact Or.inr ⟨_, (hR _ hz).2 he, southInversion_southInversion p⟩
      · refine absurd ⟨southInversion p, Or.inr ⟨?_, he⟩, southInversion_southInversion p⟩ hpK
        exact mem_closedBall_zero_iff.2 ((norm_fst_le _).trans hz.le)
  have hray : ∀ s : ℝ, s < -1 → ((0 : ℂ), s) ∉ Φ '' roundSphere := by
    intro s hs hmem
    rw [hΦ] at hmem
    have hne : (((0 : ℂ), s) : ℂ × ℝ) ≠ south := fun e => hs.ne (congrArg Prod.snd e)
    rcases hmem with e | ⟨q, hq, e⟩
    · exact hne e
    · have h2 := hlow q hq
      rw [show q = southInversion ((0 : ℂ), s) by rw [← e, southInversion_southInversion],
        southInversion_snd hne, sqNorm_sub_south, sqNorm] at h2
      simp only [norm_zero, le_div_iff₀ (show (0 : ℝ) < 0 ^ 2 + (s + 1) ^ 2 by nlinarith)] at h2
      nlinarith
  have hin := inter_roundBall_subset_image hδ (min_le_right _ _) hagree hray
  -- undo the germ at the pole
  set U := flipHeight ⁻¹' ball south δ
  set t := 1 - δ ^ 2 / 8 with ht
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hcap : roundSphere ∩ {p | t ≤ p.2} ⊆ U := by
    rintro p ⟨hp : sqNorm p = 1, hp2 : t ≤ p.2⟩
    simp only [sqNorm] at hp
    have h1 : p.2 ≤ 1 := by nlinarith [sq_nonneg ‖p.1‖]
    show flipHeight p ∈ ball south δ
    rw [mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff, flipHeight_apply]
    simp only [south, Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs]
    refine ⟨lt_of_pow_lt_pow_left₀ 2 hδ.le (by nlinarith), ?_⟩
    rw [abs_lt]
    constructor <;> nlinarith
  obtain ⟨θ, hθS, hθev⟩ := exists_sphere_germ (h := (flipHeight.trans Φ.symm).trans flipHeight)
    (show -1 < t by rw [ht]; nlinarith) (isOpen_ball.preimage flipHeight.continuous) hcap
    (fun p hp => by
      show sqNorm (flipHeight (Φ.symm (flipHeight p))) = 1 ↔ _
      rw [sqNorm_flipHeight, ← sqNorm_flipHeight p, ← hagree _ hp]
      constructor
      · exact fun h => ⟨_, h, Φ.apply_symm_apply _⟩
      · rintro ⟨x, hx, he⟩
        rw [← he, Φ.symm_apply_apply]
        exact hx)
    fun p hp hp1 => by
      show sqNorm (flipHeight (Φ.symm (flipHeight p))) < 1
      rw [← sqNorm_flipHeight p] at hp1
      obtain ⟨x, hx, he⟩ := hin ⟨hp, hp1⟩
      rw [sqNorm_flipHeight, ← he, Φ.symm_apply_apply]
      exact hx
  set Ψ := ((flipHeight.trans θ).trans flipHeight).trans Φ with hΨ
  have hΨsouth : ∀ᶠ p in 𝓝 south, Ψ p = p := by
    have hnorth : flipHeight south ∈ roundSphere ∩ {p | t ≤ p.2} :=
      ⟨(sqNorm_flipHeight south).trans south_mem_roundSphere, by
        show t ≤ -south.2
        rw [south, ht]
        nlinarith⟩
    filter_upwards [(flipHeight.continuous.tendsto south).eventually
      (eventually_nhdsSet_iff_forall.1 hθev _ hnorth)] with p hp
    show Φ (flipHeight (θ (flipHeight p))) = p
    rw [hp]
    show Φ (flipHeight (flipHeight (Φ.symm (flipHeight (flipHeight p))))) = p
    rw [flipHeight_flipHeight, flipHeight_flipHeight, Φ.apply_symm_apply]
  obtain ⟨Ψ', C, hC, hCfix, heq⟩ := exists_compact_support_eqOn Ψ hΨsouth
  have hs4 : ∀ᶠ p in 𝓝 south, Ψ' p = p := by
    filter_upwards [hΨsouth, (contDiff_sqNorm.continuous.tendsto south).eventually_le_const
      (show sqNorm south < 4 by simp [sqNorm, south])] with p hp hp4
    rw [heq p hp4, hp]
  obtain ⟨G, hG, hGK⟩ := exists_diffeomorph_conj_inversion Ψ' hs4 hC hCfix
  refine ⟨G, ?_, hGK⟩
  have hflipS : flipHeight '' roundSphere = roundSphere := by
    refine Subset.antisymm ?_ fun p hp => ⟨flipHeight p, (sqNorm_flipHeight p).trans hp,
      flipHeight_flipHeight p⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (sqNorm_flipHeight p).trans hp
  have hΨS : Ψ' '' roundSphere = insert south (southInversion '' P) := by
    rw [image_congr fun p (hp : p ∈ roundSphere) => heq p (by rw [show sqNorm p = 1 from hp]; norm_num)]
    show (fun p => Φ (flipHeight (θ (flipHeight p)))) '' roundSphere = _
    rw [← image_image (g := fun p => Φ (flipHeight (θ p))) (f := flipHeight), hflipS,
      ← image_image (g := fun p => Φ (flipHeight p)) (f := θ), hθS,
      ← image_image (g := Φ) (f := flipHeight), hflipS, hΦ]
  have hΨs : Ψ' south = south := hs4.self_of_nhds
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    obtain ⟨hps, hpS⟩ := southInversion_mem_roundSphere (p := p) hp
    rw [hG]
    rcases hΨS ▸ mem_image_of_mem Ψ' hpS with e | ⟨y, hy, e⟩
    · exact absurd (Ψ'.injective (e.trans hΨs.symm)) (southInversion_ne_south hps)
    · rw [← e, southInversion_southInversion]
      exact hy
  · intro q hq
    obtain ⟨x, hx, he⟩ := hΨS.symm.subset (Or.inr ⟨q, hq, rfl⟩)
    have hxs : x ≠ south := by
      rintro rfl
      exact hcs q hq (injective_southInversion
        ((he.symm.trans hΨs).trans southInversion_south.symm))
    refine ⟨southInversion x, ⟨mem_univ _, (southInversion_snd_eq_zero_iff hxs).2 hx⟩, ?_⟩
    rw [hG, southInversion_southInversion, he, southInversion_southInversion]

/-- **Flattening a plane.**  An injective immersed plane of space that is horizontal at height
zero outside a disc is the image of the horizontal plane under a diffeomorphism with compact
support. -/
theorem exists_diffeomorph_image_plane {c : ℂ → ℂ × ℝ} (hc : ContDiff ℝ ∞ c)
    (hinj : Injective c) (himm : ∀ z, Injective (fderiv ℝ c z)) {R : ℝ}
    (hR : ∀ z, R ≤ ‖z‖ → c z = (z, 0)) :
    ∃ G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), G '' (univ ×ˢ {0}) = range c ∧
      ∃ K, IsCompact K ∧ ∀ p ∉ K, G p = p := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).image
    (continuous_snd.comp hc.continuous)).isBounded.exists_norm_le
  set s := 2 * |B| + 1 with hs
  have hs0 : 0 < s := by positivity
  let L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
    (LinearEquiv.smulOfUnit (Units.mk0 s hs0.ne')).toContinuousLinearEquiv
  have hLi : ∀ p : ℂ × ℝ, L.symm p = s⁻¹ • p := fun p => by
    rw [L.symm_apply_eq]
    exact (smul_inv_smul₀ hs0.ne' p).symm
  set c' : ℂ → ℂ × ℝ := fun z => L.symm (c (s • z)) with hc'
  have hc's : ContDiff ℝ ∞ c' := L.symm.contDiff.comp (hc.comp (contDiff_const_smul s))
  have himm' : ∀ z, Injective (fderiv ℝ c' z) := fun z => by
    rw [show c' = ⇑L.symm ∘ c ∘ (fun w => s • w) from rfl, (L.symm.hasFDerivAt.comp z
      ((hc.differentiable (by simp) (s • z)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).const_smul s))).fderiv]
    exact L.symm.injective.comp ((himm _).comp (smul_right_injective ℂ hs0.ne'))
  have hlow : ∀ z, -(1 / 2) ≤ (c' z).2 := fun z => by
    have hb : |(c (s • z)).2| ≤ |B| := by
      rcases le_or_gt R ‖s • z‖ with h | h
      · rw [hR _ h]; simp
      · exact (hB _ ⟨s • z, mem_closedBall_zero_iff.2 h.le, rfl⟩).trans (le_abs_self B)
    rw [show (c' z).2 = s⁻¹ * (c (s • z)).2 by simp [c', hLi], inv_mul_eq_div, le_div_iff₀ hs0]
    rw [abs_le] at hb
    linarith
  have hR' : ∀ z, R / s ≤ ‖z‖ → c' z = (z, 0) := fun z hz => by
    have : R ≤ ‖s • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      rw [div_le_iff₀ hs0] at hz
      linarith
    show L.symm (c (s • z)) = (z, 0)
    rw [hR _ this, hLi, Prod.smul_mk, inv_smul_smul₀ hs0.ne', smul_zero]
  have hinj' : Injective c' := fun z z' h =>
    smul_right_injective ℂ hs0.ne' (hinj (L.symm.injective h))
  obtain ⟨f, hf, hfinj, hfimm, hfS⟩ := exists_sphere_of_plane hc's hinj' himm' hR' hlow
  obtain ⟨B', hB'⟩ := ((isCompact_closedBall (0 : ℂ) (R / s)).image
    hc's.continuous).isBounded.exists_norm_le
  have hsplit : range c' = c' '' closedBall 0 (R / s) ∪ {p | R / s ≤ ‖p.1‖ ∧ p.2 = 0} := by
    refine Subset.antisymm ?_ (union_subset (image_subset_range _ _) ?_)
    · rintro _ ⟨z, rfl⟩
      rcases le_or_gt (R / s) ‖z‖ with h | h
      · exact Or.inr (by rw [hR' z h]; exact ⟨h, rfl⟩)
      · exact Or.inl ⟨z, mem_closedBall_zero_iff.2 h.le, rfl⟩
    · rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
      exact ⟨z, hR' z hz⟩
  have hflat : ∀ p : ℂ × ℝ, max B' (R / s) + 1 ≤ ‖p‖ → (p ∈ range c' ↔ p.2 = 0) := fun p hp => by
    rw [hsplit]
    constructor
    · rintro (h | h)
      · linarith [hB' p h, le_max_left B' (R / s)]
      · exact h.2
    · intro h0
      rw [Prod.norm_def, h0, norm_zero, max_eq_left (norm_nonneg _)] at hp
      exact Or.inr ⟨by linarith [le_max_right B' (R / s)], h0⟩
  obtain ⟨G, hG, K, hK, hGK⟩ := exists_diffeomorph_image_plane_of_isRoundable (P := range c')
    (hfS ▸ isRoundable_image_roundSphere hf hfinj hfimm)
    (hsplit ▸ ((isCompact_closedBall _ _).image hc's.continuous).isClosed.union
      ((isClosed_le continuous_const continuous_fst.norm).inter
        (isClosed_eq continuous_snd continuous_const)))
    hflat (forall_mem_range.2 hlow)
  refine ⟨(L.symm.toDiffeomorph.trans G).trans L.toDiffeomorph, ?_, L '' K,
    hK.image L.continuous, fun p hp => ?_⟩
  · show (fun p => L (G (L.symm p))) '' _ = _
    rw [← image_image (g := fun p => L (G p)) (f := L.symm),
      show L.symm '' (univ ×ˢ {(0 : ℝ)}) = univ ×ˢ {(0 : ℝ)} from ?_,
      ← image_image (g := L) (f := G), hG, ← range_comp]
    · exact (Surjective.range_comp (g := c) fun w => ⟨s⁻¹ • w, smul_inv_smul₀ hs0.ne' w⟩)
        |>.symm ▸ by simp [c', Function.comp_def]
    · refine Subset.antisymm ?_ fun p hp => ⟨L p, ⟨mem_univ _, ?_⟩, L.symm_apply_apply p⟩
      · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
        exact ⟨mem_univ _, by simp [hLi, show p.2 = 0 from hp]⟩
      · show s * p.2 = 0
        rw [show p.2 = 0 from hp.2, mul_zero]
  · show L (G (L.symm p)) = p
    rw [hGK _ fun h => hp ⟨_, h, L.apply_symm_apply p⟩, L.apply_symm_apply]

end GrigsbyNi

end FloerLinks
