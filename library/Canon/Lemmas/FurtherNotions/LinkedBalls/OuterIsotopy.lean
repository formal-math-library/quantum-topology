/-
Isotopies of the outer ball that fix its sphere, made trivial near it.
-/
import Canon.Lemmas.FloerLinks.Ball.CollarCoordinates
import Canon.Lemmas.FloerLinks.Ball.CompositeUniqueFlat
import Canon.Lemmas.FloerLinks.Ball.CompositeUniqueFrames
import Canon.Lemmas.FloerLinks.Ball.Straightening
import Canon.Lemmas.FurtherNotions.LinkedBalls.Coordinates
import Canon.Lemmas.FurtherNotions.RadialUnits

/-!
# Isotopies relative to the outer sphere

An isotopy of the outer ball that fixes the points of its sphere and carries one cobordism between
linked balls to another can be replaced by one that is trivial near the sphere, if the two surfaces
agree there: in coordinates in which the surface is a cone near the sphere, the isotopy is continued
by the identity outside the ball, smoothed along the sphere without moving the cone, and squeezed
back into the ball.

## Main results

* `FurtherNotions.LinkedBalls.exists_coord_cone`: coordinates in which a surface is a cone near the
  outer sphere.
* `FurtherNotions.LinkedBalls.exists_flat_family`: the isotopy that is trivial near the sphere.
* `FurtherNotions.LinkedBalls.exists_isotopy_near_outer`: it carries the one surface to the other.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter Manifold FoamCat

noncomputable section

namespace FurtherNotions.LinkedBalls

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {X Y : BallLink}

/-- What holds near the unit sphere holds in a shell around it. -/
theorem exists_shell_of_eventually {p : E4 → Prop} (h : ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), p x) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ x, |‖x‖ - 1| < b → p x := by
  obtain ⟨W, hW, hSW, hp⟩ := eventually_nhdsSet_iff_exists.1 h
  obtain ⟨ε, hε, hεW⟩ := (isCompact_sphere (0 : E4) 1).exists_thickening_subset_open hW hSW
  refine ⟨min ε (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun x hx => hp x (hεW ?_)⟩
  have hx0 : ‖x‖ ≠ 0 := fun h0 => by
    have := hx.trans_le (min_le_right _ _)
    rw [h0] at this
    norm_num at this
  refine mem_thickening_iff.2 ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
  · simp [norm_smul, inv_mul_cancel₀ hx0]
  · have e : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, ← abs_norm x, ← abs_mul, abs_norm,
      sub_mul, one_mul, inv_mul_cancel₀ hx0]
    exact hx.trans_le (min_le_left _ _)

/-- **Conical coordinates.**  In suitable coordinates of the outer ball the surface of a cobordism
is, near the sphere, the cone over the link. -/
theorem exists_coord_cone (f : BallCobordism X Y) :
    ∃ P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space,
      (∀ y, ‖coord P y‖ = 1 ↔ y ∈ (𝓡∂ 4).boundary Y.space) ∧
      ∃ a ∈ Ioo (0 : ℝ) 1, ∀ y, 1 - a < ‖coord P y‖ →
        (y ∈ f.surface.carrier ↔ ‖coord P y‖⁻¹ • coord P y ∈ coord P '' Y.link.carrier) := by
  obtain ⟨φ, hφ⟩ := Y.exists_parametrization'
  obtain ⟨P₀, -, hb₀⟩ := FloerLinks.LinkedBall.exists_diffeomorph_unitBall hφ
  have hbd : ∀ y, ‖coord P₀ y‖ = 1 ↔ y ∈ (𝓡∂ 4).boundary Y.space := fun y => by
    rw [coord, ← hb₀, P₀.apply_symm_apply]
  obtain ⟨ε, c, hε, c1, c2, c3, c4, -, -, c7, -⟩ := f.collar_outer'
  obtain ⟨K, δ, hδ, hδε, hδ1, hKs, hKd, hKd', -, hK, -⟩ :=
    FloerLinks.LinkedBall.exists_collarCoordinates (σ := -1) (Or.inr rfl) (contMDiff_coord P₀)
      (injective_coord P₀) (bijective_mfderiv_coord P₀) hε c1 c2 c3
  have hK0 : ∀ p : sphere (0 : E4) 1, K p = coord P₀ (c (p, 0)) := fun p => by
    simpa using (hK p 0 ⟨le_rfl, hδ⟩).2
  have hc0 : ∀ p, c (p, 0) ∈ (𝓡∂ 4).boundary Y.space := fun p =>
    c4.le (mem_image_of_mem c ⟨mem_univ _, rfl⟩)
  -- a point of the sphere is the foot of a collar line
  have hfoot : ∀ u : E4, ‖u‖ = 1 → ∃ p : sphere (0 : E4) 1, coord P₀ (c (p, 0)) = u := by
    intro u hu
    have hu' : coord P₀ (point P₀ u) = u := coord_point P₀ hu.le
    obtain ⟨⟨p, τ⟩, ⟨-, hτ⟩, hq⟩ := c4.ge ((hbd (point P₀ u)).1 (by rw [hu', hu]))
    obtain rfl : τ = 0 := hτ
    exact ⟨p, by rw [hq, hu']⟩
  have hKS : K '' sphere (0 : E4) 1 = sphere (0 : E4) 1 := by
    refine Subset.antisymm ?_ fun u hu => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_sphere_zero_iff_norm.2 ((congrArg norm (hK0 ⟨p, hp⟩)).trans ((hbd _).2 (hc0 _)))
    · obtain ⟨p, hp⟩ := hfoot u (mem_sphere_zero_iff_norm.1 hu)
      exact ⟨p, p.2, (hK0 p).trans hp⟩
  have hKin : ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), ‖x‖ ≤ 1 → ‖K x‖ ≤ 1 := by
    have ho : IsOpen {x : E4 | 1 - δ < ‖x‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhdsSet.2 fun x hx => by
      rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
      linarith] with x hx h1
    have h0 : 0 < ‖x‖ := by
      have : 1 - δ < ‖x‖ := hx
      linarith
    have hp : ‖x‖⁻¹ • x ∈ sphere (0 : E4) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (norm_pos_iff.1 h0))
    have h := (hK ⟨_, hp⟩ (1 - ‖x‖) ⟨by linarith, by linarith [show 1 - δ < ‖x‖ from hx]⟩).2
    rw [neg_one_mul, neg_sub, add_sub_cancel, smul_smul, mul_inv_cancel₀ h0.ne', one_smul] at h
    rw [h]
    exact norm_coord_le P₀ _
  obtain ⟨Θ, s, hΘ, hΘf, hΘb, -, hs, hgerm⟩ := FloerLinks.LinkedBall.exists_straightening
    (G := OpenPartialHomeomorph.refl E4) (Kf := K) (Kg := OpenPartialHomeomorph.refl E4)
    (subset_univ _) contDiffOn_id contDiffOn_id hKs hKd hKd' hKS hKin (subset_univ _) contDiffOn_id
    contDiffOn_id rfl (Eventually.of_forall fun x hx => by simpa using hx) (r := 1 / 2)
    (by norm_num)
  obtain ⟨ψ, -, hψ⟩ := exists_isotopy_of_family P₀ hΘ hΘb
  set P := P₀.trans (ψ 1).symm with hPdef
  have hP : ∀ y, coord P y = Θ 1 (coord P₀ y) := fun y => hψ 1 y
  have hbdP : ∀ y, ‖coord P y‖ = 1 ↔ y ∈ (𝓡∂ 4).boundary Y.space := fun y => by
    rw [← hbd, hP]
    refine ⟨fun h => ?_, fun h => by rw [hΘf 1 _ (mem_sphere_zero_iff_norm.2 h), h]⟩
    rwa [(hΘ.bijective 1).1 (hΘf 1 _ (mem_sphere_zero_iff_norm.2 h))] at h
  obtain ⟨b, hb, hbg⟩ := exists_shell_of_eventually hgerm
  have hline : ∀ (p : sphere (0 : E4) 1), ∀ τ ∈ Ico 0 (min b δ),
      coord P (c (p, τ)) = (1 - τ) • coord P₀ (c (p, 0)) := fun p τ hτ => by
    have hp := mem_sphere_zero_iff_norm.1 p.2
    have hτb : τ < b := hτ.2.trans_le (min_le_left _ _)
    have h1 : 0 < 1 - τ := by linarith [hb.2]
    have h := (hK p τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩).2
    rw [neg_one_mul, ← sub_eq_add_neg] at h
    have hg := (hbg ((1 - τ) • (p : E4)) (by
      rw [norm_smul, hp, mul_one, Real.norm_of_nonneg h1.le, abs_lt]
      constructor <;> linarith [hτ.1, hb.1])).2.2.2.2.2
    rw [hP, ← h, ← hK0]
    refine hg.trans ?_
    show FloerLinks.LinkedBall.radialExtension s _ = _
    rw [FloerLinks.LinkedBall.radialExtension_smul s h1,
      FloerLinks.LinkedBall.radialExtension_of_norm_eq_one s hp]
    exact congrArg _ (hs p p.2)
  have hline0 : ∀ p : sphere (0 : E4) 1, coord P (c (p, 0)) = coord P₀ (c (p, 0)) := fun p => by
    simpa using hline p 0 ⟨le_rfl, lt_min hb.1 hδ⟩
  refine ⟨P, hbdP, min b δ, ⟨lt_min hb.1 hδ, (min_le_left _ _).trans_lt hb.2⟩, fun y hy => ?_⟩
  have hr0 : 0 < ‖coord P y‖ := by linarith [(min_le_left b δ).trans_lt hb.2]
  obtain ⟨p, hp⟩ := hfoot (‖coord P y‖⁻¹ • coord P y) (norm_smul_inv_norm (norm_pos_iff.1 hr0))
  have hτ : 1 - ‖coord P y‖ ∈ Ico 0 (min b δ) := ⟨by linarith [norm_coord_le P y], by linarith⟩
  have hD : (p, 1 - ‖coord P y‖) ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 ε :=
    ⟨mem_univ _, hτ.1, hτ.2.trans_le ((min_le_right _ _).trans hδε)⟩
  have hyc : c (p, 1 - ‖coord P y‖) = y := injective_coord P (by
    rw [hline p _ hτ, hp, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul])
  have hlink : ‖coord P y‖⁻¹ • coord P y ∈ coord P '' Y.link.carrier ↔
      ∃ i t, c (p, 0) = Y.link i t := by
    rw [← hp, ← hline0, (injective_coord P).mem_set_image]
    exact mem_iUnion.trans (exists_congr fun i => exists_congr fun t => eq_comm)
  rw [hlink]
  constructor
  · intro hyS
    obtain ⟨q, ⟨hq, h⟩, hqe⟩ := c7.le ⟨hyS, hyc ▸ mem_image_of_mem c hD⟩
    rwa [c2 hq hD (hqe.trans hyc.symm)] at h
  · intro h
    exact hyc ▸ (c7.ge ⟨_, ⟨hD, h⟩, rfl⟩).1

/-- A map of the space with a left inverse on a set has bijective differentials at its points. -/
theorem bijective_fderiv_of_leftInverse {f g : E4 → E4} {s : Set E4} {y : E4}
    (hu : UniqueDiffWithinAt ℝ s y) (hy : y ∈ s) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g (f y)) (h : ∀ z ∈ s, g (f z) = z) :
    Bijective (fderiv ℝ f y) := by
  have e : (fderiv ℝ g (f y)).comp (fderiv ℝ f y) = ContinuousLinearMap.id ℝ E4 :=
    hu.eq (hg.hasFDerivAt.comp y hf.hasFDerivAt).hasFDerivWithinAt
      ((hasFDerivWithinAt_id y _).congr h (h y hy))
  have hinj : Injective (fderiv ℝ f y) := fun v w hvw =>
    (DFunLike.congr_fun e v).symm.trans ((congrArg (fderiv ℝ g (f y)) hvw).trans
      (DFunLike.congr_fun e w))
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ f y).toLinearMap) hinj⟩

/-- An isotopy of the outer ball that fixes its sphere pointwise extends, in coordinates, to the
space. -/
theorem exists_family_of_isotopy (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
    (hb : ∀ y, ‖coord P y‖ = 1 ↔ y ∈ (𝓡∂ 4).boundary Y.space)
    {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hψ : IsIsotopyFixing ((𝓡∂ 4).boundary Y.space) ψ)
    {O : Set E4} (hO : IsOpen O) (hBO : closedBall (0 : E4) 1 ⊆ O) :
    ∃ B : ℝ → E4 → E4, IsSupportedFamily O B ∧ (∀ t, ∀ u ∈ sphere (0 : E4) 1, B t u = u) ∧
      ∀ y, B 1 (coord P y) = coord P (ψ 1 y) := by
  obtain ⟨hs, h0, hfix⟩ := hψ
  have hcp : ∀ y ∈ closedBall (0 : E4) 1, coord P (point P y) = y := fun y hy =>
    coord_point P (mem_closedBall_zero_iff.1 hy)
  have hmem : ∀ y, coord P y ∈ closedBall (0 : E4) 1 := fun y =>
    mem_closedBall_zero_iff.2 (norm_coord_le P y)
  obtain ⟨g, hg, hge⟩ := exists_contDiff_eqOn_univ_prod_closedBall
    (f := fun q : ℝ × E4 => coord P (ψ q.1 (point P q.2))) (contMDiffOn_iff_contDiffOn.1
      ((contMDiff_coord P).comp_contMDiffOn (hs.comp_contMDiffOn
        (contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_point P).comp
          contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)))))
  set f : ℝ → E4 → E4 := fun t y => g (t, y) - g (0, y) + y with hf
  have hfc : ContDiff ℝ ∞ (uncurry f) :=
    (hg.sub (hg.comp (contDiff_const.prodMk contDiff_snd))).add contDiff_snd
  have hfe : ∀ t, ∀ y ∈ closedBall (0 : E4) 1, f t y = coord P (ψ t (point P y)) :=
    fun t y hy => by
      simp only [hf, hge (mk_mem_prod (mem_univ t) hy), hge (mk_mem_prod (mem_univ 0) hy), h0,
        hcp y hy, sub_add_cancel]
  obtain ⟨B, τ, hB, -, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending
    (isCompact_closedBall (0 : E4) 1) isOpen_univ (subset_univ _) hfc.contDiffOn
    (fun y _ => by simp [hf]) hO isOpen_empty (fun s y hy => hy.1.elim)
    (fun s _ y hy z hz e => by
      rw [hfe s y hy, hfe s z hz] at e
      rw [← hcp y hy, (ψ s).injective (injective_coord P e), hcp z hz])
    (fun s _ y hy => by
      obtain ⟨k, hk, hke⟩ := FloerLinks.LinkedBall.exists_contDiff_eqOn_closedBall
        (f := fun y => coord P ((ψ s).symm (point P y))) (contMDiffOn_iff_contDiffOn.1
          (((contMDiff_coord P).comp (ψ s).symm.contMDiff).comp_contMDiffOn (contMDiffOn_point P)))
      refine bijective_fderiv_of_leftInverse (uniqueDiffOn_convex (convex_closedBall 0 1)
        ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩ y hy) hy
        ((hfc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y)
        (hk.differentiable (by simp) _) fun z hz => ?_
      rw [hfe s z hz, hke (hmem _)]
      simp only [point_coord, (ψ s).symm_apply_apply, hcp z hz])
    (fun s _ y hy => Or.inl (hBO (hfe s y hy ▸ hmem _)))
  refine ⟨B, hB, fun t u hu => ?_, fun y => ?_⟩
  · have hu' := sphere_subset_closedBall hu
    rw [(hev.self_of_nhdsSet u hu') t, hfe _ u hu', hfix _ _ ((hb _).1 (by
      rw [hcp u hu', mem_sphere_zero_iff_norm.1 hu])), hcp u hu']
  · rw [(hev.self_of_nhdsSet _ (hmem y)) 1, hτ1, hfe _ _ (hmem y), point_coord]

/-- Points near the sphere lie in a given neighbourhood of it. -/
theorem exists_shell_subset (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
    (hb : ∀ y, ‖coord P y‖ = 1 ↔ y ∈ (𝓡∂ 4).boundary Y.space) {O : Set Y.space} (hO : IsOpen O)
    (hbO : (𝓡∂ 4).boundary Y.space ⊆ O) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ y, 1 - a < ‖coord P y‖ → y ∈ O := by
  have hC : IsCompact Oᶜ := by
    refine IsCompact.of_isClosed_subset ?_ hO.isClosed_compl (subset_univ _)
    rw [← show point P '' closedBall 0 1 = univ from eq_univ_of_forall fun y =>
      ⟨coord P y, mem_closedBall_zero_iff.2 (norm_coord_le P y), point_coord P y⟩]
    exact (isCompact_closedBall _ _).image_of_continuousOn (contMDiffOn_point P).continuousOn
  rcases Oᶜ.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1 / 2, by norm_num, fun y _ => by_contra fun h => h0.subset h⟩
  obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn h0 (contMDiff_coord P).continuous.norm.continuousOn
  have hz1 : ‖coord P z‖ < 1 :=
    (norm_coord_le P z).lt_of_ne fun e => hz (hbO ((hb z).1 e))
  refine ⟨min (1 - ‖coord P z‖) (1 / 2), ⟨lt_min (sub_pos.2 hz1) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun y hy => by_contra fun h => ?_⟩
  have := hmax h
  have h2 := min_le_left (1 - ‖coord P z‖) (1 / 2)
  simp only [mem_ofPred_eq] at this
  linarith

open FurtherNotions.RadialUnits in
/-- **A radial squeeze.**  The ball of radius two is squeezed onto the unit ball along the rays,
with a smaller ball fixed. -/
theorem exists_squeeze {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ T : E4 → E4, ContDiff ℝ ∞ T ∧ Injective T ∧ (∀ x, Bijective (fderiv ℝ T x)) ∧
      T '' ball 0 2 = ball 0 1 ∧ (∀ x, ‖x‖ ≤ 1 - a → T x = x) ∧
      ∀ x, 1 - a < ‖x‖ → 1 - a < ‖T x‖ ∧ ‖T x‖⁻¹ • T x = ‖x‖⁻¹ • x := by
  have ha1 : 0 < 1 - a := sub_pos.2 ha.2
  obtain ⟨κ, hκ, hpos, hm, hA, hB⟩ := exists_halvingProfile
    (show (2 * (1 - a)) ^ 2 < 2 ^ 2 by nlinarith [ha.1])
  obtain ⟨D, hD⟩ := exists_diffeomorph_radialScale hκ hpos hm hB
  have hmono := strictMonoOn_radius hpos hm
  have hDn : ∀ w, ‖D w‖ = κ (‖w‖ ^ 2) * ‖w‖ := fun w => by rw [hD, norm_radialScale hpos]
  have hlt : ∀ w : E4, ∀ r : ℝ, 0 ≤ r → (‖D w‖ < κ (r ^ 2) * r ↔ ‖w‖ < r) := fun w r hr => by
    rw [hDn]
    exact hmono.lt_iff_lt (norm_nonneg w) hr
  obtain ⟨T, hT⟩ : ∃ T : E4 → E4, ∀ x, T x = (2 : ℝ)⁻¹ • D.symm x := ⟨_, fun _ => rfl⟩
  have hTs : ContDiff ℝ ∞ T := by
    rw [funext hT]
    exact D.symm.contMDiff.contDiff.const_smul (2 : ℝ)⁻¹
  have hTn : ∀ x, ‖T x‖ = 2⁻¹ * ‖D.symm x‖ := fun x => by
    rw [hT, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hinv : ∀ x, D ((2 : ℝ) • T x) = x := fun x => by
    rw [hT, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, D.apply_symm_apply]
  have hinv' : ∀ x, T (D ((2 : ℝ) • x)) = x := fun x => by
    rw [hT, D.symm_apply_apply, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  refine ⟨T, hTs, fun x y h => by rw [← hinv x, h, hinv], fun x => ?_, ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · exact bijective_fderiv_of_leftInverse (g := fun z => D ((2 : ℝ) • z)) uniqueDiffWithinAt_univ
      (mem_univ x) (hTs.differentiable (by simp) x)
      ((D.contMDiff.contDiff.comp (contDiff_id.const_smul (2 : ℝ))).differentiable (by simp) _)
      fun z _ => hinv z
  · have h2 : ∀ x, ‖x‖ < 2 ↔ ‖T x‖ < 1 := fun x => by
      have := hlt (D.symm x) 2 two_pos.le
      rw [D.apply_symm_apply, hB _ le_rfl, one_mul] at this
      rw [this, hTn]
      constructor <;> intro h <;> linarith
    ext y
    rw [mem_ball_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (h2 x).1 (mem_ball_zero_iff.1 hx)
    · exact fun hy => ⟨_, mem_ball_zero_iff.2 ((h2 _).2 (by rwa [hinv'])), hinv' y⟩
  · have e : D ((2 : ℝ) • x) = x := by
      rw [hD, UnitBall.radialScale, hA, smul_smul]
      · norm_num
      · rw [norm_smul, Real.norm_of_nonneg two_pos.le]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [← e, hinv', e]
  · constructor
    · by_contra! h
      have h1 : ‖D.symm x‖ ≤ 2 * (1 - a) := by rw [hTn] at h; linarith
      have h2 := (hmono.le_iff_le (norm_nonneg _) (show (0 : ℝ) ≤ 2 * (1 - a) by positivity)).2 h1
      simp only [hA _ le_rfl] at h2
      rw [← hDn, D.apply_symm_apply] at h2
      linarith
    · obtain ⟨c, hc, e⟩ : ∃ c : ℝ, 0 < c ∧ x = c • T x :=
        ⟨κ (‖(2 : ℝ) • T x‖ ^ 2) * 2, mul_pos (hpos _) two_pos, by
          conv_lhs => rw [← hinv x, hD, UnitBall.radialScale, smul_smul]⟩
      have h : ‖c • T x‖⁻¹ • c • T x = ‖T x‖⁻¹ • T x := by
        rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm,
          inv_mul_cancel₀ hc.ne', one_mul]
      rw [← h, ← e]

/-- **Isotopies that fix the sphere pointwise, made trivial near it.**  If such an isotopy carries
one set to another and both are, near the sphere, the cone over one set `L`, there is an isotopy
that is trivial near the sphere, carries the first set to the second and agrees with the given one
deep in the ball. -/
theorem exists_flat_family (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space)
    (hb : ∀ y, ‖coord P y‖ = 1 ↔ y ∈ (𝓡∂ 4).boundary Y.space)
    {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hψ : IsIsotopyFixing ((𝓡∂ 4).boundary Y.space) ψ)
    {S S' : Set Y.space} {L : Set E4} {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hS : ∀ y, 1 - a < ‖coord P y‖ → (y ∈ S ↔ ‖coord P y‖⁻¹ • coord P y ∈ L))
    (hS' : ∀ y, 1 - a < ‖coord P y‖ → (y ∈ S' ↔ ‖coord P y‖⁻¹ • coord P y ∈ L))
    (hSS : ∀ y, ψ 1 y ∈ S' ↔ y ∈ S) :
    ∃ R, IsSupportedFamily (ball (0 : E4) 1) R ∧
      (∀ y, ‖coord P y‖ ≤ 1 - a → ‖coord P (ψ 1 y)‖ ≤ 1 - a →
        R 1 (coord P y) = coord P (ψ 1 y)) ∧
      ∀ y y', R 1 (coord P y) = coord P y' → (y' ∈ S' ↔ y ∈ S) := by
  obtain ⟨B, hB, hBf, hB1⟩ := exists_family_of_isotopy P hb hψ isOpen_ball
    (closedBall_subset_ball one_lt_two)
  -- the sets, continued by the cone outside the ball
  let ext (S : Set Y.space) : Set E4 := {x | if ‖x‖ ≤ 1 then point P x ∈ S else ‖x‖⁻¹ • x ∈ L}
  have hin : ∀ (S : Set Y.space) y, coord P y ∈ ext S ↔ y ∈ S := fun S y => by
    simp only [ext, mem_ofPred_eq, norm_coord_le, if_true, point_coord]
  have hcone : ∀ S : Set Y.space,
      (∀ y, 1 - a < ‖coord P y‖ → (y ∈ S ↔ ‖coord P y‖⁻¹ • coord P y ∈ L)) →
      ∀ x, 1 - a < ‖x‖ → (x ∈ ext S ↔ ‖x‖⁻¹ • x ∈ L) := fun S hS x hx => by
    by_cases h : ‖x‖ ≤ 1
    · have e := coord_point P h
      rw [← e, hin]
      exact hS _ (by rwa [e])
    · simp only [ext, mem_ofPred_eq, h, if_false]
  set G : E4 → E4 := fun x => if ‖x‖ ≤ 1 then B 1 x else x with hG
  have hGi : ∀ y, G (coord P y) = coord P (ψ 1 y) := fun y => by
    simp only [hG, norm_coord_le, if_true, hB1]
  have hGS : G '' ext S = ext S' := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases h : ‖x‖ ≤ 1
      · rw [← coord_point P h] at hx ⊢
        rwa [hGi, hin, hSS, ← hin]
      · simp only [hG, ext, mem_ofPred_eq, h, if_false] at hx ⊢
        exact hx
    · by_cases h : ‖x‖ ≤ 1
      · refine ⟨coord P ((ψ 1).symm (point P x)), (hin _ _).2 ((hSS _).1 ?_), ?_⟩
        · rwa [(ψ 1).apply_symm_apply, ← hin S', coord_point P h]
        · rw [hGi, (ψ 1).apply_symm_apply, coord_point P h]
      · refine ⟨x, ?_, if_neg h⟩
        simpa only [ext, mem_ofPred_eq, h, if_false] using hx
  have habs : ∀ x : E4, |‖x‖ - 1| < a → 1 - a < ‖x‖ := fun x hx => by
    linarith [(abs_lt.1 hx).1]
  obtain ⟨F, hF, -, hFS, hFG, -⟩ := FloerLinks.LinkedBall.exists_flattened (E := E4) isOpen_ball
    (sphere_subset_closedBall.trans (closedBall_subset_ball one_lt_two))
    (IsSupportedFamily.refl _) hB (fun _ _ _ => rfl) hBf isClosed_empty (empty_disjoint _)
    (fun _ _ h => h.elim) (C := ext S) (L := L) ha.1 (fun x hx => hcone S hS x (habs x hx))
    (fun x hx => by rw [show _ '' ext S = ext S' from hGS]; exact hcone S' hS' x (habs x hx))
  obtain ⟨T, hT, hTi, hTd, hTb, hTid, hTr⟩ := exists_squeeze ha
  obtain ⟨R, hR, hRT⟩ := hF.exists_conj isOpen_ball hT.contDiffOn hTi.injOn fun x _ => hTd x
  have hTS : ∀ S : Set Y.space,
      (∀ y, 1 - a < ‖coord P y‖ → (y ∈ S ↔ ‖coord P y‖⁻¹ • coord P y ∈ L)) →
      ∀ x, T x ∈ ext S ↔ x ∈ ext S := fun S hS x => by
    rcases le_or_gt ‖x‖ (1 - a) with h | h
    · rw [hTid x h]
    · rw [hcone S hS x h, hcone S hS _ (hTr x h).1, (hTr x h).2]
  rw [hTb] at hR
  refine ⟨R, hR, fun y hy hy' => ?_, fun y y' h => ?_⟩
  · have e := hRT 1 (coord P y) (mem_ball_zero_iff.2 (by linarith [ha.1]))
    rw [hTid _ hy, hFG _ (by rw [abs_of_nonpos] <;> linarith [ha.1]),
      show (if ‖coord P y‖ ≤ 1 then B 1 (coord P y) else coord P y) = _ from hGi y,
      hTid _ hy'] at e
    exact e
  · rcases (norm_coord_le P y).lt_or_eq with h1 | h1
    · obtain ⟨x, hx, hxy⟩ := hTb.ge (mem_ball_zero_iff.2 h1)
      rw [← hxy, hRT 1 x hx] at h
      rw [← hin S', ← h, hTS S' hS', ← hin S, ← hxy, hTS S hS, ← hGS,
        show G '' ext S = F 1 '' ext S from hFS.symm, (hF.bijective 1).1.mem_set_image]
    · rw [hR.eq_of_notMem 1 (by rw [mem_ball_zero_iff, h1]; exact lt_irrefl _)] at h
      obtain rfl := injective_coord P h
      have h2 : 1 - a < ‖coord P y‖ := by linarith [ha.1]
      rw [hS' y h2, hS y h2]

/-- The tangent map of the coordinates is injective. -/
theorem injective_tangentMap_coord (P : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space) :
    Injective (tangentMap (𝓡∂ 4) (𝓡 4) (coord P)) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain rfl : x = y := injective_coord P (congrArg Bundle.TotalSpace.proj h)
  exact congrArg (fun c => (⟨x, c⟩ : TangentBundle (𝓡∂ 4) Y.space))
    ((bijective_mfderiv_coord P x).1
      (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2))

/-- **Isotopies relative to the outer sphere.**  If two cobordisms have the same surface near the
outer sphere, an isotopy of the outer ball that fixes its sphere pointwise and carries the surface
of the first to that of the second can be replaced by one that is trivial near the sphere and
carries the inner ball to the same place. -/
theorem exists_isotopy_near_outer {f g : BallCobordism X Y} {U : Set Y.space} (hU : IsOpen U)
    (hbU : (𝓡∂ 4).boundary Y.space ⊆ U) (hfg : U ∩ f.surface.carrier = U ∩ g.surface.carrier)
    {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hψ : IsIsotopyFixing ((𝓡∂ 4).boundary Y.space) ψ)
    (hc : ψ 1 '' f.surface.carrier = g.surface.carrier)
    (hF : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
      f.surface.frames = g.surface.frames) :
    ∃ (V : Set Y.space) (χ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space),
      IsOpen V ∧ (𝓡∂ 4).boundary Y.space ⊆ V ∧ IsIsotopyFixing V χ ∧
      (∀ x, χ 1 (f.embedding x) = ψ 1 (f.embedding x)) ∧
      χ 1 '' f.surface.carrier = g.surface.carrier ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1)) ''
        f.surface.frames = g.surface.frames := by
  obtain ⟨P, hb, a₁, ha₁, hcone⟩ := exists_coord_cone f
  have hcX : IsCompact (univ : Set X.space) := by
    obtain ⟨φ, hφ, -, hs, -⟩ := X.exists_parametrization'
    exact hs ▸ (isCompact_closedBall _ _).image_of_continuousOn hφ.continuousOn
  have : CompactSpace X.space := ⟨hcX⟩
  have hfc : IsCompact (range f.embedding) := isCompact_range f.contMDiff_embedding'.continuous
  have hfb : (𝓡∂ 4).boundary Y.space ⊆ (range f.embedding)ᶜ := fun y hy hyr =>
    ((𝓡∂ 4).disjoint_interior_boundary (M := Y.space)).le_bot ⟨f.range_subset_interior' hyr, hy⟩
  have hψb : (𝓡∂ 4).boundary Y.space ⊆ (ψ 1 '' range f.embedding)ᶜ := by
    rintro y hy ⟨z, hz, e⟩
    exact hfb hy ((ψ 1).injective (e.trans (hψ.2.2 1 y hy).symm) ▸ hz)
  obtain ⟨a₂, ha₂, hO⟩ := exists_shell_subset P hb
    ((hU.inter hfc.isClosed.isOpen_compl).inter
      (hfc.image (ψ 1).continuous).isClosed.isOpen_compl)
    (subset_inter (subset_inter hbU hfb) hψb)
  set a₀ := min a₁ a₂ with ha₀
  have h0 : 0 < a₀ := lt_min ha₁.1 ha₂.1
  have h01 : a₀ ≤ a₁ := min_le_left _ _
  have h02 : a₀ ≤ a₂ := min_le_right _ _
  obtain ⟨a₃, ha₃, hO'⟩ := exists_shell_subset P hb
    (O := {y | 1 - a₀ / 2 < ‖coord P (ψ 1 y)‖})
    (isOpen_lt continuous_const ((contMDiff_coord P).continuous.comp (ψ 1).continuous).norm)
    fun y hy => by
      rw [mem_ofPred_eq, hψ.2.2 1 y hy, (hb y).2 hy]
      linarith
  set a := min a₃ a₀ / 3 with ha
  have hm : 0 < min a₃ a₀ := lt_min ha₃.1 h0
  have ha3 : a < a₃ := by linarith [min_le_left a₃ a₀]
  have ha0 : a < a₀ / 2 := by linarith [min_le_right a₃ a₀]
  have ha' : a ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, ha3.trans ha₃.2⟩
  have hS : ∀ y, 1 - a₀ < ‖coord P y‖ →
      (y ∈ f.surface.carrier ↔ ‖coord P y‖⁻¹ • coord P y ∈ coord P '' Y.link.carrier) :=
    fun y hy => hcone y (by linarith)
  have hS' : ∀ y, 1 - a₀ < ‖coord P y‖ →
      (y ∈ g.surface.carrier ↔ ‖coord P y‖⁻¹ • coord P y ∈ coord P '' Y.link.carrier) :=
    fun y hy => by
      have hyU : y ∈ U := (hO y (by linarith)).1.1
      rw [← hS y hy]
      exact ⟨fun h => (hfg.ge ⟨hyU, h⟩).2, fun h => (hfg.le ⟨hyU, h⟩).2⟩
  obtain ⟨R, hR, hRψ, hRS⟩ := exists_flat_family P hb hψ ha' (fun y hy => hS y (by linarith))
    (fun y hy => hS' y (by linarith)) fun y => by
      rw [← hc, Injective.mem_set_image (f := ⇑(ψ 1)) (ψ 1).injective]
  obtain ⟨χ, hχ, hχR⟩ := exists_isotopy_of_family P hR fun t x => by
    by_cases h : x ∈ ball (0 : E4) 1
    · exact iff_of_true (mem_ball_zero_iff.1 ((hR.mem_iff t x).2 h)).le (mem_ball_zero_iff.1 h).le
    · rw [hR.eq_of_notMem t h]
  obtain ⟨-, -, -, C, hC, hCb, hCR⟩ := id hR
  -- the new isotopy is the old one deep in the ball
  have hdeep : ∀ y, ‖coord P y‖ ≤ 1 - a → ‖coord P (ψ 1 y)‖ ≤ 1 - a → χ 1 y = ψ 1 y :=
    fun y h h' => injective_coord P ((hχR 1 y).trans (hRψ y h h'))
  have hχS : ∀ y, χ 1 y ∈ g.surface.carrier ↔ y ∈ f.surface.carrier := fun y =>
    hRS y _ (hχR 1 y).symm
  have hχc : χ 1 '' f.surface.carrier = g.surface.carrier := by
    refine Subset.antisymm (image_subset_iff.2 fun y hy => (hχS y).2 hy) fun y hy => ?_
    exact ⟨(χ 1).symm y, (hχS _).1 (by rwa [(χ 1).apply_symm_apply]), (χ 1).apply_symm_apply y⟩
  refine ⟨coord P ⁻¹' Cᶜ, χ,
    hC.isClosed.isOpen_compl.preimage (contMDiff_coord P).continuous,
    fun y hy h => ?_, ⟨hχ.1, hχ.2.1, fun t y hy => injective_coord P ((hχR t y).trans
      (hCR t _ hy))⟩, fun x => ?_, hχc, ?_⟩
  · have := mem_ball_zero_iff.1 (hCb h)
    rw [(hb y).2 hy] at this
    exact lt_irrefl _ this
  · have hin : ∀ y ∈ range f.embedding ∪ ψ 1 '' range f.embedding, ‖coord P y‖ ≤ 1 - a :=
      fun y hy => not_lt.1 fun hlt => by
        have hy' := hO y (by linarith)
        exact hy.elim hy'.1.2 hy'.2
    exact hdeep _ (hin _ (Or.inl (mem_range_self x)))
      (hin _ (Or.inr (mem_image_of_mem _ (mem_range_self x))))
  -- the positive bases
  have hd : ∀ y, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (χ 1) y) := fun y =>
    ((χ 1).mfderivToContinuousLinearEquiv (by simp) y).injective
  have hdP : ∀ y, Injective (mfderiv (𝓡∂ 4) (𝓡 4) (coord P) y) := fun y =>
    (bijective_mfderiv_coord P y).1
  let S := (f.surface.mapImmersion (χ 1) (χ 1).contMDiff (χ 1).injective hd).mapImmersion (coord P)
    (contMDiff_coord P) (injective_coord P) hdP
  let S' := g.surface.mapImmersion (coord P) (contMDiff_coord P) (injective_coord P) hdP
  refine ((injective_tangentMap_coord P).prodMap (injective_tangentMap_coord P)).image_injective
    (FloerLinks.LinkedBall.frames_eq_of_common (S := S) (S' := S')
      (congrArg (coord P '' ·) hχc) ?_)
  -- a common basis at every point deep in the ball
  have hgood : ∀ w ∈ g.surface.carrier, ‖coord P w‖ ≤ 1 - a₀ / 2 →
      ∃ q ∈ S.frames, q ∈ S'.frames ∧ q.1.proj = coord P w := fun w hw hwn => by
    obtain ⟨y, hy, rfl⟩ := hc.ge hw
    rw [RadialUnits.carrier_eq_image_frames] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have hyn : ‖coord P p.1.proj‖ < 1 - a :=
      (not_lt.1 fun h => absurd (hO' _ h) (not_lt.2 hwn)).trans_lt (by linarith)
    have hev : χ 1 =ᶠ[𝓝 p.1.proj] ψ 1 := by
      filter_upwards [(isOpen_lt (contMDiff_coord P).continuous.norm continuous_const).mem_nhds hyn,
        (isOpen_lt ((contMDiff_coord P).continuous.comp (ψ 1).continuous).norm
          continuous_const).mem_nhds (show ‖coord P (ψ 1 p.1.proj)‖ < 1 - a by linarith)]
        with z hz hz'
      exact hdeep z (le_of_lt hz) (le_of_lt hz')
    have hT : ∀ v : TangentBundle (𝓡∂ 4) Y.space, v.proj = p.1.proj →
        tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1) v = tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) v := fun v hv => by
      rw [← hv] at hev
      exact Bundle.TotalSpace.ext hev.self_of_nhds
        (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq v.2))
    have e : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (χ 1)) p =
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) p :=
      Prod.ext (hT _ rfl)
        (hT _ (FloerLinks.LinkedBall.UnitCoordinates.proj_eq_of_mem_frames hp).2.symm)
    refine ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hp), ?_,
      congrArg (coord P) hev.self_of_nhds⟩
    rw [e]
    exact mem_image_of_mem _ (hF ▸ mem_image_of_mem _ hp)
  rintro _ ⟨w, hw, rfl⟩
  replace hw : w ∈ g.surface.carrier := hχc.le hw
  have hSc : S.carrier = coord P '' g.surface.carrier := congrArg (coord P '' ·) hχc
  rcases le_or_gt ‖coord P w‖ (1 - a₀ / 2) with h | h
  · obtain ⟨q, hq, hq', e⟩ := hgood w hw h
    exact ⟨{coord P w}, singleton_subset_iff.2 (hSc ▸ mem_image_of_mem _ hw),
      isPreconnected_singleton, rfl, q, hq, hq', e⟩
  -- near the sphere every point lies on a radial segment in the surface
  have hw0 : 0 < ‖coord P w‖ := by linarith [ha₂.2]
  set u := ‖coord P w‖⁻¹ • coord P w with hu
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.1 hw0)
  have huL := (hS' w (by linarith)).1 hw
  have hseg : ∀ r ∈ Icc (1 - a₀ / 2) ‖coord P w‖, coord P (point P (r • u)) = r • u ∧
      ‖r • u‖ = r ∧ point P (r • u) ∈ g.surface.carrier := fun r hr => by
    have hr0 : 0 < r := by linarith [hr.1, ha₂.2]
    have hn : ‖r • u‖ = r := by rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg hr0.le]
    have hcp := coord_point P (hn.le.trans (hr.2.trans (norm_coord_le P w)))
    refine ⟨hcp, hn, (hS' _ (by rw [hcp, hn]; linarith [hr.1])).2 ?_⟩
    rwa [hcp, hn, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
  obtain ⟨hcp, hn, hm⟩ := hseg _ (left_mem_Icc.2 h.le)
  obtain ⟨q, hq, hq', e⟩ := hgood _ hm (by rw [hcp, hn])
  refine ⟨(fun r : ℝ => r • u) '' Icc (1 - a₀ / 2) ‖coord P w‖, ?_,
    isPreconnected_Icc.image _ (by fun_prop), ⟨_, right_mem_Icc.2 h.le, ?_⟩, q, hq, hq',
    ⟨_, left_mem_Icc.2 h.le, (e.trans hcp).symm⟩⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨h1, -, h3⟩ := hseg r hr
    exact hSc ▸ ⟨_, h3, h1⟩
  · simp only [hu, smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]

end FurtherNotions.LinkedBalls

end
