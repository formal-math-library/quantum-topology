/-
Diffeomorphisms between axial models of bordisms into the circle continue to the plane.
-/
import Canon.Lemmas.Bordism.AxialModel
import Canon.Lemmas.BordismPresentation.Model.PlaneRigidity

/-!
# Continuing diffeomorphisms of axial models to the plane

An axial model of a bordism into the circle is the closed unit disc without round holes centred on
the real axis.  A diffeomorphism between two such models which carries the collars to the collars is
affine near every hole and the identity near the unit circle, so it is the restriction of a
diffeomorphism of the plane, affine on the holes and the identity outside the disc.  If it commutes
with the reflections of the models in the real axis, its continuation commutes with complex
conjugation, and is therefore the end of an isotopy inside the open unit disc.

## Main results

* `BordismB.IsCircleSystem.cen_eq`: two circle systems with the same directions have the same
  circles.
* `BordismB.IsAxialModel.exists_isOrientedDiffeo`: the continuation.
* `BordismB.isotopicToIdIn_ball_of_conj`: the isotopy.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold ComplexConjugate

noncomputable section

namespace BordismB

open PlanarDomain Manifold

namespace IsCircleSystem

variable {M : ClosedOrientedManifold 1} {cen cen' : M.carrier → ℂ} {dir : M.carrier → Circle}
  {r r' : ℝ}

/-- The centre of the circle of a point and the point of the plane depend continuously on the
point. -/
theorem continuous_cen (h : IsCircleSystem M cen dir r) :
    Continuous cen ∧ Continuous fun y => cen y + (r : ℂ) * dir y := by
  have hρ : ∀ u, HasDerivAt (fun u : ℝ => (1 + u) / 2) (1 / 2) u := fun u =>
    ((hasDerivAt_id u).const_add 1).div_const 2
  have hc := (h.isPlanarEmbedding (fun u => (1 + u) / 2) (by fun_prop)
    (fun u => by rw [(hρ u).deriv]; norm_num) (by norm_num) (by norm_num)).continuous
  have key : ∀ u : Icc (0 : ℝ) 1, Continuous fun y =>
      cen y + r • ((((1 + u) / 2 : ℝ) : ℂ) * dir y) := fun u =>
    hc.comp ((cylinderDiffeomorph M).symm.continuous.comp (Continuous.prodMk_right u))
  have h1 : Continuous fun y => cen y + (r : ℂ) * dir y := by
    simpa using key ⟨1, by simp⟩
  refine ⟨(((key ⟨0, by simp⟩).const_smul (2 : ℝ)).sub h1).congr fun y => ?_, h1⟩
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

/-- Two circle systems with the same directions consist of the same circles. -/
theorem cen_eq (h : IsCircleSystem M cen dir r) (h' : IsCircleSystem M cen' dir r')
    {x y : M.carrier} (e : cen x = cen y) : cen' x = cen' y := by
  choose γ hγ hγ' using h.exists_point x
  have hx : γ (dir x) = x := h.ext _ _ (hγ _) (hγ' _)
  have hy : γ (dir y) = y := h.ext _ _ ((hγ _).trans e) (hγ' _)
  have hi : Injective fun y => cen y + (r : ℂ) * dir y := fun y y' e => by
    simp only at e
    have hc : cen y = cen y' := by
      by_contra hne
      have h3 := h.separated y y' hne
      rw [show cen y - cen y' = (r : ℂ) * dir y' - (r : ℂ) * dir y by linear_combination e] at h3
      have h4 := norm_sub_le ((r : ℂ) * dir y') ((r : ℂ) * dir y)
      simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg h.pos.le] at h4
      linarith [h.pos]
    refine h.ext _ _ hc (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne') ?_))
    rwa [hc, add_right_inj] at e
  have hc : Continuous γ := by
    refine (h.continuous_cen.2.isClosedEmbedding hi).isInducing.continuous_iff.2 ?_
    refine (continuous_const.add (continuous_const.mul continuous_subtype_val) :
      Continuous fun w : Circle => cen x + (r : ℂ) * w).congr fun w => ?_
    simp [hγ, hγ']
  have hl : IsLocallyConstant (cen' ∘ γ) := (IsLocallyConstant.iff_eventually_eq _).2 fun w => by
    filter_upwards [(h'.continuous_cen.1.comp hc).continuousAt.eventually
      (Metric.ball_mem_nhds _ (show 0 < 3 * r' by linarith [h'.pos]))] with u hu
    by_contra hne
    rw [dist_eq_norm] at hu
    exact absurd (h'.separated _ _ hne) (not_le.2 hu)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  rw [← hx, ← hy]
  exact hl.apply_eq_of_preconnectedSpace _ _

end IsCircleSystem

variable {M : ClosedOrientedManifold 1} {W W' : BordismB M circle} {ι : W.carrier → ℂ}
  {ι' : W'.carrier → ℂ} {cen cen' : M.carrier → ℂ} {dir : M.carrier → Circle} {r r' : ℝ}

/-- The map `F` of the plane *continues* the map `ψ` between two axial models: it is `ψ` on the
models, affine on every hole, and the identity outside a disc of radius less than `1`. -/
structure IsContinuation (ι : W.carrier → ℂ) (ι' : W'.carrier → ℂ) (cen cen' : M.carrier → ℂ)
    (r r' : ℝ) (ψ : W.carrier → W'.carrier) (F : ℂ → ℂ) : Prop where
  /-- The map is `ψ` on the models. -/
  apply_model : ∀ w, F (ι w) = ι' (ψ w)
  /-- The map is affine on every hole. -/
  apply_hole : ∀ y z, ‖z - cen y‖ < r → F z = cen' y + (r' / r) • (z - cen y)
  /-- The map is the identity near the unit circle and outside it. -/
  exists_eq_id : ∃ δ < 1, ∀ z, δ ≤ ‖z‖ → F z = z

/-- A diffeomorphism between two axial models which carries the collars to the collars is continued
by a smooth map of the plane. -/
theorem IsAxialModel.exists_isContinuation (h : IsAxialModel W ι cen dir r)
    (h' : IsAxialModel W' ι' cen' dir r') (hS : IsCircleSystem M cen dir r)
    (hS' : IsCircleSystem M cen' dir r') (Ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      Ψ (W.inCollar p) = W'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Circle, p.1.1 0 < ε →
      Ψ (W.outCollar p) = W'.outCollar p) :
    ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧ IsContinuation ι ι' cen cen' r r' Ψ F := by
  classical
  have hne : Nonempty W.carrier := ⟨W.outCollar (halfLineMk 0, (1 : Circle))⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := hin
  obtain ⟨ε₂, hε₂, h₂⟩ := h.inCollar_eq
  obtain ⟨ε₃, hε₃, h₃⟩ := h'.inCollar_eq
  obtain ⟨η₁, hη₁, g₁⟩ := hout
  obtain ⟨η₂, hη₂, g₂⟩ := h.outCollar_eq
  obtain ⟨η₃, hη₃, g₃⟩ := h'.outCollar_eq
  let F : ℂ → ℂ := fun z =>
    if hz : ∃ y, ‖z - cen y‖ < r then cen' hz.choose + (r' / r) • (z - cen hz.choose)
    else if z ∈ range ι then ι' (Ψ (invFun ι z)) else z
  have hFι : ∀ w, F (ι w) = ι' (Ψ w) := fun w => by
    simp only [F]
    rw [dif_neg fun ⟨y, hy⟩ => (h.le_norm_sub w y).not_gt hy, if_pos (mem_range_self w),
      leftInverse_invFun h.isPlanarEmbedding.1 w]
  have hFhole : ∀ y z, ‖z - cen y‖ < r → F z = cen' y + (r' / r) • (z - cen y) := fun y z hz => by
    have hex : ∃ y, ‖z - cen y‖ < r := ⟨y, hz⟩
    have hc : cen hex.choose = cen y := by
      by_contra hne
      have h3 := hS.separated _ _ hne
      have h4 := norm_sub_le (z - cen y) (z - cen hex.choose)
      rw [sub_sub_sub_cancel_left] at h4
      linarith [hex.choose_spec, hS.pos]
    simp only [F]
    rw [dif_pos hex, hc, hS.cen_eq hS' hc]
  have hFout : ∀ z, 1 < ‖z‖ → F z = z := fun z hz => by
    simp only [F]
    rw [dif_neg, if_neg]
    · rw [h.range_eq]
      exact fun hm => (mem_closedBall_zero_iff.1 hm.1).not_gt hz
    · rintro ⟨y, hy⟩
      linarith [norm_le_norm_add_norm_sub' z (cen y), h.inside y]
  -- near the holes
  set a := min ε₁ (min ε₂ ε₃)
  have ha : 0 < a := lt_min hε₁ (lt_min hε₂ hε₃)
  have hnear : ∀ y z, ‖z - cen y‖ < r * kappa a → F z = cen' y + (r' / r) • (z - cen y) := by
    intro y z hz
    rcases lt_or_ge ‖z - cen y‖ r with hlt | hle
    · exact hFhole y z hlt
    obtain ⟨⟨t, w⟩, rfl⟩ : ∃ p, polar (cen y) r p = z := ⟨_, polar_polarInv _ hS.pos
      (by linarith [hS.pos]) (by nlinarith [hS.pos, kappa_lt a])⟩
    rw [norm_polar_sub _ hS.pos] at hz hle
    have ht : 0 ≤ t := one_le_kappa_iff.1 (by nlinarith [hS.pos])
    have hta : t < a := kappa_strictMono.lt_iff_lt.1 (lt_of_mul_lt_mul_left hz hS.pos.le)
    have hc : halfLineCoord (halfLineMk t) = t := halfLineCoord_mk_of_nonneg ht
    obtain ⟨x, hx, rfl⟩ := hS.exists_point y w
    have e : ι (W.inCollar (halfLineMk t, x)) = polar (cen y) r (t, dir x) := by
      rw [h₂ _ _ (hc.trans_lt (hta.trans_le ((min_le_right _ _).trans (min_le_left _ _)))), hc, hx]
    rw [polar_sub, ← e, hFι, h₁ _ (hc.trans_lt (hta.trans_le (min_le_left _ _))),
      h₃ _ _ (hc.trans_lt (hta.trans_le ((min_le_right _ _).trans (min_le_right _ _)))), hc,
      ← hS.cen_eq hS' hx, polar, Complex.real_smul]
    have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS.pos.ne'
    push_cast
    field_simp
  -- near the unit circle
  set b := min η₁ (min η₂ η₃)
  have hb : 0 < b := lt_min hη₁ (lt_min hη₂ hη₃)
  have hfar : ∀ z, kappa (-b) < ‖z‖ → F z = z := by
    intro z hz
    rcases lt_or_ge 1 ‖z‖ with hlt | hle
    · exact hFout z hlt
    obtain ⟨⟨t, w⟩, rfl⟩ : ∃ p, polar 0 1 p = z := ⟨_, polar_polarInv _ one_pos
      (by rw [sub_zero]; exact (half_lt_kappa _).trans hz) (by rw [sub_zero]; linarith)⟩
    rw [← sub_zero (polar 0 1 (t, w)), norm_polar_sub _ one_pos, one_mul] at hz hle
    have ht : t ≤ 0 := kappa_le_one_iff.1 hle
    have htb : -t < b := by linarith [kappa_strictMono.lt_iff_lt.1 hz]
    have hc : halfLineCoord (halfLineMk (-t)) = -t := halfLineCoord_mk_of_nonneg (by linarith)
    have e : ι (W.outCollar (halfLineMk (-t), w)) = polar 0 1 (t, w) := by
      rw [g₂ _ _ (hc.trans_lt (htb.trans_le ((min_le_right _ _).trans (min_le_left _ _)))), hc,
        neg_neg]
    have e' := g₃ _ w (hc.trans_lt (htb.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    rw [hc, neg_neg] at e'
    rw [← e, hFι, e, ← e']
    exact congrArg ι' (g₁ (_, w) (hc.trans_lt (htb.trans_le (min_le_left _ _))))
  have hk : kappa (-b) < 1 := by rw [← kappa_zero]; exact kappa_strictMono (by linarith)
  refine ⟨F, contDiff_iff_contDiffAt.2 fun z => ?_, hFι, hFhole, (1 + kappa (-b)) / 2,
    by linarith, fun z hz => hfar z (by linarith)⟩
  by_cases hz : kappa (-b) < ‖z‖
  · exact contDiffAt_id.congr_of_eventuallyEq
      ((continuous_norm.continuousAt.eventually (lt_mem_nhds hz)).mono hfar)
  by_cases hy : ∃ y, ‖z - cen y‖ < r * kappa a
  · obtain ⟨y, hy⟩ := hy
    refine ContDiffAt.congr_of_eventuallyEq (f := fun z => cen' y + (r' / r) • (z - cen y))
      (by fun_prop) ?_
    exact ((continuous_id.sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds hy)).mono (hnear y)
  push Not at hz hy
  have hka : 1 < kappa a := one_lt_kappa_iff.2 ha
  have hball : ∀ᶠ w in 𝓝 z, w ∈ range ι := by
    filter_upwards [Metric.ball_mem_nhds z (lt_min (sub_pos.2 hk)
      (mul_pos hS.pos (sub_pos.2 hka)))] with w hw
    rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hw
    rw [h.range_eq]
    refine ⟨mem_closedBall_zero_iff.2 (by linarith [norm_le_norm_add_norm_sub' w z]), fun hm => ?_⟩
    obtain ⟨y, hm⟩ := mem_iUnion.1 hm
    rw [Metric.mem_ball, dist_eq_norm] at hm
    have h4 := norm_sub_le (w - cen y) (w - z)
    rw [sub_sub_sub_cancel_left] at h4
    linarith [hy y]
  have hinv : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (invFun ι) z :=
    h.isPlanarEmbedding.2.2.1 _ _ z ((contMDiffAt_id).congr_of_eventuallyEq
      (hball.mono fun w hw => invFun_eq hw))
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => ι' (Ψ (invFun ι w))) z :=
    (h'.isPlanarEmbedding.2.1 _).comp z ((Ψ.contMDiff _).comp z hinv)
  refine (contMDiffAt_iff_contDiffAt.1 hcomp).congr_of_eventuallyEq (hball.mono ?_)
  rintro _ ⟨w, rfl⟩
  simp only [hFι, leftInverse_invFun h.isPlanarEmbedding.1 w]

/-- A point of the plane lies on an axial model, in one of its holes or outside the disc. -/
theorem IsAxialModel.mem_range_or (h : IsAxialModel W ι cen dir r) (z : ℂ) :
    z ∈ range ι ∨ (∃ y, ‖z - cen y‖ < r) ∨ 1 < ‖z‖ := by
  rw [h.range_eq]
  by_contra hz
  push Not at hz
  exact hz.1 ⟨mem_closedBall_zero_iff.2 hz.2.2, fun hm => by
    obtain ⟨y, hy⟩ := mem_iUnion.1 hm
    exact (hz.2.1 y).not_gt (by rwa [Metric.mem_ball, dist_eq_norm] at hy)⟩

namespace IsContinuation

variable {ψ : W.carrier → W'.carrier} {F : ℂ → ℂ}

/-- Continuations of a map and of an inverse of it are inverse to each other. -/
theorem leftInverse (hF : IsContinuation ι ι' cen cen' r r' ψ F) (h : IsAxialModel W ι cen dir r)
    (hr : 0 < r) (hr' : 0 < r') {ψ' : W'.carrier → W.carrier} {G : ℂ → ℂ}
    (hG : IsContinuation ι' ι cen' cen r' r ψ' G) (hψ : LeftInverse ψ' ψ) : LeftInverse G F := by
  intro z
  rcases h.mem_range_or z with ⟨w, rfl⟩ | ⟨y, hy⟩ | hz
  · rw [hF.apply_model, hG.apply_model, hψ]
  · rw [hF.apply_hole y z hy, hG.apply_hole y, add_sub_cancel_left, smul_smul,
      div_mul_div_cancel₀ hr'.ne', div_self hr.ne', one_smul, add_sub_cancel]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ hr]
    exact mul_lt_mul_of_pos_left hy hr'
  · obtain ⟨δ, hδ, hFδ⟩ := hF.exists_eq_id
    obtain ⟨δ', hδ', hGδ⟩ := hG.exists_eq_id
    rw [hFδ z (hδ.trans hz).le, hGδ z (hδ'.trans hz).le]

/-- A continuation commutes with complex conjugation if the map commutes with the reflections of the
models in the real axis. -/
theorem apply_conj (hF : IsContinuation ι ι' cen cen' r r' ψ F) (h : IsAxialModel W ι cen dir r)
    (h' : IsAxialModel W' ι' cen' dir r') {τ : W.carrier → W.carrier} {τ' : W'.carrier → W'.carrier}
    (hτ : ∀ w, ι (τ w) = conj (ι w)) (hτ' : ∀ w, ι' (τ' w) = conj (ι' w))
    (hψ : ∀ w, ψ (τ w) = τ' (ψ w)) (z : ℂ) : F (conj z) = conj (F z) := by
  rcases h.mem_range_or z with ⟨w, rfl⟩ | ⟨y, hy⟩ | hz
  · rw [← hτ, hF.apply_model, hψ, hτ', hF.apply_model]
  · rw [hF.apply_hole y z hy, hF.apply_hole y]
    · simp [h.conj_cen, h'.conj_cen]
    · rwa [← h.conj_cen, ← map_sub, Complex.norm_conj]
  · obtain ⟨δ, hδ, hFδ⟩ := hF.exists_eq_id
    rw [hFδ z (hδ.trans hz).le, hFδ _ (by rw [Complex.norm_conj]; exact (hδ.trans hz).le)]

end IsContinuation

/-- A smooth map of the plane with a smooth inverse which is the identity outside a disc preserves
orientation. -/
theorem det_fderiv_pos_of_leftInverse {F G : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hl : LeftInverse G F) {δ : ℝ} (hδ : ∀ z, δ ≤ ‖z‖ → F z = z) (z : ℂ) :
    0 < (fderiv ℝ F z).det := by
  have hc : Continuous fun z => (fderiv ℝ F z).det :=
    ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp))
  have hne : ∀ z, (fderiv ℝ F z).det ≠ 0 := fun z h0 => by
    have h1 : (fderiv ℝ G (F z)).comp (fderiv ℝ F z) = ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp z (hG.differentiable (by simp) _) (hF.differentiable (by simp) _),
        hl.comp_eq_id, fderiv_id]
    have h2 : (fderiv ℝ G (F z)).det * (fderiv ℝ F z).det = 1 := by
      rw [← show _ = (fderiv ℝ G (F z)).det * (fderiv ℝ F z).det from LinearMap.det_comp _ _]
      exact (congrArg ContinuousLinearMap.det h1).trans LinearMap.det_id
    simp [h0] at h2
  have h1 : (fderiv ℝ F ((|δ| + 1 : ℝ) : ℂ)).det = 1 := by
    have : F =ᶠ[𝓝 ((|δ| + 1 : ℝ) : ℂ)] id := by
      refine (continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)).mono fun w hw => hδ w hw.le
      change δ < ‖((|δ| + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [le_abs_self δ]
    rw [this.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra hz
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨z, not_lt.1 hz⟩
    ⟨_, h1.symm ▸ zero_le_one⟩
  exact hne w hw

/-- **Diffeomorphisms of axial models continue to the plane.** Let `ψ` be a diffeomorphism between
two axial models which carries the collars to the collars and commutes with the reflections in the
real axis.  It is the restriction of an orientation-preserving diffeomorphism of the plane which
commutes with complex conjugation and fixes every point outside a disc of radius less than `1`. -/
theorem IsAxialModel.exists_isOrientedDiffeo (h : IsAxialModel W ι cen dir r)
    (h' : IsAxialModel W' ι' cen' dir r') (hS : IsCircleSystem M cen dir r)
    (hS' : IsCircleSystem M cen' dir r') {a : TwoBordism.Class W W'} {ψ : W.carrier → W'.carrier}
    (ha : a.IsMappingCylinder ψ) {τ : W.carrier → W.carrier} {τ' : W'.carrier → W'.carrier}
    (hτ : ∀ w, ι (τ w) = conj (ι w)) (hτ' : ∀ w, ι' (τ' w) = conj (ι' w))
    (hψ : ∀ w, ψ (τ w) = τ' (ψ w)) :
    ∃ F : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo F ∧ (∀ w, ι' (ψ w) = F (ι w)) ∧
      (∀ z, F (conj z) = conj (F z)) ∧ ∃ δ < 1, ∀ z, δ ≤ ‖z‖ → F z = z := by
  obtain ⟨Ψ, -, hin, hout, hΨ, -⟩ := ha
  obtain rfl : ⇑Ψ = ψ := funext hΨ
  obtain ⟨F, hF, hFψ⟩ := h.exists_isContinuation h' hS hS' Ψ hin hout
  obtain ⟨G, hG, hGψ⟩ := h'.exists_isContinuation h hS' hS Ψ.symm
    (hin.imp fun ε hε => ⟨hε.1, fun p hp => by rw [← hε.2 p hp, Ψ.symm_apply_apply]⟩)
    (hout.imp fun ε hε => ⟨hε.1, fun p hp => by rw [← hε.2 p hp, Ψ.symm_apply_apply]⟩)
  have hl := hFψ.leftInverse h hS.pos hS'.pos hGψ Ψ.symm_apply_apply
  have hr := hGψ.leftInverse h' hS'.pos hS.pos hFψ Ψ.apply_symm_apply
  obtain ⟨δ, hδ, hFδ⟩ := hFψ.exists_eq_id
  exact ⟨⟨⟨F, G, hl, hr⟩, hF.continuous, hG.continuous⟩,
    ⟨hF, hG, det_fderiv_pos_of_leftInverse hF hG hl hFδ⟩, fun w => (hFψ.apply_model w).symm,
    hFψ.apply_conj h h' hτ hτ' hψ, δ, hδ, hFδ⟩

/-- A diffeomorphism of the plane which commutes with complex conjugation and fixes every point
outside a disc of radius less than `1` is the end of an isotopy inside the open unit disc. -/
theorem isotopicToIdIn_ball_of_conj {F : ℂ ≃ₜ ℂ} (hF : PlaneDiffeo.IsOrientedDiffeo F)
    (hconj : ∀ z, F (conj z) = conj (F z)) {δ : ℝ} (hδ : δ < 1) (hfix : ∀ z, δ ≤ ‖z‖ → F z = z) :
    BordismPresentation.IsotopicToIdIn (Metric.ball 0 1) F := by
  have hU : BordismPresentation.IsAxialRegion (Metric.ball (0 : ℂ) 1) :=
    ⟨Metric.isOpen_ball, Subset.rfl, ⟨0, one_pos, fun z _ hz => mem_ball_zero_iff.2 hz⟩,
      fun z hz => by simpa using hz, fun _ _ w _ _ _ hw => mem_ball_zero_iff.2 hw⟩
  refine hU.isotopicToIdIn (isCompact_closedBall 0 δ) (fun z hz => ?_) hF.contDiff hF.contDiff_symm
    F.symm_apply_apply F.apply_symm_apply (fun z hz => hfix z ?_) fun x => ?_
  · exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hδ)
  · exact (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le
  · rw [← Complex.conj_eq_iff_im, ← hconj, Complex.conj_ofReal]

end BordismB
