import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereMappingClass

/-!
# Isotopies of space which keep the unit ball

An orientation-preserving diffeomorphism of space which keeps the closed unit ball is moved, by a
compactly supported isotopy keeping the ball all along, to a map which is the identity near the
unit sphere: the induced map of the sphere is isotopic to the identity or to a reflection, the
second is excluded by the determinant, and the first is followed radially and then straightened
near the sphere.

## Main definitions and results

* `HandleCalculus.Gamma4.IsBallMotion h`: `h` ends a compactly supported isotopy from the
  identity which keeps the closed unit ball;
* `HandleCalculus.Gamma4.exists_ballMotion_eventuallyEq_id`: the normal form.
-/

noncomputable section

open Set Filter Function Metric Module Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace HandleCalculus.Gamma4

open Canon (UnitSphere IsSmoothlyIsotopicToId ManifoldOrientation IsOrientationPreserving)
open Canon.Manifold.RadialCollar (direction contMDiffOn_direction coe_direction)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The last member of a compactly supported isotopy from the identity all of whose members keep
the closed unit ball. -/
def IsBallMotion (h : E3 → E3) : Prop :=
  ∃ Φ : ℝ → (E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3),
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × E3 => Φ p.1 p.2) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × E3 => (Φ p.1).symm p.2) ∧
    (∀ x, Φ 0 x = x) ∧ ⇑(Φ 1) = h ∧ (∃ K, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ t x = x) ∧
    ∀ t, Φ t '' closedBall 0 1 = closedBall 0 1

namespace IsBallMotion

/-- Composites of motions of the ball are motions of the ball. -/
theorem comp {g h : E3 → E3} (hg : IsBallMotion g) (hh : IsBallMotion h) :
    IsBallMotion (g ∘ h) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, ⟨K, hK, hΦK⟩, hΦD⟩ := hg
  obtain ⟨Ψ, hΨ, hΨ', hΨ0, rfl, ⟨L, hL, hΨL⟩, hΨD⟩ := hh
  refine ⟨fun t => (Ψ t).trans (Φ t), hΦ.comp (contMDiff_fst.prodMk hΨ),
    hΨ'.comp (contMDiff_fst.prodMk hΦ'), fun x => ?_, rfl, ⟨K ∪ L, hK.union hL, fun t x hx => ?_⟩,
    fun t => ?_⟩
  · change Φ 0 (Ψ 0 x) = x
    rw [hΨ0, hΦ0]
  · change Φ t (Ψ t x) = x
    rw [mem_union, not_or] at hx
    rw [hΨL t x hx.2, hΦK t x hx.1]
  · change (fun x => Φ t (Ψ t x)) '' closedBall 0 1 = _
    rw [← image_image (Φ t) (Ψ t), hΨD, hΦD]

/-- The inverse of a motion of the ball is a motion of the ball. -/
theorem exists_inverse {h : E3 → E3} (hh : IsBallMotion h) :
    ∃ g, IsBallMotion g ∧ LeftInverse g h ∧ RightInverse g h := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, ⟨K, hK, hΦK⟩, hΦD⟩ := hh
  refine ⟨(Φ 1).symm, ⟨fun t => (Φ t).symm, hΦ', hΦ, fun x => ?_, rfl, ⟨K, hK, fun t x hx => ?_⟩,
    fun t => ?_⟩, (Φ 1).symm_apply_apply, (Φ 1).apply_symm_apply⟩
  · conv_lhs => rw [← hΦ0 x]
    exact (Φ 0).symm_apply_apply x
  · conv_lhs => rw [← hΦK t x hx]
    exact (Φ t).symm_apply_apply x
  · conv_lhs => rw [← hΦD t, image_image]
    simp

/-- The end of a motion of the ball keeps the ball. -/
theorem image_closedBall {h : E3 → E3} (hh : IsBallMotion h) :
    h '' closedBall 0 1 = closedBall 0 1 := by
  obtain ⟨Φ, -, -, -, rfl, -, hΦD⟩ := hh
  exact hΦD 1

/-- The end of a motion of the ball is a diffeomorphism. -/
theorem exists_diffeomorph {h : E3 → E3} (hh : IsBallMotion h) :
    ∃ φ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, ⇑φ = h := by
  obtain ⟨Φ, -, -, -, h₄, -⟩ := hh
  exact ⟨Φ 1, h₄⟩

end IsBallMotion

private theorem norm_smul_direction (x : E3) : ‖x‖ • (direction x : E3) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [coe_direction hx, smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]

/-- The profile of the radial track: zero near the origin and far out, one on the sphere. -/
private def profile (r : ℝ) : ℝ :=
  Real.smoothTransition (4 * r - 1) * Real.smoothTransition (3 - r)

/-- A family of maps of the sphere followed on the round spheres near the unit one. -/
private def track (F : ℝ × UnitSphere 2 → UnitSphere 2) (t : ℝ) (x : E3) : E3 :=
  ‖x‖ • (F (t * profile ‖x‖, direction x) : E3)

private theorem norm_track (F : ℝ × UnitSphere 2 → UnitSphere 2) (t : ℝ) (x : E3) :
    ‖track F t x‖ = ‖x‖ := by
  rw [track, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

private theorem track_of_profile {F : ℝ × UnitSphere 2 → UnitSphere 2} (h0 : ∀ u, F (0, u) = u)
    {t : ℝ} {x : E3} (h : t * profile ‖x‖ = 0) : track F t x = x := by
  rw [track, h, h0, norm_smul_direction]

private theorem contMDiff_track {F : ℝ × UnitSphere 2 → UnitSphere 2}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F) (h0 : ∀ u, F (0, u) = u) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × E3 => track F p.1 p.2 := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  intro p
  rcases eq_or_ne p.2 0 with hx | hx
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.continuousAt (x := p)).preimage_mem_nhds (ball_mem_nhds p.2
      (show (0 : ℝ) < 1 / 4 by norm_num))] with q hq
    have hq' : dist q.2 p.2 < 1 / 4 := hq
    rw [hx, dist_zero_right] at hq'
    exact track_of_profile h0 (by
      rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero])
  · have hn : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y : E3 => ‖y‖) p.2 :=
      (contDiffAt_norm ℝ hx).contMDiffAt
    have hn' := hn.comp p (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))
    have hρ : ContDiff ℝ ∞ profile :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
          contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
    have hd : ContMDiffAt (𝓡 3) (𝓡 2) ∞ direction p.2 :=
      contMDiffOn_direction.contMDiffAt (isOpen_compl_singleton.mem_nhds hx)
    have h : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × E3 => (F (q.1 * profile ‖q.2‖, direction q.2) : E3)) p :=
      contMDiff_coe_sphere.contMDiffAt.comp p (hF.contMDiffAt.comp p
        ((show ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × E3 => q.1 * profile ‖q.2‖) p from
          contMDiffAt_fst.mul ((hρ.contMDiff.contMDiffAt (x := ‖p.2‖)).comp p hn')).prodMk
          (hd.comp p contMDiffAt_snd)))
    exact hn'.smul h

private theorem track_track {F G : ℝ × UnitSphere 2 → UnitSphere 2}
    (h : ∀ t u, G (t, F (t, u)) = u) (t : ℝ) (x : E3) : track G t (track F t x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [track]
  set s := t * profile ‖x‖
  have hne : track F t x ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_track, norm_ne_zero_iff]
    exact hx
  have hdir : direction (track F t x) = F (s, direction x) := Subtype.ext (by
    rw [coe_direction hne, norm_track, track, inv_smul_smul₀ (norm_ne_zero_iff.2 hx)])
  show ‖track F t x‖ • (G (_, direction (track F t x)) : E3) = x
  rw [norm_track, hdir, h, norm_smul_direction]

/-- A map of the sphere isotopic to the identity is induced by a motion of the ball. -/
theorem exists_ballMotion_of_isotopic {f : UnitSphere 2 → UnitSphere 2}
    (hf : IsSmoothlyIsotopicToId (𝓡 2) (∅ : Set (UnitSphere 2)) f) :
    ∃ h, IsBallMotion h ∧ ∀ u : UnitSphere 2, h u = f u := by
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ := hf
  have hG0 : ∀ u, G (0, u) = u := fun u => by conv_lhs => rw [← h0 u, hGF]
  have hsm : ∀ (H : ℝ × UnitSphere 2 → UnitSphere 2),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ H → (∀ u, H (0, u) = u) → ∀ t : ℝ,
      ContMDiff (𝓡 3) (𝓡 3) ∞ (track H t) := fun H hH hH0 t => by
    have h := (contMDiff_track hH hH0).comp
      (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun x : E3 => (t, x))
    exact h
  let Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun t =>
    ⟨⟨track F t, track G t, track_track hGF t, track_track hFG t⟩, hsm F hF h0 t, hsm G hG hG0 t⟩
  have happ : ∀ t x, Φ t x = track F t x := fun t x => rfl
  refine ⟨Φ 1, ⟨Φ, contMDiff_track hF h0, contMDiff_track hG hG0,
    fun x => track_of_profile h0 (zero_mul _), rfl,
    ⟨closedBall 0 3, isCompact_closedBall _ _, fun t x hx => ?_⟩, fun t => ?_⟩, fun u => ?_⟩
  · rw [mem_closedBall_zero_iff, not_le] at hx
    exact track_of_profile h0 (by
      rw [profile, Real.smoothTransition.zero_of_nonpos (show 3 - ‖x‖ ≤ 0 by linarith), mul_zero,
        mul_zero])
  · refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
      ⟨track G t x, ?_, (happ t _).trans (track_track hFG t x)⟩
    · show Φ t x ∈ closedBall (0 : E3) 1
      rw [happ, mem_closedBall_zero_iff, norm_track]
      exact mem_closedBall_zero_iff.1 hx
    · rw [mem_closedBall_zero_iff, norm_track]
      exact mem_closedBall_zero_iff.1 hx
  · rw [happ]
    have hu : ‖(u : E3)‖ = 1 := norm_eq_of_mem_sphere u
    have hd : direction (u : E3) = u := Subtype.ext (by
      rw [coe_direction (ne_zero_of_mem_unit_sphere u), hu, inv_one, one_smul])
    rw [track, hu, hd, profile, Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), mul_one, mul_one, h1, one_smul]

/-- At a point of the fixed sphere, a map which keeps the ball inside fixes the tangent plane and
moves the normal outwards; so the segment from its derivative to the identity is invertible. -/
theorem injective_segment_of_fix_sphere {k : E3 → E3} (hk : ContDiff ℝ ∞ k)
    (hinj : ∀ x, Injective (fderiv ℝ k x)) (hfix : ∀ x ∈ sphere (0 : E3) 1, k x = x)
    (hin : ∀ x : E3, ‖x‖ < 1 → ‖k x‖ ≤ 1) {x : E3} (hx : x ∈ sphere (0 : E3) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective ((1 - s) • fderiv ℝ k x + s • ContinuousLinearMap.id ℝ E3) := by
  rw [mem_sphere_zero_iff_norm] at hx
  set D := fderiv ℝ k x
  have hd : HasFDerivAt k D x := (hk.differentiable (by simp) x).hasFDerivAt
  have htan : ∀ v, ⟪x, v⟫ = 0 → D v = v := fun v hv => by
    let c : ℝ → E3 := fun θ => Real.cos (‖v‖ * θ) • x + Real.sin (‖v‖ * θ) • (‖v‖⁻¹ • v)
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    have hlin : HasDerivAt (fun θ : ℝ => ‖v‖ * θ) ‖v‖ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul ‖v‖
    have hc : HasDerivAt c v 0 := by
      have := (hlin.cos.smul_const x).fun_add (hlin.sin.smul_const (‖v‖⁻¹ • v))
      simpa [c, smul_smul, hn] using this
    have hcs : ∀ θ, c θ ∈ sphere (0 : E3) 1 := fun θ => by
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have ho : ⟪x, ‖v‖⁻¹ • v⟫ = 0 := by rw [real_inner_smul_right, hv, mul_zero]
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, ho,
        hx, hu]
      simp [sq_abs]
    have h0 : c 0 = x := by simp [c]
    have h1 : HasDerivAt (k ∘ c) (D v) 0 := HasFDerivAt.comp_hasDerivAt 0 (h0.symm ▸ hd) hc
    rw [show k ∘ c = c from funext fun θ => hfix _ (hcs θ)] at h1
    exact h1.unique hc
  have hge : 0 ≤ ⟪x, D x⟫ := by
    have h1 : HasDerivAt (fun t : ℝ => k (t • x)) (D x) 1 := by
      have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
      have hd' : HasFDerivAt k D ((1 : ℝ) • x) := by rwa [one_smul]
      exact hd'.comp_hasDerivAt 1 hl
    have h2 := h1.norm_sq
    rw [one_smul, hfix x (mem_sphere_zero_iff_norm.2 hx)] at h2
    have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left
      (nhdsWithin_mono _ (show Iio (1 : ℝ) ⊆ {(1 : ℝ)}ᶜ from fun t ht => ne_of_lt ht))
    have h4 : (0 : ℝ) ≤ 2 * ⟪x, D x⟫ := by
      refine ge_of_tendsto h3 ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      have hle := hin (t • x) (by
        rw [norm_smul, hx, mul_one, Real.norm_of_nonneg ht.1.le]; exact ht.2)
      rw [slope_def_field, one_smul, hfix x (mem_sphere_zero_iff_norm.2 hx), hx, one_pow]
      exact div_nonneg_of_nonpos (by nlinarith [norm_nonneg (k (t • x))]) (by linarith [ht.2])
    linarith
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hpos : 0 < ⟪x, D x⟫ := hge.lt_of_ne fun h => by
    have := hinj x ((htan (D x) h.symm).trans rfl)
    rw [this, hxx] at h
    norm_num at h
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  replace hv : (1 - s) • D v + s • v = 0 := hv
  set r : ℝ := ⟪x, v⟫
  have hw : ⟪x, v - r • x⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hxx, mul_one, sub_self]
  have hDv : D v = r • D x + (v - r • x) := by
    rw [← map_smul, ← htan _ hw, ← map_add, add_sub_cancel]
  have h2 := congrArg (fun y => ⟪x, y⟫) hv
  simp only [hDv, inner_add_right, real_inner_smul_right, hw, inner_zero_right, add_zero] at h2
  have hsp : 0 < (1 - s) * ⟪x, D x⟫ + s := by
    rcases hs.2.eq_or_lt with h | h
    · simp [h]
    · linarith [mul_pos (sub_pos.2 h) hpos, hs.1]
  have hr : r = 0 := (mul_eq_zero.1 (show r * ((1 - s) * ⟪x, D x⟫ + s) = 0 by
    linarith [h2])).resolve_right hsp.ne'
  rwa [hDv, hr, zero_smul, zero_smul, zero_add, sub_zero, ← add_smul, sub_add_cancel,
    one_smul] at hv

/-- A diffeomorphism which keeps the ball keeps the sphere. -/
theorem image_sphere_of_image_closedBall (Q : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3)
    (h : Q '' closedBall 0 1 = closedBall 0 1) : Q '' sphere 0 1 = sphere 0 1 := by
  have hfr := Q.toHomeomorph.image_frontier (closedBall (0 : E3) 1)
  rwa [show Q.toHomeomorph '' closedBall (0 : E3) 1 = closedBall 0 1 from h,
    frontier_closedBall _ one_ne_zero] at hfr

/-- A diffeomorphism of space which keeps the ball and fixes the sphere preserves orientation. -/
theorem det_fderiv_pos_of_fix_sphere {k : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}
    (hD : k '' closedBall 0 1 = closedBall 0 1) (hfix : ∀ x ∈ sphere (0 : E3) 1, k x = x)
    {x : E3} (hx : x ∈ sphere (0 : E3) 1) : 0 < (fderiv ℝ k x).det := by
  have hinj : ∀ y, Injective (fderiv ℝ k y) := fun y => by
    rw [← mfderiv_eq_fderiv]
    exact (k.mfderivToContinuousLinearEquiv (by simp) y).injective
  set g : ℝ → E3 →L[ℝ] E3 := fun s => (1 - s) • fderiv ℝ k x + s • ContinuousLinearMap.id ℝ E3
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, (g s).det ≠ 0 := fun s hs h0 =>
    LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2
      (injective_segment_of_fix_sphere k.contMDiff.contDiff hinj hfix (fun y hy =>
        mem_closedBall_zero_iff.1 (hD.le (mem_image_of_mem k (mem_closedBall_zero_iff.2 hy.le))))
        hx hs))
  by_contra hlt
  have hc : ContinuousOn (fun s => (g s).det) (Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
  have h1 : (g 1).det = 1 := by
    simp only [g, sub_self, one_smul]
    rw [show (0 : ℝ) • fderiv ℝ k x = 0 from zero_smul ℝ (fderiv ℝ k x), zero_add]
    exact LinearMap.det_id
  have h0 : (g 0).det = (fderiv ℝ k x).det := by
    simp only [g, sub_zero, one_smul]
    rw [show (0 : ℝ) • ContinuousLinearMap.id ℝ E3 = 0 from
      zero_smul ℝ (ContinuousLinearMap.id ℝ E3), add_zero]
  obtain ⟨s, hs, hs0⟩ := isPreconnected_Icc.intermediate_value (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨h0.trans_le (not_lt.1 hlt), h1.symm ▸ zero_le_one⟩)
  exact hne s hs hs0

/-- The determinant along a motion from the identity stays positive. -/
theorem IsBallMotion.det_fderiv_pos {h : E3 → E3} (hh : IsBallMotion h) (x : E3) :
    0 < (fderiv ℝ h x).det := by
  obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
  obtain ⟨Φ, -, -, -, hΦ1, ⟨K, hK, hΦK⟩, -⟩ := hh
  have hc : Continuous fun y => (fderiv ℝ φ y).det :=
    ContinuousLinearMap.continuous_det.comp (φ.contMDiff.contDiff.continuous_fderiv (by simp))
  have hne : ∀ y, (fderiv ℝ φ y).det ≠ 0 := fun y h0 =>
    LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 (by
      rw [← mfderiv_eq_fderiv]
      exact (φ.mfderivToContinuousLinearEquiv (by simp) y).injective))
  obtain ⟨z, hz⟩ : ∃ z, z ∉ K := by
    by_contra hall
    exact noncompact_univ E3 ((eq_univ_of_forall fun z => not_not.1 fun hz => hall ⟨z, hz⟩) ▸ hK)
  have h1 : (fderiv ℝ φ z).det = 1 := by
    have : (φ : E3 → E3) =ᶠ[𝓝 z] id := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
      rw [← hΦ1]
      exact hΦK 1 w hw
    rw [this.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra hlt
  obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ z)
    hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hlt, h1.symm ▸ zero_le_one⟩)
  exact hne y hy

/-- An orientation-preserving diffeomorphism which keeps the ball is followed by a motion of the
ball to a map which fixes the sphere. -/
theorem exists_ballMotion_fix_sphere (Q : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3)
    (hdet : ∀ x, 0 < (fderiv ℝ Q x).det) (hQ : Q '' closedBall 0 1 = closedBall 0 1) :
    ∃ h, IsBallMotion h ∧ ∀ x ∈ sphere (0 : E3) 1, h (Q x) = x := by
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : PreconnectedSpace (UnitSphere 2) := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  have hS := image_sphere_of_image_closedBall Q hQ
  have hS' : ∀ u : UnitSphere 2, Q.symm u ∈ sphere (0 : E3) 1 := fun u => by
    obtain ⟨y, hy, hyu⟩ := hS.ge u.2
    rw [← hyu, Q.symm_apply_apply]
    exact hy
  let f : UnitSphere 2 ≃ₜ UnitSphere 2 :=
    { toFun := fun u => ⟨Q u, hS.le (mem_image_of_mem Q u.2)⟩
      invFun := fun u => ⟨Q.symm u, hS' u⟩
      left_inv := fun u => Subtype.ext (Q.symm_apply_apply u)
      right_inv := fun u => Subtype.ext (Q.apply_symm_apply u)
      continuous_toFun := (Q.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Q.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hfm : ContMDiff (𝓡 2) (𝓡 2) ∞ f :=
    (Q.contMDiff.comp (contMDiff_coe_sphere (n := 2))).codRestrict_sphere (n := 2) fun u => (f u).2
  have hfm' : ContMDiff (𝓡 2) (𝓡 2) ∞ f.symm :=
    (Q.symm.contMDiff.comp (contMDiff_coe_sphere (n := 2))).codRestrict_sphere (n := 2)
      fun u => (f.symm u).2
  set o := ManifoldOrientation.sphere 2
  have key : ∀ (ψ : UnitSphere 2 ≃ₜ UnitSphere 2), ψ ∈ Canon.diffeomorphismGroup (𝓡 2) _ →
      IsOrientationPreserving o o ψ →
      ∃ h, IsBallMotion h ∧ ∀ u : UnitSphere 2, h (ψ u) = u := fun ψ hψ ho => by
    have := Canon.MappingClassGroup.subsingleton_sphere o
    obtain ⟨h, hh, hhu⟩ := exists_ballMotion_of_isotopic (Canon.MappingClassGroup.mk_eq_one_iff.1
      (Subsingleton.elim (Canon.MappingClassGroup.mk o ∅ ⟨ψ, hψ, ho, image_empty _⟩) 1))
    obtain ⟨g, hg, hgh, -⟩ := hh.exists_inverse
    exact ⟨g, hg, fun u => by rw [← hhu u, hgh]⟩
  have hd : ∀ u, Bijective (Canon.differential (𝓡 2) (𝓡 2) f u) := fun u =>
    ((({ f.toEquiv with contMDiff_toFun := hfm, contMDiff_invFun := hfm' } :
      UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2).mfderivToContinuousLinearEquiv (by simp) u).bijective)
  by_cases ho : IsOrientationPreserving o o f
  · obtain ⟨h, hh, hhu⟩ := key f ⟨hfm, hfm'⟩ ho
    exact ⟨h, hh, fun x hx => hhu ⟨x, hx⟩⟩
  -- otherwise a reflection follows, and its determinant is wrong
  exfalso
  obtain ⟨u₀⟩ : Nonempty (UnitSphere 2) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hr : IsOrientationPreserving o (-o) f := fun u => by
    rcases Canon.preservesOrientationAt_or_neg (o := o) (o' := o) (hd u₀) with h | h
    · exact (ho fun y => h.of_isPreconnected (s := univ) isPreconnected_univ
        (fun z _ => (hfm.of_le (by simp)) z) (fun z _ => hd z) (mem_univ _) (mem_univ y)).elim
    · exact h.of_isPreconnected (s := univ) isPreconnected_univ
        (fun z _ => (hfm.of_le (by simp)) z) (fun z _ => hd z) (mem_univ _) (mem_univ u)
  let e := (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))ᗮ.reflection
  have he : LinearMap.det e.toLinearEquiv.toLinearMap < 0 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num
  set r := Canon.sphereIsometryMap e
  have hrs : r ∈ Canon.diffeomorphismGroup (𝓡 2) (UnitSphere 2) :=
    ⟨Canon.contMDiff_sphereIsometryMap e, Canon.contMDiff_sphereIsometryMap e.symm⟩
  have hro : IsOrientationPreserving (-o) o r := by
    have h := Canon.isOrientationPreserving_neg_neg_iff.2
      (Canon.isOrientationReversing_sphereIsometryMap e he)
    rwa [neg_neg] at h
  obtain ⟨h, hh, hhu⟩ := key (r * f) (mul_mem hrs ⟨hfm, hfm'⟩)
    (hro.comp hr (hrs.1.mdifferentiable (by simp)) (hfm.mdifferentiable (by simp)))
  obtain ⟨φ, hφ⟩ := hh.exists_diffeomorph
  let R := e.toContinuousLinearEquiv.toDiffeomorph
  let k : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := (Q.trans R).trans φ
  have hkfix : ∀ x ∈ sphere (0 : E3) 1, k x = x := fun x hx => by
    show φ (e (Q x)) = x
    rw [hφ]
    exact hhu ⟨x, hx⟩
  have hkD : k '' closedBall 0 1 = closedBall 0 1 := by
    show (fun x => φ (e (Q x))) '' closedBall 0 1 = _
    rw [← image_image (g := fun y => φ (e y)) (f := Q), hQ, ← image_image (g := φ) (f := e), hφ]
    rw [show e '' closedBall (0 : E3) 1 = closedBall 0 1 by
      rw [e.image_closedBall, map_zero], hh.image_closedBall]
  have hx₀ : (u₀ : E3) ∈ sphere (0 : E3) 1 := u₀.2
  have hpos := det_fderiv_pos_of_fix_sphere hkD hkfix hx₀
  have hchain : fderiv ℝ k (u₀ : E3) = (fderiv ℝ h (e (Q u₀))).comp
      ((e.toContinuousLinearEquiv : E3 →L[ℝ] E3).comp (fderiv ℝ Q u₀)) := by
    subst hφ
    exact ((φ.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt.comp (u₀ : E3)
      ((e.toContinuousLinearEquiv.hasFDerivAt).comp (u₀ : E3)
        (Q.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt)).fderiv
  rw [hchain] at hpos
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at hpos
  have h1 : 0 < LinearMap.det (fderiv ℝ h (e (Q u₀))).toLinearMap := hh.det_fderiv_pos _
  have h2 : 0 < LinearMap.det (fderiv ℝ Q u₀).toLinearMap := hdet _
  exact hpos.not_gt (mul_neg_of_pos_of_neg h1 (mul_neg_of_neg_of_pos he h2))

/-- An isotopy from the identity which fixes the sphere keeps the ball. -/
theorem image_closedBall_of_fix_sphere {Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × E3 => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × E3 => (Φ p.1).symm p.2)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦK : ∀ t, ∀ x ∈ sphere (0 : E3) 1, Φ t x = x) (t : ℝ) :
    Φ t '' closedBall 0 1 = closedBall 0 1 := by
  have hb : ∀ s, ∀ x ∈ ball (0 : E3) 1, Φ s x ∈ ball (0 : E3) 1 := fun s x hx => by
    have hc : Continuous fun s => ‖Φ s x‖ := continuous_norm.comp
      (hΦ.continuous.comp (continuous_id.prodMk continuous_const))
    by_contra hout
    have h0 : ‖Φ 0 x‖ < 1 := by rw [hΦ0]; exact mem_ball_zero_iff.1 hx
    obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ)) (mem_univ s)
      hc.continuousOn (show (1 : ℝ) ∈ Icc _ _ from
        ⟨h0.le, not_lt.1 fun h => hout (mem_ball_zero_iff.2 h)⟩)
    have hrS : Φ r x ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2 hr
    have : Φ r x = x := (Φ r).injective (hΦK r _ hrS)
    rw [this, mem_sphere_zero_iff_norm] at hrS
    exact (mem_ball_zero_iff.1 hx).ne hrS
  have hb' : ∀ s, ∀ x ∈ ball (0 : E3) 1, (Φ s).symm x ∈ ball (0 : E3) 1 := fun s x hx => by
    have hc : Continuous fun s => ‖(Φ s).symm x‖ := continuous_norm.comp
      (hΦ'.continuous.comp (continuous_id.prodMk continuous_const))
    by_contra hout
    have h0 : ‖(Φ 0).symm x‖ < 1 := by
      rw [show (Φ 0).symm x = x from
        (Φ 0).injective (((Φ 0).apply_symm_apply x).trans (hΦ0 x).symm)]
      exact mem_ball_zero_iff.1 hx
    obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : ℝ)) (mem_univ s)
      hc.continuousOn (show (1 : ℝ) ∈ Icc _ _ from
        ⟨h0.le, not_lt.1 fun h => hout (mem_ball_zero_iff.2 h)⟩)
    have hrS : (Φ r).symm x ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2 hr
    have : x = (Φ r).symm x := by
      conv_lhs => rw [← (Φ r).apply_symm_apply x, hΦK r _ hrS]
    rw [← this, mem_sphere_zero_iff_norm] at hrS
    exact (mem_ball_zero_iff.1 hx).ne hrS
  rw [← ball_union_sphere, image_union]
  congr 1
  · exact subset_antisymm (image_subset_iff.2 (hb t))
      fun x hx => ⟨_, hb' t x hx, (Φ t).apply_symm_apply x⟩
  · exact (image_congr (hΦK t)).trans (image_id _)

/-- An orientation-preserving diffeomorphism which keeps the ball is followed by a motion of the
ball to a map which is the identity near the sphere. -/
theorem exists_ballMotion_eventuallyEq_id (Q : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3)
    (hdet : ∀ x, 0 < (fderiv ℝ Q x).det) (hQ : Q '' closedBall 0 1 = closedBall 0 1) :
    ∃ h, IsBallMotion h ∧ ∀ᶠ x in 𝓝ˢ (sphere (0 : E3) 1), h (Q x) = x := by
  obtain ⟨h₁, hh₁, hfix⟩ := exists_ballMotion_fix_sphere Q hdet hQ
  obtain ⟨φ, rfl⟩ := hh₁.exists_diffeomorph
  let k := Q.trans φ
  have hkD : k '' closedBall 0 1 = closedBall 0 1 := by
    show (fun x => φ (Q x)) '' closedBall 0 1 = _
    rw [← image_image (g := φ) (f := Q), hQ, hh₁.image_closedBall]
  have hinj : ∀ y, Injective (fderiv ℝ k y) := fun y => by
    rw [← mfderiv_eq_fderiv]
    exact (k.mfderivToContinuousLinearEquiv (by simp) y).injective
  obtain ⟨Φ, hΦ, hΦ', hΦ0, ⟨C, hC, -, hΦC⟩, hΦK, hev⟩ := exists_straighten_near
    k.contMDiff.contDiff (isCompact_sphere (0 : E3) 1) hfix
    (fun x hx s hs => injective_segment_of_fix_sphere k.contMDiff.contDiff hinj hfix
      (fun y hy => mem_closedBall_zero_iff.1
        (hkD.le (mem_image_of_mem k (mem_closedBall_zero_iff.2 hy.le)))) hx hs)
    isOpen_univ (subset_univ _)
  have hball := image_closedBall_of_fix_sphere hΦ hΦ' hΦ0 hΦK
  exact ⟨Φ 1 ∘ φ, IsBallMotion.comp ⟨Φ, hΦ, hΦ', hΦ0, rfl, ⟨C, hC, hΦC⟩, hball⟩ hh₁, hev⟩

end HandleCalculus.Gamma4
