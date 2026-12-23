/-
Meridian disks of isotopic links of the 3-sphere correspond.
-/
import Canon.Lemmas.FurtherTheory.MeridianCircle.Disks
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks.Chart
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks.Stretch
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks.Thickening

/-!
# Meridian disks of isotopic links

Small concentric parts of the meridian disks of a link in the 3-sphere are fibres of tubes, and a
diffeomorphism of the sphere that fixes the link carries such a part to the whole disk. Hence
meridian disks of isotopic links correspond, up to a reflection.

## Main results

* `SingularInstanton.MeridianDisk.exists_diffeomorph_smul`: the radius of a meridian disk may be
  changed.
* `SingularInstanton.MeridianDisk.exists_tube_univBall`: small parts are fibres of tubes.
* `SingularInstanton.MeridianDisk.exists_diffeomorph_link`: the theorem.
* `SingularInstanton.MeridianDisk.exists_diffeomorph`: the case of knots.
-/

open Function Set Metric Manifold
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.SingularDetection

/-- Multiples of two vectors, the longer vector with the larger factor, spread them apart. -/
theorem mul_norm_sq_le_inner_smul_sub {a b c : ℝ} {z w : ℂ} (ha : c ≤ a) (hb : c ≤ b)
    (h : 0 ≤ (a - b) * (‖w‖ ^ 2 - ‖z‖ ^ 2)) :
    c * ‖w - z‖ ^ 2 ≤ ⟪a • w - b • z, w - z⟫ := by
  have h1 : ⟪a • w - b • z, w - z⟫ =
      (a + b) / 2 * ‖w - z‖ ^ 2 + (a - b) * (‖w‖ ^ 2 - ‖z‖ ^ 2) / 2 := by
    rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm w z]
    ring
  have h2 := mul_le_mul_of_nonneg_right (show c ≤ (a + b) / 2 by linarith) (sq_nonneg ‖w - z‖)
  rw [h1]
  linarith

/-- The inverse of the radial diffeomorphism of the plane onto a ball. -/
theorem univBall_zero_symm_apply {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < r) :
    (OpenPartialHomeomorph.univBall (0 : ℂ) r).symm z = (√(r ^ 2 - ‖z‖ ^ 2))⁻¹ • z := by
  have h0 : 0 < r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set u := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have h1 : u ((√(r ^ 2 - ‖z‖ ^ 2))⁻¹ • z) = z := by
    have h2 : √(1 + ‖(√(r ^ 2 - ‖z‖ ^ 2))⁻¹ • z‖ ^ 2) = r / √(r ^ 2 - ‖z‖ ^ 2) := by
      rw [← Real.sqrt_sq (div_pos hr (Real.sqrt_pos.2 h0)).le, norm_smul, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, div_pow, Real.sq_sqrt h0.le]
      congr 1
      field_simp
      ring
    rw [Knot.univBall_zero_apply hr, h2, smul_smul]
    have h3 := (Real.sqrt_pos.2 h0).ne'
    rw [show r * (r / √(r ^ 2 - ‖z‖ ^ 2))⁻¹ * (√(r ^ 2 - ‖z‖ ^ 2))⁻¹ = 1 by field_simp, one_smul]
  rw [← h1, u.left_inv (by simp [u]), h1]

/-- The inverse of the radial diffeomorphism of the plane onto a ball is strongly monotone. -/
theorem inv_mul_norm_sq_le_inner_univBall_symm {r : ℝ} (hr : 0 < r) {z w : ℂ} (hz : ‖z‖ < r)
    (hw : ‖w‖ < r) : r⁻¹ * ‖w - z‖ ^ 2 ≤ ⟪(OpenPartialHomeomorph.univBall (0 : ℂ) r).symm w -
      (OpenPartialHomeomorph.univBall (0 : ℂ) r).symm z, w - z⟫ := by
  have h0 : ∀ {z : ℂ}, ‖z‖ < r → 0 < r ^ 2 - ‖z‖ ^ 2 := fun {z} hz => by nlinarith [norm_nonneg z]
  have h1 : ∀ {z : ℂ}, ‖z‖ < r → r⁻¹ ≤ (√(r ^ 2 - ‖z‖ ^ 2))⁻¹ := fun {z} hz =>
    inv_anti₀ (Real.sqrt_pos.2 (h0 hz)) (Real.sqrt_le_iff.2 ⟨hr.le, by nlinarith [norm_nonneg z]⟩)
  rw [univBall_zero_symm_apply hr hz, univBall_zero_symm_apply hr hw]
  refine mul_norm_sq_le_inner_smul_sub (h1 hw) (h1 hz) ?_
  rcases le_total (‖z‖ ^ 2) (‖w‖ ^ 2) with h | h
  · exact mul_nonneg (sub_nonneg.2 (inv_anti₀ (Real.sqrt_pos.2 (h0 hw))
      (Real.sqrt_le_sqrt (by linarith)))) (sub_nonneg.2 h)
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (inv_anti₀ (Real.sqrt_pos.2 (h0 hz))
      (Real.sqrt_le_sqrt (by linarith)))) (sub_nonpos.2 h)

end FurtherProofs.SingularDetection

open FurtherProofs.SingularDetection

namespace SingularInstanton.MeridianDisk

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n}
  {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}

/-- A meridian disk of a link in the 3-sphere has a thickening with its axis in the link. -/
theorem exists_thickening (D : MeridianDisk K i t v) :
    ∃ q : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, (∀ w, q (0, w) = D w) ∧
      (∀ s, q (s, 0) = K i (t + s)) ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ q (0, w) := by
  obtain ⟨f, k, v₀, D₀, hf, -, hk, hD⟩ := exists_chart_meridianDisk D
  have hd : ∀ w u, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D₀ w u = fderiv ℝ D₀ w u := fun w u =>
    congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u) mfderiv_eq_fderiv
  have hγ : deriv (fun s => k i (t + s)) 0 =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (k i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
    rw [deriv_comp_const_add, add_zero, ← fderiv_apply_one_eq_deriv]
    exact congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ 1) mfderiv_eq_fderiv.symm
  obtain ⟨Φ, hΦ, hΦ0, hΦk, hΦd⟩ := FurtherProofs.SingularDetection.exists_thickening
    (γ := fun s => k i (t + s)) ((k.contDiff i).comp (contDiff_const.add contDiff_id))
    (contMDiff_iff_contDiff.1 D₀.contMDiff) (by rw [add_zero, D₀.apply_zero])
    (B := closedBall 0 1) (by simp) (fun w hw u u' h => D₀.mfderiv_injective
      (mem_closedBall_zero_iff.1 hw) ((hd w u).trans (h.trans (hd w u').symm))) fun w h =>
      D₀.mfderiv_ne w ((hd 0 w).trans (h.trans hγ))
  refine ⟨f ∘ Φ, fun w => by rw [comp_apply, hΦ0, hD], fun s => by rw [comp_apply, hΦk, hk],
    fun w hw => ?_⟩
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ (0, w) :=
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun x => hΦ.contMDiff x)
      (by rw [mfderiv_eq_fderiv]; exact hΦd w hw)
  exact h1.comp (𝓡 3) _ (hf _)

/-- The radius of a meridian disk of a link in the 3-sphere may be changed by a diffeomorphism that
fixes the link. -/
theorem exists_diffeomorph_smul (D : MeridianDisk K i t v) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (sphereOrientation 3).Preserves (sphereOrientation 3) Ξ ∧ (∀ j s, Ξ (K j s) = K j s) ∧
        ∀ w : ℂ, ‖w‖ ≤ 1 → Ξ (D (r • w)) = D w := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨q, hqD, hqK, hq⟩ := D.exists_thickening
  have hb : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) r → ‖w‖ ≤ r := fun hw => mem_closedBall_zero_iff.1 hw
  obtain ⟨Ξ, hΞo, hΞK, hΞ⟩ := exists_diffeomorph_stretch (sphereOrientation 3) T D hq hqD hqK
    (isCompact_closedBall 0 r) isOpen_univ (subset_univ _) (mem_univ _) (g := fun w => r⁻¹ • w)
    (contDiff_id.const_smul r⁻¹).contDiffOn (smul_zero _) (inv_pos.2 hr) (fun z _ w _ => by
      rw [← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq])
    (closedBall_subset_closedBall hr1) fun w hw => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_le_one₀ hr]
      exact hb hw
  refine ⟨Ξ, hΞo, hΞK, fun w hw => ?_⟩
  rw [hΞ, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le hw

/-- A small concentric part of a meridian disk of a link in the 3-sphere is a fibre of a tube. -/
theorem exists_tube_univBall (D : MeridianDisk K i t v) :
    ∃ (T : Knot.Tube K) (r : ℝ), 0 < r ∧ r ≤ 1 ∧
      ∀ w : ℂ, T i (t, w) = D (OpenPartialHomeomorph.univBall (0 : ℂ) r w) := by
  obtain ⟨f, k, v₀, D₀, hf, hi, hk, hD⟩ := exists_chart_meridianDisk D
  obtain ⟨T, r, hr, hr1, hT⟩ := FurtherTheory.exists_tube_univBall D₀
  exact ⟨(T.map f hf.contMDiff hi fun x =>
    ((hf x).mfderivToContinuousLinearEquiv (by simp)).injective).copy K fun j s => (hk j s).symm,
    r, hr, hr1, fun w => (congrArg f (hT w)).trans (hD _)⟩

/-- The part of a meridian disk that is a fibre of a tube is carried to the whole disk by a
diffeomorphism that fixes the link. -/
theorem exists_diffeomorph_univBall (D : MeridianDisk K i t v) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (sphereOrientation 3).Preserves (sphereOrientation 3) Ξ ∧ (∀ j s, Ξ (K j s) = K j s) ∧
        ∀ w : ℂ, ‖w‖ ≤ 1 → Ξ (D (OpenPartialHomeomorph.univBall (0 : ℂ) r w)) = D w := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨q, hqD, hqK, hq⟩ := D.exists_thickening
  set u := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hu : ∀ w, u.symm (u w) = w := fun w => u.left_inv (by simp [u])
  have hub : ∀ w, u w ∈ ball (0 : ℂ) r := ThinTube.univBall_mem_ball hr
  obtain ⟨Ξ, hΞo, hΞK, hΞ⟩ := exists_diffeomorph_stretch (sphereOrientation 3) T D hq hqD hqK
    (κ := u '' closedBall 0 1) (U := ball 0 r)
    ((isCompact_closedBall 0 1).image (OpenPartialHomeomorph.continuous_univBall 0 r)) isOpen_ball
    (by rintro _ ⟨w, -, rfl⟩; exact hub w) (mem_ball_self hr)
    OpenPartialHomeomorph.contDiffOn_univBall_symm
    (OpenPartialHomeomorph.univBall_symm_apply_center 0 r) (inv_pos.2 hr)
    (fun z hz w hw => inv_mul_norm_sq_le_inner_univBall_symm hr (mem_ball_zero_iff.1 hz)
      (mem_ball_zero_iff.1 hw))
    (by
      rintro _ ⟨w, -, rfl⟩
      exact ball_subset_closedBall (ball_subset_ball hr1 (hub w))) (by
      rintro _ ⟨w, hw, rfl⟩
      rwa [hu])
  exact ⟨Ξ, hΞo, hΞK, fun w hw => by
    rw [hΞ _ (mem_image_of_mem u (mem_closedBall_zero_iff.2 hw)), hu]⟩

/-- A meridian disk is one of the link with its parameters shifted. -/
theorem exists_shift (D : MeridianDisk K i t v)
    {K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : ∀ j s, K₁ j s = K j (t + s)) : ∃ (v₁ : TangentSpace (𝓡 3) (K₁ i 0))
      (D₁ : MeridianDisk K₁ i 0 v₁), ∀ w, D₁ w = D w := by
  have h0 : K₁ i 0 = K i t := by rw [h, add_zero]
  have hd : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K₁ i) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
    have h1 := Knot.Link.mfderiv_comp_map_of_hasFDerivAt (f := K i) (g := fun s : ℝ => t + s)
      (w := 0) ((K.contMDiff i).mdifferentiableAt (by simp)) ((hasFDerivAt_id (0 : ℝ)).const_add t)
    rw [show (fun s => K i (t + s)) = K₁ i from funext fun s => (h i s).symm] at h1
    refine (congrArg (fun φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ 1) h1).trans ?_
    have h2 : ∀ t', t' = t → (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (1 : ℝ) = (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
      rintro _ rfl
      rfl
    exact h2 _ (add_zero t)
  exact ⟨v,
    { toFun := D
      contMDiff' := D.contMDiff
      mfderiv_injective' := fun w hw => D.mfderiv_injective hw
      injOn' := D.injOn
      apply_zero' := D.apply_zero.trans h0.symm
      eq_zero_of_apply_eq' := fun w hw j s hs => D.eq_zero_of_apply_eq hw (hs.trans (h j s))
      mfderiv_ne' := fun w hw => D.mfderiv_ne w (hw.trans hd)
      mfderiv_one' := D.mfderiv_one }, fun _ => rfl⟩

/-- Meridian disks of isotopic links of the 3-sphere, at components with the same label, correspond
under an orientation-preserving diffeomorphism of the sphere that carries one link to the other, up
to a reflection of one disk in its real axis. -/
theorem exists_diffeomorph_link
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hK : K.IsotopicB K')
    {i : Fin n} {t t' : ℝ} {v : TangentSpace (𝓡 3) (K i t)} {v' : TangentSpace (𝓡 3) (K' i t')}
    (D : MeridianDisk K i t v) (D' : MeridianDisk K' i t' v') :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (sphereOrientation 3).Preserves (sphereOrientation 3) Ξ ∧
      (∀ j s, Ξ (K j (t + s)) = K' j (t' + s)) ∧
      ((∀ w : ℂ, ‖w‖ ≤ 1 → Ξ (D w) = D' w) ∨
        ∀ w : ℂ, ‖w‖ ≤ 1 → Ξ (D w) = D' ((starRingEnd ℂ) w)) := by
  -- shift the parameters
  have hs : ∀ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (a : ℝ),
      ∃ L₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
        (∀ j s, L₁ j s = L j (a + s)) ∧ L.IsotopicB L₁ := fun L a =>
    ⟨L.reparam (fun _ s => a + s) (fun _ => contDiff_const.add contDiff_id)
      (fun _ s => by rw [deriv_const_add, deriv_id'']; exact one_pos) (fun _ s => by ring),
      fun _ _ => rfl, L.isotopic_reparam _ _ _ _⟩
  obtain ⟨K₁, hK₁, hKK₁⟩ := hs K t
  obtain ⟨K₁', hK₁', hKK₁'⟩ := hs K' t'
  obtain ⟨v₁, D₁, hD₁⟩ := D.exists_shift hK₁
  obtain ⟨v₁', D₁', hD₁'⟩ := D'.exists_shift hK₁'
  obtain ⟨T, r, hr, hr1, hT⟩ := D₁.exists_tube_univBall
  obtain ⟨T', r', hr', hr1', hT'⟩ := D₁'.exists_tube_univBall
  obtain ⟨c, hc⟩ := T.exists_conjOn_preserves (sphereOrientation 3)
  obtain ⟨c', hc'⟩ := T'.exists_conjOn_preserves (sphereOrientation 3)
  -- carry one link to the other, then one tube to the other
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ :=
    ((hKK₁.symm.trans hK).trans hKK₁').exists_diffeomorph_family_sphere
  have hψo := (sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1
  let A : Knot.Tube K₁' := ((T.conjOn c).mapDiffeo (ψ 1)).copy K₁' fun j s => (hψ1 j s).symm
  obtain ⟨Ξ, hΞo, hΞ⟩ := A.exists_diffeomorph_twist_sphere (T'.conjOn c')
    (Knot.Tube.PreservesOrientation.mapDiffeo (T := T.conjOn c) hc hψo) hc'
  have hΦK : ∀ j s, Ξ (ψ 1 (K₁ j s)) = K₁' j s := fun j s =>
    (congrArg Ξ ((hψ1 j s).trans ((A.twist _).core j s).symm)).trans
      ((hΞ j s 0 (by simp)).trans ((T'.conjOn c').core j s))
  obtain ⟨θ, hθo, hθK, hθ⟩ := D₁.exists_diffeomorph_univBall hr hr1
  obtain ⟨θ', hθo', hθK', hθ'⟩ := D₁'.exists_diffeomorph_univBall hr' hr1'
  have hΦD : (∀ w : ℂ, ‖w‖ ≤ 1 → Ξ (ψ 1 (T i (0, w))) = T' i (0, w)) ∨
      ∀ w : ℂ, ‖w‖ ≤ 1 → Ξ (ψ 1 (T i (0, w))) = T' i (0, (starRingEnd ℂ) w) := by
    have h1 : ∀ w : ℂ, ‖w‖ ≤ 1 → Ξ (ψ 1 (T i (Knot.Tube.discConjIf (c i) (0, w)))) =
        T' i (Knot.Tube.discConjIf (c' i) (0, w)) := fun w hw => by
      rw [← Knot.Tube.conjOn_apply, ← Knot.Tube.conjOn_apply, ← hΞ i 0 w hw,
        Knot.Tube.twist_apply_zero]
      rfl
    have h2 : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(starRingEnd ℂ) w‖ ≤ 1 := fun w hw => by rwa [Complex.norm_conj]
    cases hc0 : c i <;> cases hc0' : c' i <;> rw [hc0, hc0'] at h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inr fun w hw => by simpa [Knot.Tube.discConjIf] using h1 _ (h2 w hw)
    · exact Or.inl fun w hw => by simpa [Knot.Tube.discConjIf] using h1 _ (h2 w hw)
  have hd : ∀ (Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), MDifferentiable (𝓡 3) (𝓡 3) Ψ := fun Ψ =>
    Ψ.contMDiff.mdifferentiable (by simp)
  have hθD : ∀ w : ℂ, ‖w‖ ≤ 1 → θ.symm (D w) = T i (0, w) := fun w hw => by
    rw [hT, ← hD₁, ← hθ w hw, θ.symm_apply_apply]
  refine ⟨((θ.symm.trans (ψ 1)).trans Ξ).trans θ', hθo'.comp (hΞo.comp (hψo.comp
    hθo.diffeomorph_symm (hd (ψ 1)) (hd θ.symm)) (hd Ξ) (hd (θ.symm.trans (ψ 1)))) (hd θ')
      (hd ((θ.symm.trans (ψ 1)).trans Ξ)), fun j s => ?_,
    hΦD.imp (fun h w hw => ?_) fun h w hw => ?_⟩
  · show θ' (Ξ (ψ 1 (θ.symm (K j (t + s))))) = _
    rw [← hK₁, ← hθK j s, θ.symm_apply_apply, hΦK, hθK', hK₁']
  · show θ' (Ξ (ψ 1 (θ.symm (D w)))) = _
    rw [hθD w hw, h w hw, hT', hθ' w hw, hD₁']
  · show θ' (Ξ (ψ 1 (θ.symm (D w)))) = _
    rw [hθD w hw, h w hw, hT', hθ' _ (by rwa [Complex.norm_conj]), hD₁']

/-- Meridian disks of isotopic knots of the 3-sphere correspond under an orientation-preserving
diffeomorphism of the sphere that carries one knot to the other, up to a reflection of one disk in
its real axis. -/
theorem exists_diffeomorph
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : K.IsotopicB K')
    {t t' : ℝ} {v : TangentSpace (𝓡 3) (K 0 t)} {v' : TangentSpace (𝓡 3) (K' 0 t')}
    (D : MeridianDisk K 0 t v) (D' : MeridianDisk K' 0 t' v') :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (sphereOrientation 3).Preserves (sphereOrientation 3) Ξ ∧
      (∀ s, Ξ (K 0 (t + s)) = K' 0 (t' + s)) ∧
      ((∀ w : ℂ, ‖w‖ ≤ 1 → Ξ (D w) = D' w) ∨
        ∀ w : ℂ, ‖w‖ ≤ 1 → Ξ (D w) = D' ((starRingEnd ℂ) w)) := by
  obtain ⟨Ξ, ho, hk, hd⟩ := exists_diffeomorph_link hK D D'
  exact ⟨Ξ, ho, hk 0, hd⟩

end SingularInstanton.MeridianDisk

end
