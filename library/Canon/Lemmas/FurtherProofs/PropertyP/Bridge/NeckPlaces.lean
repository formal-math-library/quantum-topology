/-
Surfaces in necks and in slabs as the fibres of maps to the plane.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PointPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.End.Places

/-!
# Surfaces in necks as points of the plane

Parallel copies of a surface in a neck, and the surfaces before the holes of a cylinder, are fibres
of maps to the plane.  So the copies in the necks around two of the holes of a cut cylinder can be
moved to the fibres before the holes.

## Main definitions

* `FurtherProofs.PropertyP.IsStack.cutPlane`: the height and the time on the cut cylinder, as a
  map to the plane.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.isPlaneMap`
* `FurtherProofs.PropertyP.SurfaceNeck.exists_isPoint_of_mem_places`
* `FurtherProofs.PropertyP.IsStack.exists_isPoint_of_mem_places`
* `FurtherProofs.PropertyP.IsStack.number_necks`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A linear map of the plane preserves the orientation if its determinant is positive. -/
theorem im_conj_apply_mul_apply (L : ℂ →L[ℝ] ℂ) :
    (conj (L 1) * L Complex.I).im = LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

/-- Holomorphic functions preserve the orientation. -/
theorem exists_hasStrictFDerivAt {κ : ℂ → ℂ} {w z : ℂ} (h : HasStrictDerivAt κ w z) (hw : w ≠ 0) :
    ∃ L : ℂ →L[ℝ] ℂ, HasStrictFDerivAt κ L z ∧ 0 < (conj (L 1) * L Complex.I).im := by
  refine ⟨_, h.hasStrictFDerivAt.restrictScalars ℝ, ?_⟩
  have h1 : 0 < w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_apply]
    exact Complex.normSq_pos.2 hw
  simpa using h1

section Step

variable {a b : ℝ}

theorem stepBetween_eq_half_iff (h : a < b) {t : ℝ} :
    stepBetween a b t = 1 / 2 ↔ t = (a + b) / 2 := by
  rw [stepBetween, Real.smoothTransition_eq_half_iff, div_eq_iff (sub_pos.2 h).ne']
  constructor <;> intro h <;> linarith

theorem exists_hasDerivAt_stepBetween (h : a < b) :
    ∃ d > 0, HasDerivAt (stepBetween a b) d ((a + b) / 2) := by
  have h1 : (((a + b) / 2 - a) / (b - a)) = 1 / 2 := by
    rw [div_eq_iff (sub_pos.2 h).ne']
    ring
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (1 / 2))
      (((a + b) / 2 - a) / (b - a)) := by
    rw [h1]
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  exact ⟨_, mul_pos (Real.deriv_smoothTransition_pos (by norm_num) (by norm_num))
    (one_div_pos.2 (sub_pos.2 h)), h2.comp ((a + b) / 2)
      (((hasDerivAt_id _).sub_const a).div_const (b - a))⟩

/-- The function of a surface in a slice, where the slice and the circle are coordinates of the
plane, preserves the orientation. -/
theorem exists_hasFDerivAt_step (h : a < b) : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u : ℂ =>
      (stepBetween a b u.re : ℂ) - (1 - stepBetween a b u.re) * Complex.exp (-u.im * Complex.I)) L
        ((a + b) / 2 : ℝ) ∧ 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) := by
  obtain ⟨d, hd, hσ⟩ := exists_hasDerivAt_stepBetween h
  have h0 : HasFDerivAt (fun u : ℂ => stepBetween a b u.re) (d • Complex.reCLM)
      ((a + b) / 2 : ℝ) := HasDerivAt.comp_hasFDerivAt (h₂ := stepBetween a b)
        (((a + b) / 2 : ℝ) : ℂ) hσ Complex.reCLM.hasFDerivAt
  have h1 : HasFDerivAt (fun u : ℂ => (stepBetween a b u.re : ℂ))
      (Complex.ofRealCLM.comp (d • Complex.reCLM)) ((a + b) / 2 : ℝ) :=
    Complex.ofRealCLM.hasFDerivAt.comp (((a + b) / 2 : ℝ) : ℂ) h0
  have h2 := (((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt
    (x := (((a + b) / 2 : ℝ) : ℂ))).neg.mul_const Complex.I).cexp
  refine ⟨_, h1.sub ((h1.const_sub 1).mul h2), ?_⟩
  rw [← im_conj_apply_mul_apply]
  have h3 : stepBetween a b ((a + b) / 2) = 1 / 2 := (stepBetween_eq_half_iff h).2 rfl
  simp [h3]
  positivity

end Step

/-- **A surface in a slice is a point** for every map to the plane which is near the surface a map
`κ` of the slice and the circle to the plane. -/
theorem Slab.isPoint_place {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {S : Slab X}
    {E : X → ℂ} (hE : S.IsAngle E) {a b : ℝ} (h : 0 < a ∧ a < b ∧ b < 1) {c : X → ℂ} {V : Set X}
    {κ : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} (hκ : HasStrictFDerivAt κ L ((a + b) / 2 : ℝ))
    (hL : 0 < (conj (L 1) * L Complex.I).im)
    (hV : ∀ x ∈ S.region, S.time x = (a + b) / 2 → E x = -1 →
      x ∈ V ∧ ∀ᶠ y in 𝓝 x, c y = κ (S.time y - (-E y).arg * Complex.I))
    (hV' : ∀ x ∈ V, c x = κ ((a + b) / 2 : ℝ) →
      x ∈ S.region ∧ S.time x = (a + b) / 2 ∧ E x = -1) :
    (S.place hE h).IsPoint c V (κ ((a + b) / 2 : ℝ)) := by
  have hz : ∀ x, x ∈ (S.place hE h).zeros ↔ x ∈ S.region ∧ S.time x = (a + b) / 2 ∧ E x = -1 :=
    fun x => by
    refine and_congr_right fun hx => ?_
    have h1 : (S.place hE h).toFun x = (stepBetween a b (S.time x) : ℂ) +
      (1 - stepBetween a b (S.time x)) * E x := rfl
    rw [h1]
    constructor
    · intro h2
      have h3 := eq_half_of_add_eq_zero (hE.norm_eq_one x hx) h2
      refine ⟨(stepBetween_eq_half_iff h.2.1).1 h3, ?_⟩
      rw [h3] at h2
      push_cast at h2
      linear_combination 2 * h2
    · rintro ⟨h2, h3⟩
      rw [(stepBetween_eq_half_iff h.2.1).2 h2, h3]
      norm_num
  obtain ⟨R, hR, hR0⟩ := exists_hasFDerivAt_step h.2.1
  rw [im_conj_apply_mul_apply] at hL
  let L' : ℂ ≃L[ℝ] ℂ := L.toContinuousLinearEquivOfDetNeZero hL.ne'
  have hκ' : HasStrictFDerivAt κ (L' : ℂ →L[ℝ] ℂ) ((a + b) / 2 : ℝ) := hκ
  have hg : hκ'.localInverse κ L' _ (κ ((a + b) / 2 : ℝ)) = ((a + b) / 2 : ℝ) :=
    hκ'.localInverse_apply_image
  set F : ℂ → ℂ := fun u => (stepBetween a b u.re : ℂ) -
    (1 - stepBetween a b u.re) * Complex.exp (-u.im * Complex.I)
  refine ⟨?_, F ∘ hκ'.localInverse κ L' _, R.comp (L'.symm : ℂ →L[ℝ] ℂ), ?_, ?_, ?_,
    fun x hx => ?_⟩
  · ext x
    rw [hz]
    refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun hx => hV' x hx.1 hx.2⟩
    obtain ⟨h4, h5⟩ := hV x h1 h2 h3
    refine ⟨h4, h5.self_of_nhds.trans ?_⟩
    simp [h2, h3]
  · rw [Function.comp_apply, hg]
    simp [F, (stepBetween_eq_half_iff h.2.1).2 rfl]
    norm_num
  · exact HasFDerivAt.comp _ (by rwa [hg]) hκ'.to_localInverse.hasFDerivAt
  · rw [im_conj_apply_mul_apply]
    refine (pos_iff_pos_of_mul_pos ?_).2 hL
    rw [← LinearMap.det_comp]
    refine hR0.trans_eq (congrArg LinearMap.det (LinearMap.ext fun v => ?_))
    exact (congrArg R (L'.symm_apply_apply v)).symm
  · obtain ⟨h1, h2, h3⟩ := (hz x).1 hx
    have h4 : ContinuousAt (fun y => (S.time y : ℂ) - (-E y).arg * Complex.I) x := by
      have h4 := S.contMDiffOn_time.continuousOn.continuousAt (S.isOpen_region.mem_nhds h1)
      have h5 : ContinuousAt (fun y => (-E y).arg) x :=
        (Complex.continuousAt_arg (by simp [h3])).comp
          (hE.contMDiffOn.continuousOn.continuousAt (S.isOpen_region.mem_nhds h1)).neg
      exact (Complex.continuous_ofReal.continuousAt.comp h4).sub
        ((Complex.continuous_ofReal.continuousAt.comp h5).mul continuousAt_const)
    have h5 : (S.time x : ℂ) - (-E x).arg * Complex.I = ((a + b) / 2 : ℝ) := by simp [h2, h3]
    rw [ContinuousAt, h5] at h4
    filter_upwards [(hV x h1 h2 h3).2, h4 hκ'.eventually_left_inverse,
      S.isOpen_region.mem_nhds h1] with y h6 h7 h8
    rw [Function.comp_apply, h6, h7]
    have h9 := Complex.norm_mul_exp_arg_mul_I (-E y)
    rw [norm_neg, hE.norm_eq_one y h8, Complex.ofReal_one, one_mul] at h9
    simp [F, h9]
    rfl

/-- **Copies of a surface in the slices of a slab** are points. -/
theorem Slab.exists_isPoint_of_mem_places {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}
    {S : Slab X} {E : S.angles} {c : X → ℂ} {V : Set X} {κ : ℂ → ℂ}
    (hκ : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ L : ℂ →L[ℝ] ℂ, HasStrictFDerivAt κ L t ∧
      0 < (conj (L 1) * L Complex.I).im)
    (hV : ∀ x ∈ S.region, E.1 x = -1 →
      x ∈ V ∧ ∀ᶠ y in 𝓝 x, c y = κ (S.time y - (-E.1 y).arg * Complex.I))
    (hV' : ∀ x ∈ V, ∀ t ∈ Ioo (0 : ℝ) 1, c x = κ t → x ∈ S.region ∧ S.time x = t ∧ E.1 x = -1)
    {k m : ℕ} {p : Place X} (hp : p ∈ S.places k (List.replicate m E)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, p.IsPoint c V (κ t) := by
  induction m generalizing k with
  | zero => simp [places] at hp
  | succ m ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · have h := slot_mem (Nat.lt_succ_self (4 * k))
      have ht : (slotTime (4 * k) + slotTime (4 * k + 1)) / 2 ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [h.1, h.2.1], by linarith [h.2.1, h.2.2]⟩
      obtain ⟨L, hL, hL0⟩ := hκ _ ht
      exact ⟨_, ht, isPoint_place E.2 h hL hL0 (fun x hx _ => hV x hx) fun x hx => hV' x hx _ ht⟩
    · exact ih hp

theorem SurfaceNeck.exists_plane_eq {K : SurfaceNeck} {r : ℝ}
    (hr : r ∈ Ioo (Real.exp (-1)) (Real.exp 1)) : ∃ x : K.piece, K.plane x = (-r : ℝ) := by
  obtain ⟨s⟩ : Nonempty K := inferInstance
  have h1 : (((-r : ℝ) : ℂ), s) ∈ range K.base := by
    rw [SurfaceNeck.range_base]
    show _ < ‖((-r : ℝ) : ℂ)‖ ∧ ‖((-r : ℝ) : ℂ)‖ < _
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg ((Real.exp_pos _).trans hr.1).le]
    exact hr
  obtain ⟨x, hx⟩ := h1
  exact ⟨x, congrArg Prod.fst hx⟩

/-- **Copies of a surface in a neck** are points of a map to the plane which is on the neck a map
`κ` of the conjugate of the coordinate in the plane. -/
theorem SurfaceNeck.exists_isPoint_of_mem_places {K : SurfaceNeck} {X : TwistedSpace}
    {k : K.piece → X.toPiece} (hk : Piece.IsPart k) {c : X.toPiece → ℂ} {V : Set X.toPiece}
    {κ : ℂ → ℂ} (hV : ∀ x, k x ∈ V ∧ c (k x) = κ (conj (K.plane x)))
    (hκi : InjOn κ {z | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1})
    (hκ : ∀ r ∈ Ioo (Real.exp (-1)) (Real.exp 1), ∃ L : ℂ →L[ℝ] ℂ,
      HasStrictFDerivAt κ L (-r : ℝ) ∧ 0 < (conj (L 1) * L Complex.I).im)
    (hVk : ∀ x, ∀ y ∈ V, c y = c (k x) → y ∈ range k) {m : ℕ} {p : Place X.toPiece}
    (hp : p ∈ K.places hk m) :
    ∃ r ∈ Ioo (Real.exp (-1)) (Real.exp 1), p.IsPoint c V (κ (-r : ℝ)) := by
  let A : ℂ →L[ℝ] ℂ := (2 : ℝ) • Complex.ofRealCLM.comp Complex.reCLM +
    (Complex.ofRealCLM.comp Complex.imCLM).smulRight Complex.I
  have hr : ∀ t ∈ Ioo (0 : ℝ) 1, Real.exp (2 * t - 1) ∈ Ioo (Real.exp (-1)) (Real.exp 1) :=
    fun t ht => ⟨Real.exp_lt_exp.2 (by linarith [ht.1]), Real.exp_lt_exp.2 (by linarith [ht.2])⟩
  have hA : ∀ u : ℂ, A u = (2 * u.re : ℝ) + u.im * Complex.I := fun u => by simp [A]
  have he : ∀ t : ℝ, -Complex.exp (A t - 1) = (-Real.exp (2 * t - 1) : ℝ) := fun t => by
    rw [hA]
    simp
  have hp0 : ∀ x : K.piece, 0 < ‖K.plane x‖ := fun x => norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)
  have hpl : ∀ x : K.piece, -Complex.exp (A (((Real.log ‖K.plane x‖ + 1) / 2 : ℝ) -
      (-(K.plane x / ‖K.plane x‖)).arg * Complex.I) - 1) = conj (K.plane x) := fun x => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (-(K.plane x / ‖K.plane x‖))
    rw [norm_neg, norm_div, Complex.norm_real, norm_norm, div_self (hp0 x).ne', Complex.ofReal_one,
      one_mul] at h1
    have h2 : A (((Real.log ‖K.plane x‖ + 1) / 2 : ℝ) -
        (-(K.plane x / ‖K.plane x‖)).arg * Complex.I) - 1 =
          (Real.log ‖K.plane x‖ : ℝ) - (-(K.plane x / ‖K.plane x‖)).arg * Complex.I := by
      rw [hA]
      simp
      ring
    have h3 : (‖K.plane x‖ : ℂ) ≠ 0 := by exact_mod_cast (hp0 x).ne'
    have h4 := SurfaceNeck.plane_ne_zero x
    rw [h2, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (hp0 x), h1]
    have h5 := Complex.mul_conj' (K.plane x)
    field_simp
    linear_combination -h5
  set S := K.slab.map hk
  have hS : ∀ x : K.piece, S.time (k x) = (Real.log ‖K.plane x‖ + 1) / 2 := fun x =>
    hk.injective.extend_apply _ _ x
  set F : S.angles := ⟨_, K.isAngle_slab.map hk⟩
  have hF : ∀ x : K.piece, F.1 (k x) = K.plane x / ‖K.plane x‖ := fun x =>
    hk.injective.extend_apply (fun x => K.plane x / ‖K.plane x‖) 0 x
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ L : ℂ →L[ℝ] ℂ,
      HasStrictFDerivAt (fun u => κ (-Complex.exp (A u - 1))) L t ∧
        0 < (conj (L 1) * L Complex.I).im := fun t ht => by
    obtain ⟨L, hL, hL0⟩ := hκ _ (hr t ht)
    rw [← he] at hL
    refine ⟨_, hL.comp (t : ℂ) ((A.hasStrictFDerivAt.sub_const 1).cexp.neg), ?_⟩
    have h1 : Complex.exp (A t - 1) = Real.exp (2 * t - 1) := by
      have h1 := he t
      rwa [Complex.ofReal_neg, neg_inj] at h1
    have h2 : ∀ v, (L.comp (-(Complex.exp (A t - 1) • A))) v = -Real.exp (2 * t - 1) • L (A v) :=
      fun v => by
      rw [← map_smul, h1]
      simp
    rw [h2, h2, hA, hA]
    have h3 : ∀ (r : ℝ) (z w : ℂ), conj (-r • z) * (-r • w) = r ^ 2 • (conj z * w) :=
      fun r z w => by
        simp
        ring
    have h4 : L ((2 * Complex.re 1 : ℝ) + (Complex.im 1 : ℝ) * Complex.I) = (2 : ℝ) • L 1 := by
      rw [← map_smul]
      simp
    have h5 : L ((2 * Complex.re Complex.I : ℝ) + (Complex.im Complex.I : ℝ) * Complex.I) =
        L Complex.I := by simp
    rw [h3, h4, h5, Complex.smul_im]
    refine mul_pos (by positivity) ?_
    simp at hL0 ⊢
    linarith
  have h2 : ∀ x ∈ S.region, F.1 x = -1 → x ∈ V ∧ ∀ᶠ y in 𝓝 x,
      c y = κ (-Complex.exp (A (S.time y - (-F.1 y).arg * Complex.I) - 1)) := by
    rintro _ ⟨x, -, rfl⟩ -
    refine ⟨(hV x).1, ?_⟩
    rw [← hk.isOpenEmbedding.map_nhds_eq x, eventually_map]
    exact .of_forall fun y => by rw [hS, hF, hpl, (hV y).2]
  have h3 : ∀ x ∈ V, ∀ t ∈ Ioo (0 : ℝ) 1, c x = κ (-Complex.exp (A t - 1)) →
      x ∈ S.region ∧ S.time x = t ∧ F.1 x = -1 := fun y hy t ht h => by
    have hE := Real.exp_pos (2 * t - 1)
    obtain ⟨x₀, hx₀⟩ := exists_plane_eq (K := K) (hr t ht)
    have h4 : c y = c (k x₀) := by rw [h, he, (hV x₀).2, hx₀, Complex.conj_ofReal]
    obtain ⟨x, rfl⟩ := hVk x₀ y hy h4
    have hm : ∀ x : K.piece, conj (K.plane x) ∈ {z | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1} :=
      fun x => by
      rw [mem_ofPred_eq, Complex.norm_conj]
      exact SurfaceNeck.base_mem x
    rw [(hV x).2, (hV x₀).2] at h4
    have h5 : K.plane x = (-Real.exp (2 * t - 1) : ℝ) :=
      ((starRingEnd ℂ).injective (hκi (hm x) (hm x₀) h4)).trans hx₀
    have h6 : ‖K.plane x‖ = Real.exp (2 * t - 1) := by
      rw [h5, Complex.norm_real, norm_neg, Real.norm_of_nonneg hE.le]
    refine ⟨⟨x, trivial, rfl⟩, ?_, ?_⟩
    · rw [hS, h6, Real.log_exp]
      ring
    · rw [hF, h6, h5, Complex.ofReal_neg, neg_div, div_self (by exact_mod_cast hE.ne')]
  obtain ⟨t, ht, h⟩ := Slab.exists_isPoint_of_mem_places
    (κ := fun u => κ (-Complex.exp (A u - 1))) h1 h2 h3 hp
  exact ⟨_, hr t ht, by rwa [he] at h⟩

theorem SurfaceNeck.isSeparated_places {K : SurfaceNeck} {X : TwistedSpace}
    {k : K.piece → X.toPiece} (hk : Piece.IsPart k) (m : ℕ) : IsSeparated (K.places hk m) := by
  have h := Slab.isSeparated_places (S := K.slab.map hk) (k := 0)
    (w := List.replicate m ⟨_, K.isAngle_slab.map hk⟩) (l := []) .nil fun p hp => by simp at hp
  rwa [List.append_nil] at h

/-- Fibres over different points are disjoint. -/
theorem Place.IsPoint.disjoint {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {p p' : Place X}
    {c : X → ℂ} {V : Set X} {z z' : ℂ} (hp : p.IsPoint c V z) (hp' : p'.IsPoint c V z')
    (h : z ≠ z') : Disjoint p.zeros p'.zeros := by
  rw [hp.zeros_eq, hp'.zeros_eq]
  exact disjoint_left.2 fun x hx hx' => h (hx.2.symm.trans hx'.2)

/-- **The time and a function on a part of the three-manifold** as a map of a cylinder with holes to
the plane. -/
theorem HoledCylinder.isPlaneMap {C : HoledCylinder} {W : Set C} (hW : IsOpen W) {θ : C → ℝ}
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ θ W) {A : Set ℝ}
    (hA : ∀ K ⊆ A, IsCompact K → IsCompact {y | y ∈ W ∧ θ y ∈ K}) :
    IsPlaneMap (fun x => (θ (C.base x).2 : ℂ) + (C.base x).1 * Complex.I) {x | (C.base x).2 ∈ W}
      {z | z.re ∈ A ∧ ∀ y ∈ W, θ y = z.re → (z.im, y) ∈ C.part} where
  isOpen := hW.preimage (continuous_snd.comp contMDiff_base.continuous)
  smul_mem g x hx := by
    show (C.base (g • x)).2 ∈ W
    rwa [base_smul]
  apply_smul g x _ := by rw [base_smul]
  contMDiffOn := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.2 : ℂ) + z.1 * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
    exact h1.contMDiff.comp_contMDiffOn
      ((contMDiff_fst.comp contMDiff_base).contMDiffOn.prodMk_space
        (hθ.comp (contMDiff_snd.comp contMDiff_base).contMDiffOn fun x hx => hx))
  isCompact {K} hK hKD := by
    have h1 := (hK.image Complex.continuous_im).prod (hA _ (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hKD hz).1) (hK.image Complex.continuous_re))
    have h2 : {p : ℝ × C | p.2 ∈ W ∧ (θ p.2 : ℂ) + p.1 * Complex.I ∈ K} =
        ((Complex.im '' K) ×ˢ {y | y ∈ W ∧ θ y ∈ Complex.re '' K}) ∩
          (fun p => (θ p.2 : ℂ) + p.1 * Complex.I) ⁻¹' K := by
      ext p
      exact ⟨fun hp => ⟨⟨⟨_, hp.2, by simp⟩, hp.1, _, hp.2, by simp⟩, hp.2⟩,
        fun hp => ⟨hp.1.2.1, hp.2⟩⟩
    have h3 : ContinuousOn (fun p : ℝ × C => (θ p.2 : ℂ) + p.1 * Complex.I)
        ((Complex.im '' K) ×ˢ {y | y ∈ W ∧ θ y ∈ Complex.re '' K}) :=
      (Complex.continuous_ofReal.comp_continuousOn (hθ.continuousOn.comp continuousOn_snd
        fun p hp => hp.2.1)).add
          ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).continuousOn
    have h4 : IsCompact {p : ℝ × C | p.2 ∈ W ∧ (θ p.2 : ℂ) + p.1 * Complex.I ∈ K} := by
      rw [h2]
      exact h1.of_isClosed_subset (h3.preimage_isClosed_of_isClosed h1.isClosed hK.isClosed)
        inter_subset_left
    refine isCompact_preimage_base (C := C) h4 ?_
    rintro ⟨t, y⟩ ⟨hy, hz⟩
    have h4 : ((θ y : ℂ) + t * Complex.I).im = t := by simp
    have h5 := (hKD hz).2 y hy (by simp)
    rwa [h4] at h5

section Stack

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b : N → ℂ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

/-- Insertions before the holes of a cylinder are points of a map to the plane which is near their
surfaces a map `κ` of the time and an angle. -/
theorem IsStack.exists_isPoint_of_eventually {L : List (ℝ × (N → ℂ))} (H : IsStack a b L)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {v : N → ℍ[ℝ]}
    {X : TwistedSpace} {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    (E : {E : N → ℂ // IsCircleMap E}) {c : X.toPiece → ℂ} {V : Set X.toPiece} {κ : ℂ → ℂ}
    (hκ : ∀ t ∈ Ioo (-1 : ℝ) 0, ∃ L : ℂ →L[ℝ] ℂ, HasStrictFDerivAt κ L t ∧
      0 < (conj (L 1) * L Complex.I).im)
    (hV : ∀ x, ((H.cylinder hf).base x).1 ∈ Ioo (-1) 0 → E.1 ((H.cylinder hf).base x).2 = -1 →
      j x ∈ V ∧ ∀ᶠ x in 𝓝 x, c (j x) = κ (((H.cylinder hf).base x).1 -
        (-E.1 ((H.cylinder hf).base x).2).arg * Complex.I))
    (hVj : ∀ y ∈ V, ∀ t ∈ Ioo (-1 : ℝ) 0, c y = κ t → ∃ x, ((H.cylinder hf).base x).1 = t ∧
      E.1 ((H.cylinder hf).base x).2 = -1 ∧ j x = y) {k m : ℕ} {p : Place X.toPiece}
    (hp : p ∈ ((H.slab hf).map hj.isPart).places k ((List.replicate m E).map (H.angle hf hj))) :
    ∃ t ∈ Ioo (-1 : ℝ) 0, p.IsPoint c V (κ t) := by
  rw [List.map_replicate] at hp
  have hjp := hj.isPart
  have hS : ∀ x, ((H.slab hf).map hj.isPart).time (j x) = ((H.cylinder hf).base x).1 + 1 :=
    fun x => (hjp.injective.extend_apply _ _ x).trans (by simp [slab, HoledCylinder.slab])
  have hF : ∀ x, (H.angle hf hj E).1 (j x) = E.1 ((H.cylinder hf).base x).2 := fun x =>
    hjp.injective.extend_apply (fun x => E.1 ((H.cylinder hf).base x).2) 0 x
  have ht : ∀ t ∈ Ioo (0 : ℝ) 1, t - 1 ∈ Ioo (-1 : ℝ) 0 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ L : ℂ →L[ℝ] ℂ, HasStrictFDerivAt (fun u => κ (u - 1)) L t ∧
      0 < (conj (L 1) * L Complex.I).im := fun t h => by
    obtain ⟨L, hL, hL0⟩ := hκ _ (ht t h)
    push_cast at hL
    exact ⟨L, hL.comp (t : ℂ) ((hasStrictFDerivAt_id (t : ℂ)).sub_const 1), hL0⟩
  have h2 : ∀ y ∈ ((H.slab hf).map hjp).region, (H.angle hf hj E).1 y = -1 → y ∈ V ∧
      ∀ᶠ y' in 𝓝 y, c y' = κ (((H.slab hf).map hjp).time y' -
        (-(H.angle hf hj E).1 y').arg * Complex.I - 1) := by
    rintro _ ⟨x, hx, rfl⟩ hE
    rw [hF] at hE
    refine ⟨(hV x hx hE).1, ?_⟩
    rw [← hjp.isOpenEmbedding.map_nhds_eq x, eventually_map]
    filter_upwards [(hV x hx hE).2] with x' h3
    rw [hS, hF, h3]
    congr 1
    push_cast
    ring
  have h3 : ∀ y ∈ V, ∀ t ∈ Ioo (0 : ℝ) 1, c y = κ (t - 1) → y ∈ ((H.slab hf).map hjp).region ∧
      ((H.slab hf).map hjp).time y = t ∧ (H.angle hf hj E).1 y = -1 := fun y hy t h hc => by
    obtain ⟨x, hx, hE, rfl⟩ := hVj y hy _ (ht t h) (by push_cast; exact hc)
    have h4 := ht t h
    rw [← hx] at h4
    exact ⟨⟨x, h4, rfl⟩, by rw [hS, hx]; ring, (hF x).trans hE⟩
  obtain ⟨t, ht', h⟩ := Slab.exists_isPoint_of_mem_places (κ := fun u => κ (u - 1)) h1 h2 h3 hp
  exact ⟨_, ht t ht', by push_cast; exact h⟩

/-- **Insertions before the holes** of a cylinder are points of a map to the plane which is there a
map `κ` of the time and an angle. -/
theorem IsStack.exists_isPoint_of_mem_places {L : List (ℝ × (N → ℂ))} (H : IsStack a b L)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {v : N → ℍ[ℝ]}
    {X : TwistedSpace} {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    (E : {E : N → ℂ // IsCircleMap E}) {c : X.toPiece → ℂ} {V : Set X.toPiece} {κ : ℂ → ℂ}
    (hκ : ∀ t ∈ Ioo (-1 : ℝ) 0, ∃ L : ℂ →L[ℝ] ℂ, HasStrictFDerivAt κ L t ∧
      0 < (conj (L 1) * L Complex.I).im)
    (hV : ∀ x, ((H.cylinder hf).base x).1 ∈ Ioo (-1) 0 → (E.1 ((H.cylinder hf).base x).2).re < 0 →
      j x ∈ V ∧ c (j x) = κ (((H.cylinder hf).base x).1 -
        (-E.1 ((H.cylinder hf).base x).2).arg * Complex.I))
    (hVj : ∀ y ∈ V, ∀ t ∈ Ioo (-1 : ℝ) 0, c y = κ t → ∃ x, ((H.cylinder hf).base x).1 = t ∧
      E.1 ((H.cylinder hf).base x).2 = -1 ∧ j x = y) {k m : ℕ} {p : Place X.toPiece}
    (hp : p ∈ ((H.slab hf).map hj.isPart).places k ((List.replicate m E).map (H.angle hf hj))) :
    ∃ t ∈ Ioo (-1 : ℝ) 0, p.IsPoint c V (κ t) := by
  refine H.exists_isPoint_of_eventually hf hj E hκ (fun x hx hE => ⟨(hV x hx (by simp [hE])).1, ?_⟩)
    hVj hp
  have h1 : ContinuousAt (fun x => (E.1 ((H.cylinder hf).base x).2).re) x :=
    (Complex.continuous_re.comp (E.2.contMDiff.continuous.comp
      (continuous_snd.comp HoledCylinder.contMDiff_base.continuous))).continuousAt
  filter_upwards [h1.eventually_lt_const (show _ < (0 : ℝ) by simp [hE]),
    (H.slab hf).isOpen_region.mem_nhds hx] with x' h2 h3
  exact (hV x' h3 h2).2

namespace IsStack

variable {E : N → ℂ} (H : IsStack a b [(0, E)])
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (δ : ℝ)

/-- The coordinate in the plane on the cut cylinder: the height and the time. -/
def cutPlane (x : (H.cutCylinder hf δ).piece) : ℂ :=
  CyclicCover.height ((H.cutCylinder hf δ).base x).2 + ((H.cutCylinder hf δ).base x).1 * Complex.I

/-- The heights and times which belong to the cut cylinder. -/
def cutDomain : Set ℂ :=
  {z | ∀ p : H.Cut, p.height = z.re → (z.im, p) ∈ (H.cutCylinder hf δ).part}

variable {δ}

theorem cutPlane_re (x : (H.cutCylinder hf δ).piece) :
    (H.cutPlane hf δ x).re = CyclicCover.height ((H.cutCylinder hf δ).base x).2 := by
  simp [cutPlane]

theorem cutPlane_im (x : (H.cutCylinder hf δ).piece) :
    (H.cutPlane hf δ x).im = ((H.cutCylinder hf δ).base x).1 := by
  simp [cutPlane]

theorem cutPlane_re_mem (x : (H.cutCylinder hf δ).piece) :
    (H.cutPlane hf δ x).re ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ) := by
  rw [cutPlane_re]
  exact (HoledCylinder.base_mem x).1.2

theorem cutPlane_mem (x : (H.cutCylinder hf δ).piece) :
    H.cutPlane hf δ x ∈ H.cutDomain hf δ := fun p hp => by
  obtain ⟨h1, h2⟩ := HoledCylinder.base_mem x
  rw [cutPlane_re] at hp
  rw [cutPlane_im]
  have h3 : E p.proj = E (CyclicCover.proj ((H.cutCylinder hf δ).base x).2) := by
    have h3 := CyclicCover.exp_height p
    rw [hp] at h3
    exact h3.symm.trans (CyclicCover.exp_height (E := H.isCircleMap.toCircle) _)
  refine ⟨⟨h1.1, ?_⟩, fun h => h2 ?_⟩
  · show p.height ∈ _
    rw [hp]
    exact h1.2
  · refine (Eq.trans ?_ h : _ = (0 : ℂ))
    simp only [cutCylinder, stackHole, List.map_cons, List.map_nil, h3]

theorem isPlaneMap_cutPlane : IsPlaneMap (H.cutPlane hf δ) univ (H.cutDomain hf δ) := by
  have h := HoledCylinder.isPlaneMap (C := H.cutCylinder hf δ) isOpen_univ
    (CyclicCover.contMDiff_height H.isCircleMap.contMDiff).contMDiffOn (A := univ) fun K _ hK => by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hR
      simp only [mem_univ, true_and]
      exact (CyclicCover.isCompact_slab (-R) R).of_isClosed_subset
        (hK.isClosed.preimage CyclicCover.continuous_height) fun p hp => hR hp
  simp only [mem_univ, true_and, forall_const] at h
  exact h

theorem isPoint_cutPlace {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) (hδ : δ ∈ Ioo 0 Real.pi) :
    (H.cutPlace hf δ ht hδ).IsPoint (H.cutPlane hf δ) univ (Real.pi + t * Complex.I) := by
  have h1 : ∀ x, (H.cutPlace hf δ ht hδ).toFun x =
      H.cutPlane hf δ x - (Real.pi + t * Complex.I) := fun x => by
    simp only [cutPlace, cutPlane]
    push_cast
    ring
  refine ⟨?_, fun w => w - (Real.pi + t * Complex.I), .id ℝ ℂ, sub_self _,
    (hasFDerivAt_id _).sub_const _, by simp, fun x _ => .of_forall h1⟩
  ext x
  refine ⟨fun hx => ⟨trivial, sub_eq_zero.1 ((h1 x).symm.trans hx.2)⟩, fun hx =>
    ⟨?_, (h1 x).trans (sub_eq_zero.2 hx.2)⟩⟩
  have h2 := congrArg Complex.im hx.2
  rw [cutPlane_im] at h2
  refine h2.trans_lt ?_
  simpa using ht.2

theorem segment_subset_cutDomain {z z' : ℂ} (hz : z ∈ H.cutDomain hf δ)
    (hz₀ : z.im = 0) (hzr : z.re ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ)) (hz' : z'.im ∈ Ioo (-1) 0)
    (hzr' : z'.re ∈ Ioo (-(3 * δ)) (2 * Real.pi - δ)) : segment ℝ z z' ⊆ H.cutDomain hf δ := by
  rw [segment_eq_image]
  rintro _ ⟨s, hs, rfl⟩
  rcases hs.1.eq_or_lt with rfl | hs0
  · simpa using hz
  intro p hp
  have h1 : ((1 - s) • z + s • z').im = s * z'.im := by simp [hz₀]
  have h2 : ((1 - s) • z + s • z').re = (1 - s) • z.re + s • z'.re := by simp
  rw [h1]
  refine H.mem_part_cutCylinder hf δ ⟨?_, mul_neg_of_pos_of_neg hs0 hz'.2⟩ ?_
  · nlinarith [hz'.1, hz'.2, hs.2]
  · rw [hp, h2]
    exact (convex_Ioo _ _).segment_subset hzr hzr' ⟨1 - s, s, sub_nonneg.2 hs.2, hs.1, by ring, rfl⟩

/-- Copies of a surface in a neck in the cut cylinder are points, if the neck is an annulus in the
plane of the height and the time. -/
theorem isPoint_cutPlane_of_mem_places {X : TwistedSpace}
    {j : (H.cutCylinder hf δ).piece → X.toPiece} (hj : Piece.IsPart j) {K : SurfaceNeck}
    {k : K.piece → (H.cutCylinder hf δ).piece} (hk : Piece.IsPart (j ∘ k)) {κ : ℂ → ℂ}
    (h : ∀ x, H.cutPlane hf δ (k x) = κ (conj (K.plane x)))
    (hs : ∀ x y, H.cutPlane hf δ y = H.cutPlane hf δ (k x) → y ∈ range k)
    (hκi : InjOn κ {z | Real.exp (-1) < ‖z‖ ∧ ‖z‖ < Real.exp 1})
    (hκ : ∀ z, z ≠ 0 → ∃ w, w ≠ 0 ∧ HasStrictDerivAt κ w z) {m : ℕ} {p : Place X.toPiece}
    (hp : p ∈ K.places hk m) :
    ∃ x, (∃ r ∈ Ioo (Real.exp (-1)) (Real.exp 1), H.cutPlane hf δ x = κ (-r : ℝ)) ∧
      p.IsPoint (Function.extend j (H.cutPlane hf δ) 0) (j '' univ) (H.cutPlane hf δ x) := by
  have hc : ∀ x, Function.extend j (H.cutPlane hf δ) 0 (j x) = H.cutPlane hf δ x :=
    fun x => hj.injective.extend_apply _ _ x
  have h1 : ∀ r ∈ Ioo (Real.exp (-1)) (Real.exp 1), ∃ L : ℂ →L[ℝ] ℂ,
      HasStrictFDerivAt κ L (-r : ℝ) ∧ 0 < (conj (L 1) * L Complex.I).im := fun r hr => by
    obtain ⟨w, hw, h1⟩ := hκ ((-r : ℝ) : ℂ) (by
      rw [Complex.ofReal_ne_zero, neg_ne_zero]
      exact ((Real.exp_pos _).trans hr.1).ne')
    exact exists_hasStrictFDerivAt h1 hw
  obtain ⟨r, hr, hp⟩ := SurfaceNeck.exists_isPoint_of_mem_places hk (V := j '' univ)
    (fun x => ⟨⟨k x, trivial, rfl⟩, (hc _).trans (h x)⟩) hκi h1 (by
      rintro x _ ⟨y, -, rfl⟩ hy
      rw [hc, Function.comp_apply, hc] at hy
      obtain ⟨x', rfl⟩ := hs x y hy
      exact ⟨x', rfl⟩) hp
  obtain ⟨x, hx⟩ := SurfaceNeck.exists_plane_eq (K := K) hr
  have h2 : H.cutPlane hf δ (k x) = κ (-r : ℝ) := by rw [h, hx, Complex.conj_ofReal]
  exact ⟨k x, ⟨r, hr, h2⟩, by rwa [h2]⟩

/-- **Copies of a surface in the necks** around the first and the last hole of the cut cylinder may
be moved to the fibres before the holes. -/
theorem number_necks {n : Counting} (hn : IsInvariant n) (hδ : δ ∈ Ioo 0 Real.pi)
    {X : TwistedSpace} (hX : X.IsConnected) {j : (H.cutCylinder hf δ).piece → X.toPiece}
    (hj : Piece.IsPart j) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlj : ∀ p ∈ l, Disjoint p.zeros (range j)) {K : SurfaceNeck}
    {k k' : K.piece → (H.cutCylinder hf δ).piece} {r : ℝ} (hr : 0 < r)
    (hrδ : r * Real.exp 1 < δ) (hk : Piece.IsPart (j ∘ k)) (hk' : Piece.IsPart (j ∘ k'))
    (h : ∀ x, H.cutPlane hf δ (k x) = -(2 * δ) - r / conj (K.plane x))
    (h' : ∀ x, H.cutPlane hf δ (k' x) = 2 * Real.pi - 2 * δ + r * conj (K.plane x))
    (hs : ∀ x y, H.cutPlane hf δ y = H.cutPlane hf δ (k x) → y ∈ range k)
    (hs' : ∀ x y, H.cutPlane hf δ y = H.cutPlane hf δ (k' x) → y ∈ range k') (i m : ℕ) :
    n X (K.places hk i ++ (K.places hk' m ++ l)) = n X ((List.range (i + m)).map (fun i =>
      (H.cutPlace hf δ (t := slotTime i - 1) ⟨by linarith [(slotTime_mem i).1],
        by linarith [(slotTime_mem i).2]⟩ hδ).map hj) ++ l) := by
  set c := Function.extend j (H.cutPlane hf δ) 0
  set V := j '' univ
  have hc : IsPlaneMap c V (H.cutDomain hf δ) := (H.isPlaneMap_cutPlane hf).map hj
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  -- the copies in the necks
  have hA : ∀ p ∈ K.places hk i, ∃ x, (H.cutPlane hf δ x).im = 0 ∧ (H.cutPlane hf δ x).re < -δ ∧
      p.IsPoint c V (H.cutPlane hf δ x) := fun p hp => by
    obtain ⟨x, ⟨ρ, hρ, hx⟩, h1⟩ := H.isPoint_cutPlane_of_mem_places hf hj hk
      (κ := fun z => -(2 * δ) - r / z) h hs (fun z _ w _ hzw => by
        simpa [div_eq_mul_inv, hr'] using hzw) (fun z hz => ⟨_, by simp [hr', hz],
          ((hasStrictDerivAt_inv hz).const_mul (r : ℂ)).const_sub (-(2 * δ) : ℂ)⟩) hp
    have h2 : H.cutPlane hf δ x = (-(2 * δ) + r / ρ : ℝ) := by
      rw [hx]
      push_cast
      ring
    refine ⟨x, ?_, ?_, h1⟩
    · rw [h2, Complex.ofReal_im]
    · rw [h2, Complex.ofReal_re]
      have h3 : r / ρ < r * Real.exp 1 := by
        rw [div_lt_iff₀ ((Real.exp_pos _).trans hρ.1), mul_assoc]
        refine lt_mul_of_one_lt_right hr ?_
        have h3 := mul_lt_mul_of_pos_left hρ.1 (Real.exp_pos 1)
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      linarith
  have hB : ∀ p ∈ K.places hk' m, ∃ x, (H.cutPlane hf δ x).im = 0 ∧ -δ < (H.cutPlane hf δ x).re ∧
      p.IsPoint c V (H.cutPlane hf δ x) := fun p hp => by
    obtain ⟨x, ⟨ρ, hρ, hx⟩, h1⟩ := H.isPoint_cutPlane_of_mem_places hf hj hk'
      (κ := fun z => 2 * Real.pi - 2 * δ + r * z) h' hs' (fun z _ w _ hzw => by
        simpa [hr'] using hzw) (fun z hz => ⟨_, by simp [hr'],
          ((hasStrictDerivAt_id z).const_mul (r : ℂ)).const_add (2 * Real.pi - 2 * δ : ℂ)⟩) hp
    have h2 : H.cutPlane hf δ x = (2 * Real.pi - 2 * δ - r * ρ : ℝ) := by
      rw [hx]
      push_cast
      ring
    refine ⟨x, ?_, ?_, h1⟩
    · rw [h2, Complex.ofReal_im]
    · rw [h2, Complex.ofReal_re]
      nlinarith [hρ.2, hδ.2]
  have hM : ∀ p ∈ K.places hk i ++ K.places hk' m, ∃ x, (H.cutPlane hf δ x).im = 0 ∧
      p.IsPoint c V (H.cutPlane hf δ x) := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨x, h1, -, h2⟩ := hA p hp
      exact ⟨x, h1, h2⟩
    · obtain ⟨x, h1, -, h2⟩ := hB p hp
      exact ⟨x, h1, h2⟩
  -- the fibres before the holes
  set F : ℕ → Place X.toPiece := fun i =>
    (H.cutPlace hf δ (t := slotTime i - 1) ⟨by linarith [(slotTime_mem i).1],
      by linarith [(slotTime_mem i).2]⟩ hδ).map hj
  have hF : ∀ i, (F i).IsPoint c V (Real.pi + (slotTime i - 1 : ℝ) * Complex.I) := fun i =>
    (H.isPoint_cutPlace hf _ hδ).map hj
  have hV : ∀ {p : Place X.toPiece} {z : ℂ}, p.IsPoint c V z → ∀ p' ∈ l,
      Disjoint p.zeros p'.zeros := fun hp p' hp' => by
    refine (hlj p' hp').symm.mono_left fun x hx => ?_
    rw [hp.zeros_eq] at hx
    exact image_subset_range _ _ hx.1
  have hMF : ∀ p ∈ K.places hk i ++ K.places hk' m, ∀ i, Disjoint p.zeros (F i).zeros :=
    fun p hp i => by
      obtain ⟨x, h1, h2⟩ := hM p hp
      refine h2.disjoint (hF i) fun h3 => ?_
      rw [h3] at h1
      have h4 : slotTime i - 1 = 0 := by simpa using h1
      linarith [(slotTime_mem i).2]
  have hs : IsSeparated (K.places hk i ++ K.places hk' m ++ l) := by
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨SurfaceNeck.isSeparated_places hk i,
      SurfaceNeck.isSeparated_places hk' m, fun p hp p' hp' => ?_⟩, hl, fun p hp => ?_⟩
    · obtain ⟨x, -, h1, h2⟩ := hA p hp
      obtain ⟨x', -, h3, h4⟩ := hB p' hp'
      exact h2.disjoint h4 fun h5 => (h1.trans h3).ne (congrArg Complex.re h5)
    · obtain ⟨x, -, h1⟩ := hM p hp
      exact hV h1
  have hs' : IsSeparated ((List.range (i + m)).map F ++ l) := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.pairwise_lt_range.imp fun h1 =>
      (hF _).disjoint (hF _) fun h2 => (slotTime_lt h1).ne ?_), hl,
        List.forall_mem_map.2 fun i _ => hV (hF i)⟩
    simpa using h2
  rw [← List.append_assoc]
  refine hn.eq_of_forall₂_isPoint hX hc (List.forall₂_iff_zip.2 ⟨?_, fun {p p'} hpp => ?_⟩) hs hs'
    fun p hp => List.forall_mem_map.2 fun i _ => hMF p hp i
  · simp [SurfaceNeck.places, Slab.length_places]
  · obtain ⟨h1, h2⟩ := List.of_mem_zip hpp
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 h2
    obtain ⟨x, h3, h4⟩ := hM p h1
    have h5 := slotTime_mem q
    refine ⟨_, _, H.segment_subset_cutDomain hf (H.cutPlane_mem hf x) h3 (H.cutPlane_re_mem hf x)
      ?_ ?_, h4, hF q⟩
    · rw [show (Real.pi + (slotTime q - 1 : ℝ) * Complex.I : ℂ).im = slotTime q - 1 by simp]
      exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
    · rw [show (Real.pi + (slotTime q - 1 : ℝ) * Complex.I : ℂ).re = Real.pi by simp]
      exact ⟨by linarith [hδ.1, Real.pi_pos], by linarith [hδ.2]⟩

end IsStack

end Stack

end FurtherProofs.PropertyP
