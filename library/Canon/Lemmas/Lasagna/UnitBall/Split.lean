/-
Splitting a straight diagram into a radial part and an inner diagram.
-/
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram

/-!
# Splitting a straight diagram

A diagram which is straight outside some radius is carried by an isotopy of the closed ball to
one which consists of the framed product of the output link with `[r, 1]` and of a second diagram
scaled by `r`.

## Main results

* `Lasagna.SphereLink.cone_union_smul`, `Lasagna.SphereLink.coneFraming_union_smul`,
  `Lasagna.SphereLink.coneFrames_union_smul`: products with adjacent intervals.
* `Lasagna.Diagram.IsStraight.exists_split`: the splitting.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Bundle

noncomputable section

namespace Lasagna

/-- The tangent map of a dilation. -/
theorem tangentMap_smul_apply (r : ℝ) (v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :
    tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => r • x) v =
      ⟨r • v.proj, r • @id (EuclideanSpace ℝ (Fin 4)) v.2⟩ := by
  have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => r • x)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) v.proj :=
    (hasFDerivAt_id v.proj).const_smul r
  simp only [tangentMap]
  rw [mfderiv_eq_fderiv, hd.fderiv]
  rfl

namespace SphereLink

variable {r b : ℝ}

/-- The product with `[r, 1]` and the scaled product with `[b, 1]` make up that with
`[r * b, 1]`. -/
theorem cone_union_smul (L : SphereLink) (hr0 : 0 < r) (hr1 : r ≤ 1) (hb : b ≤ 1) :
    L.cone r ∪ (fun x => r • x) '' L.cone b = L.cone (r * b) := by
  ext x
  constructor
  · rintro (⟨p, hp, t, ht, rfl⟩ | ⟨_, ⟨p, hp, t, ht, rfl⟩, rfl⟩)
    · exact ⟨p, hp, t, ⟨(mul_le_of_le_one_right hr0.le hb).trans ht.1, ht.2⟩, rfl⟩
    · exact ⟨p, hp, r * t, ⟨mul_le_mul_of_nonneg_left ht.1 hr0.le,
        (mul_le_of_le_one_right hr0.le ht.2).trans hr1⟩, smul_smul r t _⟩
  · rintro ⟨p, hp, t, ht, rfl⟩
    rcases le_total r t with h | h
    · exact Or.inl ⟨p, hp, t, ⟨h, ht.2⟩, rfl⟩
    · refine Or.inr ⟨_, ⟨p, hp, t / r, ⟨(le_div_iff₀ hr0).2 (by rw [mul_comm]; exact ht.1),
        (div_le_one hr0).2 h⟩, rfl⟩, ?_⟩
      show r • (t / r) • (p : EuclideanSpace ℝ (Fin 4)) = _
      rw [smul_smul, mul_div_cancel₀ _ hr0.ne']

/-- The same for the framings. -/
theorem coneFraming_union_smul (L : SphereLink) (hr0 : 0 < r) (hr1 : r ≤ 1) (hb : b ≤ 1) :
    L.coneFraming r ∪ tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => r • x) ''
      L.coneFraming b = L.coneFraming (r * b) := by
  have key : ∀ (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (t : ℝ),
      tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => r • x)
          (⟨t • (v.proj : EuclideanSpace ℝ (Fin 4)), t • sphereVec v⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨(r * t) • (v.proj : EuclideanSpace ℝ (Fin 4)), (r * t) • sphereVec v⟩ := fun v t => by
    rw [tangentMap_smul_apply, ← smul_smul r t, ← smul_smul r t]
    rfl
  ext x
  constructor
  · rintro (⟨v, hv, t, ht, rfl⟩ | ⟨_, ⟨v, hv, t, ht, rfl⟩, rfl⟩)
    · exact ⟨v, hv, t, ⟨(mul_le_of_le_one_right hr0.le hb).trans ht.1, ht.2⟩, rfl⟩
    · exact ⟨v, hv, r * t, ⟨mul_le_mul_of_nonneg_left ht.1 hr0.le,
        (mul_le_of_le_one_right hr0.le ht.2).trans hr1⟩, key v t⟩
  · rintro ⟨v, hv, t, ht, rfl⟩
    rcases le_total r t with h | h
    · exact Or.inl ⟨v, hv, t, ⟨h, ht.2⟩, rfl⟩
    · refine Or.inr ⟨_, ⟨v, hv, t / r, ⟨(le_div_iff₀ hr0).2 (by rw [mul_comm]; exact ht.1),
        (div_le_one hr0).2 h⟩, rfl⟩, (key v (t / r)).trans ?_⟩
      rw [mul_div_cancel₀ _ hr0.ne']

/-- The same for the positive bases. -/
theorem coneFrames_union_smul (L : SphereLink) (hr0 : 0 < r) (hr1 : r ≤ 1) (hb : b ≤ 1) :
    L.coneFrames r ∪ Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : EuclideanSpace ℝ (Fin 4) => r • x)
      (tangentMap (𝓡 4) (𝓡 4) fun x : EuclideanSpace ℝ (Fin 4) => r • x) '' L.coneFrames b =
      L.coneFrames (r * b) := by
  have key : ∀ (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (t α β : ℝ),
      tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => r • x)
          (⟨t • (v.proj : EuclideanSpace ℝ (Fin 4)),
            α • (v.proj : EuclideanSpace ℝ (Fin 4)) + β • sphereVec v⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨(r * t) • (v.proj : EuclideanSpace ℝ (Fin 4)),
          (r * α) • (v.proj : EuclideanSpace ℝ (Fin 4)) + (r * β) • sphereVec v⟩ :=
    fun v t α β => by
    rw [tangentMap_smul_apply, ← smul_smul r t, ← smul_smul r α, ← smul_smul r β, ← smul_add]
    rfl
  ext x
  constructor
  · rintro (⟨v, hv, t, ht, h⟩ | ⟨_, ⟨v, hv, t, ht, α, β, γ, δ, hdet, rfl⟩, rfl⟩)
    · exact ⟨v, hv, t, ⟨(mul_le_of_le_one_right hr0.le hb).trans ht.1, ht.2⟩, h⟩
    · refine ⟨v, hv, r * t, ⟨mul_le_mul_of_nonneg_left ht.1 hr0.le,
        (mul_le_of_le_one_right hr0.le ht.2).trans hr1⟩, r * α, r * β, r * γ, r * δ, ?_,
        Prod.ext (key v t α β) (key v t γ δ)⟩
      rw [show r * α * (r * δ) - r * β * (r * γ) = r ^ 2 * (α * δ - β * γ) by ring]
      positivity
  · rintro ⟨v, hv, t, ht, α, β, γ, δ, hdet, rfl⟩
    rcases le_total r t with h | h
    · exact Or.inl ⟨v, hv, t, ⟨h, ht.2⟩, α, β, γ, δ, hdet, rfl⟩
    · refine Or.inr ⟨_, ⟨v, hv, t / r, ⟨(le_div_iff₀ hr0).2 (by rw [mul_comm]; exact ht.1),
        (div_le_one hr0).2 h⟩, α / r, β / r, γ / r, δ / r, ?_, rfl⟩,
        Prod.ext ((key v (t / r) (α / r) (β / r)).trans ?_)
          ((key v (t / r) (γ / r) (δ / r)).trans ?_)⟩
      · rw [show α / r * (δ / r) - β / r * (γ / r) = (α * δ - β * γ) / r ^ 2 by field_simp]
        positivity
      all_goals
        simp only [mul_div_cancel₀ _ hr0.ne']
        rw [mul_div_cancel₀ t hr0.ne']

end SphereLink

/-- **Splitting a straight diagram.**  A straight diagram is carried by an isotopy of the closed
ball to one which is the product of the output link with `[r, 1]` outside the radius `r` and a
diagram scaled by `r` inside. -/
theorem Diagram.IsStraight.exists_split {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    {D : Diagram L T} {a : ℝ} (hD : D.IsStraight a) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ (f : ℝ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (D'' D' : Diagram L T),
      IsBallIsotopy f ∧ IsImageUnder (f 1) D.ball D.surface D''.ball D''.surface ∧
      (∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D''.ball i).toFun p = r • (D'.ball i).toFun p) ∧
      D''.surface.carrier = T.cone r ∪ (fun x => r • x) '' D'.surface.carrier ∧
      D''.surface.frames = T.coneFrames r ∪
        Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : EuclideanSpace ℝ (Fin 4) => r • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : EuclideanSpace ℝ (Fin 4) => r • x) '' D'.surface.frames ∧
      D''.surface.normal = T.coneFraming r ∪
        tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => r • x) ''
          D'.surface.normal := by
  have ha0 := hD.pos
  have ha1 := hD.lt_one
  -- a bound on the slope of the transition
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -a / (1 - a)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 ⟨by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - a)]; linarith, le_rfl⟩)
  set m := max a r with hm
  have hm0 : 0 < m := lt_max_of_lt_left ha0
  have hm1 : m < 1 := max_lt ha1 h1
  obtain ⟨ε, hε, hεC, hεm⟩ : ∃ ε > (0 : ℝ), ε * C < 1 - a ∧ (1 + ε) * m < 1 := by
    refine ⟨min ((1 - a) / (C + 1)) ((1 - m) / (2 * m)),
      lt_min (by have : 0 < 1 - a := by linarith
                 positivity) (by have : 0 < 1 - m := by linarith
                                 positivity), ?_, ?_⟩
    · calc _ ≤ (1 - a) / (C + 1) * C := mul_le_mul_of_nonneg_right (min_le_left _ _) hC0
        _ < 1 - a := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
    · calc _ ≤ (1 + (1 - m) / (2 * m)) * m :=
            mul_le_mul_of_nonneg_right (by gcongr; exact min_le_right _ _) hm0.le
        _ < 1 := by
          rw [add_mul, div_mul_eq_mul_div, mul_comm 2 m, ← div_div, mul_div_cancel_right₀ _ hm0.ne']
          linarith
  set w := 1 + ε with hw
  have hwpos : 0 < w := by linarith
  set b := w⁻¹ with hb
  have hb0 : 0 < b := inv_pos.2 hwpos
  have hb1 : b < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hab : a ≤ b := by
    rw [hb, ← one_div, le_div_iff₀ hwpos]
    nlinarith [le_max_left a r]
  set c := r * w with hc
  have hc0 : 0 < c := mul_pos h0 hwpos
  have hc1 : c < 1 := by nlinarith [le_max_right a r]
  -- the two profiles
  let kf : ℝ → ℝ := fun t => c + (1 - c) * Real.smoothTransition ((t - b) / (1 - b))
  let kg : ℝ → ℝ := fun t => w - ε * Real.smoothTransition ((t - a) / (1 - a))
  have hinner : ∀ e : ℝ, ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - e) / (1 - e)) :=
    fun e => Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hzero : ∀ e : ℝ, e < 1 → ∀ t ≤ e, Real.smoothTransition ((t - e) / (1 - e)) = 0 :=
    fun e he t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hone : ∀ e : ℝ, e < 1 → Real.smoothTransition ((1 - e) / (1 - e)) = 1 := fun e he => by
    rw [div_self (by linarith : (1 : ℝ) - e ≠ 0), Real.smoothTransition.one]
  have hsl : ∀ e t : ℝ, HasDerivAt (fun t => Real.smoothTransition ((t - e) / (1 - e)))
      (deriv Real.smoothTransition ((t - e) / (1 - e)) * (1 / (1 - e))) t := fun e t =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).sub_const e).div_const _)
  have hkf : RadialProfile kf b := by
    refine ⟨contDiff_const.add (contDiff_const.mul (hinner b)), hb0, hb1.le, fun t ht => ?_, ?_,
      fun t ht => ?_, fun t ht => ?_⟩
    · simp only [kf, hzero b hb1 t ht, hzero b hb1 0 hb0.le]
    · simp [kf, hone b hb1]
    · have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c)
        (Real.smoothTransition.nonneg ((t - b) / (1 - b)))
      simp only [kf]
      linarith
    · have h := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - c)
        (Real.smoothTransition.nonneg ((t - b) / (1 - b)))
      have hd : deriv kf t = (1 - c) *
          (deriv Real.smoothTransition ((t - b) / (1 - b)) * (1 / (1 - b))) :=
        (((hsl b t).const_mul (1 - c)).const_add c).deriv
      have hnn : 0 ≤ deriv kf t * t := by
        refine mul_nonneg ?_ ht.1
        rw [hd]
        exact mul_nonneg (by linarith) (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
          (one_div_nonneg.2 (by linarith)))
      simp only [kf] at hnn ⊢
      linarith
  have hkg : RadialProfile kg a := by
    refine ⟨contDiff_const.sub (contDiff_const.mul (hinner a)), ha0, ha1.le, fun t ht => ?_, ?_,
      fun t ht => ?_, fun t ht => ?_⟩
    · simp only [kg, hzero a ha1 t ht, hzero a ha1 0 ha0.le]
    · simp [kg, hone a ha1, hw]
    · have := mul_le_of_le_one_right hε.le (Real.smoothTransition.le_one ((t - a) / (1 - a)))
      simp only [kg, hw]
      linarith
    · have hd : deriv kg t =
          -(ε * (deriv Real.smoothTransition ((t - a) / (1 - a)) * (1 / (1 - a)))) :=
        (((hsl a t).const_mul ε).const_sub w).deriv
      have h1a : 0 < 1 - a := by linarith
      have hu : (t - a) / (1 - a) ∈ Icc (-a / (1 - a)) 1 :=
        ⟨div_le_div_of_nonneg_right (by linarith [ht.1]) h1a.le,
          (div_le_one h1a).2 (by linarith [ht.2])⟩
      have hCu := (le_abs_self _).trans (hC _ hu)
      have hkge : 1 ≤ kg t := by
        have := mul_le_of_le_one_right hε.le (Real.smoothTransition.le_one ((t - a) / (1 - a)))
        simp only [kg, hw]
        linarith
      have hsd : ε * (deriv Real.smoothTransition ((t - a) / (1 - a)) * (1 / (1 - a))) < 1 := by
        rw [← mul_assoc, mul_one_div, div_lt_one h1a]
        exact (mul_le_mul_of_nonneg_left hCu hε.le).trans_lt hεC
      rw [hd]
      nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_right hsd.le ht.1]
  obtain ⟨F, hF, hF1⟩ := exists_isBallIsotopy_radial hkf
  obtain ⟨G, hG, hG1⟩ := exists_isBallIsotopy_radial hkg
  obtain ⟨D'', hD'', -⟩ := hF.exists_image_diagram 1 D
  obtain ⟨D', hD', -⟩ := hG.exists_image_diagram 1 D
  refine ⟨F, D'', D', hF, hD'', ?_⟩
  rw [hF1] at hD''
  rw [hG1] at hD'
  have hkf0 : kf 0 = r * kg 0 := by
    simp only [kf, kg, hzero b hb1 0 hb0.le, hzero a ha1 0 ha0.le, hc]
    ring
  -- inside the radius `a` the two maps differ by the dilation
  have hin : ∀ x : EuclideanSpace ℝ (Fin 4), ‖x‖ ≤ a →
      radialMap kf x = r • radialMap kg x := fun x hx => by
    rw [hkf.radialMap_of_le (hx.trans hab), hkg.radialMap_of_le hx, smul_smul, hkf0]
  have hinT : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)), ‖v.proj‖ ≤ a →
      tangentMap (𝓡 4) (𝓡 4) (radialMap kf) v =
        tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => r • x)
          (tangentMap (𝓡 4) (𝓡 4) (radialMap kg) v) := fun ⟨x, u⟩ hx => by
    erw [RadialProfile.tangentMap_radialMap, RadialProfile.tangentMap_radialMap,
      tangentMap_smul_apply]
    refine TotalSpace.ext (hin x hx) (heq_of_eq ?_)
    show fderiv ℝ (radialMap kf) x u = r • fderiv ℝ (radialMap kg) x u
    have hx' : ‖x‖ ≤ a := hx
    refine (hkf.fderiv_radialMap_of_le (hx'.trans hab) u).trans ?_
    refine Eq.trans ?_ (congrArg (r • ·) (hkg.fderiv_radialMap_of_le hx' u)).symm
    exact (congrArg (· • _) hkf0).trans (mul_smul _ _ _)
  have ha01 : a ∈ Ioc (0 : ℝ) 1 := ⟨ha0, ha1.le⟩
  have hga : kg a * a ≤ 1 := by
    have := hkg.strictMonoOn_profile.monotoneOn ⟨ha0.le, ha1.le⟩ ⟨zero_le_one, le_rfl⟩ ha1.le
    simpa [hkg.map_one] using this
  have hprod : kf a * a = r * (kg a * a) := by
    rw [hkf.eq_zero a hab, hkg.eq_zero a le_rfl, hkf0]
    ring
  refine ⟨fun i p hp => ?_, ?_, ?_, ?_⟩
  · rw [hD''.1 i p hp, hD'.1 i p hp]
    exact hin _ (mem_closedBall_zero_iff.1 (hD.image_subset i (mem_image_of_mem _ hp)))
  · have hsplit : D.surface.carrier = D.surface.carrier ∩ {x | ‖x‖ ≤ a} ∪ T.cone a := by
      rw [← hD.carrier_inter, ← inter_union_distrib_left, inter_eq_self_of_subset_left]
      exact fun x _ => (le_total ‖x‖ a).imp id id
    rw [← hD''.2.1, ← hD'.2.1, hsplit, image_union, image_union, image_union,
      union_left_comm, hkf.image_cone ⟨ha0.le, ha1.le⟩, hkg.image_cone ⟨ha0.le, ha1.le⟩,
      T.cone_union_smul h0 h1.le hga, hprod, image_image]
    exact congrArg₂ (· ∪ ·) (image_congr fun x hx => hin x hx.2) rfl
  · have hproj : ∀ u ∈ D.surface.frames, u.2.proj = u.1.proj := fun u hu => by
      obtain ⟨X, _, _, _, _, _, oX, i, ν, -, -, -, -, -, -, -, -, hfr, -⟩ :=
        D.surface.exists_parametrization'
      rw [hfr] at hu
      obtain ⟨q, e, -, rfl⟩ := hu
      rfl
    have hsplit : D.surface.frames = D.surface.frames ∩ {u | ‖u.1.proj‖ ≤ a} ∪ T.coneFrames a := by
      rw [← hD.frames_inter, ← inter_union_distrib_left, inter_eq_self_of_subset_left]
      exact fun x _ => (le_total ‖x.1.proj‖ a).imp id id
    rw [← hD''.2.2.1, ← hD'.2.2.1, hsplit, image_union, image_union, image_union,
      union_left_comm, hkf.image_coneFrames ha01, hkg.image_coneFrames ha01,
      T.coneFrames_union_smul h0 h1.le hga, hprod, image_image]
    exact congrArg₂ (· ∪ ·) (image_congr fun u hu =>
      Prod.ext (hinT _ hu.2) (hinT _ (by rw [hproj u hu.1]; exact hu.2))) rfl
  · have hsplit : D.surface.normal = D.surface.normal ∩ {u | ‖u.proj‖ ≤ a} ∪ T.coneFraming a := by
      rw [← hD.normal_inter, ← inter_union_distrib_left, inter_eq_self_of_subset_left]
      exact fun x _ => (le_total ‖x.proj‖ a).imp id id
    rw [← hD''.2.2.2, ← hD'.2.2.2, hsplit, image_union, image_union, image_union,
      union_left_comm, hkf.image_coneFraming ha01, hkg.image_coneFraming ha01,
      T.coneFraming_union_smul h0 h1.le hga, hprod, image_image]
    exact congrArg₂ (· ∪ ·) (image_congr fun u hu => hinT u hu.2) rfl

end Lasagna

end
