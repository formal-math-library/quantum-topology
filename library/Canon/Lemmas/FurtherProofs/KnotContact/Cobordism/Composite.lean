/-
Composites of cobordisms, with a neck of any length, and paths of cobordisms.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Exists
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic

/-!
# Composites of cobordisms

Two cobordisms are put one above the other, with a cylindrical part of any length between them.
Between two cobordisms with the same map there is a path of cobordisms; so the composite of a
cobordism with one for the inverse isotopy is joined to the trivial cobordism.

## Main definitions

* `KnotContact.Cobordism.comp`: the composite.
* `KnotContact.Cobordism.between`: a cobordism between two with the same map.

## Main results

* `KnotContact.pullBack_comp`, `KnotContact.cotangentLift_comp`
* `KnotContact.IsCylindrical.pullBack_scaleFibre`
-/

open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

variable {J : Phase → Phase →L[ℝ] Phase}

/-- Pull-backs compose. -/
theorem pullBack_comp {Φ Ψ : Phase → Phase} {x : Phase} (hΦ : DifferentiableAt ℝ Φ x)
    (hΨ : DifferentiableAt ℝ Ψ (Φ x)) (hΨi : (fderiv ℝ Ψ (Φ x)).IsInvertible) :
    pullBack (Ψ ∘ Φ) J x = pullBack Φ (pullBack Ψ J) x := by
  rw [pullBack, fderiv_comp x hΨ hΦ, hΨi.inverse_comp_of_left]
  rfl

theorem pullBack_congr {Φ : Phase → Phase} {J' : Phase → Phase →L[ℝ] Phase} {x : Phase}
    (h : J (Φ x) = J' (Φ x)) : pullBack Φ J x = pullBack Φ J' x := by
  rw [pullBack, h, pullBack]

/-- Cotangent lifts compose. -/
theorem cotangentLift_comp (φ ψ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) :
    cotangentLift (φ.trans ψ) = cotangentLift ψ ∘ cotangentLift φ := by
  funext x
  have h1 : fderiv ℝ (φ.trans ψ) x.1 = (fderiv ℝ ψ (φ x.1)).comp (fderiv ℝ φ x.1) :=
    fderiv_comp x.1 ((contDiff_diffeomorph ψ).differentiable (by simp) _)
      ((contDiff_diffeomorph φ).differentiable (by simp) _)
  refine Prod.ext rfl ?_
  simp only [cotangentLift, h1, Function.comp_apply, ContinuousLinearMap.adjoint_comp]
  rw [(isInvertible_adjoint_fderiv φ x.1).inverse_comp_apply_of_left]

/-- Cotangent lifts commute with the scalings of the covectors. -/
theorem cotangentLift_scaleFibre (φ : Space → Space) (c : ℝ) (x : Phase) :
    cotangentLift φ (scaleFibre c x) = scaleFibre c (cotangentLift φ x) :=
  Prod.ext rfl (map_smul _ _ _)

theorem hasFDerivAt_scaleFibre (c : ℝ) (x : Phase) : HasFDerivAt (scaleFibre c)
    ((ContinuousLinearMap.id ℝ Space).prodMap (c • ContinuousLinearMap.id ℝ Space)) x :=
  ((ContinuousLinearMap.id ℝ Space).prodMap (c • ContinuousLinearMap.id ℝ Space)).hasFDerivAt

theorem fderiv_scaleFibre (c : ℝ) (x v : Phase) : fderiv ℝ (scaleFibre c) x v = scaleFibre c v := by
  rw [(hasFDerivAt_scaleFibre c x).fderiv]
  rfl

theorem contDiff_scaleFibre (c : ℝ) : ContDiff ℝ ∞ (scaleFibre c) :=
  ((ContinuousLinearMap.id ℝ Space).prodMap (c • ContinuousLinearMap.id ℝ Space)).contDiff

theorem scaleFibre_injective {c : ℝ} (hc : 0 < c) : Function.Injective (scaleFibre c) :=
  fun _ _ h => Prod.ext (Prod.ext_iff.1 h).1 (smul_right_injective _ hc.ne' (Prod.ext_iff.1 h).2)

theorem scaleFibre_zero (c : ℝ) : scaleFibre c 0 = 0 :=
  Prod.ext rfl (smul_zero c)

theorem isInvertible_fderiv_scaleFibre {c : ℝ} (hc : 0 < c) (x : Phase) :
    (fderiv ℝ (scaleFibre c) x).IsInvertible := by
  refine isInvertible_of_injective fun v hv => scaleFibre_injective hc ?_
  rw [← fderiv_scaleFibre c x, hv, scaleFibre_zero]

/-- The pull-back under a scaling. -/
theorem scaleFibre_pullBack_scaleFibre {c : ℝ} (hc : 0 < c) (x v : Phase) :
    scaleFibre c (pullBack (scaleFibre c) J x v) = J (scaleFibre c x) (scaleFibre c v) := by
  have h1 := (isInvertible_fderiv_scaleFibre hc x).self_apply_inverse
    (J (scaleFibre c x) (fderiv ℝ (scaleFibre c) x v))
  rw [fderiv_scaleFibre, fderiv_scaleFibre] at h1
  change scaleFibre c ((fderiv ℝ (scaleFibre c) x).inverse
    (J (scaleFibre c x) (fderiv ℝ (scaleFibre c) x v))) = _
  rw [fderiv_scaleFibre, h1]

/-- The scalings keep a cylindrical structure. -/
theorem IsCylindrical.pullBack_scaleFibre (hJ : IsCylindrical J) {c : ℝ} (hc : 0 < c) {x : Phase}
    (hx : x.2 ≠ 0) : pullBack (scaleFibre c) J x = J x := by
  refine DFunLike.ext _ _ fun v => scaleFibre_injective hc ?_
  rw [scaleFibre_pullBack_scaleFibre hc]
  exact hJ.apply_scale x c hx hc v

/-- The scalings keep tamed structures. -/
theorem isTamed_pullBack_scaleFibre {c : ℝ} (hc : 0 < c) {x : Phase}
    (h : IsTamed (J (scaleFibre c x))) : IsTamed (pullBack (scaleFibre c) J x) := by
  constructor
  · intro v
    apply scaleFibre_injective hc
    rw [scaleFibre_pullBack_scaleFibre hc, scaleFibre_pullBack_scaleFibre hc, h.apply_apply]
    exact Prod.ext rfl (smul_neg _ _).symm
  · intro v hv
    have h4 := h.pairing_pos (scaleFibre c v) fun h0 =>
      hv (scaleFibre_injective hc (h0.trans (scaleFibre_zero c).symm))
    rw [← scaleFibre_pullBack_scaleFibre hc] at h4
    have h5 : ∀ v w : Phase, liouvillePairing (scaleFibre c v) (scaleFibre c w) =
        c * liouvillePairing v w := by
      intro v w
      simp only [liouvillePairing, scaleFibre, real_inner_smul_left]
      ring
    rw [h5] at h4
    exact (mul_pos_iff_of_pos_left hc).1 h4

theorem contDiffOn_pullBack_scaleFibre {c : ℝ} (hc : 0 < c) (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) :
    ContDiffOn ℝ ∞ (pullBack (scaleFibre c) J) {x | x.2 ≠ 0} := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (scaleFibre c)) := (contDiff_scaleFibre c).fderiv_right (by simp)
  exact (contDiffOn_inverse h1.contDiffOn fun x _ => isInvertible_fderiv_scaleFibre hc x).clm_comp
    ((hJ.comp (contDiff_scaleFibre c).contDiffOn fun x hx =>
      smul_ne_zero hc.ne' hx).clm_comp h1.contDiffOn)

theorem norm_scaleFibre_inv {r : ℝ} (hr : 0 < r) (x : Phase) :
    ‖(scaleFibre r⁻¹ x).2‖ = ‖x.2‖ / r := by
  rw [scaleFibre, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]

namespace Cobordism

variable {K₀ K₁ K₂ : SpaceKnot} {p₀ p₁ p₂ : Space} {J₀ J₁ J₂ : Phase → Phase →L[ℝ] Phase}

theorem ratio_pos (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) : 0 < C.ratio :=
  (norm_nonneg _).trans_lt (C.lift_lt (0, 0) (by simp))

theorem isTamed (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {x : Phase} (hx : x.2 ≠ 0) : IsTamed (C.acs x) :=
  ⟨C.apply_apply x hx, C.pairing_pos x hx⟩

/-- The structure of the composite where the covectors are large. -/
def upperPart (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (D : Cobordism K₁ p₁ J₁ K₂ p₂ J₂) (r : ℝ) :
    Phase → Phase →L[ℝ] Phase :=
  pullBack (cotangentLift C.map) (pullBack (scaleFibre r⁻¹) D.acs)

/-- On the neck the two parts agree. -/
theorem upperPart_eq (hJ₁ : IsCylindrical J₁) (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)
    (D : Cobordism K₁ p₁ J₁ K₂ p₂ J₂) {r : ℝ} {x : Phase}
    (h1 : C.ratio ≤ ‖(cotangentLift C.map x).2‖) (h2 : ‖(cotangentLift C.map x).2‖ ≤ r) :
    C.upperPart D r x = C.acs x := by
  have hr : 0 < r := C.ratio_pos.trans_le (h1.trans h2)
  have hne : (cotangentLift C.map x).2 ≠ 0 := norm_pos_iff.1 (C.ratio_pos.trans_le h1)
  rw [C.upper x h1]
  refine pullBack_congr ?_
  rw [← hJ₁.pullBack_scaleFibre (inv_pos.2 hr) hne]
  refine pullBack_congr (D.lower _ ?_ ?_)
  · exact smul_ne_zero (inv_ne_zero hr.ne') hne
  · rw [norm_scaleFibre_inv hr]
    exact div_le_one_of_le₀ h2 hr.le

/-- The structure of the composite. -/
def compAcs (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (D : Cobordism K₁ p₁ J₁ K₂ p₂ J₂) (r : ℝ)
    (x : Phase) : Phase →L[ℝ] Phase :=
  if ‖(cotangentLift C.map x).2‖ ≤ C.ratio then C.acs x else C.upperPart D r x

theorem compAcs_of_le (hJ₁ : IsCylindrical J₁) (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)
    (D : Cobordism K₁ p₁ J₁ K₂ p₂ J₂) {r : ℝ} {x : Phase}
    (h : ‖(cotangentLift C.map x).2‖ ≤ r) : C.compAcs D r x = C.acs x := by
  rw [compAcs]
  split_ifs with h1
  · rfl
  · exact C.upperPart_eq hJ₁ D (not_le.1 h1).le h

theorem compAcs_of_ge (hJ₁ : IsCylindrical J₁) (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)
    (D : Cobordism K₁ p₁ J₁ K₂ p₂ J₂) {r : ℝ} (hr : C.ratio ≤ r) {x : Phase}
    (h : C.ratio ≤ ‖(cotangentLift C.map x).2‖) : C.compAcs D r x = C.upperPart D r x := by
  rw [compAcs]
  split_ifs with h1
  · exact (C.upperPart_eq hJ₁ D h (h1.trans hr)).symm
  · rfl

theorem isTamed_compAcs (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (D : Cobordism K₁ p₁ J₁ K₂ p₂ J₂) {r : ℝ}
    (hr : 0 < r) {x : Phase} (hx : x.2 ≠ 0) : IsTamed (C.compAcs D r x) := by
  rw [compAcs]
  split_ifs
  · exact C.isTamed hx
  · exact isTamed_pullBack C.map (isTamed_pullBack_scaleFibre (inv_pos.2 hr)
      (D.isTamed (smul_ne_zero (inv_ne_zero hr.ne') (cotangentLift_snd_ne_zero C.map hx))))

theorem contDiffOn_compAcs (hJ₁ : IsCylindrical J₁) (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)
    (D : Cobordism K₁ p₁ J₁ K₂ p₂ J₂) {r : ℝ} (hr : C.ratio < r) :
    ContDiffOn ℝ ∞ (C.compAcs D r) {x | x.2 ≠ 0} := by
  have h1 : Continuous fun x => ‖(cotangentLift C.map x).2‖ :=
    (contDiff_cotangentLift C.map).continuous.snd.norm
  intro x hx
  rcases lt_or_ge ‖(cotangentLift C.map x).2‖ r with h | h
  · refine (C.contDiffOn x hx).congr_of_eventuallyEq ?_
      (C.compAcs_of_le hJ₁ D h.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.tendsto x |>.eventually (gt_mem_nhds h))]
      with y hy using C.compAcs_of_le hJ₁ D hy.le
  · have h2 := hr.trans_le h
    refine ((contDiffOn_pullBack C.map (contDiffOn_pullBack_scaleFibre
      (inv_pos.2 (C.ratio_pos.trans hr)) D.contDiffOn)) x hx).congr_of_eventuallyEq ?_
      (C.compAcs_of_ge hJ₁ D hr.le h2.le)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h1.tendsto x |>.eventually (lt_mem_nhds h2))]
      with y hy using C.compAcs_of_ge hJ₁ D hr.le hy.le

theorem compAcs_of_upper (hJ₁ : IsCylindrical J₁) (hJ₂ : IsCylindrical J₂)
    (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (D : Cobordism K₁ p₁ J₁ K₂ p₂ J₂) {r : ℝ} (hr : C.ratio < r)
    {x : Phase} (hx : r * D.ratio ≤ ‖(cotangentLift (C.map.trans D.map) x).2‖) :
    C.compAcs D r x = pullBack (cotangentLift (C.map.trans D.map)) J₂ x := by
  have hr0 : 0 < r := C.ratio_pos.trans hr
  have hdiff : ∀ (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (y : Phase),
      DifferentiableAt ℝ (cotangentLift φ) y := fun φ y =>
    (contDiff_cotangentLift φ).differentiable (by simp) y
  set y := cotangentLift C.map x with hy
  have h1 : D.ratio ≤ ‖(cotangentLift D.map (scaleFibre r⁻¹ y)).2‖ := by
    rw [cotangentLift_scaleFibre, norm_scaleFibre_inv hr0, le_div_iff₀ hr0, mul_comm]
    rwa [cotangentLift_comp] at hx
  have h2 : r < ‖y.2‖ := by
    by_contra h
    refine h1.not_gt (D.lift_lt _ ?_)
    rw [norm_scaleFibre_inv hr0]
    exact div_le_one_of_le₀ (not_lt.1 h) hr0.le
  have h3 : (cotangentLift D.map y).2 ≠ 0 :=
    cotangentLift_snd_ne_zero D.map (norm_pos_iff.1 (hr0.trans h2))
  rw [C.compAcs_of_ge hJ₁ D hr.le (hr.trans h2).le, upperPart, cotangentLift_comp,
    pullBack_comp (hdiff _ _) (hdiff _ _) (isInvertible_fderiv_cotangentLift _ _)]
  refine pullBack_congr ?_
  rw [← hy, pullBack_congr (D.upper _ h1),
    ← pullBack_comp ((contDiff_scaleFibre _).differentiable (by simp) _) (hdiff _ _)
      (isInvertible_fderiv_cotangentLift _ _),
    show cotangentLift D.map ∘ scaleFibre r⁻¹ = scaleFibre r⁻¹ ∘ cotangentLift D.map from
      funext (cotangentLift_scaleFibre D.map r⁻¹),
    pullBack_comp (hdiff _ _) ((contDiff_scaleFibre _).differentiable (by simp) _)
      (isInvertible_fderiv_scaleFibre (inv_pos.2 hr0) _)]
  exact pullBack_congr (hJ₂.pullBack_scaleFibre (inv_pos.2 hr0) h3)

/-- Two cobordisms one above the other: the structure of the upper one begins where the covectors of
the middle data have length `r`. -/
def comp (hJ₁ : IsCylindrical J₁) (hJ₂ : IsCylindrical J₂) (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)
    (D : Cobordism K₁ p₁ J₁ K₂ p₂ J₂) {r : ℝ} (hr : C.ratio < r) : Cobordism K₀ p₀ J₀ K₂ p₂ J₂ where
  map := C.map.trans D.map
  map_knot s := by
    change D.map (C.map (K₀ 0 s)) = _
    rw [C.map_knot, D.map_knot]
  map_point := by
    change D.map (C.map p₀) = _
    rw [C.map_point, D.map_point]
  acs := C.compAcs D r
  ratio := r * D.ratio
  lift_lt x hx := by
    have hr0 : 0 < r := C.ratio_pos.trans hr
    have h1 := D.lift_lt (scaleFibre r⁻¹ (cotangentLift C.map x)) (by
      rw [norm_scaleFibre_inv hr0]
      exact div_le_one_of_le₀ ((C.lift_lt x hx).le.trans hr.le) hr0.le)
    rw [cotangentLift_scaleFibre, norm_scaleFibre_inv hr0, div_lt_iff₀ hr0] at h1
    rw [cotangentLift_comp, mul_comm]
    exact h1
  contDiffOn := C.contDiffOn_compAcs hJ₁ D hr
  apply_apply x hx := (C.isTamed_compAcs D (C.ratio_pos.trans hr) hx).apply_apply
  pairing_pos x hx := (C.isTamed_compAcs D (C.ratio_pos.trans hr) hx).pairing_pos
  lower x hx hx1 := by
    rw [C.compAcs_of_le hJ₁ D ((C.lift_lt x hx1).le.trans hr.le), C.lower x hx hx1]
  upper x hx := C.compAcs_of_upper hJ₁ hJ₂ D hr hx
  far := by
    have hr0 : 0 < r := C.ratio_pos.trans hr
    obtain ⟨R, hR⟩ := C.far
    obtain ⟨R', hR'⟩ := D.far
    refine ⟨max (R + 1) R', fun x hx hxR => ?_⟩
    have h1 : R + 1 ≤ ‖x.1‖ := (le_max_left _ _).trans hxR
    have h2 : R' ≤ ‖x.1‖ := (le_max_right _ _).trans hxR
    have h3 : C.map x.1 = x.1 := (hR x hx (by linarith)).1
    refine ⟨?_, fun v => ?_⟩
    · change D.map (C.map x.1) = _
      rw [h3, (hR' x hx h2).1]
    · rw [compAcs]
      split_ifs with h
      · exact (hR x hx (by linarith)).2 v
      · have h4 : C.map =ᶠ[nhds x.1] id := by
          have h5 : R < ‖x.1‖ := by linarith
          filter_upwards [continuous_norm.tendsto x.1 |>.eventually (lt_mem_nhds h5)] with q hq
          exact (hR (q, x.2) hx hq.le).1
        rw [upperPart, pullBack_cotangentLift_of_eventuallyEq h4]
        apply scaleFibre_injective (inv_pos.2 hr0)
        rw [scaleFibre_pullBack_scaleFibre (inv_pos.2 hr0),
          (hR' (scaleFibre r⁻¹ x) (smul_ne_zero (inv_ne_zero hr0.ne') hx) h2).2]
        simp only [scaleFibre, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, mul_inv, inv_inv,
          smul_neg, smul_smul]
        refine Prod.ext ?_ rfl
        change (r * ‖x.2‖⁻¹ * r⁻¹) • v.2 = ‖x.2‖⁻¹ • v.2
        rw [mul_right_comm, mul_inv_cancel₀ hr0.ne', one_mul]

/-- Between two cobordisms with the same map there is a path of cobordisms. -/
def between (hJ₀ : IsCylindrical J₀) (C D : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (h : C.map = D.map) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Cobordism K₀ p₀ J₀ K₁ p₁ J₁ where
  map := C.map
  map_knot := C.map_knot
  map_point := C.map_point
  acs x := interpolate (J₀ x) t (C.acs x) (D.acs x)
  ratio := max C.ratio D.ratio
  lift_lt x hx := (C.lift_lt x hx).trans_le (le_max_left _ _)
  contDiffOn := contDiffOn_interpolate hJ₀.contDiffOn C.contDiffOn D.contDiffOn contDiffOn_const
    (fun _ hx => hJ₀.isCompatible hx) (fun _ hx => C.isTamed hx) (fun _ hx => D.isTamed hx)
    fun _ _ => ht
  apply_apply x hx := ((hJ₀.isCompatible hx).isTamed_interpolate (C.isTamed hx) (D.isTamed hx)
    ht).apply_apply
  pairing_pos x hx := ((hJ₀.isCompatible hx).isTamed_interpolate (C.isTamed hx) (D.isTamed hx)
    ht).pairing_pos
  lower x hx hx1 := by
    rw [C.lower x hx hx1, D.lower x hx hx1, (hJ₀.isCompatible hx).interpolate_self (hJ₀.isTamed hx)]
  upper x hx := by
    have h1 := (le_max_left _ _).trans hx
    have hx0 : x.2 ≠ 0 := fun h0 =>
      (C.lift_lt x (by rw [h0, norm_zero]; exact zero_le_one)).not_ge h1
    have h2 : D.acs x = C.acs x := by
      rw [C.upper x h1, D.upper x (by rw [← h]; exact (le_max_right _ _).trans hx), h]
    rw [h2, (hJ₀.isCompatible hx0).interpolate_self (C.isTamed hx0), C.upper x h1]
  far := by
    obtain ⟨R, hR⟩ := C.far
    obtain ⟨R', hR'⟩ := D.far
    refine ⟨max R R', fun x hx hxR => ?_⟩
    have h1 := hR x hx ((le_max_left _ _).trans hxR)
    have h2 := hR' x hx ((le_max_right _ _).trans hxR)
    have h3 : D.acs x = C.acs x := DFunLike.ext _ _ fun v => by rw [h1.2, h2.2]
    refine ⟨h1.1, fun v => ?_⟩
    rw [h3, (hJ₀.isCompatible hx).interpolate_self (C.isTamed hx), h1.2]

end Cobordism

end KnotContact
