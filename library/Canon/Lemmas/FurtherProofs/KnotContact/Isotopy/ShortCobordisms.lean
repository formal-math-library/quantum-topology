/-
Cobordisms near the trivial one have frames.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Frame
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Retraction
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearCobordisms
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearTrivial
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismFrame

/-!
# Cobordisms near the trivial one are short

The frames of the target of a cobordism are joined from those of the two ends.  The boundary frames
are frames as soon as the diffeomorphism is near the identity.  The complex frames are compared with
the one of the limit, at the scale of the covector.

## Main results

* `KnotContact.Cobordism.injective_target_boundary`: the boundary frames of a cobordism.
* `KnotContact.IsNearTrivial.eventually_isShort`: the frames of the targets are frames.
-/

open Filter Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness

section Determinant

variable {D : Space →L[ℝ] Space}

/-- A linear map near the identity turns no vector to an orthogonal one. -/
private theorem inner_map_pos (hD : ‖D - .id ℝ Space‖ < 1) {v : Space} (hv : v ≠ 0) :
    0 < ⟪D v, v⟫ := by
  have hv' := norm_pos_iff.2 hv
  have h1 := (D - .id ℝ Space).le_opNorm v
  have h2 : ⟪(D - .id ℝ Space) v, v⟫ = ⟪D v, v⟫ - ‖v‖ * ‖v‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, ← inner_sub_left]
    rfl
  have h3 := neg_le_of_abs_le (abs_real_inner_le_norm ((D - .id ℝ Space) v) v)
  have h4 := mul_lt_mul_of_pos_right (h1.trans_lt (mul_lt_of_lt_one_left hv' hD)) hv'
  rw [h2] at h3
  linarith

/-- A linear map near the identity keeps the orientation. -/
private theorem det_pos_of_norm_sub_lt_one (hD : ‖D - .id ℝ Space‖ < 1) : 0 < D.det := by
  let f (t : ℝ) : Space →L[ℝ] Space := .id ℝ Space + t • (D - .id ℝ Space)
  have hf : ContinuousOn (fun t => (f t).det) (Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
  by_contra h
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' zero_le_one hf (show (0 : ℝ) ∈ _ by
    simpa [f, ContinuousLinearMap.det] using not_lt.1 h)
  obtain ⟨v, hv, hv0⟩ := SetLike.exists_of_lt (LinearMap.bot_lt_ker_of_det_eq_zero h0)
  refine (inner_map_pos (D := f t) ?_ hv0).ne' ?_
  · rw [show f t - .id ℝ Space = t • (D - .id ℝ Space) from add_sub_cancel_left _ _, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hD
  · rw [show f t v = 0 from hv, inner_zero_left]

/-- The volume of three vectors that are moved by a linear map. -/
private theorem inner_map_cross (u v w : Space) :
    ⟪D u, cross (D v) (D w)⟫ = D.det * ⟪u, cross v w⟫ := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h (u v w : Space) : ⟪u, cross v w⟫ = b.det ![u, v, w] := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [b, Module.Basis.toMatrix_apply, PiLp.inner_apply, cross, cross_apply,
      Fin.sum_univ_three]
    ring
  rw [h, h, ContinuousLinearMap.det, ← Module.Basis.det_comp]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Covectors at a point, joined to their images. -/
private theorem eq_zero_of_joined (hD : ‖D - .id ℝ Space‖ < 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : 0 < a + b) {w : Space}
    (h : a • w + b • ContinuousLinearMap.adjoint D w = 0) : w = 0 := by
  by_contra hw
  have h1 := congrArg (fun z => ⟪z, w⟫) h
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (D w)] at h1
  have h2 := inner_map_pos hD hw
  have h3 := real_inner_self_pos.2 hw
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    have := mul_pos hab h2
    linarith
  · have := mul_pos ha h3
    have := mul_nonneg hb h2.le
    linarith

/-- Covectors orthogonal to a curve, joined to their images. -/
private theorem eq_zero_of_joined_cross (hD : ‖D - .id ℝ Space‖ < 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : 0 < a + b) {v p q : Space} (hv : v ≠ 0) (hp : p ≠ 0) (hpv : ⟪p, v⟫ = 0)
    (hq : ContinuousLinearMap.adjoint D (D q) = p) {c d : ℝ}
    (h : c • (a • ‖v‖⁻¹ • cross v p + b • ‖D v‖⁻¹ •
      ContinuousLinearMap.adjoint D (cross (D v) (D q))) + d • p = 0) : c = 0 ∧ d = 0 := by
  have h1 : ⟪cross v p, cross v p⟫ = ⟪v, v⟫ * ⟪p, p⟫ := by
    rw [inner_cross_cross, hpv, mul_zero, sub_zero]
  have h2 : ⟪ContinuousLinearMap.adjoint D (cross (D v) (D q)), cross v p⟫ =
      D.det * (⟪v, v⟫ * ⟪D q, D q⟫) := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, inner_map_cross,
      inner_cross_cross, hpv, mul_zero, sub_zero, ← hq, ContinuousLinearMap.adjoint_inner_left]
  have hq0 : D q ≠ 0 := fun h0 => hp (by rw [← hq, h0, map_zero])
  have hv0 : D v ≠ 0 := fun h0 => (inner_map_pos hD hv).ne' (by rw [h0, inner_zero_left])
  have h3 : c = 0 := by
    have h4 := congrArg (fun z => ⟪z, cross v p⟫) h
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, h1, h2,
      (inner_self_cross v p).2, mul_zero, add_zero] at h4
    refine (mul_eq_zero.1 h4).resolve_right (ne_of_gt ?_)
    have h5 := real_inner_self_pos.2 hv
    have h6 : 0 < ‖v‖⁻¹ * (⟪v, v⟫ * ⟪p, p⟫) :=
      mul_pos (inv_pos.2 (norm_pos_iff.2 hv)) (mul_pos h5 (real_inner_self_pos.2 hp))
    have h7 : 0 < ‖D v‖⁻¹ * (D.det * (⟪v, v⟫ * ⟪D q, D q⟫)) :=
      mul_pos (inv_pos.2 (norm_pos_iff.2 hv0)) (mul_pos (det_pos_of_norm_sub_lt_one hD)
        (mul_pos h5 (real_inner_self_pos.2 hq0)))
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      rw [zero_mul, zero_add]
      exact mul_pos hab h7
    · exact add_pos_of_pos_of_nonneg (mul_pos ha h6) (mul_nonneg hb h7.le)
  rw [h3, zero_smul, zero_add] at h
  exact ⟨h3, (smul_eq_zero.1 h).resolve_right hp⟩

end Determinant

/-- The frame of the conormal cone at a point with the parameter `s`. -/
private theorem exists_coneFrame_eq {K : SpaceKnot} {s : ℝ} {x : Phase} (hx : x ∈ conormalCone K)
    (hs : K 0 s = x.1)
    (e : Fin 3 → ℝ) : ∃ c : Space, coneFrame K x e = (e 0 • deriv (K 0) s, e 0 • c +
      (e 1 • ‖deriv (K 0) s‖⁻¹ • cross (deriv (K 0) s) x.2 + e 2 • x.2)) := by
  have h := (deriv_parameter K s).1
  rw [hs] at h
  refine ⟨(coneFrame K x (Pi.single 0 1)).2, ?_⟩
  have h1 (c : ℝ) (v w : Space) : cross (c • v) w = c • cross v w := by
    simp [cross]
  simp [FurtherNotions.ConormalCone.coneFrame_eq hx, Fin.sum_univ_three, h, h1, add_assoc]

/-- **The boundary frames of a cobordism** whose diffeomorphism is near the identity. -/
theorem Cobordism.injective_target_boundary {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)
    (hC : ∀ q, ‖fderiv ℝ C.map q - .id ℝ Space‖ < 1) {x : Phase}
    (hx : x ∈ conormalCone K₀ ∪ fibreCone p₀) : Function.Injective (C.target.boundary x) := by
  have hx0 : x.2 ≠ 0 := hx.elim (fun h => h.1) fun h => h.2
  have hL := isInvertible_fderiv_cotangentLift C.map x
  have hv (w : Space) : (fderiv ℝ (cotangentLift C.map) x).inverse (0, w) =
      (0, ContinuousLinearMap.adjoint (fderiv ℝ C.map x.1) w) :=
    hL.inverse_apply_eq.2 (fderiv_cotangentLift_adjoint C.map x w).symm
  have hy : (cotangentLift C.map x).1 = C.map x.1 := rfl
  have hy0 := norm_pos_iff.2 (cotangentLift_snd_ne_zero C.map hx0)
  obtain ⟨h0, h1⟩ := C.height_mem_Icc x
  rw [← sub_nonneg] at h1
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  replace he : (1 - C.height x) • linkFrame K₀ p₀ x e + C.height x •
      (fderiv ℝ (cotangentLift C.map) x).inverse (linkFrame K₁ p₁ (cotangentLift C.map x) e) = 0 :=
    he
  by_cases hxp : x.1 = p₀
  · have e1 : linkFrame K₀ p₀ x e = (-‖x.2‖) • ((0, toSpace e) : Phase) := by
      rw [linkFrame, if_pos hxp]
      rfl
    have e2 : linkFrame K₁ p₁ (cotangentLift C.map x) e =
        (-‖(cotangentLift C.map x).2‖) • ((0, toSpace e) : Phase) := by
      rw [linkFrame, if_pos (hy.trans ((congrArg C.map hxp).trans C.map_point))]
      rfl
    rw [e1, e2, map_smul, hv] at he
    have h2 : ((1 - C.height x) * ‖x.2‖) • toSpace e +
        (C.height x * ‖(cotangentLift C.map x).2‖) •
          ContinuousLinearMap.adjoint (fderiv ℝ C.map x.1) (toSpace e) = 0 := by
      refine Eq.trans ?_ ((congrArg (fun z : Phase => -z.2) he).trans neg_zero)
      simp only [Prod.snd_add, Prod.smul_snd]
      module
    have h3 := eq_zero_of_joined (hC x.1) (mul_nonneg h1 (norm_nonneg _))
      (mul_nonneg h0 (norm_nonneg _)) ?_ h2
    · exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.map_eq_zero_iff.1 h3
    · rcases h0.eq_or_lt with h | h
      · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
        exact norm_pos_iff.2 hx0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 (norm_nonneg _)) (mul_pos h hy0)
  · have hxK : x ∈ conormalCone K₀ := hx.resolve_right fun h => hxp h.1
    have hxK' : cotangentLift C.map x ∈ conormalCone K₁ :=
      ((Set.ext_iff.1 C.preimage_union x).2 hx).resolve_right fun h =>
        hxp (C.map.injective (h.1.trans C.map_point.symm))
    obtain ⟨-, s, hs, hxs⟩ := id hxK
    have hs' : K₁ 0 s = (cotangentLift C.map x).1 := (C.map_knot s).symm.trans (congrArg C.map hs)
    rw [linkFrame, linkFrame, if_neg hxp, if_neg fun h => hxp (C.map.injective
      (h.trans C.map_point.symm))] at he
    obtain ⟨c, hc⟩ := exists_coneFrame_eq hxK hs e
    obtain ⟨c', hc'⟩ := exists_coneFrame_eq hxK' hs' e
    have hv0 := K₀.deriv_ne_zero 0 s
    rw [C.deriv_knot, hs] at hc'
    have e0 : e 0 = 0 := by
      have h2 : ((fderiv ℝ (cotangentLift C.map) x).inverse
          (coneFrame K₁ (cotangentLift C.map x) e)).1 = e 0 • deriv (K₀ 0) s := by
        refine (isInvertible_fderiv C.map x.1).bijective.injective ?_
        rw [← fderiv_cotangentLift_fst, hL.self_apply_inverse, hc', map_smul]
      have h3 := congrArg Prod.fst he
      rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, h2, hc, ← add_smul, sub_add_cancel,
        one_smul] at h3
      exact (smul_eq_zero.1 h3).resolve_right hv0
    obtain ⟨q, hq⟩ := (isInvertible_fderiv C.map x.1).bijective.surjective (cotangentLift C.map x).2
    have hadj : ContinuousLinearMap.adjoint (fderiv ℝ C.map x.1) (fderiv ℝ C.map x.1 q) = x.2 :=
      hq ▸ (isInvertible_adjoint_fderiv C.map x.1).self_apply_inverse x.2
    rw [e0, zero_smul, zero_smul, zero_add] at hc hc'
    rw [hc, hc', hv, ← hq, map_add, map_smul, map_smul, map_smul, hadj] at he
    have h2 := eq_zero_of_joined_cross (hC x.1) h1 h0 (by simp) hv0 hx0 hxs hadj (c := e 1)
      (d := e 2) (by
        refine Eq.trans ?_ (congrArg Prod.snd he)
        simp only [Prod.snd_add, Prod.smul_snd]
        module)
    ext i
    fin_cases i
    exacts [e0, h2.1, h2.2]

/-- The complex frame of a structure `A` whose horizontal vectors are joined to their images. -/
private def joinedFrame (A D : Phase →L[ℝ] Phase) (t : ℝ) : Vec →L[ℝ] Phase :=
  ((1 - t) • horizontalRe + t • D.comp horizontalRe) +
    A.comp ((1 - t) • horizontalIm + t • D.comp horizontalIm)

private theorem joinedFrame_id (J : Phase → Phase →L[ℝ] Phase) (x : Phase) (t : ℝ) :
    joinedFrame (J x) (.id ℝ Phase) t = complexFrame J x := by
  have h (B : Vec →L[ℝ] Phase) : (1 - t) • B + t • (ContinuousLinearMap.id ℝ Phase).comp B = B := by
    rw [ContinuousLinearMap.id_comp]
    module
  rw [joinedFrame, h, h, complexFrame]

/-- The complex frame of a tame structure. -/
private theorem isInvertible_complexFrame {J : Phase → Phase →L[ℝ] Phase} {x : Phase}
    (h : ∀ v, v ≠ 0 → 0 < liouvillePairing v (J x v)) : (complexFrame J x).IsInvertible := by
  refine isInvertible_of_forall_eq_zero fun v hv => ?_
  have h1 : J x (horizontalIm v) = -horizontalRe v := eq_neg_of_add_eq_zero_right hv
  have h2 : horizontalIm v = 0 := by
    by_contra h0
    refine (h _ h0).ne' ?_
    rw [h1]
    simp [liouvillePairing, horizontalRe, horizontalIm]
  rw [h2, map_zero, zero_eq_neg] at h1
  ext i
  exact Complex.ext (congrArg (fun y : Phase => y.1 i) h1) (congrArg (fun y : Phase => y.1 i) h2)

section Limits

variable {K K' : ℕ → SpaceKnot} {p p' : ℕ → Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)}
  {R : ℝ}

/-- What holds in the end for each sequence holds in the end for all elements at once. -/
private theorem eventually_forall_mem {α : Type*} {S : Set α} (hS : S.Nonempty) {p : ℕ → α → Prop}
    (h : ∀ s : ℕ → α, (∀ n, s n ∈ S) → ∀ᶠ n in atTop, p n (s n)) :
    ∀ᶠ n in atTop, ∀ x ∈ S, p n x := by
  have h1 (n : ℕ) : ∃ x ∈ S, p n x → ∀ y ∈ S, p n y := by
    by_cases h2 : ∀ y ∈ S, p n y
    · exact hS.imp fun a ha => ⟨ha, fun _ => h2⟩
    · push Not at h2
      exact h2.imp fun a ha => ⟨ha.1, fun h => (ha.2 h).elim⟩
  choose s hs h2 using h1
  exact (h s hs).mono h2

/-- The frames of the targets, seen at any scales, are frames in the end. -/
private theorem IsNearTrivial.eventually_isInvertible (h : IsNearTrivial C R J₀)
    (hJ₀ : IsCylindrical J₀) : ∀ᶠ n in atTop, ∀ r ∈ Ioi (0 : ℝ),
      ∀ x ∈ (closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1) ×ˢ Icc (0 : ℝ) 1,
        (joinedFrame ((fibreScaling r⁻¹).comp (((C n).acs (scaleFibre r x.1)).comp
          (fibreScaling r))) (fderiv ℝ (cotangentLift (C n).map) x.1).inverse
            x.2).IsInvertible := by
  refine eventually_forall_mem nonempty_Ioi fun s hs => ?_
  refine eventually_forall_of_isCompact (((isCompact_closedBall _ _).prod
    (isCompact_sphere _ _)).prod isCompact_Icc) fun x hx => ?_
  have hx0 : x.1.2 ≠ 0 := ne_of_mem_of_not_mem hx.1.2 (by simp)
  have h1 := (h.tendsto_acs s hs).tendstoLocallyUniformlyOn
  rw [inter_univ] at h1
  have h2 := tendsto_prod_nhdsWithin h1 hJ₀.contDiffOn.continuousOn hx0
  rw [isOpen_punctured.nhdsWithin_eq hx0] at h2
  have h3 : IsSmoothLimit univ (fun n => cotangentLift (C n).map) id :=
    ⟨isOpen_univ, fun n => (contDiff_cotangentLift _).contDiffOn, contDiff_id.contDiffOn,
      tendstoSmoothlyOn_cotangentLift h.tendsto_map⟩
  have h4 := h3.fderiv.inverse (fun n x _ => isInvertible_fderiv_cotangentLift (C n).map x)
    fun x _ => ⟨.refl ℝ Phase, fderiv_id.symm⟩
  have h5 := h4.tendsto.tendstoLocallyUniformlyOn
  rw [inter_univ] at h5
  have h6 := tendsto_prod_nhdsWithin h5 h4.contDiffOn_lim.continuousOn (mem_univ x.1)
  rw [nhdsWithin_univ, fderiv_id, ContinuousLinearMap.inverse_id] at h6
  have h7 : Tendsto (fun y : ℕ × Phase × ℝ => (y.1, y.2.1))
      (atTop ×ˢ 𝓝[(closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1) ×ˢ Icc (0 : ℝ) 1] x)
        (atTop ×ˢ 𝓝 x.1) :=
    tendsto_fst.prodMk (((continuous_fst.tendsto x).mono_left nhdsWithin_le_nhds).comp tendsto_snd)
  have h8 : Tendsto (fun y : ℕ × Phase × ℝ => y.2.2)
      (atTop ×ˢ 𝓝[(closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1) ×ˢ Icc (0 : ℝ) 1] x)
        (𝓝 x.2) :=
    ((continuous_snd.tendsto x).mono_left nhdsWithin_le_nhds).comp tendsto_snd
  have h9 : Continuous fun q : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) × ℝ =>
      joinedFrame q.1 q.2.1 q.2.2 := by
    unfold joinedFrame
    fun_prop
  refine ((h9.tendsto (J₀ x.1, .id ℝ Phase, x.2)).comp ((h2.comp h7).prodMk_nhds
    ((h6.comp h7).prodMk_nhds h8))).eventually (ContinuousLinearEquiv.isOpen.mem_nhds ?_)
  change joinedFrame (J₀ x.1) _ x.2 ∈ _
  rw [joinedFrame_id]
  exact isInvertible_complexFrame fun v hv => hJ₀.liouvillePairing_pos hx0 hv

/-- Joined frames that are carried to each other. -/
private theorem joinedFrame_comp {A A' D D' S : Phase →L[ℝ] Phase} {t : ℝ}
    (hA : A.comp S = S.comp A') (hD : D.comp S = S.comp D')
    (hS : ∀ v : Space, S (v, 0) = (v, 0)) : joinedFrame A D t = S.comp (joinedFrame A' D' t) := by
  have h (B : Vec →L[ℝ] Phase) (hB : S.comp B = B) :
      (1 - t) • B + t • D.comp B = S.comp ((1 - t) • B + t • D'.comp B) := by
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul,
      hB, ← ContinuousLinearMap.comp_assoc, ← hD, ContinuousLinearMap.comp_assoc, hB]
  rw [joinedFrame, joinedFrame, h horizontalRe (ContinuousLinearMap.ext fun v => hS _),
    h horizontalIm (ContinuousLinearMap.ext fun v => hS _), ← ContinuousLinearMap.comp_assoc, hA,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_add]

/-- The frame of the target of a cobordism, read at the scale `r`. -/
private theorem bijective_target_frame {K K' : SpaceKnot} {p p' : Space}
    {J J' : Phase → Phase →L[ℝ] Phase} (C : Cobordism K p J K' p' J') {r : ℝ} (hr : r ≠ 0)
    {x : Phase} (h : (joinedFrame ((fibreScaling r⁻¹).comp ((C.acs (scaleFibre r x)).comp
      (fibreScaling r))) (fderiv ℝ (cotangentLift C.map) x).inverse
        (C.height (scaleFibre r x))).IsInvertible) :
    Function.Bijective (C.target.frame (scaleFibre r x)) := by
  have hL := isInvertible_fderiv_cotangentLift C.map
  have h1 : C.target.frame (scaleFibre r x) = (fibreScaling r).comp (joinedFrame
      ((fibreScaling r⁻¹).comp ((C.acs (scaleFibre r x)).comp (fibreScaling r)))
        (fderiv ℝ (cotangentLift C.map) x).inverse (C.height (scaleFibre r x))) := by
    refine joinedFrame_comp (ContinuousLinearMap.ext fun v =>
      (Target.fibreScaling_inv_apply hr _).symm) (ContinuousLinearMap.ext fun v => ?_)
      fun v => Prod.ext rfl (smul_zero r)
    refine (hL _).inverse_apply_eq.2 ?_
    refine Eq.trans ?_ (fderiv_cotangentLift_scaleFibre C.map r x _).symm
    exact congrArg (scaleFibre r) ((hL x).self_apply_inverse v).symm
  have h2 : Function.Bijective (fibreScaling r) :=
    ⟨Function.LeftInverse.injective (g := fibreScaling r⁻¹) (scaleFibre_inv_scaleFibre hr),
      fun v => ⟨_, Target.fibreScaling_inv_apply hr v⟩⟩
  rw [h1, ContinuousLinearMap.coe_comp]
  exact h2.comp h.bijective

/-- **Cobordisms near the trivial one are short.** -/
theorem IsNearTrivial.eventually_isShort (h : IsNearTrivial C R J₀) (hJ₀ : IsCylindrical J₀) :
    ∀ᶠ n in atTop, (C n).IsShort ∧
      ∀ q, ‖fderiv ℝ (C n).map q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4 := by
  obtain ⟨e, he⟩ := exists_ne (0 : Space)
  have hfar (n : ℕ) (q : Space) (hq : R ≤ ‖q‖) : (C n).map q = q := (h.far n (q, e) he hq).1
  filter_upwards [h.eventually_isInvertible hJ₀,
    eventually_norm_fderiv_sub_le hfar h.tendsto_map] with n h1 h2
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, h2⟩
  · rcases le_or_gt ‖x.1‖ R with h3 | h3
    · have hr := norm_pos_iff.2 hx
      have h4 := h1 _ hr (scaleFibre ‖x.2‖⁻¹ x, (C n).height x) ⟨⟨mem_closedBall_zero_iff.2 h3,
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩, (C n).height_mem_Icc x⟩
      have h5 := bijective_target_frame (C n) hr.ne' (x := scaleFibre ‖x.2‖⁻¹ x)
      have h6 : scaleFibre ‖x.2‖ (scaleFibre ‖x.2‖⁻¹ x) = x :=
        Target.fibreScaling_inv_apply hr.ne' x
      rw [h6] at h4 h5
      exact h5 h4
    · have h4 : (C n).map =ᶠ[𝓝 x.1] id := by
        filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h3)] with q hq using
          hfar n q hq.le
      change Function.Bijective (joinedFrame ((C n).acs x)
        (fderiv ℝ (cotangentLift (C n).map) x).inverse ((C n).height x))
      rw [(cotangentLift_eventuallyEq h4).fderiv_eq, fderiv_id, ContinuousLinearMap.inverse_id,
        joinedFrame_id]
      exact (isInvertible_complexFrame ((C n).pairing_pos x hx)).bijective
  · exact (C n).injective_target_boundary (fun q => (h2 q).trans_lt (by norm_num)) hx

end Limits

end KnotContact

end
