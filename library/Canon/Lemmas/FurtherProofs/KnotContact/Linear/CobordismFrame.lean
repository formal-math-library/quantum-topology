/-
A global Lagrangian frame for the boundary condition of the discs of a cobordism.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Composite
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ConeTangents
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Fields

/-!
# The frame of a cobordism

The global frame of the lower data and that of the upper data, carried back by the cotangent lift,
are frames of one kind.  Joined by the height they give a global Lagrangian frame that is tangent to
the cone of the cobordism, so it is a complex frame of the almost complex structure.

## Main definitions

* `KnotContact.Cobordism.globalFrame`: the frame.

## Main results

* `KnotContact.Cobordism.isComplex_target`: the target of a short cobordism has a complex frame.
* `KnotContact.Cobordism.range_boundary`: its boundary spaces are the tangent spaces of the cone.
-/

open Set
open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

/-- Frames with smooth vectors are smooth. -/
theorem contDiffOn_shearFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {a : E → ℝ} {t z : E → Space} (ha : ContDiffOn ℝ ∞ a S) (ht : ContDiffOn ℝ ∞ t S)
    (hz : ContDiffOn ℝ ∞ z S) : ContDiffOn ℝ ∞ (fun x => shearFrame (a x) (t x) (z x)) S := by
  refine contDiffOn_clm_apply.2 fun e => ?_
  have h : ContDiffOn ℝ ∞ (fun x => ⟪t x, toSpace e⟫) S := ht.inner ℝ contDiffOn_const
  exact (h.smul ht).prodMk ((ha.smul contDiffOn_const).sub (h.smul hz))

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (V₀ : LinkField K₀ p₀) (V₁ : LinkField K₁ p₁) {x : Phase}

section Height

theorem height_eq_zero (hx : ‖x.2‖ ≤ 1) : C.height x = 0 := by
  rw [height, Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

private theorem height_pos : 0 < Real.smoothTransition (‖x.2‖ - 1) +
    Real.smoothTransition (C.ratio - ‖(cotangentLift C.map x).2‖) := by
  rcases le_or_gt ‖x.2‖ 1 with h | h
  · exact add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.pos_of_pos (sub_pos.2 (C.lift_lt x h)))
  · exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (sub_pos.2 h))
      (Real.smoothTransition.nonneg _)

theorem height_eq_one (hx : C.ratio ≤ ‖(cotangentLift C.map x).2‖) : C.height x = 1 := by
  have h := C.height_pos (x := x)
  rw [height]
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx), add_zero] at h ⊢
  exact div_self h.ne'

theorem height_mem_Icc (x : Phase) : C.height x ∈ Icc 0 1 :=
  ⟨div_nonneg (Real.smoothTransition.nonneg _) C.height_pos.le,
    (div_le_one C.height_pos).2 (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))⟩

theorem contDiffOn_height : ContDiffOn ℝ ∞ C.height {x | x.2 ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun x : Phase => Real.smoothTransition (‖x.2‖ - 1)) {x | x.2 ≠ 0} :=
    Real.smoothTransition.contDiff.comp_contDiffOn
      ((contDiff_snd.contDiffOn.norm ℝ fun x hx => hx).sub contDiffOn_const)
  exact h1.div (h1.add (Real.smoothTransition.contDiff.comp_contDiffOn (contDiffOn_const.sub
    ((contDiff_cotangentLift C.map).snd.contDiffOn.norm ℝ fun x hx =>
      cotangentLift_snd_ne_zero C.map hx)))) fun x _ => C.height_pos.ne'

end Height

/-- The factor by which the diffeomorphism stretches the knot, extended to space. -/
def stretch (q : Space) : ℝ :=
  √(‖fderiv ℝ C.map q (V₀.tangent q)‖ ^ 2 + (1 - ‖V₀.tangent q‖ ^ 2) ^ 2)

/-- The vector of the global frame of the upper data, carried back. -/
def upperVector (x : Phase) : Phase :=
  let y := cotangentLift C.map x
  (fderiv ℝ (cotangentLift C.map) x).inverse
    (V₁.direction y, -((‖y.2‖ + ⟪y.2, V₁.bend y.1⟫) • V₁.direction y))

/-- The global frame: on the cone it is tangent to it. -/
def globalFrame (x : Phase) : (Fin 3 → ℝ) →L[ℝ] Phase :=
  let h := C.height x
  let s := C.stretch V₀ x.1
  shearFrame ((1 - h) * ‖x.2‖ + h * (s ^ 2 * ‖(cotangentLift C.map x).2‖))
    ((1 - h) • V₀.direction x + (h * s) • (C.upperVector V₁ x).1)
    ((1 - h) • (‖x.2‖ + ⟪x.2, V₀.bend x.1⟫) • V₀.direction x - (h * s) • (C.upperVector V₁ x).2)

private theorem stretch_arg_pos (q : Space) :
    0 < ‖fderiv ℝ C.map q (V₀.tangent q)‖ ^ 2 + (1 - ‖V₀.tangent q‖ ^ 2) ^ 2 := by
  rcases eq_or_ne (V₀.tangent q) 0 with h | h
  · simp [h]
  · have h1 : fderiv ℝ C.map q (V₀.tangent q) ≠ 0 := fun h0 =>
      h ((isInvertible_fderiv C.map q).bijective.injective (h0.trans (map_zero _).symm))
    have := norm_pos_iff.2 h1
    positivity

theorem stretch_pos (q : Space) : 0 < C.stretch V₀ q :=
  Real.sqrt_pos.2 (C.stretch_arg_pos V₀ q)

theorem contDiff_stretch : ContDiff ℝ ∞ (C.stretch V₀) :=
  (((((contDiff_diffeomorph C.map).fderiv_right (by simp)).clm_apply
    V₀.contDiff_tangent).norm_sq ℝ).add
      ((contDiff_const.sub (V₀.contDiff_tangent.norm_sq ℝ)).pow 2)).sqrt
    fun q => (C.stretch_arg_pos V₀ q).ne'

theorem contDiffOn_upperVector : ContDiffOn ℝ ∞ (C.upperVector V₁) {x | x.2 ≠ 0} := by
  have hL := contDiff_cotangentLift C.map
  have h0 : ∀ x ∈ {x : Phase | x.2 ≠ 0}, cotangentLift C.map x ∈ {x : Phase | x.2 ≠ 0} :=
    fun x hx => cotangentLift_snd_ne_zero C.map hx
  have h1 := V₁.contDiffOn_direction.comp hL.contDiffOn h0
  have h2 : ContDiffOn ℝ ∞ (fun x : Phase => (cotangentLift C.map x).2) {x | x.2 ≠ 0} :=
    hL.snd.contDiffOn
  exact (contDiffOn_inverse (hL.fderiv_right (by simp)).contDiffOn fun x _ =>
    isInvertible_fderiv_cotangentLift C.map x).clm_apply (h1.prodMk (((h2.norm ℝ h0).add
      (h2.inner ℝ (V₁.contDiff_bend.comp hL.fst).contDiffOn)).smul h1).neg)

theorem contDiffOn_globalFrame : ContDiffOn ℝ ∞ (C.globalFrame V₀ V₁) {x | x.2 ≠ 0} := by
  have hh := C.contDiffOn_height
  have h1 : ContDiffOn ℝ ∞ (fun x => 1 - C.height x) {x | x.2 ≠ 0} := contDiffOn_const.sub hh
  have hs : ContDiffOn ℝ ∞ (fun x : Phase => C.stretch V₀ x.1) {x | x.2 ≠ 0} :=
    ((C.contDiff_stretch V₀).comp contDiff_fst).contDiffOn
  have hv := C.contDiffOn_upperVector V₁
  have hd := V₀.contDiffOn_direction
  have h2 : ContDiffOn ℝ ∞ (fun x : Phase => x.2) {x | x.2 ≠ 0} := contDiff_snd.contDiffOn
  have h3 := h2.norm ℝ fun x hx => hx
  exact contDiffOn_shearFrame ((h1.mul h3).add (hh.mul ((hs.pow 2).mul
    ((contDiff_cotangentLift C.map).snd.contDiffOn.norm ℝ fun x hx =>
      cotangentLift_snd_ne_zero C.map hx)))) ((h1.smul hd).add ((hh.mul hs).smul hv.fst))
    ((h1.smul ((h3.add (h2.inner ℝ (V₀.contDiff_bend.comp contDiff_fst).contDiffOn)).smul hd)).sub
      ((hh.mul hs).smul hv.snd))

theorem injective_globalFrame (hx : x.2 ≠ 0) : Function.Injective (C.globalFrame V₀ V₁ x) := by
  refine injective_shearFrame (ne_of_gt ?_) _ _
  have h1 := norm_pos_iff.2 hx
  have h2 := norm_pos_iff.2 (cotangentLift_snd_ne_zero C.map hx)
  have h3 := C.stretch_pos V₀ x.1
  obtain ⟨h4, h5⟩ := C.height_mem_Icc x
  rcases h4.eq_or_lt with h | h
  · simpa [← h] using hx
  · have : 0 ≤ 1 - C.height x := sub_nonneg.2 h5
    positivity

theorem liouvillePairing_globalFrame (x : Phase) (e e' : Fin 3 → ℝ) :
    liouvillePairing (C.globalFrame V₀ V₁ x e) (C.globalFrame V₀ V₁ x e') = 0 :=
  liouvillePairing_shearFrame _ _ _ _ _

/-- At the lower end the frame is that of the lower data. -/
theorem globalFrame_of_norm_le (hx : ‖x.2‖ ≤ 1) : C.globalFrame V₀ V₁ x = V₀.frame x := by
  simp [globalFrame, C.height_eq_zero hx, LinkField.frame]

/-- The real change of coordinates between the frame of the cobordism and that of the upper data. -/
def upperChange (q : Space) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp ((C.stretch V₀ q ^ 2 •
    (ContinuousLinearMap.adjoint (fderiv ℝ C.map q)).inverse).comp toSpace)

theorem toSpace_upperChange (q : Space) (e : Fin 3 → ℝ) : toSpace (C.upperChange V₀ q e) =
    C.stretch V₀ q ^ 2 • (ContinuousLinearMap.adjoint (fderiv ℝ C.map q)).inverse (toSpace e) :=
  rfl

/-- The frame of the upper data, carried back. -/
theorem inverse_frame_upperChange (x : Phase) (e : Fin 3 → ℝ) :
    (fderiv ℝ (cotangentLift C.map) x).inverse
      (V₁.frame (cotangentLift C.map x) (C.upperChange V₀ x.1 e)) =
    shearFrame (C.stretch V₀ x.1 ^ 2 * ‖(cotangentLift C.map x).2‖)
      (C.stretch V₀ x.1 • (C.upperVector V₁ x).1) (-(C.stretch V₀ x.1 • (C.upperVector V₁ x).2))
      e := by
  have hL := isInvertible_fderiv_cotangentLift C.map x
  have hA := isInvertible_adjoint_fderiv C.map x.1
  set v := C.upperVector V₁ x with hv
  set s := C.stretch V₀ x.1
  set y := cotangentLift C.map x with hy
  have h1 : fderiv ℝ (cotangentLift C.map) x v =
      (V₁.direction y, -((‖y.2‖ + ⟪y.2, V₁.bend y.1⟫) • V₁.direction y)) := hL.self_apply_inverse _
  have h2 : V₁.direction y = fderiv ℝ C.map x.1 v.1 := by
    rw [← fderiv_cotangentLift_fst, h1]
  set w := (ContinuousLinearMap.adjoint (fderiv ℝ C.map x.1)).inverse (toSpace e)
  have h3 : ContinuousLinearMap.adjoint (fderiv ℝ C.map x.1) w = toSpace e :=
    hA.self_apply_inverse _
  have h4 : ⟪V₁.direction y, w⟫ = ⟪v.1, toSpace e⟫ := by
    rw [h2, ← ContinuousLinearMap.adjoint_inner_right, h3]
  have h5 : shearFrame (s ^ 2 * ‖y.2‖) (s • v.1) (-(s • v.2)) e = (s ^ 2 * ⟪v.1, toSpace e⟫) • v +
      (s ^ 2 * ‖y.2‖) • ((0, ContinuousLinearMap.adjoint (fderiv ℝ C.map x.1) w) : Phase) := by
    rw [shearFrame_apply, h3, real_inner_smul_left]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
      module
    · simp only [Prod.snd_add, Prod.smul_snd]
      module
  rw [hL.inverse_apply_eq, h5, map_add, map_smul, map_smul, h1, fderiv_cotangentLift_adjoint,
    V₁.frame_apply, toSpace_upperChange, real_inner_smul_right]
  change ((s ^ 2 * ⟪V₁.direction y, w⟫) • V₁.direction y, ‖y.2‖ • s ^ 2 • w -
    (s ^ 2 * ⟪V₁.direction y, w⟫) • (‖y.2‖ + ⟪y.2, V₁.bend y.1⟫) • V₁.direction y) = _
  rw [h4]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd]
    module

/-- At the upper end the frame is that of the upper data, up to a real change of coordinates. -/
theorem globalFrame_of_ratio_le (hx : C.ratio ≤ ‖(cotangentLift C.map x).2‖) (e : Fin 3 → ℝ) :
    fderiv ℝ (cotangentLift C.map) x (C.globalFrame V₀ V₁ x e) =
      V₁.frame (cotangentLift C.map x) (C.upperChange V₀ x.1 e) := by
  refine ((isInvertible_fderiv_cotangentLift C.map x).inverse_apply_eq.1 ?_).symm
  rw [inverse_frame_upperChange]
  simp [globalFrame, C.height_eq_one hx]

/-- The first vectors of the two frames are parallel on the cone. -/
theorem stretch_smul_upperVector (hx : x ∈ conormalCone K₀ ∪ fibreCone p₀) :
    C.stretch V₀ x.1 • (C.upperVector V₁ x).1 = V₀.direction x := by
  rcases hx with hx | hx
  · obtain ⟨-, s, hs, h⟩ := id hx
    have hD := isInvertible_fderiv C.map x.1
    have h1 : ⟪(cotangentLift C.map x).2, deriv (K₁ 0) s⟫ = 0 := by
      rw [C.deriv_knot, hs, inner_cotangentLift_fderiv, h]
    have h2 : fderiv ℝ C.map x.1 (C.upperVector V₁ x).1 = ‖deriv (K₁ 0) s‖⁻¹ • deriv (K₁ 0) s := by
      rw [← V₁.direction_eq ((C.map_knot s).symm.trans (congrArg C.map hs)) h1,
        ← fderiv_cotangentLift_fst]
      exact congrArg Prod.fst ((isInvertible_fderiv_cotangentLift C.map x).self_apply_inverse _)
    have hn : ‖deriv (K₀ 0) s‖ ≠ 0 := norm_ne_zero_iff.2 (K₀.deriv_ne_zero 0 s)
    have hn' : ‖deriv (K₁ 0) s‖ ≠ 0 := norm_ne_zero_iff.2 (K₁.deriv_ne_zero 0 s)
    have h3 : C.stretch V₀ x.1 = ‖deriv (K₀ 0) s‖⁻¹ * ‖deriv (K₁ 0) s‖ := by
      rw [stretch, ← hs, V₀.tangent_knot, map_smul, ← C.deriv_knot, norm_smul, norm_smul, norm_inv,
        norm_norm, inv_mul_cancel₀ hn, one_pow, sub_self, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (by positivity)]
    refine hD.bijective.injective ?_
    rw [map_smul, h2, V₀.direction_eq hs h, map_smul, h3, ← hs, ← C.deriv_knot, smul_smul,
      mul_inv_cancel_right₀ hn']
  · have h1 : (cotangentLift C.map x).1 = p₁ := ((Set.ext_iff.1 C.preimage_fibreCone x).2 hx).1
    rw [V₀.direction_eq_zero hx.1]
    simp [upperVector, V₁.direction_eq_zero h1, show ((0 : Space), (0 : Space)) = 0 from rfl]

/-- **On the cone** the frame is tangent to it. -/
theorem range_globalFrame (hx : x ∈ conormalCone K₀ ∪ fibreCone p₀) :
    range (C.globalFrame V₀ V₁ x) = range (V₀.frame x) := by
  have hx2 : x.2 ≠ 0 := hx.elim (fun h => h.1) fun h => h.2
  refine range_eq_of_forall_mem (C.injective_globalFrame V₀ V₁ hx2) (V₀.injective_frame hx2)
    fun e => ?_
  obtain ⟨e', he⟩ := C.inverse_frame_mem V₀ V₁ hx (C.upperChange V₀ x.1 e)
  refine ⟨(1 - C.height x) • e + C.height x • e', ?_⟩
  rw [map_add, map_smul, map_smul, he, inverse_frame_upperChange,
    C.stretch_smul_upperVector V₀ V₁ hx, globalFrame, LinkField.frame, mul_smul,
    C.stretch_smul_upperVector V₀ V₁ hx, ← add_smul, sub_add_cancel, one_smul]
  simp only [shearFrame_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]
    module
  · simp only [Prod.snd_add, Prod.smul_snd]
    module

/-- The target with the global frame. -/
def globalTarget : FramedTarget where
  acs := C.acs
  frame := complexify C.acs (C.globalFrame V₀ V₁)
  boundary := C.globalFrame V₀ V₁

theorem isComplex_globalTarget : (C.globalTarget V₀ V₁).IsComplex :=
  .of_eq_complexify rfl C.contDiffOn (fun _ => C.isTamed) (C.contDiffOn_globalFrame V₀ V₁)
    (fun _ => C.injective_globalFrame V₀ V₁) (C.liouvillePairing_globalFrame V₀ V₁)

/-- The frame of the target comes from horizontal vectors, joined between the ends. -/
theorem target_frame_eq :
    C.target.frame = complexify C.acs (C.joined horizontalFrame horizontalFrame) := by
  refine funext fun x => ContinuousLinearMap.ext fun ζ => ?_
  rw [complexify_apply]
  rfl

/-- The target of a short cobordism has a complex frame. -/
theorem isComplex_target (hC : C.IsShort) : C.target.IsComplex where
  contDiffOn_acs := C.contDiffOn
  apply_apply := C.apply_apply
  contDiffOn_frame := C.target_frame_eq ▸ contDiffOn_complexify C.contDiffOn
    (((contDiffOn_const.sub C.contDiffOn_height).smul contDiffOn_const).add
      (C.contDiffOn_height.smul ((contDiffOn_inverse ((contDiff_cotangentLift C.map).fderiv_right
        (by simp)).contDiffOn fun x _ => isInvertible_fderiv_cotangentLift C.map x).clm_comp
          contDiffOn_const)))
  bijective := hC.1
  map_I_smul x hx ζ := C.target_frame_eq ▸ complexify_I_smul (C.apply_apply x hx) ζ

/-- The boundary spaces of a short cobordism are the tangent spaces of the cone. -/
theorem range_boundary (hC : C.IsShort) (hx : x ∈ conormalCone K₀ ∪ fibreCone p₀) :
    range (C.target.boundary x) = range (V₀.frame x) := by
  have hx2 : x.2 ≠ 0 := hx.elim (fun h => h.1) fun h => h.2
  refine range_eq_of_forall_mem (hC.2 x hx) (V₀.injective_frame hx2) fun e => ?_
  obtain ⟨V₁⟩ : Nonempty (LinkField K₁ p₁) := nonempty_linkField fun s h => V₀.knot_ne s
    (C.map.injective ((C.map_knot s).trans (h.trans C.map_point.symm)))
  obtain ⟨A, -, hA⟩ := V₀.exists_linkFrame_eq hx
  obtain ⟨B, -, hB⟩ := V₁.exists_linkFrame_eq ((Set.ext_iff.1 C.preimage_union x).2 hx)
  obtain ⟨e', he⟩ := C.inverse_frame_mem V₀ V₁ hx (B e)
  refine ⟨(1 - C.height x) • A e + C.height x • e', ?_⟩
  rw [map_add, map_smul, map_smul, he]
  change _ = (1 - C.height x) • linkFrame K₀ p₀ x e + C.height x •
    (fderiv ℝ (cotangentLift C.map) x).inverse (linkFrame K₁ p₁ (cotangentLift C.map x) e)
  rw [hA, hB]
  rfl

end Cobordism

end KnotContact

end
