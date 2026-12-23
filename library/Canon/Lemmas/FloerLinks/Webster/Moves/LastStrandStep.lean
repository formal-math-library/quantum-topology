/-
Strips between orders of red strands, one last strand at a time.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.StrandEnds
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings

/-!
# The step of the induction along the last strand

The corner of `p` is cut by the kinds of the last strand. If the smaller strip has no higher
self-extensions, finite projective dimension and full endomorphisms, and so has the piece of a red
last strand, then the strip from `p` to `q` has all three.

For a black last strand the piece is the smaller strip tensored with a bimodule that is projective
on both sides, and by the trace it is also the homomorphisms into the smaller strip out of such a
bimodule. So the two adjunctions turn extensions with the piece on either side into extensions of
copies of the smaller strip.

## Main results

* `FloerLinks.Webster.IsBlackEnd.isExtOrthogonal_from`,
  `FloerLinks.Webster.IsBlackEnd.isExtOrthogonal_to`: no higher extensions at a black piece.
* `FloerLinks.Webster.isExtFullStrip_of_pieces`: the step.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct CategoryTheory Limits

namespace FloerLinks.Webster

attribute [local instance] tensorRightModule homRightModule

namespace Strip

variable {A B R : Type u} [Ring A] [Ring B] [Ring R] {e : A} {f : B} {i : A →ₙ+* R}
  {he : IsIdempotentElem e} {j : B →ₙ+* R} {hf : IsIdempotentElem f}

/-- Multiplication on the left between two strips. -/
def mulLeftMap {A' : Type u} [Ring A'] {i' : A' →ₙ+* R} {e' : A'} {he' : IsIdempotentElem e'}
    (a : R) (ha : i' e' * a = a) : Strip i he j hf →ₗ[hf.Cornerᵐᵒᵖ] Strip i' he' j hf where
  toFun x := mk (a * x.val) (by rw [← mul_assoc, ha]) (by rw [mul_assoc, x.val_right])
  map_add' x y := ext (by simp [mul_add])
  map_smul' b x := ext (by simp [mul_assoc])

@[simp] theorem val_mulLeftMap {A' : Type u} [Ring A'] {i' : A' →ₙ+* R} {e' : A'}
    {he' : IsIdempotentElem e'} (a : R) (ha : i' e' * a = a) (x : Strip i he j hf) :
    (mulLeftMap (he' := he') a ha x).val = a * x.val := rfl

variable {p : R} {hp : IsIdempotentElem p}

/-- An element fixed by an idempotent under `p`, as an element of the corner of `p` on the right. -/
def rightCorner (h₂ : p * j f = j f) (w : Strip j hf (NonUnitalRingHom.id R) hp) : hp.Corner :=
  toCorner hp w.val (by rw [← w.left_val, ← mul_assoc, h₂]) w.val_right

/-- Homomorphisms out of a strip whose idempotent on the left lies under `p`. -/
def homEquiv (h₁ : j f * p = j f) (h₂ : p * j f = j f) :
    (Strip j hf (NonUnitalRingHom.id R) hp →ₗ[hp.Cornerᵐᵒᵖ] Strip i he (NonUnitalRingHom.id R) hp)
      ≃ₗ[hf.Cornerᵐᵒᵖ] Strip i he j hf :=
  let w₀ : Strip j hf (NonUnitalRingHom.id R) hp := mk (j f) (by rw [← map_mul, hf.eq]) h₁
  have key : ∀ (g : Strip j hf (NonUnitalRingHom.id R) hp →ₗ[hp.Cornerᵐᵒᵖ]
      Strip i he (NonUnitalRingHom.id R) hp) (w : Strip j hf (NonUnitalRingHom.id R) hp),
      (g w).val = (g w₀).val * w.val := fun g w => by
    conv_lhs => rw [show w = op (rightCorner h₂ w) • w₀ from ext w.left_val.symm, map_smul]
    rfl
  { toFun := fun g => mk (g w₀).val (g w₀).left_val (key g w₀).symm
    map_add' := fun _ _ => rfl
    map_smul' := fun a g => ext (by
      show (g (a.unop • w₀)).val = (g w₀).val * j (cornerVal a.unop)
      rw [key g (a.unop • w₀)]
      show _ * (j (cornerVal a.unop) * j f) = _
      rw [← map_mul, cornerVal_mul_self])
    invFun := fun y =>
      { toFun := fun w => mk (y.val * w.val) (by rw [← mul_assoc, y.left_val])
          (by rw [mul_assoc, w.val_right])
        map_add' := fun w w' => ext (by simp [mul_add])
        map_smul' := fun b w => ext (by simp [mul_assoc]) }
    left_inv := fun g => LinearMap.ext fun w => ext (key g w).symm
    right_inv := fun y => ext y.val_right }

end Strip

variable {R R' : Type u} [Ring R] [Ring R'] {p q : R} {p' q' : R'} {hp : IsIdempotentElem p}
  {hq : IsIdempotentElem q} {hp' : IsIdempotentElem p'} {hq' : IsIdempotentElem q'}
  {j : R' →ₙ+* R}

namespace IsBlackEnd

variable (h : IsBlackEnd j hp hq hp' hq')
include h

theorem mul_left_idem : j p' * p = j p' ∧ p * j p' = j p' :=
  let ⟨_, _, _, _, t⟩ := h.trace_left
  ⟨t.mul_idem, t.idem_mul⟩

theorem mul_right_idem : j q' * q = j q' ∧ q * j q' = j q' :=
  let ⟨_, _, _, _, t⟩ := h.trace_right
  ⟨t.mul_idem, t.idem_mul⟩

/-- The strip into the smaller corner on the right as a tensor product. -/
def pullEquiv : BalancedTensorProduct hp'.Corner (Strip (NonUnitalRingHom.id R) hp j hp')
      (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq') ≃ₗ[hq'.Cornerᵐᵒᵖ]
    Strip (NonUnitalRingHom.id R) hp j hq' :=
  LinearEquiv.ofBijective
    { toFun := Strip.pullHom
      map_add' := map_add _
      map_smul' := fun a z => by
        induction z using tmul_induction with
        | zero => simp
        | tmul x y => exact Strip.ext (by simp [mul_assoc])
        | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply] }
    h.pull_bijective

/-- The piece as a tensor product. -/
def pushEquiv : BalancedTensorProduct hq'.Corner
      (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq')
      (Strip j hq' (NonUnitalRingHom.id R) hq) ≃ₗ[hq.Cornerᵐᵒᵖ]
    Strip j hp' (NonUnitalRingHom.id R) hq :=
  LinearEquiv.ofBijective
    { toFun := Strip.pushHom
      map_add' := map_add _
      map_smul' := fun a z => by
        induction z using tmul_induction with
        | zero => simp
        | tmul x y => exact Strip.ext (by simp [mul_assoc])
        | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply] }
    h.push_bijective

omit h

variable {ε : R →+ R'} {m : ℕ} {b b' : Fin m → R}

/-- A coefficient in the strip into the smaller corner, as an element of the smaller strip. -/
def coeff (h : IsBlackEnd j hp hq hp' hq') (t : IsCornerTrace j p p' ε b b') (s : Fin m) :
    Strip (NonUnitalRingHom.id R) hp j hq' →ₗ[hq'.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' :=
  let f := lift (AddMonoidHom.mk' (fun v => AddMonoidHom.mk'
      (fun x : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' =>
        t.leftCoeff hp hp' v s • x) (smul_add _))
    fun v v' => AddMonoidHom.ext fun x => Strip.ext (by
      show ε (b' s * (v.val + v'.val)) * x.val =
        ε (b' s * v.val) * x.val + ε (b' s * v'.val) * x.val
      rw [mul_add, map_add, add_mul]))
    fun v a x => Strip.ext (by
      show ε (b' s * (v.val * j (cornerVal a))) * x.val =
        ε (b' s * v.val) * (cornerVal a * x.val)
      rw [← mul_assoc (b' s), t.map_mul_right _ (mul_cornerVal _) (cornerVal_mul_self _),
        mul_assoc])
  { toFun := f
    map_add' := map_add f
    map_smul' := fun a z => by
      induction z using tmul_induction with
      | zero => simp
      | tmul x y => exact smul_comm (t.leftCoeff hp hp' x s) a y
      | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply]
      : BalancedTensorProduct hp'.Corner (Strip (NonUnitalRingHom.id R) hp j hp')
        (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq') →ₗ[hq'.Cornerᵐᵒᵖ]
        Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' } ∘ₗ
    h.pullEquiv.symm.toLinearMap

/-- A basis element times an element of the smaller strip. -/
def expand (h : IsBlackEnd j hp hq hp' hq') (t : IsCornerTrace j p p' ε b b') (s : Fin m) :
    Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' →ₗ[hq'.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) hp j hq' where
  toFun x := h.pullEquiv (tmulHom hp'.Corner _ _ (t.leftElem hp hp' s) x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    rw [RingHom.id_apply, ← map_smul]
    rfl

theorem coeff_mul (h : IsBlackEnd j hp hq hp' hq') (t : IsCornerTrace j p p' ε b b') (s : Fin m)
    (v : Strip (NonUnitalRingHom.id R) hp j hp')
    (x : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq') :
    h.coeff t s (h.pullEquiv (tmulHom hp'.Corner _ _ v x)) = t.leftCoeff hp hp' v s • x := by
  simp only [coeff, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem sum_expand_coeff (h : IsBlackEnd j hp hq hp' hq') (t : IsCornerTrace j p p' ε b b')
    (y : Strip (NonUnitalRingHom.id R) hp j hq') : ∑ s, h.expand t s (h.coeff t s y) = y := by
  obtain ⟨z, rfl⟩ := h.pullEquiv.surjective y
  induction z using tmul_induction with
  | zero => simp
  | tmul v x =>
    simp only [coeff_mul]
    show ∑ s, h.pullEquiv (tmulHom hp'.Corner _ _ (t.leftElem hp hp' s)
      (t.leftCoeff hp hp' v s • x)) = _
    simp only [← tmulHom_balanced, ← map_sum]
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum, t.sum_leftElem hp hp' v]
  | add z z' hz hz' => simp only [map_add, Finset.sum_add_distrib, hz, hz']

include h

/-- No higher extensions of the smaller strip by the strip into the smaller corner. -/
theorem isExtOrthogonal_pull (h' : IsExtFullStrip hp' hq') :
    IsExtOrthogonal
      (ModuleCat.of hq'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq'))
      (ModuleCat.of hq'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp j hq')) ∧
    IsExtOrthogonal (ModuleCat.of hq'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp j hq'))
      (ModuleCat.of hq'.Cornerᵐᵒᵖ
        (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq')) := by
  obtain ⟨ε, m, b, b', t⟩ := h.trace_left
  have hs : ∑ s, ModuleCat.ofHom (h.coeff t s) ≫ ModuleCat.ofHom (h.expand t s) =
      𝟙 (ModuleCat.of hq'.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp j hq')) :=
    ModuleCat.hom_ext (LinearMap.ext fun y => by
      simpa using h.sum_expand_coeff t y)
  exact ⟨IsExtOrthogonal.of_sum_right (fun _ => h'.ext) _ _ hs,
    IsExtOrthogonal.of_sum_left (fun _ => h'.ext) _ _ hs⟩

/-- No higher extensions of the piece by the strip. -/
theorem isExtOrthogonal_from (h' : IsExtFullStrip hp' hq') :
    IsExtOrthogonal (ModuleCat.of hq.Cornerᵐᵒᵖ (Strip j hp' (NonUnitalRingHom.id R) hq))
      (ModuleCat.of hq.Cornerᵐᵒᵖ
        (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq)) := by
  obtain ⟨ε, m, b, b', t⟩ := h.trace_right
  have := t.projective_left hq hq'
  have := Strip.projective_of_le_left (he := hq') (hp := hq) h.mul_right_idem.1 h.mul_right_idem.2
  refine IsExtOrthogonal.of_retract ((isExtOrthogonal_tensor_iff
    (M := ModuleCat.of hq'.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq'))
    isTorAcyclic_of_projective_right _).2 ?_)
    (Retract.ofIso h.pushEquiv.toModuleIso.symm) (Retract.refl _)
  exact (h.isExtOrthogonal_pull h').1.of_retract (Retract.refl _)
    (Retract.ofIso (Strip.homEquiv h.mul_right_idem.1 h.mul_right_idem.2).toModuleIso)

/-- No higher extensions of the strip by the piece. -/
theorem isExtOrthogonal_to (h' : IsExtFullStrip hp' hq') :
    IsExtOrthogonal
      (ModuleCat.of hq.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq))
      (ModuleCat.of hq.Cornerᵐᵒᵖ (Strip j hp' (NonUnitalRingHom.id R) hq)) := by
  obtain ⟨ε, m, b, b', t⟩ := h.trace_right
  have := t.projective_right hq hq'
  have := Strip.projective_of_le_right (hg := hq') (hp := hq) h.mul_right_idem.1 h.mul_right_idem.2
  let e := LinearEquiv.ofBijective
    (Strip.mulLinearRight (i := NonUnitalRingHom.id R) (he := hp) (j := NonUnitalRingHom.id R)
      (hf := hq) (l := j) (hg := hq'))
    (Strip.mulHom_bijective_of_le_right h.mul_right_idem.1 h.mul_right_idem.2)
  refine IsExtOrthogonal.of_retract ((isExtOrthogonal_tensor_iff
    (A := hq.Corner) (W := Strip (NonUnitalRingHom.id R) hq j hq')
    (M := ModuleCat.of hq.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq))
    isTorAcyclic_of_projective_right
    (ModuleCat.of hq'.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq'))).1 ?_)
    (Retract.refl _) (Retract.ofIso
      (h.pushEquiv.symm ≪≫ₗ t.tensorHomIso hq hq' _).toModuleIso)
  exact (h.isExtOrthogonal_pull h').2.of_retract (Retract.ofIso e.toModuleIso) (Retract.refl _)

/-- The piece has finite projective dimension. -/
theorem exists_hasProjectiveDimensionLT (h' : IsExtFullStrip hp' hq') :
    ∃ d, HasProjectiveDimensionLT
      (ModuleCat.of hq.Cornerᵐᵒᵖ (Strip j hp' (NonUnitalRingHom.id R) hq)) d := by
  obtain ⟨ε, m, b, b', t⟩ := h.trace_right
  obtain ⟨d, hd⟩ := h'.dimension
  have := t.projective_left hq hq'
  have := Strip.projective_of_le_left (he := hq') (hp := hq) h.mul_right_idem.1 h.mul_right_idem.2
  let F := tensorFunctor hq'.Corner hq.Corner (Strip j hq' (NonUnitalRingHom.id R) hq)
  have : PreservesFiniteLimits F := preservesFiniteLimits_tensorFunctor
  have : F.PreservesProjectiveObjects := preservesProjectiveObjects_tensorFunctor
  have := hasProjectiveDimensionLT_map F (fun P hP => F.projective_obj P) d _
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of hq'.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq')) d (d + 1) (by omega))
  have : HasProjectiveDimensionLT (ModuleCat.of hq.Cornerᵐᵒᵖ (BalancedTensorProduct hq'.Corner
      (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq')
      (Strip j hq' (NonUnitalRingHom.id R) hq))) (d + 1) := this
  exact ⟨d + 1, (Retract.ofIso h.pushEquiv.toModuleIso.symm).hasProjectiveDimensionLT (d + 1)⟩

/-- An element under the piece on the right that kills the smaller strip is zero. -/
theorem eq_zero_of_mul_piece (h' : IsExtFullStrip hp' hq') {v : R} (h₁ : p * v = v)
    (h₂ : v * j p' = v)
    (hv : ∀ x : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq',
      v * j x.val = 0) : v = 0 := by
  obtain ⟨ε, m, b, b', t⟩ := h.trace_left
  have hc : ∀ s, t.leftCoeff hp hp' (Strip.mk v h₁ h₂) s = 0 := fun s => h'.full.1
    (LinearMap.ext fun x => by
      refine Eq.trans ?_ (zero_smul hp'.Corner x).symm
      show t.leftCoeff hp hp' (Strip.mk v h₁ h₂) s • x = 0
      rw [← h.coeff_mul t,
        show h.pullEquiv (tmulHom hp'.Corner _ _ (Strip.mk v h₁ h₂) x) = 0 from Strip.ext (hv x),
        map_zero])
  have := congrArg Strip.val (t.sum_leftElem hp hp' (Strip.mk v h₁ h₂))
  simpa [hc] using this.symm

/-- A map out of the piece is a multiplication. -/
theorem exists_of_piece (h' : IsExtFullStrip hp' hq')
    (g : Strip j hp' (NonUnitalRingHom.id R) hq →ₗ[hq.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq) :
    ∃ v, p * v = v ∧ v * j p' = v ∧ ∀ z, (g z).val = v * z.val := by
  obtain ⟨ε, m, b, b', t⟩ := h.trace_left
  have key : ∀ (z : Strip j hp' (NonUnitalRingHom.id R) hq)
      (w : Strip j hq' (NonUnitalRingHom.id R) hq),
      (g (op (Strip.rightCorner h.mul_right_idem.2 w) • z)).val = (g z).val * w.val :=
    fun z w => by rw [map_smul]; rfl
  have hx : ∀ x : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq',
      j x.val * q = j x.val := fun x => by
    rw [← x.val_right]
    show j (x.val * q') * q = j (x.val * q')
    rw [map_mul, mul_assoc, h.mul_right_idem.1]
  have hr : ∀ x : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq',
      j p' * j x.val = j x.val := fun x => by
    rw [← map_mul]; exact congrArg j x.left_val
  let lift₁ := fun x : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' =>
    (Strip.mk (j x.val) (hr x) (hx x) : Strip j hp' (NonUnitalRingHom.id R) hq)
  have hjq : ∀ x, (g (lift₁ x)).val * j q' = (g (lift₁ x)).val := fun x => by
    refine ((key (lift₁ x) (Strip.mk (j q') (by rw [← map_mul, hq'.eq]) h.mul_right_idem.1)).symm :
      (g (lift₁ x)).val * j q' = _).trans ?_
    exact congrArg (fun y => (g y).val) (Strip.ext (by
      show j x.val * j q' = j x.val
      rw [← map_mul]; exact congrArg j x.val_right))
  let g₁ : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq' →ₗ[hq'.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) hp j hq' :=
    { toFun := fun x => Strip.mk (g (lift₁ x)).val (g (lift₁ x)).left_val (hjq x)
      map_add' := fun x y => Strip.ext (by
        show (g (lift₁ (x + y))).val = (g (lift₁ x)).val + (g (lift₁ y)).val
        rw [show lift₁ (x + y) = lift₁ x + lift₁ y from Strip.ext (map_add j _ _), map_add]
        rfl)
      map_smul' := fun a x => Strip.ext (by
        show (g (lift₁ (a • x))).val = (g (lift₁ x)).val * j (cornerVal a.unop)
        refine Eq.trans ?_ (key (lift₁ x) (Strip.mk (j (cornerVal a.unop))
          (by rw [← map_mul, mul_cornerVal])
          (by show _ * q = _; rw [← cornerVal_mul_self a.unop, map_mul, mul_assoc,
            h.mul_right_idem.1])))
        exact congrArg (fun y => (g y).val) (Strip.ext (map_mul j _ _))) }
  choose α hα using fun s => h'.full.2 (h.coeff t s ∘ₗ g₁)
  let v := ∑ s, op (α s) • t.leftElem hp hp' s
  refine ⟨v.val, v.left_val, v.val_right, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := h.pushEquiv.surjective z
  induction z using tmul_induction with
  | zero => simp
  | add z z' hz hz' => simp [map_add, mul_add, hz, hz']
  | tmul x w =>
    have hw : h.pushEquiv (tmulHom hq'.Corner _ _ x w) =
        op (Strip.rightCorner h.mul_right_idem.2 w) • lift₁ x := Strip.ext rfl
    rw [hw, key]
    show (g₁ x).val * w.val = v.val * (j x.val * w.val)
    rw [← h.sum_expand_coeff t (g₁ x), Strip.val_sum, Strip.val_sum]
    simp only [Finset.sum_mul, ← mul_assoc]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show h.coeff t s (g₁ x) = α s • x from (LinearMap.congr_fun (hα s) x).symm]
    show b s * j (cornerVal (α s) * x.val) * w.val = b s * j (cornerVal (α s)) * j x.val * w.val
    simp only [map_mul, mul_assoc]

/-- An element of the piece killed by the strip out of the corner on the right is zero. -/
theorem eq_zero_of_mul_out {y : Strip j hp' (NonUnitalRingHom.id R) hq}
    (hy : ∀ v : Strip (NonUnitalRingHom.id R) hq j hq', y.val * v.val = 0) : y = 0 := by
  obtain ⟨ε, m, b, b', t⟩ := h.trace_right
  obtain ⟨z, rfl⟩ := h.pushEquiv.surjective y
  suffices t.tensorHomIso hq hq' _ z = 0 by
    rw [(t.tensorHomIso hq hq' _).map_eq_zero_iff.1 this, map_zero]
  refine LinearMap.ext fun v => ?_
  let v₀ : Strip (NonUnitalRingHom.id R) hq j hq' :=
    Strip.mk (j q') h.mul_right_idem.2 (by rw [← map_mul, hq'.eq])
  let β : hq.Corner := toCorner hq v.val v.left_val (by
    rw [← v.val_right, mul_assoc, h.mul_right_idem.1])
  have hβ : op β • z = 0 := h.pushEquiv.injective (by
    rw [map_smul, map_zero]
    exact Strip.ext (hy v))
  calc t.tensorHomIso hq hq' _ z v = t.tensorHomIso hq hq' _ z (β • v₀) :=
        congrArg _ (Strip.ext v.val_right.symm)
    _ = (op β • t.tensorHomIso hq hq' _ z) v₀ := rfl
    _ = 0 := by rw [← map_smul, hβ, map_zero]; rfl

/-- An element under the piece on the left that kills the strip is zero. -/
theorem eq_zero_of_mul_strip (h' : IsExtFullStrip hp' hq') {y : R} (h₁ : j p' * y = y)
    (h₂ : y * p = y)
    (hy : ∀ z : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq,
      y * z.val = 0) : y = 0 := by
  obtain ⟨ε, m, b, b', t⟩ := h.trace_left
  rw [← t.sum_right y h₁ h₂]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [h.eq_zero_of_mul_piece h' (v := y * b s)
    (by rw [← h₁, ← mul_assoc, ← mul_assoc, t.idem_mul])
    (by rw [mul_assoc, (t.left_mem s).2]) fun x => ?_]
  · simp
  · rw [mul_assoc]
    exact hy (Strip.mk (b s * j x.val) (by
      show p * (b s * j x.val) = _
      rw [← mul_assoc, (t.left_mem s).1]) (by
      show b s * j x.val * q = _
      rw [← x.val_right]
      show b s * j (x.val * q') * q = b s * j (x.val * q')
      rw [map_mul, mul_assoc (b s), mul_assoc (j x.val), h.mul_right_idem.1]))

/-- A map into the piece is a multiplication. -/
theorem exists_of_strip (h' : IsExtFullStrip hp' hq')
    (f : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq →ₗ[hq.Cornerᵐᵒᵖ]
      Strip j hp' (NonUnitalRingHom.id R) hq) :
    ∃ a, j p' * a = a ∧ a * p = a ∧ ∀ z, (f z).val = a * z.val := by
  obtain ⟨ε, m, b, b', t⟩ := h.trace_left
  obtain ⟨hl, hl'⟩ := h.mul_left_idem
  have hjp : j p' * j p' = j p' := by rw [← map_mul, hp'.eq]
  let inc : Strip j hp' (NonUnitalRingHom.id R) hq →ₗ[hq.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq :=
    Strip.mulLeftMap (j p') hl'
  let back : Strip (NonUnitalRingHom.id R) hp j hp' →
      (Strip j hp' (NonUnitalRingHom.id R) hq →ₗ[hq.Cornerᵐᵒᵖ]
        Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq) := fun w =>
    inc ∘ₗ f ∘ₗ Strip.mulLeftMap w.val w.left_val
  choose κ hκ₁ hκ₂ hκ using fun w => h.exists_of_piece h' (back w)
  have hjx : ∀ x : Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq',
      j p' * j x.val = j x.val ∧ j x.val * q = j x.val := fun x => by
    refine ⟨by rw [← map_mul]; exact congrArg j x.left_val, ?_⟩
    rw [← x.val_right]
    show j (x.val * q') * q = j (x.val * q')
    rw [map_mul, mul_assoc, h.mul_right_idem.1]
  have hval : ∀ w (z : Strip j hp' (NonUnitalRingHom.id R) hq),
      (f (Strip.mulLeftMap w.val w.left_val z)).val = κ w * z.val := fun w z =>
    ((f _).left_val.symm.trans (hκ w z))
  have huniq : ∀ (w) (v : R), p * v = v → v * j p' = v → (∀ z : Strip j hp'
      (NonUnitalRingHom.id R) hq, (f (Strip.mulLeftMap w.val w.left_val z)).val = v * z.val) →
      κ w = v := fun w v h₁ h₂ hv => sub_eq_zero.1 (h.eq_zero_of_mul_piece h'
    (by rw [mul_sub, hκ₁, h₁]) (by rw [sub_mul, hκ₂, h₂]) fun x => by
      rw [sub_mul, sub_eq_zero]
      exact (hval w (Strip.mk (j x.val) (hjx x).1 (hjx x).2)).symm.trans (hv _))
  have hκl : ∀ w, j p' * κ w = κ w := fun w => (huniq w _
    (by rw [← mul_assoc, hl']) (by rw [mul_assoc, hκ₂]) fun z => by
      rw [mul_assoc, ← hval]; exact (f _).left_val.symm).symm
  have hadd : ∀ w w', κ (w + w') = κ w + κ w' := fun w w' => huniq _ _
    (by rw [mul_add, hκ₁, hκ₁]) (by rw [add_mul, hκ₂, hκ₂]) fun z => by
      rw [add_mul, ← hval, ← hval, ← Strip.val_add, ← map_add]
      exact congrArg (fun y => (f y).val) (Strip.ext (add_mul w.val w'.val z.val))
  have hmul : ∀ w w' (u : R), j p' * u = u → u * j p' = u → w'.val = w.val * u →
      κ w' = κ w * u := fun w w' u hu₁ hu₂ e => huniq _ _
    (by rw [← mul_assoc, hκ₁]) (by rw [mul_assoc, hu₂]) fun z => by
      rw [mul_assoc, ← show (Strip.mulLeftMap (he' := hp') u hu₁ z).val = u * z.val from rfl,
        ← hval w]
      exact congrArg (fun y => (f y).val) (Strip.ext (by
        show w'.val * z.val = w.val * (u * z.val)
        rw [e, mul_assoc]))
  let K : Strip (NonUnitalRingHom.id R) hp j hp' →+ R := AddMonoidHom.mk' κ hadd
  let a := ∑ s, j (ε (κ (t.leftElem hp hp' s))) * b' s
  have hcorner : ∀ s, p' * ε (κ (t.leftElem hp hp' s)) = ε (κ (t.leftElem hp hp' s)) := fun s =>
    (t.map_mem_corner hp' (hκl _) (hκ₂ _)).1
  have ha₁ : j p' * a = a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, ← map_mul, hcorner]
  have ha₂ : a * p = a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [mul_assoc, (t.right_mem s).2]
  refine ⟨a, ha₁, ha₂, fun z => ?_⟩
  have hw : ∀ w, κ w = a * w.val := fun w => by
    have hbw : ∀ s, j p' * (b' s * w.val) = b' s * w.val ∧ b' s * w.val * p = b' s * w.val :=
      fun s => ⟨by rw [← mul_assoc, (t.right_mem s).1], by
        rw [mul_assoc, ← w.val_right, mul_assoc, hl]⟩
    have hr : ∀ r, ε (κ w * b r) =
        ∑ s, ε (κ (t.leftElem hp hp' s)) * ε (b' s * w.val * b r) := fun r => by
      let u := j p' * b r
      have hu₁ : j p' * u = u := by rw [← mul_assoc, hjp]
      have hu₂ : u * j p' = u := by rw [mul_assoc, (t.left_mem r).2]
      let wu : Strip (NonUnitalRingHom.id R) hp j hp' :=
        Strip.mk (w.val * u) (by rw [← mul_assoc, w.left_val]) (by rw [mul_assoc, hu₂])
      have hwu : w.val * u = w.val * b r := by rw [← mul_assoc, w.val_right]
      calc ε (κ w * b r) = ε (K wu) := by
            show _ = ε (κ wu)
            rw [hmul w wu u hu₁ hu₂ rfl, ← mul_assoc, hκ₂]
        _ = ε (∑ s, K (op (t.leftCoeff hp hp' wu s) • t.leftElem hp hp' s)) := by
            rw [← map_sum, t.sum_leftElem]
        _ = _ := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            show ε (κ _) = _
            have hc := t.map_mem_corner hp' (y := b' s * wu.val)
              (by rw [← mul_assoc, (t.right_mem s).1]) (by rw [mul_assoc, wu.val_right])
            rw [hmul (t.leftElem hp hp' s) _ (j (ε (b' s * wu.val)))
              (by rw [← map_mul, hc.1]) (by rw [← map_mul, hc.2]) rfl,
              t.map_mul_right _ hc.1 hc.2]
            show _ * ε (b' s * (w.val * u)) = _
            rw [hwu, mul_assoc (b' s)]
    calc κ w = ∑ r, j (ε (κ w * b r)) * b' r :=
          (t.sum_right _ (hκl w) (by rw [← hκ₂ w, mul_assoc, hl])).symm
      _ = ∑ s, j (ε (κ (t.leftElem hp hp' s))) * ∑ r, j (ε (b' s * w.val * b r)) * b' r := by
          simp only [hr, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = a * w.val := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by
            rw [t.sum_right _ (hbw s).1 (hbw s).2, mul_assoc]
  suffices hzero : ∀ z' : Strip (NonUnitalRingHom.id R) hp j hq',
      ∀ y : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq, y.val = z'.val →
        (f y).val = a * y.val by
    refine sub_eq_zero.1 (congrArg Strip.val (h.eq_zero_of_mul_out
      (y := f z - Strip.mulLeftMap a ha₁ z) fun v => ?_))
    have hv : v.val * q = v.val := by rw [← v.val_right, mul_assoc, h.mul_right_idem.1]
    let β : hq.Corner := toCorner hq v.val v.left_val hv
    have := hzero (Strip.mk (z.val * v.val) (by rw [← mul_assoc, z.left_val])
      (by rw [mul_assoc, v.val_right])) (op β • z) rfl
    rw [map_smul] at this
    show ((f z).val - a * z.val) * v.val = 0
    rw [sub_mul, sub_eq_zero]
    exact this.trans (mul_assoc a z.val v.val).symm
  intro z' y hy
  obtain ⟨τ, rfl⟩ := h.pullEquiv.surjective z'
  induction τ using tmul_induction generalizing y with
  | zero =>
    rw [map_zero] at hy
    rw [show y = 0 from Strip.ext hy, map_zero]
    simp
  | tmul w x =>
    let x₁ : Strip j hp' (NonUnitalRingHom.id R) hq := Strip.mk (j x.val) (hjx x).1 (hjx x).2
    have : y = Strip.mulLeftMap w.val w.left_val x₁ := Strip.ext hy
    rw [this, hval, hw, mul_assoc]
    rfl
  | add τ τ' hτ hτ' =>
    have lift₂ : ∀ σ, ∃ y : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq,
        y.val = (h.pullEquiv σ).val := fun σ =>
      ⟨Strip.mk _ (h.pullEquiv σ).left_val (by
        show _ * q = _
        rw [← (h.pullEquiv σ).val_right, mul_assoc, h.mul_right_idem.1]), rfl⟩
    obtain ⟨y₁, h₁⟩ := lift₂ τ
    obtain ⟨y₂, h₂⟩ := lift₂ τ'
    rw [map_add, Strip.val_add, ← h₁, ← h₂] at hy
    rw [show y = y₁ + y₂ from Strip.ext hy, map_add, Strip.val_add, Strip.val_add, mul_add,
      hτ y₁ h₁, hτ' y₂ h₂]

end IsBlackEnd

/-- **The step along the last strand.** -/
theorem isExtFullStrip_of_pieces {ι : Type*} [Fintype ι] {R' : ι → Type u} [∀ c, Ring (R' c)]
    {p' q' : ∀ c, R' c} {hp' : ∀ c, IsIdempotentElem (p' c)} {hq' : ∀ c, IsIdempotentElem (q' c)}
    {j : ∀ c, R' c →ₙ+* R} {pb : R} {hpb : IsIdempotentElem pb}
    (hsum : ∑ c, j c (p' c) + pb = p) (hb₁ : p * pb = pb) (hb₂ : pb * p = pb)
    (h : ∀ c, IsBlackEnd (j c) hp hq (hp' c) (hq' c))
    (h' : ∀ c, IsExtFullStrip (hp' c) (hq' c)) (hb : IsExtFullStrip hpb hq) :
    IsExtFullStrip hp hq := by
  let X := ModuleCat.of hq.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq)
  let Xb := ModuleCat.of hq.Cornerᵐᵒᵖ
    (Strip (NonUnitalRingHom.id R) hpb (NonUnitalRingHom.id R) hq)
  let Xc := fun c => ModuleCat.of hq.Cornerᵐᵒᵖ
    (Strip (j c) (hp' c) (NonUnitalRingHom.id R) hq)
  let Z : Option ι → ModuleCat.{u} hq.Cornerᵐᵒᵖ := fun o => o.elim Xb Xc
  let i : ∀ o, X ⟶ Z o
    | none => ModuleCat.ofHom (Strip.mulLeftMap pb hpb.eq)
    | some c => ModuleCat.ofHom (Strip.mulLeftMap (j c (p' c)) (by rw [← map_mul, (hp' c).eq]))
  let r : ∀ o, Z o ⟶ X
    | none => ModuleCat.ofHom (Strip.mulLeftMap pb hb₁)
    | some c => ModuleCat.ofHom (Strip.mulLeftMap (j c (p' c)) (h c).mul_left_idem.2)
  have hz : ∀ y : R, p * y = y → ∑ c, j c (p' c) * y + pb * y = y := fun y hy => by
    rw [← Finset.sum_mul, ← add_mul, hsum, hy]
  have hir : ∑ o, i o ≫ r o = 𝟙 X := ModuleCat.hom_ext (LinearMap.ext fun z => Strip.ext (by
    rw [Fintype.sum_option]
    show ((i none ≫ r none + ∑ c, i (some c) ≫ r (some c)).hom z).val = z.val
    simp only [ModuleCat.hom_add, ModuleCat.hom_sum, LinearMap.add_apply, LinearMap.sum_apply]
    refine (Strip.val_add _ _).trans ?_
    erw [Strip.val_sum]
    show pb * (pb * z.val) + ∑ c, j c (p' c) * (j c (p' c) * z.val) = z.val
    simp only [← mul_assoc, ← map_mul, hpb.eq, (hp' _).eq]
    rw [add_comm]
    exact hz z.val z.left_val))
  refine ⟨IsExtOrthogonal.of_sum_left (fun o => ?_) i r hir, ⟨fun a₁ a₂ e => ?_, fun f => ?_⟩, ?_⟩
  · cases o with
    | some c => exact (h c).isExtOrthogonal_from (h' c)
    | none =>
      refine IsExtOrthogonal.of_sum_right (fun o => ?_) i r hir
      cases o with
      | none => exact hb.ext
      | some c =>
        refine ((h c).isExtOrthogonal_to (h' c)).of_retract
          { i := r none, r := i none, retract := ?_ } (Retract.refl _)
        exact ModuleCat.hom_ext (LinearMap.ext fun z => Strip.ext (by
          show pb * (pb * z.val) = z.val
          rw [← mul_assoc, hpb.eq]
          exact z.left_val))
  · suffices ∀ a : R, p * a = a → a * p = a →
        (∀ z : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq, a * z.val = 0) →
        a = 0 from
      cornerVal_injective (sub_eq_zero.1 (this _ (by rw [mul_sub, mul_cornerVal, mul_cornerVal])
        (by rw [sub_mul, cornerVal_mul_self, cornerVal_mul_self]) fun z => by
          rw [sub_mul, sub_eq_zero]
          exact congrArg Strip.val (LinearMap.congr_fun e z)))
    intro a ha₁ ha₂ ha
    have e₁ : ∀ c, j c (p' c) * a = 0 := fun c => (h c).eq_zero_of_mul_strip (h' c)
      (by rw [← mul_assoc, ← map_mul, (hp' c).eq]) (by rw [mul_assoc, ha₂])
      fun z => by rw [mul_assoc, ha, mul_zero]
    have e₂ : ∀ c, pb * a * j c (p' c) = 0 := fun c => (h c).eq_zero_of_mul_piece (h' c)
      (by rw [← mul_assoc, ← mul_assoc, hb₁]) (by rw [mul_assoc, ← map_mul, (hp' c).eq]) fun x => by
        have hx₁ : j c (p' c) * j c x.val = j c x.val := by
          rw [← map_mul]; exact congrArg (j c) x.left_val
        let z : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq := Strip.mk (j c x.val)
          (by show p * _ = _; rw [← hx₁, ← mul_assoc, (h c).mul_left_idem.2])
          (by
            show j c x.val * q = _
            rw [← x.val_right]
            show j c (x.val * q' c) * q = j c (x.val * q' c)
            rw [map_mul, mul_assoc, (h c).mul_right_idem.1])
        rw [mul_assoc, hx₁, mul_assoc]
        exact (congrArg (pb * ·) (ha z)).trans (mul_zero pb)
    have e₃ : pb * a * pb = 0 := by
      refine congrArg cornerVal (hb.full.1 (LinearMap.ext fun z => Strip.ext ?_) :
        toCorner hpb (pb * a * pb) (by rw [← mul_assoc, ← mul_assoc, hpb.eq])
          (by rw [mul_assoc, hpb.eq]) = 0)
      let z' : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq := Strip.mk (pb * z.val)
        (by show p * _ = _; rw [← mul_assoc, hb₁]) (by rw [mul_assoc, z.val_right])
      show pb * a * pb * z.val = (0 : R) * z.val
      rw [zero_mul, mul_assoc, mul_assoc]
      exact (congrArg (pb * ·) (ha z')).trans (mul_zero pb)
    calc a = pb * a * p := by
          rw [mul_assoc, ha₂]
          conv_lhs => rw [← hz a ha₁]
          simp [e₁]
      _ = 0 := by rw [← hsum, mul_add, Finset.mul_sum, e₃]; simp [e₂]
  · choose a ha₁ ha₂ ha using fun c => (h c).exists_of_strip (h' c) ((i (some c)).hom ∘ₗ f)
    choose v hv₁ hv₂ hv using fun c => (h c).exists_of_piece (h' c)
      ((r none).hom ∘ₗ (i none).hom ∘ₗ f ∘ₗ (r (some c)).hom)
    obtain ⟨w, hw⟩ := hb.full.2 ((i none).hom ∘ₗ f ∘ₗ (r none).hom)
    let A := ∑ c, a c + pb * (∑ c, v c + cornerVal w)
    have hA₁ : p * A = A := by
      rw [mul_add, Finset.mul_sum, ← mul_assoc, hb₁]
      congr 1
      exact Finset.sum_congr rfl fun c _ => by
        rw [← ha₁ c, ← mul_assoc, (h c).mul_left_idem.2]
    have hA₂ : A * p = A := by
      have hwp : cornerVal w * p = cornerVal w := by
        rw [← cornerVal_mul_self w, mul_assoc, hb₂]
      have hvp : ∀ c, v c * p = v c := fun c => by
        rw [← hv₂ c, mul_assoc, (h c).mul_left_idem.1]
      simp only [A, add_mul, mul_assoc, Finset.sum_mul, ha₂, hvp, hwp]
    refine ⟨toCorner hp A hA₁ hA₂, LinearMap.ext fun z => Strip.ext ?_⟩
    show A * z.val = (f z).val
    rw [← hz (f z).val (f z).left_val, add_mul, Finset.sum_mul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => (ha c z).symm) ?_
    have hv' : ∀ c, pb * (pb * (f ((r (some c)).hom ((i (some c)).hom z))).val) =
        v c * (j c (p' c) * z.val) := fun c => hv c _
    have hw' : pb * (f ((r none).hom ((i none).hom z))).val = cornerVal w * (pb * z.val) :=
      (congrArg Strip.val (LinearMap.congr_fun hw ((i none).hom z))).symm
    have hzz : z = (r none).hom ((i none).hom z) +
        ∑ c, (r (some c)).hom ((i (some c)).hom z) := by
      conv_lhs => rw [← show (𝟙 X : X ⟶ X).hom z = z from rfl, ← hir]
      rw [Fintype.sum_option]
      simp only [ModuleCat.hom_add, ModuleCat.hom_sum, LinearMap.add_apply, LinearMap.sum_apply]
      rfl
    conv_rhs => rw [hzz, map_add, map_sum]
    show pb * (∑ c, v c + cornerVal w) * z.val = pb * (Strip.val (_ + _))
    rw [Strip.val_add, Strip.val_sum, mul_assoc, add_mul, Finset.sum_mul, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum, add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun c _ => ?_)
    · rw [hw', ← mul_assoc, mul_cornerVal, ← mul_assoc, cornerVal_mul_self]
    · calc pb * (v c * z.val) = pb * (v c * (j c (p' c) * z.val)) := by
            rw [← mul_assoc (v c), hv₂]
        _ = _ := by
            rw [← hv' c]
            simp only [← mul_assoc, hpb.eq]
  · choose d hd using fun c => (h c).exists_hasProjectiveDimensionLT (h' c)
    obtain ⟨d₀, hd₀⟩ := hb.dimension
    refine ⟨d₀ + ∑ c, d c, hasProjectiveDimensionLT_of_sum (fun o => ?_) i r hir⟩
    cases o with
    | none => exact hasProjectiveDimensionLT_of_ge Xb d₀ _ (by omega)
    | some c =>
      have := hd c
      exact hasProjectiveDimensionLT_of_ge (Xc c) (d c) _
        ((Finset.single_le_sum (fun c _ => Nat.zero_le (d c)) (Finset.mem_univ c)).trans
          (Nat.le_add_left _ _))

end FloerLinks.Webster

end
