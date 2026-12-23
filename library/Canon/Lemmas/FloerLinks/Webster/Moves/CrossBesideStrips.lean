/-
A crossing inside a box from strips of corners.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BesideBox
import Canon.Lemmas.FloerLinks.Webster.Moves.StrandEnds
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransport

/-!
# A crossing inside a box, from strips

Let the algebras of a box and of a row, above and below a crossing, be corners of two rings joined
by a map `j`, the placements of the box the restrictions of `j`, and the two crossings the strips
between those corners. If the product of the strip of the box with the strip from its lower end is
bijective, the crossing of the row below the box is the crossing of the box followed by strands
beside it.

## Main definitions

* `FloerLinks.Webster.StripPlacement`: the data.
* `FloerLinks.Webster.StripPlacement.crossBeside`: the crossing inside the box.

## Main results

* `FloerLinks.Webster.StripPlacement.val_κ`: its value.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct RightGradedModuleCat

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {k : Type v} [Field k] {P P' R R' S S' : Type u} [Ring P] [Algebra k P] [Ring P']
  [Algebra k P'] [Ring R] [Algebra k R] [Ring R'] [Algebra k R'] [Ring S] [Ring S']
  {𝒟 : ℤ → Submodule k P} {𝒟' : ℤ → Submodule k P'} {ℛ : ℤ → Submodule k R}
  {ℛ' : ℤ → Submodule k R'}

/-- The box and the row as corners of two rings, with the crossings as strips. -/
structure StripPlacement (ι : P →ₙₐ[k] R) (ι' : P' →ₙₐ[k] R') (B : GradedBimodule 𝒟 𝒟' ℤ)
    (Y : GradedBimodule ℛ ℛ' ℤ) (j : S' →ₙ+* S) {f f' : S'} {e g : S}
    (hf : IsIdempotentElem f) (hf' : IsIdempotentElem f') (he : IsIdempotentElem e)
    (hg : IsIdempotentElem g) where
  /-- The box above. -/
  boxTop : P ≃+* hf.Corner
  /-- The box below. -/
  boxBottom : P' ≃+* hf'.Corner
  /-- The row above. -/
  rowTop : R ≃+* he.Corner
  /-- The row below. -/
  rowBottom : R' ≃+* hg.Corner
  /-- The placement above. -/
  top_val : ∀ a, cornerVal (rowTop (ι a)) = j (cornerVal (boxTop a))
  /-- The placement below. -/
  bottom_val : ∀ a, cornerVal (rowBottom (ι' a)) = j (cornerVal (boxBottom a))
  /-- The crossing of the box. -/
  boxStrip : B.carrier ≃+
    Strip (NonUnitalRingHom.id S') hf (NonUnitalRingHom.id S') hf'
  /-- It respects the box above. -/
  boxStrip_smul : ∀ a b, (boxStrip (a • b)).val = cornerVal (boxTop a) * (boxStrip b).val
  /-- It respects the box below. -/
  boxStrip_op_smul : ∀ a b,
    (boxStrip (op a • b)).val = (boxStrip b).val * cornerVal (boxBottom a)
  /-- The crossing of the row. -/
  rowStrip : Y.carrier ≃+ Strip (NonUnitalRingHom.id S) he (NonUnitalRingHom.id S) hg
  /-- It respects the row above. -/
  rowStrip_smul : ∀ a y, (rowStrip (a • y)).val = cornerVal (rowTop a) * (rowStrip y).val
  /-- It respects the row below. -/
  rowStrip_op_smul : ∀ a y,
    (rowStrip (op a • y)).val = (rowStrip y).val * cornerVal (rowBottom a)
  /-- A homogeneous crossing of the box in place is one of the row of the same degree. -/
  mem_deg : ∀ z, ∀ b ∈ B.deg z, ∃ y ∈ Y.deg z, (rowStrip y).val = j (boxStrip b).val

namespace StripPlacement

variable {ι : P →ₙₐ[k] R} {ι' : P' →ₙₐ[k] R'} {B : GradedBimodule 𝒟 𝒟' ℤ}
  {Y : GradedBimodule ℛ ℛ' ℤ} {j : S' →ₙ+* S} {f f' : S'} {e g : S} {hf : IsIdempotentElem f}
  {hf' : IsIdempotentElem f'} {he : IsIdempotentElem e} {hg : IsIdempotentElem g}
  (D : StripPlacement ι ι' B Y j hf hf' he hg)

include D in
/-- The unit of the box above lies in the row above. -/
theorem mul_map_top : e * j f = j f := by
  have h := mul_cornerVal (D.rowTop (ι 1))
  rwa [D.top_val, map_one, cornerVal_one] at h

include D in
/-- The unit of the box below lies in the row below. -/
theorem map_bottom_mul : j f' * g = j f' := by
  have h := cornerVal_mul_self (D.rowBottom (ι' 1))
  rwa [D.bottom_val, map_one, cornerVal_one] at h

include D in
/-- The unit of the box below lies in the row below, on the other side. -/
theorem mul_map_bottom : g * j f' = j f' := by
  have h := mul_cornerVal (D.rowBottom (ι' 1))
  rwa [D.bottom_val, map_one, cornerVal_one] at h

/-- A crossing of the box, in place. -/
def kappa : B.carrier →+ Y.carrier :=
  AddMonoidHom.mk' (fun b => D.rowStrip.symm (Strip.mk (j (D.boxStrip b).val)
    (show e * _ = _ by
      conv_lhs => rw [← show f * (D.boxStrip b).val = (D.boxStrip b).val from
        (D.boxStrip b).left_val, map_mul, ← mul_assoc, D.mul_map_top, ← map_mul]
      exact congrArg j (D.boxStrip b).left_val)
    (show _ * g = _ by
      conv_lhs => rw [← show (D.boxStrip b).val * f' = (D.boxStrip b).val from
        (D.boxStrip b).val_right, map_mul, mul_assoc, D.map_bottom_mul, ← map_mul]
      exact congrArg j (D.boxStrip b).val_right)))
    fun a b => by
      rw [← map_add]
      exact congrArg _ (Strip.ext (by simp))

/-- Its value. -/
theorem val_kappa (b : B.carrier) : (D.rowStrip (D.kappa b)).val = j (D.boxStrip b).val := by
  show (D.rowStrip (D.rowStrip.symm _)).val = _
  rw [AddEquiv.apply_symm_apply, Strip.val_mk]

theorem kappa_smul (a : P) (b : B.carrier) : D.kappa (a • b) = ι a • D.kappa b :=
  D.rowStrip.injective (Strip.ext (by
    rw [D.val_kappa, D.rowStrip_smul, D.val_kappa, D.boxStrip_smul, map_mul, D.top_val]))

theorem kappa_op_smul (a : P') (b : B.carrier) : D.kappa (op a • b) = op (ι' a) • D.kappa b :=
  D.rowStrip.injective (Strip.ext (by
    rw [D.val_kappa, D.rowStrip_op_smul, D.val_kappa, D.boxStrip_op_smul, map_mul, D.bottom_val]))

/-- The strands beside the box below, as a strip from it. -/
def besideEquiv : BesideStrip ι' ≃+ Strip j hf' (NonUnitalRingHom.id S) hg where
  toFun y := Strip.mk (cornerVal (D.rowBottom y.val))
    (by
      have h := congrArg (fun r => cornerVal (D.rowBottom r)) y.one_mul_val
      simp only [map_mul, cornerVal_mul, D.bottom_val, map_one, cornerVal_one] at h
      exact h)
    (cornerVal_mul_self _)
  invFun v := BesideStrip.mk (D.rowBottom.symm (toCorner hg v.val
      (by rw [← show j f' * v.val = v.val from v.left_val, ← mul_assoc, D.mul_map_bottom])
      v.val_right)) (D.rowBottom.injective (cornerVal_injective (by
    simp only [map_mul, cornerVal_mul, D.bottom_val, map_one, cornerVal_one,
      RingEquiv.apply_symm_apply, cornerVal_toCorner]
    exact v.left_val)))
  left_inv y := BesideStrip.ext (by
    refine D.rowBottom.injective (cornerVal_injective ?_)
    simp)
  right_inv v := Strip.ext (by simp)
  map_add' y y' := Strip.ext (by simp)

/-- It respects the box below. -/
theorem besideEquiv_smul (a : P') (y : BesideStrip ι') :
    D.besideEquiv (a • y) = D.boxBottom a • D.besideEquiv y :=
  Strip.ext (by simp [besideEquiv, D.bottom_val])

/-- The crossings respect the box below. -/
theorem boxStrip_op (a : P') (b : B.carrier) :
    D.boxStrip (op a • b) = op (D.boxBottom a) • D.boxStrip b :=
  Strip.ext (by rw [D.boxStrip_op_smul]; rfl)

/-- The product below the box, read in the strips. -/
theorem val_rowStrip_boxTensor (t : BalancedTensorProduct P' B.carrier (BesideStrip ι')) :
    (D.rowStrip (boxTensor D.kappa D.kappa_op_smul t)).val =
      (Strip.pushHom (tensorTransport D.boxBottom D.boxStrip D.boxStrip_op D.besideEquiv
        D.besideEquiv_smul t)).val := by
  induction t using tmul_induction with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul b y =>
    rw [boxTensor_tmul, D.rowStrip_op_smul, D.val_kappa, tensorTransport_tmul,
      Strip.val_pushHom_tmul]
    rfl

variable (hpush : Function.Bijective (Strip.pushHom : BalancedTensorProduct hf'.Corner
  (Strip (NonUnitalRingHom.id S') hf (NonUnitalRingHom.id S') hf')
  (Strip j hf' (NonUnitalRingHom.id S) hg) →+ Strip j hf (NonUnitalRingHom.id S) hg))

include hpush in
/-- **The crossing inside the box.** -/
def crossBeside : CrossBeside ι ι' B Y where
  κ := D.kappa
  κ_smul := D.kappa_smul
  κ_op_smul := D.kappa_op_smul
  κ_mem z b hb := by
    obtain ⟨y, hy, hv⟩ := D.mem_deg z b hb
    have : D.kappa b = y :=
      D.rowStrip.injective (Strip.ext ((D.val_kappa b).trans hv.symm))
    rw [this]
    exact hy
  injective := (injective_iff_map_eq_zero _).2 fun t ht => by
    have h : Strip.pushHom (tensorTransport D.boxBottom D.boxStrip D.boxStrip_op D.besideEquiv
        D.besideEquiv_smul t) = 0 := Strip.ext (by
      rw [← D.val_rowStrip_boxTensor, ht, map_zero, Strip.val_zero, Strip.val_zero])
    exact (injective_iff_map_eq_zero _).1 (tensorTransport_injective _ _ _ _ _) t
      ((injective_iff_map_eq_zero _).1 hpush.1 _ h)
  exists_eq y hy := by
    have hl : j f * (D.rowStrip y).val = (D.rowStrip y).val := by
      have h := D.rowStrip_smul (ι 1) y
      rw [hy, D.top_val, map_one, cornerVal_one] at h
      exact h.symm
    obtain ⟨s, hs⟩ := hpush.2 (Strip.mk (D.rowStrip y).val hl (D.rowStrip y).val_right)
    obtain ⟨t, rfl⟩ : ∃ t, tensorTransport D.boxBottom D.boxStrip D.boxStrip_op D.besideEquiv
        D.besideEquiv_smul t = s := by
      clear hs
      induction s using tmul_induction with
      | zero => exact ⟨0, map_zero _⟩
      | tmul x v => exact ⟨tmulHom P' _ _ (D.boxStrip.symm x) (D.besideEquiv.symm v), by simp⟩
      | add s s' hs hs' =>
        obtain ⟨a, rfl⟩ := hs
        obtain ⟨b, rfl⟩ := hs'
        exact ⟨a + b, map_add _ _ _⟩
    refine ⟨t, D.rowStrip.injective (Strip.ext ?_)⟩
    rw [D.val_rowStrip_boxTensor, hs, Strip.val_mk]

/-- **The value of the crossing in place.** -/
theorem val_κ (b : B.carrier) :
    (D.rowStrip ((D.crossBeside hpush).κ b)).val = j (D.boxStrip b).val :=
  D.val_kappa b

end StripPlacement

end FloerLinks.Webster

end
