/-
Strips turned upside down.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.StrandEnds
import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingBimodule
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Strips under an anti-automorphism

An anti-automorphism that fixes two idempotents exchanges the strips between them, and with them
the right modules and the left ones. So a strip is tilting on both sides as soon as it and the
reversed strip are tilting on the right.

## Main results

* `FloerLinks.Webster.isTiltingBimodule_of_flip`: tilting on both sides.
-/

noncomputable section

universe u

open MulOpposite CategoryTheory

namespace FloerLinks.Webster

variable {R : Type u} [Ring R] {p q : R} {hp : IsIdempotentElem p} {hq : IsIdempotentElem q}
  (φ : R ≃+* Rᵐᵒᵖ) (hp₀ : φ p = op p) (hq₀ : φ q = op q)

/-- An anti-automorphism on the corner of a fixed idempotent. -/
def cornerFlip : hp.Cornerᵐᵒᵖ ≃+* hp.Corner where
  toFun b := toCorner hp (φ (cornerVal b.unop)).unop
    ((congrArg (· * _) (congrArg unop hp₀)).symm.trans ((unop_mul _ _).symm.trans
      (congrArg unop ((map_mul φ _ _).symm.trans (congrArg φ (cornerVal_mul_self b.unop))))))
    ((congrArg (_ * ·) (congrArg unop hp₀)).symm.trans ((unop_mul _ _).symm.trans
      (congrArg unop ((map_mul φ _ _).symm.trans (congrArg φ (mul_cornerVal b.unop))))))
  invFun a := op (toCorner hp (φ.symm (op (cornerVal a)))
    (φ.injective (by rw [map_mul, φ.apply_symm_apply, hp₀, ← op_mul, cornerVal_mul_self]))
    (φ.injective (by rw [map_mul, φ.apply_symm_apply, hp₀, ← op_mul, mul_cornerVal])))
  left_inv b := unop_injective (cornerVal_injective (by simp))
  right_inv a := cornerVal_injective (by simp)
  map_mul' b c := cornerVal_injective (by
    show (φ (cornerVal c.unop * cornerVal b.unop)).unop = _
    rw [map_mul, unop_mul]
    rfl)
  map_add' b c := cornerVal_injective (by
    show (φ (cornerVal b.unop + cornerVal c.unop)).unop = _
    rw [map_add, MulOpposite.unop_add]
    rfl)

/-- An anti-automorphism exchanges the strips between fixed idempotents. -/
def stripFlip : Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hp ≃+
    Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq where
  toFun y := Strip.mk (φ y.val).unop
    ((congrArg (· * _) (congrArg unop hp₀)).symm.trans ((unop_mul _ _).symm.trans
      (congrArg unop ((map_mul φ _ _).symm.trans (congrArg φ y.val_right)))))
    ((congrArg (_ * ·) (congrArg unop hq₀)).symm.trans ((unop_mul _ _).symm.trans
      (congrArg unop ((map_mul φ _ _).symm.trans (congrArg φ y.left_val)))))
  invFun x := Strip.mk (φ.symm (op x.val))
    (φ.injective (by
      show φ (q * _) = _
      rw [map_mul, φ.apply_symm_apply, hq₀, ← op_mul]
      exact congrArg op x.val_right))
    (φ.injective (by
      show φ (_ * p) = _
      rw [map_mul, φ.apply_symm_apply, hp₀, ← op_mul]
      exact congrArg op x.left_val))
  left_inv y := Strip.ext (by simp)
  right_inv x := Strip.ext (by simp)
  map_add' y y' := Strip.ext (by simp)

theorem stripFlip_op_smul (b : hp.Cornerᵐᵒᵖ)
    (y : Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hp) :
    stripFlip φ hp₀ hq₀ (b • y) = cornerFlip φ hp₀ b • stripFlip φ hp₀ hq₀ y :=
  Strip.ext (by
    show (φ (y.val * cornerVal b.unop)).unop = (φ (cornerVal b.unop)).unop * (φ y.val).unop
    rw [map_mul, unop_mul])

theorem stripFlip_smul (a : hq.Corner)
    (y : Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hp) :
    stripFlip φ hp₀ hq₀ (a • y) = op (cornerFlip φ hq₀ (op a)) • stripFlip φ hp₀ hq₀ y :=
  Strip.ext (by
    show (φ (cornerVal a * y.val)).unop = (φ y.val).unop * (φ (cornerVal a)).unop
    rw [map_mul, unop_mul])

include hp₀ hq₀

/-- A strip is tilting on both sides if it and the reversed strip are tilting on the right and an
anti-automorphism fixes their idempotents. -/
theorem isTiltingBimodule_of_flip (h : IsExtFullStrip hp hq) (h' : IsExtFullStrip hq hp) :
    haveI := SMulCommClass.symm hp.Corner hq.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq)
    IsTiltingBimodule hp.Corner hq.Corner
      (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq) := by
  have := SMulCommClass.symm hp.Corner hq.Cornerᵐᵒᵖ
    (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq)
  let σ := stripFlip (hp := hp) (hq := hq) φ hp₀ hq₀
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (cornerFlip (hp := hp) φ hp₀)
  let X := ModuleCat.of hp.Corner (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq)
  let X' := ModuleCat.of hp.Cornerᵐᵒᵖ
    (Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hp)
  let : Module hp.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq) :=
    Module.compHom _ (cornerFlip (hp := hp) φ hp₀).toRingHom
  let e₀ : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq ≃ₗ[hp.Cornerᵐᵒᵖ]
      Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hp :=
    { σ.symm with
      map_smul' := fun b x => σ.injective (by
        show σ (σ.symm (b • x)) = σ (b • σ.symm x)
        rw [σ.apply_symm_apply, stripFlip_op_smul, σ.apply_symm_apply]
        rfl) }
  let e : E.functor.obj X ≅ X' := (LinearEquiv.toModuleIso e₀ :)
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : E.symm.functor.Additive := ‹E.inverse.Additive›
  have : E.inverse.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms E.symm.toAdjunction
  refine
    { right_dimension := h.dimension, left_dimension := ?_, right_ext := h.ext, left_ext := ?_,
      right_end := h.full, left_end := ⟨fun a₁ a₂ eq => ?_, fun f => ?_⟩ }
  · obtain ⟨d, hd⟩ := h'.dimension
    have : HasProjectiveDimensionLT (E.functor.obj X) (d + 1) :=
      have : HasProjectiveDimensionLT X' (d + 1) := hasProjectiveDimensionLT_of_ge X' d _ (by omega)
      (Retract.ofIso e).hasProjectiveDimensionLT _
    have := hasProjectiveDimensionLT_map E.inverse (fun P hP => E.inverse.projective_obj P) d _ this
    exact ⟨d + 1, @Retract.hasProjectiveDimensionLT _ _ _ X (E.inverse.obj (E.functor.obj X))
      (Retract.ofIso (E.unitIso.app X)) _ this⟩
  · have h₁ : IsExtOrthogonal (E.functor.obj X) (E.functor.obj X) :=
      IsExtOrthogonal.of_retract h'.ext (Retract.ofIso e) (Retract.ofIso e)
    exact ((isExtOrthogonal_iff_of_adjunction E.symm.toAdjunction
      (isLeftAdapted_of_preservesFiniteLimits _ (E.functor.obj X)) X).2 h₁).of_retract
      (Retract.ofIso (E.unitIso.app X)) (Retract.refl X)
  · have hinj : ∀ y, ((cornerFlip (hp := hq) φ hq₀).symm a₁.unop).unop • y =
        ((cornerFlip (hp := hq) φ hq₀).symm a₂.unop).unop • y := fun y => σ.injective (by
      rw [stripFlip_smul, stripFlip_smul, op_unop, op_unop, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply]
      exact LinearMap.congr_fun eq (σ y))
    exact unop_injective ((cornerFlip (hp := hq) φ hq₀).symm.injective
      (unop_injective (h'.full.1 (LinearMap.ext hinj))))
  · let g : Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hp →ₗ[hp.Cornerᵐᵒᵖ]
        Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hp :=
      { toFun := fun y => σ.symm (f (σ y))
        map_add' := fun y y' => by simp only [map_add]
        map_smul' := fun b y => σ.injective (by
          rw [RingHom.id_apply, σ.apply_symm_apply, stripFlip_op_smul, stripFlip_op_smul,
            σ.apply_symm_apply, map_smul]) }
    obtain ⟨a, ha⟩ := h'.full.2 g
    refine ⟨op (cornerFlip (hp := hq) φ hq₀ (op a)), LinearMap.ext fun x => ?_⟩
    show op (cornerFlip (hp := hq) φ hq₀ (op a)) • x = f x
    rw [← σ.apply_symm_apply x, ← stripFlip_smul,
      show a • σ.symm x = g (σ.symm x) from LinearMap.congr_fun ha (σ.symm x)]
    exact σ.apply_symm_apply _

end FloerLinks.Webster

end
