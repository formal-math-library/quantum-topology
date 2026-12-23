/-
Strips cut by a central idempotent.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.LastStrandStep

/-!
# Strips cut by a central idempotent

If the strip from `p` to `q` has no higher self-extensions, finite projective dimension and full
endomorphisms, then so has its part under a central idempotent, over the part of the corner.

## Main results

* `FloerLinks.Webster.IsExtFullStrip.cut`: the statement.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct CategoryTheory Limits

namespace FloerLinks.Webster

attribute [local instance] tensorRightModule homRightModule

variable {R : Type u} [Ring R] {p q z : R} {hp : IsIdempotentElem p} {hq : IsIdempotentElem q}

/-- The part of a strip under a central idempotent. -/
theorem IsExtFullStrip.cut (h : IsExtFullStrip hp hq) (hz : IsIdempotentElem z)
    (hc : ∀ a, Commute z a) {hpz : IsIdempotentElem (p * z)} {hqz : IsIdempotentElem (q * z)} :
    IsExtFullStrip hpz hqz := by
  have hp₁ : p * (p * z) = p * z := by rw [← mul_assoc, hp.eq]
  have hq₁ : q * (q * z) = q * z := by rw [← mul_assoc, hq.eq]
  have hq₂ : q * z * q = q * z := by rw [mul_assoc, (hc q).eq, hq₁]
  have hzl : ∀ {y : R}, p * z * y = y → y * z = y := fun {y} hy => by
    rw [← (hc y).eq, ← hy, ← mul_assoc, ← mul_assoc, (hc p).eq, mul_assoc p z z, hz.eq]
  have hleft : ∀ {y : R}, p * z * y = y → p * y = y := fun {y} hy => by
    rw [← hy, ← mul_assoc, hp₁]
  have hright : ∀ {y : R}, y * (q * z) = y → y * q = y := fun {y} hy => by
    conv_lhs => rw [← hy, mul_assoc, hq₂]
    exact hy
  let X := ModuleCat.of hq.Cornerᵐᵒᵖ (Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq)
  let Xz := ModuleCat.of hq.Cornerᵐᵒᵖ
    (Strip (NonUnitalRingHom.id R) hpz (NonUnitalRingHom.id R) hq)
  let ρ : Retract Xz X :=
    { i := ModuleCat.ofHom (Strip.mulLeftMap (p * z) hp₁)
      r := ModuleCat.ofHom (Strip.mulLeftMap (p * z) hpz.eq)
      retract := ModuleCat.hom_ext (LinearMap.ext fun y => Strip.ext (by
        show p * z * (p * z * y.val) = y.val
        rw [← mul_assoc (p * z), hpz.eq]
        exact y.left_val)) }
  have hW : Module.Projective hq.Corner
      (Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hqz) :=
    Strip.projective_of_le_right hq₂ hq₁
  have hWl : ∀ {y : R}, q * y = y → y * (q * z) = y → q * z * y = y := fun {y} h₁ h₂ => by
    rw [mul_assoc, (hc y).eq, ← mul_assoc, h₁]
    conv_lhs => rw [← h₂, mul_assoc, mul_assoc q z z, hz.eq]
    exact h₂
  have hW' : Module.Projective hqz.Cornerᵐᵒᵖ
      (Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hqz) := by
    have := Strip.projective_of_le_left (i := NonUnitalRingHom.id R) (he := hqz) (hp := hqz)
      hqz.eq hqz.eq
    exact Module.Projective.of_split
      (Strip.mulLeftMap (i' := NonUnitalRingHom.id R) (he' := hqz) (q * z) hqz.eq)
      (Strip.mulLeftMap (i' := NonUnitalRingHom.id R) (he' := hq) (q * z) hq₁)
      (LinearMap.ext fun y => Strip.ext (by
        show q * z * (q * z * y.val) = y.val
        rw [hWl y.left_val y.val_right, hWl y.left_val y.val_right]))
  let F := tensorFunctor hq.Corner hqz.Corner
    (Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hqz)
  let Y := Strip (NonUnitalRingHom.id R) hpz (NonUnitalRingHom.id R) hqz
  let e : F.obj Xz ≅ ModuleCat.of hqz.Cornerᵐᵒᵖ Y := (LinearEquiv.ofBijective
    (Strip.mulLinearRight (i := NonUnitalRingHom.id R) (he := hpz) (j := NonUnitalRingHom.id R)
      (hf := hq) (l := NonUnitalRingHom.id R) (hg := hqz))
    (Strip.mulHom_bijective_of_le_right hq₂ hq₁)).toModuleIso
  let w₀ : Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hqz :=
    Strip.mk (q * z) hq₁ hqz.eq
  have hY : ∀ (g : Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hqz →ₗ[hqz.Cornerᵐᵒᵖ] Y)
      (w : Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hqz),
      (g w).val = (g w₀).val * w.val := fun g w => by
    let β : hqz.Corner := toCorner hqz w.val (hWl w.left_val w.val_right) w.val_right
    conv_lhs => rw [show w = op β • w₀ from Strip.ext (hWl w.left_val w.val_right).symm, map_smul]
    rfl
  let v : (Strip (NonUnitalRingHom.id R) hq (NonUnitalRingHom.id R) hqz →ₗ[hqz.Cornerᵐᵒᵖ] Y)
      ≃ₗ[hq.Cornerᵐᵒᵖ] Strip (NonUnitalRingHom.id R) hpz (NonUnitalRingHom.id R) hq :=
    { toFun := fun g => Strip.mk (g w₀).val (g w₀).left_val (hright (g w₀).val_right)
      map_add' := fun _ _ => rfl
      map_smul' := fun a g => Strip.ext (by
        show (g (a.unop • w₀)).val = (g w₀).val * cornerVal a.unop
        rw [hY g (a.unop • w₀)]
        show _ * (cornerVal a.unop * (q * z)) = _
        rw [← mul_assoc (cornerVal a.unop), cornerVal_mul_self, ← mul_assoc,
          hzl (y := (g w₀).val * cornerVal a.unop)
            (by rw [← mul_assoc]; exact congrArg (· * _) (g w₀).left_val)])
      invFun := fun y =>
        { toFun := fun w => Strip.mk (y.val * w.val)
            (by rw [← mul_assoc, y.left_val]) (by rw [mul_assoc, w.val_right])
          map_add' := fun w w' => Strip.ext (mul_add y.val w.val w'.val)
          map_smul' := fun b w => Strip.ext (mul_assoc y.val w.val _).symm }
      left_inv := fun g => LinearMap.ext fun w => Strip.ext (hY g w).symm
      right_inv := fun y => Strip.ext (by
        show y.val * (q * z) = y.val
        rw [← mul_assoc, show y.val * q = y.val from y.val_right]
        exact hzl y.left_val) }
  refine ⟨?_, ⟨fun a₁ a₂ e' => ?_, fun g => ?_⟩, ?_⟩
  · have h₁ := IsExtOrthogonal.of_retract h.ext ρ ρ
    exact ((isExtOrthogonal_tensor_iff (M := Xz) isTorAcyclic_of_projective_right
      (ModuleCat.of hqz.Cornerᵐᵒᵖ Y)).2 (h₁.of_retract (Retract.refl _)
        (Retract.ofIso v.toModuleIso))).of_retract (Retract.ofIso e.symm) (Retract.refl _)
  · have hpa : ∀ a : hpz.Corner, p * cornerVal a = cornerVal a ∧ cornerVal a * p = cornerVal a :=
      fun a => ⟨by rw [← mul_cornerVal a, ← mul_assoc, hp₁],
        by rw [← cornerVal_mul_self a, mul_assoc, mul_assoc, (hc p).eq, hp₁]⟩
    have := h.full.1 (a₁ := toCorner hp (cornerVal a₁) (hpa a₁).1 (hpa a₁).2)
      (a₂ := toCorner hp (cornerVal a₂) (hpa a₂).1 (hpa a₂).2) (LinearMap.ext fun x => Strip.ext ?_)
    · exact cornerVal_injective (congrArg cornerVal this :)
    · let y : Y := Strip.mk (p * z * x.val)
        (by show p * z * _ = _; rw [← mul_assoc, hpz.eq]) (by
          show p * z * x.val * (q * z) = _
          rw [mul_assoc (p * z), ← mul_assoc x.val, show x.val * q = x.val from x.val_right,
            ← (hc x.val).eq, ← mul_assoc, mul_assoc p z z, hz.eq])
      show cornerVal a₁ * x.val = cornerVal a₂ * x.val
      rw [← cornerVal_mul_self a₁, ← cornerVal_mul_self a₂, mul_assoc _ (p * z),
        mul_assoc _ (p * z)]
      exact congrArg Strip.val (LinearMap.congr_fun e' y)
  · have hmem : ∀ x : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq,
        p * z * x.val * (q * z) = p * z * x.val := fun x => by
      rw [mul_assoc (p * z), ← mul_assoc x.val, show x.val * q = x.val from x.val_right,
        ← (hc x.val).eq, ← mul_assoc, mul_assoc p z z, hz.eq]
    let π : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq → Y := fun x =>
      Strip.mk (p * z * x.val) (by show p * z * _ = _; rw [← mul_assoc, hpz.eq]) (hmem x)
    let g' : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq →ₗ[hq.Cornerᵐᵒᵖ]
        Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq :=
      { toFun := fun x => Strip.mk (g (π x)).val (hleft (g (π x)).left_val)
          (hright (g (π x)).val_right)
        map_add' := fun x x' => Strip.ext (by
          show (g (π (x + x'))).val = (g (π x)).val + (g (π x')).val
          rw [show π (x + x') = π x + π x' from Strip.ext (mul_add _ _ _), map_add]
          rfl)
        map_smul' := fun b x => Strip.ext (by
          let β : hqz.Corner := toCorner hqz (cornerVal b.unop * z)
            (by rw [← mul_assoc, mul_assoc q z, (hc _).eq, ← mul_assoc, mul_cornerVal,
              mul_assoc, hz.eq])
            (by rw [← mul_assoc, mul_assoc _ z q, (hc q).eq, ← mul_assoc, cornerVal_mul_self,
              mul_assoc, hz.eq])
          show (g (π (b • x))).val = (g (π x)).val * cornerVal b.unop
          rw [show π (b • x) = op β • π x from Strip.ext (by
            show p * z * (x.val * cornerVal b.unop) = p * z * x.val * (cornerVal b.unop * z)
            rw [← mul_assoc _ (cornerVal b.unop), ← (hc (p * z * x.val * cornerVal b.unop)).eq]
            simp only [← mul_assoc, (hc p).eq]
            simp only [mul_assoc p z z, hz.eq]), map_smul]
          show (g (π x)).val * (cornerVal b.unop * z) = _
          rw [← mul_assoc, hzl (by rw [← mul_assoc]; exact congrArg (· * _) (g (π x)).left_val)]) }
    obtain ⟨a, ha⟩ := h.full.2 g'
    refine ⟨toCorner hpz (p * z * cornerVal a) (by rw [← mul_assoc, hpz.eq])
      (by rw [mul_assoc (p * z), ← mul_assoc (cornerVal a), cornerVal_mul_self,
        ← (hc (cornerVal a)).eq, ← mul_assoc, mul_assoc p z z, hz.eq]), LinearMap.ext fun y => Strip.ext ?_⟩
    show p * z * cornerVal a * y.val = (g y).val
    let x : Strip (NonUnitalRingHom.id R) hp (NonUnitalRingHom.id R) hq :=
      Strip.mk y.val (hleft y.left_val) (hright y.val_right)
    have : cornerVal a * y.val = (g (π x)).val := congrArg Strip.val (LinearMap.congr_fun ha x)
    rw [mul_assoc, this, show π x = y from Strip.ext y.left_val]
    exact (g y).left_val
  · obtain ⟨d, hd⟩ := h.dimension
    have hXz : HasProjectiveDimensionLT Xz (d + 1) :=
      have : HasProjectiveDimensionLT X (d + 1) := hasProjectiveDimensionLT_of_ge X d _ (by omega)
      ρ.hasProjectiveDimensionLT _
    have : PreservesFiniteLimits F := preservesFiniteLimits_tensorFunctor
    have : F.PreservesProjectiveObjects := preservesProjectiveObjects_tensorFunctor
    have := hasProjectiveDimensionLT_map F (fun P hP => F.projective_obj P) d Xz hXz
    exact ⟨d + 1, (Retract.ofIso e.symm).hasProjectiveDimensionLT _⟩

end FloerLinks.Webster

end
