/-
Products with a strip inside the smaller ring after a change of rings.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.InducedStrips

/-!
# The split of a strip passes to quotients

Let `j : B → R` lie over `j' : B' → S` along maps `ρ : B → B'` and `π : R → S` that are onto.
If the product of the strip from `f` to `f'` inside `B` with that from `j f'` to `g` is bijective,
and what `π` kills between `j f` and `g` is generated from the left by what it kills in the
corner of `g`, then the product is bijective for the images as well.

The intended case has for `π` the quotient by the cut, for `B` a box with strands appended to it,
and for `g` the idempotent of an order of all strands.

## Main results

* `FloerLinks.Webster.Strip.pushHom_bijective_map`: the split of the images.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {B B' R S : Type u} [Ring B] [Ring B'] [Ring R] [Ring S] {j : B →ₙ+* R}
  {j' : B' →ₙ+* S} {ρ : B →ₙ+* B'} {π : R →ₙ+* S} {f f' : B} {g : R}
  {hf : IsIdempotentElem f} {hf' : IsIdempotentElem f'} {hg : IsIdempotentElem g}

namespace Strip

/-- The image of a strip inside `B`. -/
def imageLeft : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf' →+
    Strip (NonUnitalRingHom.id B') (hf.map ρ) (NonUnitalRingHom.id B') (hf'.map ρ) :=
  AddMonoidHom.mk' (fun x => mk (ρ x.val)
      (show ρ f * ρ x.val = _ by rw [← map_mul]; exact congrArg ρ x.left_val)
      (show ρ x.val * ρ f' = _ by rw [← map_mul]; exact congrArg ρ x.val_right))
    fun x y => ext (by simp)

@[simp] theorem val_imageLeft (x : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf') :
    (imageLeft (ρ := ρ) x).val = ρ x.val := rfl

variable (hj : ∀ b, j' (ρ b) = π (j b))
include hj

/-- The image of a strip from the image of an idempotent of `B`. -/
def imageRight : Strip j hf' (NonUnitalRingHom.id R) hg →+
    Strip j' (hf'.map ρ) (NonUnitalRingHom.id S) (hg.map π) :=
  AddMonoidHom.mk' (fun y => mk (π y.val)
      (show j' (ρ f') * π y.val = _ by rw [hj, ← map_mul]; exact congrArg π y.left_val)
      (show π y.val * π g = _ by rw [← map_mul]; exact congrArg π y.val_right))
    fun y y' => ext (by simp)

@[simp] theorem val_imageRight (y : Strip j hf' (NonUnitalRingHom.id R) hg) :
    (imageRight (π := π) hj y).val = π y.val := rfl

/-- The image of a product of two strips, as a product of the images. -/
def imageTensor : BalancedTensorProduct hf'.Corner
    (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
    (Strip j hf' (NonUnitalRingHom.id R) hg) →+
  BalancedTensorProduct (hf'.map ρ).Corner
    (Strip (NonUnitalRingHom.id B') (hf.map ρ) (NonUnitalRingHom.id B') (hf'.map ρ))
    (Strip j' (hf'.map ρ) (NonUnitalRingHom.id S) (hg.map π)) :=
  lift (((tmulHom (hf'.map ρ).Corner _ _).comp (imageLeft (ρ := ρ))).compl₂ (imageRight hj))
    fun x b y => by
      let c : (hf'.map ρ).Corner := toCorner (hf'.map ρ) (ρ (cornerVal b))
        (by rw [← map_mul, mul_cornerVal]) (by rw [← map_mul, cornerVal_mul_self])
      show tmulHom (hf'.map ρ).Corner _ _ (imageLeft (op b • x)) (imageRight hj y) =
        tmulHom (hf'.map ρ).Corner _ _ (imageLeft x) (imageRight hj (b • y))
      rw [show imageLeft (ρ := ρ) (op b • x) = op c • imageLeft x from ext (by simp [c]),
        tmulHom_balanced]
      exact congrArg _ (ext (by simp [c, hj]))

theorem val_pushHom_imageTensor (t : BalancedTensorProduct hf'.Corner
    (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
    (Strip j hf' (NonUnitalRingHom.id R) hg)) :
    (pushHom (imageTensor (π := π) hj t)).val = π (pushHom t).val := by
  induction t using tmul_induction with
  | zero => simp
  | tmul x y => simp [imageTensor, hj, map_mul]
  | add p q hp hq => simp [hp, hq]

/-- What is killed in the corner of `g` goes to zero. -/
theorem imageTensor_smul_eq_zero (c : hg.Corner) (hc : π (cornerVal c) = 0)
    (t : BalancedTensorProduct hf'.Corner
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg)) : imageTensor (π := π) hj (op c • t) = 0 := by
  induction t using tmul_induction with
  | zero => simp
  | add p q hp hq => simp [smul_add, hp, hq]
  | tmul x y =>
    show tmulHom _ _ _ _ _ = 0
    refine (congrArg _ (ext ?_ : imageRight hj (op c • y) = 0)).trans (map_zero _)
    simp [hc]

/-- **The split of the images.** -/
theorem pushHom_bijective_map (hρ : Function.Surjective ρ) (hπ : Function.Surjective π)
    (hpush : Function.Bijective (pushHom : BalancedTensorProduct hf'.Corner
      (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hf')
      (Strip j hf' (NonUnitalRingHom.id R) hg) →+ Strip j hf (NonUnitalRingHom.id R) hg))
    (hker : ∀ y : Strip j hf (NonUnitalRingHom.id R) hg, π y.val = 0 →
      y.val ∈ AddSubgroup.closure
        {r | ∃ (x : Strip j hf (NonUnitalRingHom.id R) hg) (c : hg.Corner),
          π (cornerVal c) = 0 ∧ x.val * cornerVal c = r}) :
    Function.Bijective (pushHom : BalancedTensorProduct (hf'.map ρ).Corner
      (Strip (NonUnitalRingHom.id B') (hf.map ρ) (NonUnitalRingHom.id B') (hf'.map ρ))
      (Strip j' (hf'.map ρ) (NonUnitalRingHom.id S) (hg.map π)) →+
        Strip j' (hf.map ρ) (NonUnitalRingHom.id S) (hg.map π)) := by
  let Ψ := imageTensor (π := π) (hf := hf) (hf' := hf') (hg := hg) hj
  have hsurj : Function.Surjective Ψ := fun t => by
    induction t using tmul_induction with
    | zero => exact ⟨0, map_zero _⟩
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩
    | tmul x y =>
      obtain ⟨a, ha⟩ := hρ x.val
      obtain ⟨r, hr⟩ := hπ y.val
      refine ⟨tmulHom _ _ _
        (mk (f * a * f') (show f * _ = _ by rw [← mul_assoc, ← mul_assoc, hf.eq])
          (show _ * f' = _ by rw [mul_assoc, hf'.eq]))
        (mk (j f' * r * g) (show j f' * _ = _ by rw [← mul_assoc, ← mul_assoc, ← map_mul, hf'.eq])
          (show _ * g = _ by rw [mul_assoc, hg.eq])), ?_⟩
      refine congrArg₂ (fun p q => tmulHom _ _ _ p q) (ext ?_) (ext ?_)
      · show ρ (f * a * f') = x.val
        rw [map_mul, map_mul, ha, show ρ f * x.val = x.val from x.left_val]
        exact x.val_right
      · show π (j f' * r * g) = y.val
        rw [map_mul, map_mul, hr, ← hj, show j' (ρ f') * y.val = y.val from y.left_val]
        exact y.val_right
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun y => ?_⟩
  · obtain ⟨t, rfl⟩ := hsurj z
    have h0 : π (pushHom t).val = 0 := by rw [← val_pushHom_imageTensor hj, hz, val_zero]
    suffices ∀ r ∈ AddSubgroup.closure
        {r | ∃ (x : Strip j hf (NonUnitalRingHom.id R) hg) (c : hg.Corner),
          π (cornerVal c) = 0 ∧ x.val * cornerVal c = r},
        ∃ t', (pushHom t').val = r ∧ Ψ t' = 0 by
      obtain ⟨t', ht', h'⟩ := this _ (hker _ h0)
      rw [← hpush.1 (ext ht')]
      exact h'
    intro r hr
    induction hr using AddSubgroup.closure_induction with
    | mem r hr =>
      obtain ⟨x, c, hc, rfl⟩ := hr
      obtain ⟨t', rfl⟩ := hpush.2 x
      refine ⟨op c • t', ?_, imageTensor_smul_eq_zero hj c hc t'⟩
      clear h0 hz
      induction t' using tmul_induction with
      | zero => simp
      | tmul p q => simp [mul_assoc]
      | add p q hp hq => simp [smul_add, hp, hq, add_mul]
    | zero => exact ⟨0, by simp, map_zero _⟩
    | add p q _ _ hp hq =>
      obtain ⟨a, rfl, ha⟩ := hp
      obtain ⟨b, rfl, hb⟩ := hq
      exact ⟨a + b, by simp, by rw [map_add, ha, hb, add_zero]⟩
    | neg p _ hp =>
      obtain ⟨a, rfl, ha⟩ := hp
      exact ⟨-a, by rw [map_neg]; rfl, by rw [map_neg, ha, neg_zero]⟩
  · obtain ⟨r, hr⟩ := hπ y.val
    obtain ⟨t, ht⟩ := hpush.2 (mk (j f * r * g)
      (by rw [← mul_assoc, ← mul_assoc, ← map_mul, hf.eq])
      (show _ * g = _ by rw [mul_assoc, hg.eq]))
    refine ⟨Ψ t, ext ?_⟩
    rw [val_pushHom_imageTensor hj, ht, val_mk, map_mul, map_mul, hr, ← hj,
      show j' (ρ f) * y.val = y.val from y.left_val]
    exact y.val_right

end Strip

end FloerLinks.Webster

end
