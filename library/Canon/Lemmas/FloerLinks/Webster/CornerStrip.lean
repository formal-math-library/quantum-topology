/-
Strips between idempotents as bimodules over corners.
-/
import Canon.Lemmas.FloerLinks.Webster.TorAcyclicBimodule
import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Strips between idempotents

For idempotents `e` and `f` of rings `A` and `B` that map to a ring `R` by multiplicative additive
maps `i` and `j`, the strip is the set of the `r` in `R` with `i e * r = r = r * j f`. It is a
bimodule over the corners of `e` and `f`. Strips multiply, and the product is bijective when the
idempotent of an outer side lies in the corner of the middle one.

## Main definitions

* `FloerLinks.Webster.Strip`: the bimodule.
* `FloerLinks.Webster.Strip.mulHom`: the product of strips.
* `FloerLinks.Webster.Strip.pullHom`: the product with a strip of the ring that maps to `R`.

## Main results

* `FloerLinks.Webster.Strip.mulHom_bijective_of_le_left`,
  `FloerLinks.Webster.Strip.mulHom_bijective_of_le_right`: the product is bijective.
* `FloerLinks.Webster.Strip.projective_of_le_left`: such a strip is projective.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

section Corner

variable {R : Type u} [Ring R] {e : R}

/-- An element fixed by `e` on both sides, in the corner of `e`. -/
def toCorner (he : IsIdempotentElem e) (r : R) (h₁ : e * r = r) (h₂ : r * e = r) : he.Corner :=
  ⟨r, (Subsemigroup.mem_corner_iff he).2 ⟨h₁, h₂⟩⟩

/-- The element of the ring under an element of a corner. -/
def cornerVal {he : IsIdempotentElem e} (a : he.Corner) : R := Subtype.val a

variable {he : IsIdempotentElem e}

theorem cornerVal_injective : Function.Injective (cornerVal (he := he)) := Subtype.val_injective

@[simp] theorem cornerVal_toCorner (r : R) (h₁ : e * r = r) (h₂ : r * e = r) :
    cornerVal (toCorner he r h₁ h₂) = r := rfl

@[simp] theorem cornerVal_mul (a b : he.Corner) : cornerVal (a * b) = cornerVal a * cornerVal b :=
  rfl

@[simp] theorem cornerVal_add (a b : he.Corner) : cornerVal (a + b) = cornerVal a + cornerVal b :=
  rfl

@[simp] theorem cornerVal_one : cornerVal (1 : he.Corner) = e := rfl

@[simp] theorem cornerVal_zero : cornerVal (0 : he.Corner) = 0 := rfl

theorem mul_cornerVal (a : he.Corner) : e * cornerVal a = cornerVal a :=
  ((Subsemigroup.mem_corner_iff he).1 a.2).1

theorem cornerVal_mul_self (a : he.Corner) : cornerVal a * e = cornerVal a :=
  ((Subsemigroup.mem_corner_iff he).1 a.2).2

end Corner

variable {A B R : Type u} [Ring A] [Ring B] [Ring R] {e : A} {f : B}

/-- The elements of `R` fixed by `i e` on the left and by `j f` on the right. -/
def stripAddSubgroup (i : A →ₙ+* R) (e : A) (j : B →ₙ+* R) (f : B) : AddSubgroup R where
  carrier := {r | i e * r = r ∧ r * j f = r}
  add_mem' h h' := ⟨by rw [mul_add, h.1, h'.1], by rw [add_mul, h.2, h'.2]⟩
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  neg_mem' h := ⟨by rw [mul_neg, h.1], by rw [neg_mul, h.2]⟩

/-- The strip between two idempotents, a bimodule over their corners. -/
def Strip (i : A →ₙ+* R) (_he : IsIdempotentElem e) (j : B →ₙ+* R) (_hf : IsIdempotentElem f) :
    Type u :=
  stripAddSubgroup i e j f

namespace Strip

attribute [local instance] tensorLeftModule tensorRightModule

variable {i : A →ₙ+* R} {he : IsIdempotentElem e} {j : B →ₙ+* R} {hf : IsIdempotentElem f}

instance : AddCommGroup (Strip i he j hf) :=
  inferInstanceAs (AddCommGroup (stripAddSubgroup i e j f))

/-- The element of `R`. -/
def val (x : Strip i he j hf) : R := Subtype.val x

/-- An element of a strip. -/
def mk (r : R) (h₁ : i e * r = r) (h₂ : r * j f = r) : Strip i he j hf := ⟨r, h₁, h₂⟩

theorem val_injective : Function.Injective (val (i := i) (he := he) (j := j) (hf := hf)) :=
  Subtype.val_injective

@[ext]
theorem ext {x y : Strip i he j hf} (h : x.val = y.val) : x = y := val_injective h

@[simp] theorem val_mk (r : R) (h₁ : i e * r = r) (h₂ : r * j f = r) :
    (mk r h₁ h₂ : Strip i he j hf).val = r := rfl

@[simp] theorem val_add (x y : Strip i he j hf) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_zero : (0 : Strip i he j hf).val = 0 := rfl

/-- Reading an element in `R`, additively. -/
def valHom : Strip i he j hf →+ R := AddMonoidHom.mk' val val_add

@[simp] theorem valHom_apply (x : Strip i he j hf) : valHom x = x.val := rfl

@[simp] theorem val_sum {ι : Type*} (S : Finset ι) (g : ι → Strip i he j hf) :
    (∑ b ∈ S, g b).val = ∑ b ∈ S, (g b).val :=
  map_sum (valHom (i := i) (he := he) (j := j) (hf := hf)) g S

theorem left_val (x : Strip i he j hf) : i e * x.val = x.val := x.2.1

theorem val_right (x : Strip i he j hf) : x.val * j f = x.val := x.2.2

theorem mem_mul (a : he.Corner) (x : Strip i he j hf) :
    i e * (i (cornerVal a) * x.val) = i (cornerVal a) * x.val ∧
      i (cornerVal a) * x.val * j f = i (cornerVal a) * x.val :=
  ⟨by rw [← mul_assoc, ← map_mul, mul_cornerVal], by rw [mul_assoc, x.val_right]⟩

theorem mul_mem (b : hf.Corner) (x : Strip i he j hf) :
    i e * (x.val * j (cornerVal b)) = x.val * j (cornerVal b) ∧
      x.val * j (cornerVal b) * j f = x.val * j (cornerVal b) :=
  ⟨by rw [← mul_assoc, x.left_val], by rw [mul_assoc, ← map_mul, cornerVal_mul_self]⟩

instance : SMul he.Corner (Strip i he j hf) :=
  ⟨fun a x => mk _ (mem_mul a x).1 (mem_mul a x).2⟩

instance : SMul hf.Cornerᵐᵒᵖ (Strip i he j hf) :=
  ⟨fun b x => mk _ (mul_mem b.unop x).1 (mul_mem b.unop x).2⟩

@[simp] theorem val_smul (a : he.Corner) (x : Strip i he j hf) :
    (a • x).val = i (cornerVal a) * x.val := rfl

@[simp] theorem val_op_smul (b : hf.Cornerᵐᵒᵖ) (x : Strip i he j hf) :
    (b • x).val = x.val * j (cornerVal b.unop) := rfl

instance : Module he.Corner (Strip i he j hf) where
  one_smul x := ext (by simp [x.left_val])
  mul_smul a b x := ext (by simp [mul_assoc])
  smul_zero a := ext (by simp)
  smul_add a x y := ext (by simp [mul_add])
  add_smul a b x := ext (by simp [add_mul])
  zero_smul x := ext (by simp)

instance : Module hf.Cornerᵐᵒᵖ (Strip i he j hf) where
  one_smul x := ext (by simp [x.val_right])
  mul_smul a b x := ext (by simp [mul_assoc])
  smul_zero a := ext (by simp)
  smul_add a x y := ext (by simp [add_mul])
  add_smul a b x := ext (by simp [mul_add])
  zero_smul x := ext (by simp)

instance : SMulCommClass he.Corner hf.Cornerᵐᵒᵖ (Strip i he j hf) :=
  ⟨fun a b x => ext (by simp [mul_assoc])⟩

/-- Strips with the same idempotents in `R`, as right modules. -/
def congrLeft {A' : Type u} [Ring A'] {i' : A' →ₙ+* R} {e' : A'} {he' : IsIdempotentElem e'}
    (h : i e = i' e') : Strip i he j hf ≃ₗ[hf.Cornerᵐᵒᵖ] Strip i' he' j hf where
  toFun x := mk x.val (h ▸ x.left_val) x.val_right
  invFun x := mk x.val (h ▸ x.left_val) x.val_right
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Strips with the same idempotents in `R`, as left modules. -/
def congrRight {B' : Type u} [Ring B'] {j' : B' →ₙ+* R} {f' : B'} {hf' : IsIdempotentElem f'}
    (h : j f = j' f') : Strip i he j hf ≃ₗ[he.Corner] Strip i he j' hf' where
  toFun x := mk x.val x.left_val (h ▸ x.val_right)
  invFun x := mk x.val x.left_val (h ▸ x.val_right)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem val_congrRight {B' : Type u} [Ring B'] {j' : B' →ₙ+* R} {f' : B'}
    {hf' : IsIdempotentElem f'} (h : j f = j' f') (x : Strip i he j hf) :
    (congrRight (hf' := hf') h x).val = x.val := rfl

@[simp] theorem val_congrLeft {A' : Type u} [Ring A'] {i' : A' →ₙ+* R} {e' : A'}
    {he' : IsIdempotentElem e'} (h : i e = i' e') (x : Strip i he j hf) :
    (congrLeft (he' := he') h x).val = x.val := rfl

section Product

variable {C : Type u} [Ring C] {g : C} {hg : IsIdempotentElem g} {l : C →ₙ+* R}

/-- The product of two strips. -/
def mulHom : BalancedTensorProduct hf.Corner (Strip i he j hf) (Strip j hf l hg) →+
    Strip i he l hg :=
  lift (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => mk (x.val * y.val) (by rw [← mul_assoc, x.left_val])
        (by rw [mul_assoc, y.val_right]))
      fun y y' => ext (by simp [mul_add]))
    fun x x' => AddMonoidHom.ext fun y => ext (by simp [add_mul]))
    fun x b y => ext (by simp [mul_assoc])

@[simp] theorem val_mulHom_tmul (x : Strip i he j hf) (y : Strip j hf l hg) :
    (mulHom (tmulHom hf.Corner _ _ x y)).val = x.val * y.val := rfl

/-- The product as a map of left modules. -/
def mulLinearLeft : BalancedTensorProduct hf.Corner (Strip i he j hf) (Strip j hf l hg)
    →ₗ[he.Corner] Strip i he l hg where
  toFun := mulHom
  map_add' := map_add _
  map_smul' a z := by
    induction z using tmul_induction with
    | zero => simp
    | tmul x y => exact ext (by simp [mul_assoc])
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply]

/-- The product as a map of right modules. -/
def mulLinearRight : BalancedTensorProduct hf.Corner (Strip i he j hf) (Strip j hf l hg)
    →ₗ[hg.Cornerᵐᵒᵖ] Strip i he l hg where
  toFun := mulHom
  map_add' := map_add _
  map_smul' a z := by
    induction z using tmul_induction with
    | zero => simp
    | tmul x y => exact ext (by simp [mul_assoc])
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply]

@[simp] theorem mulLinearLeft_apply
    (z : BalancedTensorProduct hf.Corner (Strip i he j hf) (Strip j hf l hg)) :
    mulLinearLeft z = mulHom z := rfl

@[simp] theorem mulLinearRight_apply
    (z : BalancedTensorProduct hf.Corner (Strip i he j hf) (Strip j hf l hg)) :
    mulLinearRight z = mulHom z := rfl

end Product

section Pull

variable {g : B} {hg : IsIdempotentElem g}

/-- The product of a strip with one inside `B`. -/
def pullHom : BalancedTensorProduct hf.Corner (Strip i he j hf)
    (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) →+ Strip i he j hg :=
  lift (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => mk (x.val * j y.val) (by rw [← mul_assoc, x.left_val])
        (by rw [mul_assoc, ← map_mul]; exact congrArg (fun b => x.val * j b) y.val_right))
      fun y y' => ext (by simp [mul_add]))
    fun x x' => AddMonoidHom.ext fun y => ext (by simp [add_mul]))
    fun x b y => ext (by simp [mul_assoc])

@[simp] theorem val_pullHom_tmul (x : Strip i he j hf)
    (y : Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) :
    (pullHom (tmulHom hf.Corner _ _ x y)).val = x.val * j y.val := rfl

/-- The product with a strip inside `B`, as a map of left modules. -/
def pullLinear : BalancedTensorProduct hf.Corner (Strip i he j hf)
    (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg) →ₗ[he.Corner]
    Strip i he j hg where
  toFun := pullHom
  map_add' := map_add _
  map_smul' a z := by
    induction z using tmul_induction with
    | zero => simp
    | tmul x y => exact ext (by simp [mul_assoc])
    | add z z' hz hz' => simp only [smul_add, map_add, hz, hz', RingHom.id_apply]

@[simp] theorem pullLinear_apply (z : BalancedTensorProduct hf.Corner (Strip i he j hf)
    (Strip (NonUnitalRingHom.id B) hf (NonUnitalRingHom.id B) hg)) :
    pullLinear z = pullHom z := rfl

end Pull

section Summand

variable {C : Type u} [Ring C] {g : C} {hg : IsIdempotentElem g} {l : C →ₙ+* R} {p : R}
  {hp : IsIdempotentElem p}

/-- The product is bijective if the idempotent on the left lies in the middle corner. -/
theorem mulHom_bijective_of_le_left (h₁ : i e * p = i e) (h₂ : p * i e = i e) :
    Function.Bijective (mulHom : BalancedTensorProduct hp.Corner
      (Strip i he (NonUnitalRingHom.id R) hp) (Strip (NonUnitalRingHom.id R) hp l hg) →+
        Strip i he l hg) := by
  have hid : i e * i e = i e := by rw [← map_mul, he.eq]
  let x₀ : Strip i he (NonUnitalRingHom.id R) hp := mk (i e) hid h₁
  let inv : Strip i he l hg →+ BalancedTensorProduct hp.Corner
      (Strip i he (NonUnitalRingHom.id R) hp) (Strip (NonUnitalRingHom.id R) hp l hg) :=
    AddMonoidHom.mk' (fun y => tmulHom _ _ _ x₀ (mk y.val
        (by rw [← y.left_val, ← mul_assoc]; exact congrArg (· * y.val) h₂) y.val_right))
      fun y y' => by
        rw [← map_add]
        exact congrArg _ (ext rfl)
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun z => ?_, fun y => ext y.left_val⟩
  refine DFunLike.congr_fun (addHom_ext (φ := inv.comp mulHom) (ψ := AddMonoidHom.id _)
    fun x y => ?_) z
  let c : hp.Corner := toCorner hp x.val
    (by rw [← x.left_val, ← mul_assoc, h₂]) x.val_right
  calc inv (mulHom (tmulHom hp.Corner _ _ x y))
      = tmulHom hp.Corner _ _ x₀ (c • y) := congrArg _ (ext rfl)
    _ = tmulHom hp.Corner _ _ (op c • x₀) y := (tmulHom_balanced _ _ _).symm
    _ = tmulHom hp.Corner _ _ x y := congrArg (tmulHom hp.Corner _ _ · y) (ext x.left_val)

/-- The product is bijective if the idempotent on the right lies in the middle corner. -/
theorem mulHom_bijective_of_le_right (h₁ : l g * p = l g) (h₂ : p * l g = l g) :
    Function.Bijective (mulHom : BalancedTensorProduct hp.Corner
      (Strip i he (NonUnitalRingHom.id R) hp) (Strip (NonUnitalRingHom.id R) hp l hg) →+
        Strip i he l hg) := by
  have hid : l g * l g = l g := by rw [← map_mul, hg.eq]
  let y₀ : Strip (NonUnitalRingHom.id R) hp l hg := mk (l g) h₂ hid
  let inv : Strip i he l hg →+ BalancedTensorProduct hp.Corner
      (Strip i he (NonUnitalRingHom.id R) hp) (Strip (NonUnitalRingHom.id R) hp l hg) :=
    AddMonoidHom.mk' (fun x => tmulHom _ _ _ (mk x.val x.left_val
        (by rw [← x.val_right, mul_assoc]; exact congrArg (x.val * ·) h₁)) y₀)
      fun x x' => by
        rw [← AddMonoidHom.add_apply, ← map_add]
        exact congrArg (tmulHom hp.Corner _ _ · y₀) (ext rfl)
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun z => ?_, fun y => ext y.val_right⟩
  refine DFunLike.congr_fun (addHom_ext (φ := inv.comp mulHom) (ψ := AddMonoidHom.id _)
    fun x y => ?_) z
  let c : hp.Corner := toCorner hp y.val y.left_val
    (by rw [← y.val_right, mul_assoc, h₁])
  calc inv (mulHom (tmulHom hp.Corner _ _ x y))
      = tmulHom hp.Corner _ _ (op c • x) y₀ :=
        congrArg (tmulHom hp.Corner _ _ · y₀) (ext rfl)
    _ = tmulHom hp.Corner _ _ x (c • y₀) := tmulHom_balanced _ _ _
    _ = tmulHom hp.Corner _ _ x y := congrArg _ (ext y.val_right)

/-- A strip whose idempotent on the left lies in the corner on the right is projective. -/
theorem projective_of_le_left (h₁ : i e * p = i e) (h₂ : p * i e = i e) :
    Module.Projective hp.Cornerᵐᵒᵖ (Strip i he (NonUnitalRingHom.id R) hp) := by
  have hid : i e * i e = i e := by rw [← map_mul, he.eq]
  let x₀ : Strip i he (NonUnitalRingHom.id R) hp := mk (i e) hid h₁
  let s : Strip i he (NonUnitalRingHom.id R) hp →ₗ[hp.Cornerᵐᵒᵖ] hp.Cornerᵐᵒᵖ :=
    { toFun := fun x => op (toCorner hp x.val
        (by rw [← x.left_val, ← mul_assoc, h₂]) x.val_right)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_split s (LinearMap.toSpanSingleton hp.Cornerᵐᵒᵖ _ x₀)
    (LinearMap.ext fun x => ext x.left_val)

/-- A strip whose idempotent on the right lies in the corner on the left is projective. -/
theorem projective_of_le_right (h₁ : l g * p = l g) (h₂ : p * l g = l g) :
    Module.Projective hp.Corner (Strip (NonUnitalRingHom.id R) hp l hg) := by
  have hid : l g * l g = l g := by rw [← map_mul, hg.eq]
  let y₀ : Strip (NonUnitalRingHom.id R) hp l hg := mk (l g) h₂ hid
  let s : Strip (NonUnitalRingHom.id R) hp l hg →ₗ[hp.Corner] hp.Corner :=
    { toFun := fun y => toCorner hp y.val y.left_val
        (by rw [← y.val_right, mul_assoc, h₁])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_split s (LinearMap.toSpanSingleton hp.Corner _ y₀)
    (LinearMap.ext fun x => ext x.val_right)

end Summand

end Strip

end FloerLinks.Webster

end
