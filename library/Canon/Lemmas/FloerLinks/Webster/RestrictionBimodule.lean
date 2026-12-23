import Canon.Lemmas.FloerLinks.Webster.TorAcyclicBimodule

/-!
# Restriction along a map of rings as a product with a bimodule

For a multiplicative additive map `φ : B → A` that need not keep the unit, the elements `y` of
`A` with `φ(1) y = y` form a bimodule, and the product with it is restriction along `φ`. If it is
projective on the left, induction of a right module along `φ` has higher `Tor` only as far as the
module has with restrictions. Projectivity on the left is kept by composites and by orthogonal
sums of maps.

## Main definitions

* `FloerLinks.Webster.restrictionBimodule`: the bimodule `φ(1) A`.
* `FloerLinks.Webster.restrictedPart`: the part `φ(1) N` of a left module.

## Main results

* `FloerLinks.Webster.restrictionTensorEquiv`: the product is restriction.
* `FloerLinks.Webster.isTorAcyclic_restriction`: change of rings along `φ`.
* `FloerLinks.Webster.projective_restrictionBimodule_comp`,
  `FloerLinks.Webster.projective_restrictionBimodule_sum`: composites and orthogonal sums.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable {A B : Type u} [Ring A] [Ring B] (φ : B →ₙ+* A)

/-- The elements `y` with `φ(1) y = y`. -/
def restrictionBimodule : Submodule Aᵐᵒᵖ A where
  carrier := {y | φ 1 * y = y}
  add_mem' {x y} hx hy := by
    show φ 1 * (x + y) = x + y
    rw [mul_add, show φ 1 * x = x from hx, show φ 1 * y = y from hy]
  zero_mem' := mul_zero _
  smul_mem' a x hx := by
    show φ 1 * (x * a.unop) = x * a.unop
    rw [← mul_assoc, show φ 1 * x = x from hx]

/-- The part of a left module fixed by `φ(1)`. -/
def restrictedPart (N : Type u) [AddCommGroup N] [Module A N] : AddSubgroup N where
  carrier := {n | φ 1 • n = n}
  add_mem' {x y} hx hy := by
    show φ 1 • (x + y) = x + y
    rw [smul_add, hx, hy]
  zero_mem' := smul_zero _
  neg_mem' {x} hx := by
    show φ 1 • (-x) = -x
    rw [smul_neg, hx]

variable {φ}

/-- Images of `φ` put elements in the bimodule. -/
theorem map_mul_mem_restrictionBimodule (b : B) (x : A) : φ b * x ∈ restrictionBimodule φ := by
  show φ 1 * (φ b * x) = φ b * x
  rw [← mul_assoc, ← map_mul, one_mul]

variable {N : Type u} [AddCommGroup N] [Module A N]

/-- Images of `φ` put vectors in the restricted part. -/
theorem map_smul_mem_restrictedPart (b : B) (n : N) : φ b • n ∈ restrictedPart φ N := by
  show φ 1 • φ b • n = φ b • n
  rw [← mul_smul, ← map_mul, one_mul]

/-- The bimodule as a group; for algebras given by generators and relations instance search does
not find this through the submodules of the opposite algebra. -/
instance : AddCommGroup (restrictionBimodule φ) :=
  Submodule.addCommGroup _

instance : Module B (restrictionBimodule φ) where
  smul b y := ⟨φ b * y.1, map_mul_mem_restrictionBimodule _ _⟩
  one_smul y := Subtype.ext y.2
  mul_smul a b y := Subtype.ext (show φ (a * b) * y.1 = φ a * (φ b * y.1) by
    rw [map_mul, mul_assoc])
  smul_zero b := Subtype.ext (mul_zero _)
  smul_add b x y := Subtype.ext (mul_add _ _ _)
  add_smul a b y := Subtype.ext (show φ (a + b) * y.1 = φ a * y.1 + φ b * y.1 by
    rw [map_add, add_mul])
  zero_smul y := Subtype.ext (show φ 0 * y.1 = 0 by rw [map_zero, zero_mul])

/-- The action of `B` on the bimodule is multiplication through `φ`. -/
@[simp]
theorem val_smul_restrictionBimodule (b : B) (y : restrictionBimodule φ) :
    (b • y).1 = φ b * y.1 := rfl

instance : SMulCommClass B Aᵐᵒᵖ (restrictionBimodule φ) :=
  ⟨fun b a y => Subtype.ext (mul_assoc (φ b) y.1 a.unop).symm⟩

instance : Module B (restrictedPart φ N) where
  smul b n := ⟨φ b • n.1, map_smul_mem_restrictedPart _ _⟩
  one_smul n := Subtype.ext n.2
  mul_smul a b n := Subtype.ext (show φ (a * b) • n.1 = φ a • φ b • n.1 by
    rw [map_mul, mul_smul])
  smul_zero b := Subtype.ext (smul_zero _)
  smul_add b x y := Subtype.ext (smul_add _ _ _)
  add_smul a b n := Subtype.ext (show φ (a + b) • n.1 = φ a • n.1 + φ b • n.1 by
    rw [map_add, add_smul])
  zero_smul n := Subtype.ext (show φ 0 • n.1 = 0 by rw [map_zero, zero_smul])

/-- The action of `B` on the restricted part is the action through `φ`. -/
@[simp]
theorem val_smul_restrictedPart (b : B) (n : restrictedPart φ N) : (b • n).1 = φ b • n.1 := rfl

instance : Module.Projective Aᵐᵒᵖ (restrictionBimodule φ) :=
  Module.Projective.of_split
    ({ toFun := fun y => op y.1
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : restrictionBimodule φ →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ)
    (LinearMap.toSpanSingleton Aᵐᵒᵖ _
      ⟨φ 1, show φ 1 * φ 1 = φ 1 by rw [← map_mul, mul_one]⟩)
    (LinearMap.ext fun y => Subtype.ext y.2)

/-- The unit of the bimodule. -/
def restrictionUnit : restrictionBimodule φ :=
  ⟨φ 1, show φ 1 * φ 1 = φ 1 by rw [← map_mul, mul_one]⟩

attribute [local instance] tensorLeftModule tensorRightModule

section Tensor

variable (φ N)

/-- The product with the bimodule, mapped to the restricted part. -/
def restrictionTensorHom :
    BalancedTensorProduct A (restrictionBimodule φ) N →+ restrictedPart φ N :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun y => AddMonoidHom.mk'
        (fun n => (⟨y.1 • n, by
          show φ 1 • y.1 • n = y.1 • n
          rw [← mul_smul, show φ 1 * y.1 = y.1 from y.2]⟩ : restrictedPart φ N))
        fun n n' => Subtype.ext (smul_add _ _ _))
      fun y y' => AddMonoidHom.ext fun n => Subtype.ext (add_smul _ _ _))
    fun y a n => Subtype.ext (mul_smul y.1 a n)

/-- The product with the bimodule is restriction. -/
def restrictionTensorEquiv :
    BalancedTensorProduct A (restrictionBimodule φ) N ≃ₗ[B] restrictedPart φ N where
  toFun := restrictionTensorHom φ N
  invFun n := tmulHom A _ N restrictionUnit n.1
  left_inv z := by
    induction z using tmul_induction with
    | zero => simp
    | add p q hp hq =>
      simp only [map_add, AddSubgroup.coe_add] at hp hq ⊢
      rw [hp, hq]
    | tmul y n =>
      show tmulHom A _ N restrictionUnit (y.1 • n) = _
      rw [← tmulHom_balanced]
      exact congrArg (fun z => tmulHom A _ N z n) (Subtype.ext y.2)
  right_inv n := Subtype.ext (show φ 1 • n.1 = n.1 from n.2)
  map_add' := map_add _
  map_smul' b z := by
    induction z using tmul_induction with
    | zero => simp
    | add p q hp hq =>
      simp only [smul_add, map_add, RingHom.id_apply] at hp hq ⊢
      rw [hp, hq]
    | tmul y n =>
      refine Subtype.ext ?_
      show (φ b * y.1) • n = φ b • y.1 • n
      rw [mul_smul]

/-- The product sends `y ⊗ n` to `y n`. -/
@[simp]
theorem val_restrictionTensorEquiv_tmul (y : restrictionBimodule φ) (n : N) :
    (restrictionTensorEquiv φ N (tmulHom A _ N y n)).1 = y.1 • n := rfl

/-- **Change of rings along `φ`.** -/
theorem isTorAcyclic_restriction [Module.Projective B (restrictionBimodule φ)] {M : Type u}
    [AddCommGroup M] [Module Bᵐᵒᵖ M] (h : IsTorAcyclic B M (restrictedPart φ N)) :
    IsTorAcyclic A (BalancedTensorProduct B M (restrictionBimodule φ)) N := fun n =>
  (torVanishes_tensor_iff (A := B) (B := A) (X := restrictionBimodule φ) n).2
    ((h n).congr_right (restrictionTensorEquiv φ N).symm)

end Tensor

section Closure

/-- Restriction along a bijective map that keeps the unit is projective. -/
theorem projective_restrictionBimodule_of_bijective (h : Function.Bijective φ) (h₁ : φ 1 = 1) :
    Module.Projective B (restrictionBimodule φ) :=
  Module.Projective.of_equiv' (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton B (restrictionBimodule φ) restrictionUnit)
    ⟨fun a b hab => h.1 (by
        have := congrArg Subtype.val hab
        simpa [restrictionUnit, h₁] using this),
      fun y => by
        obtain ⟨b, hb⟩ := h.2 y.1
        exact ⟨b, Subtype.ext (by simpa [restrictionUnit, h₁] using hb)⟩⟩)

variable {C : Type u} [Ring C] (ψ : A →ₙ+* C)

/-- Restriction along a composite is projective if it is along both maps. -/
theorem projective_restrictionBimodule_comp [Module.Projective B (restrictionBimodule φ)]
    [Module.Projective A (restrictionBimodule ψ)] :
    Module.Projective B (restrictionBimodule (ψ.comp φ)) := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance :
    Module.Projective A (restrictionBimodule ψ))
  let X := restrictionBimodule ψ
  let Y := restrictionBimodule φ
  have hmem : ∀ y : restrictionBimodule (ψ.comp φ), ψ 1 * y.1 = y.1 := fun y => by
    conv_lhs => rw [← show ψ (φ 1) * y.1 = y.1 from y.2, ← mul_assoc, ← map_mul, one_mul]
    exact y.2
  let inX : restrictionBimodule (ψ.comp φ) → X := fun y => ⟨y.1, hmem y⟩
  have hfix : ∀ y, φ 1 • inX y = inX y := fun y => Subtype.ext y.2
  let S : restrictionBimodule (ψ.comp φ) →ₗ[B] (X →₀ Y) :=
    { toFun := fun y => Finsupp.mapRange (fun a => (⟨φ 1 * a, map_mul_mem_restrictionBimodule 1 a⟩
        : Y)) (Subtype.ext (mul_zero _)) (s (inX y))
      map_add' := fun y y' => by
        rw [show inX (y + y') = inX y + inX y' from Subtype.ext rfl, map_add]
        exact Finsupp.ext fun i => Subtype.ext (mul_add _ _ _)
      map_smul' := fun b y => by
        rw [show inX (b • y) = φ b • inX y from Subtype.ext rfl, map_smul]
        refine Finsupp.ext fun i => Subtype.ext ?_
        show φ 1 * (φ b * s (inX y) i) = φ b * (φ 1 * s (inX y) i)
        rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, one_mul, mul_one] }
  let R : (X →₀ Y) →ₗ[B] restrictionBimodule (ψ.comp φ) :=
    Finsupp.lsum ℕ fun x =>
      { toFun := fun a => ⟨ψ a.1 * x.1, by
          show ψ (φ 1) * (ψ a.1 * x.1) = ψ a.1 * x.1
          rw [← mul_assoc, ← map_mul, show φ 1 * a.1 = a.1 from a.2]⟩
        map_add' := fun a a' => Subtype.ext (by
          show ψ (a.1 + a'.1) * x.1 = ψ a.1 * x.1 + ψ a'.1 * x.1
          rw [map_add, add_mul])
        map_smul' := fun b a => Subtype.ext (by
          show ψ (φ b * a.1) * x.1 = ψ (φ b) * (ψ a.1 * x.1)
          rw [map_mul, mul_assoc]) }
  have : Module.Projective B (X →₀ Y) :=
    Module.Projective.of_equiv (finsuppLequivDFinsupp B).symm
  refine Module.Projective.of_split S R (LinearMap.ext fun y => Subtype.ext ?_)
  have hR : ∀ c : X →₀ A,
      (R (Finsupp.mapRange (fun a => (⟨φ 1 * a, map_mul_mem_restrictionBimodule 1 a⟩ : Y))
        (Subtype.ext (mul_zero _)) c)).1 =
      (Finsupp.linearCombination A id (φ 1 • c) : X).1 := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' hc hc' =>
      rw [Finsupp.mapRange_add (hf := Subtype.ext (mul_zero _))
        (fun a b => Subtype.ext (mul_add _ _ _)), map_add, smul_add, map_add]
      exact congrArg₂ (· + ·) hc hc'
    | single x a =>
      simp [R]
      show _ = ψ (φ 1 * a) * x.1
      rw [map_mul]
  show (R (S y)).1 = y.1
  refine (hR _).trans ?_
  rw [map_smul]
  exact congrArg Subtype.val ((congrArg (φ 1 • ·) (LinearMap.congr_fun hs (inX y))).trans (hfix y))

/-- An orthogonal sum of maps has a projective bimodule if each of them has. -/
theorem projective_restrictionBimodule_sum {ι : Type v} [Fintype ι] (χ : ι → B →ₙ+* A)
    [∀ i, Module.Projective B (restrictionBimodule (χ i))]
    (h : ∀ b, φ b = ∑ i, χ i b) (hχ : ∀ i i', i ≠ i' → χ i 1 * χ i' 1 = 0) :
    Module.Projective B (restrictionBimodule φ) := by
  classical
  have hmul : ∀ i b, χ i 1 * φ b = χ i b := fun i b => by
    rw [h, Finset.mul_sum, Finset.sum_eq_single i, ← map_mul, one_mul]
    · intro i' _ hi
      rw [← one_mul b, map_mul, ← mul_assoc, hχ i i' hi.symm, zero_mul]
    · simp
  let S : restrictionBimodule φ →ₗ[B] Π₀ i, restrictionBimodule (χ i) :=
    { toFun := fun y => DFinsupp.equivFunOnFintype.symm fun i =>
        (⟨χ i 1 * y.1, map_mul_mem_restrictionBimodule 1 y.1⟩ : restrictionBimodule (χ i))
      map_add' := fun y y' => DFinsupp.ext fun i => Subtype.ext (mul_add _ _ _)
      map_smul' := fun b y => DFinsupp.ext fun i => Subtype.ext (by
        show χ i 1 * (φ b * y.1) = χ i b * (χ i 1 * y.1)
        rw [← mul_assoc, hmul, ← mul_assoc, ← map_mul, mul_one]) }
  let R : (Π₀ i, restrictionBimodule (χ i)) →ₗ[B] restrictionBimodule φ :=
    DFinsupp.lsum ℕ fun i =>
      { toFun := fun y => ⟨y.1, by
          show φ 1 * y.1 = y.1
          conv_lhs => rw [← show χ i 1 * y.1 = y.1 from y.2]
          rw [← mul_assoc, h, Finset.sum_mul, Finset.sum_eq_single i, ← map_mul, one_mul, y.2]
          · intro i' _ hi
            exact hχ i' i hi
          · simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun b y => Subtype.ext (by
          show χ i b * y.1 = φ b * y.1
          conv_rhs => rw [← show χ i 1 * y.1 = y.1 from y.2]
          rw [← mul_assoc, h, Finset.sum_mul, Finset.sum_eq_single i, ← map_mul, mul_one]
          · intro i' _ hi
            rw [← mul_one b, map_mul, mul_assoc, hχ i' i hi, mul_zero]
          · simp) }
  refine Module.Projective.of_split S R (LinearMap.ext fun y => Subtype.ext ?_)
  rw [LinearMap.comp_apply, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum,
    AddSubmonoidClass.coe_finsetSum]
  refine ((Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans ?_)
  · rw [DFinsupp.notMem_support_iff.1 hi]; rfl
  · refine Eq.trans ?_ (show φ 1 * y.1 = y.1 from y.2)
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((congrArg (· * y.1) (h 1)).trans (Finset.sum_mul _ _ _)).symm
    rfl

end Closure

end FloerLinks.Webster

end
