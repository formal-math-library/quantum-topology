import Canon.Published3.ArcAlgebra.SummandRing

/-!
# Products of elements of the summands of the arc algebra

The product of `Hⁿ` carries `_d(Hⁿ)_c` and `_c(Hⁿ)_a` into `_d(Hⁿ)_a` and is zero between summands
that do not fit.  On `_a(Hⁿ)_a` it is the product of the ring structure of that summand, and
`_b(Hⁿ)_a` is the product of its ring structure with the elements of `_b(Hⁿ)_b` and of `_a(Hⁿ)_a`
moved along the circles.
-/

open KhovanovArc EdgeProduct Published3.ArcMerge
open scoped TensorProduct DualNumber

noncomputable section

namespace Published3.ArcAlgebra

variable {n : ℕ}

/-- The coefficients of the tensor of an element of `_b(Hⁿ)_a` are its coordinates. -/
theorem evalAt_summandEquiv {b a : Matching n} (x : summand b a)
    (ℓ : Circle (vertical n) (verticalState n) a b → Bool) :
    LabelTensor.evalAt ℓ (summandEquiv b a x) = (x : ArcAlgebra n) ⟨(a, b), ℓ⟩ :=
  evalAt_tensor b a x ℓ

/-- The product of two summands that fit. -/
theorem mul_mem_summand {d c a : Matching n} {x y : ArcAlgebra n} (hx : x ∈ summand d c)
    (hy : y ∈ summand c a) : x * y ∈ summand d a := by
  rintro ⟨⟨a', d'⟩, ℓ⟩ hv
  rw [mul_apply] at hv
  obtain ⟨c', -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨ℓ₁, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨ℓ₂, -, h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  have h := left_ne_zero_of_mul h₂
  exact Prod.ext (congrArg Prod.fst (hy _ (right_ne_zero_of_mul h)) :)
    (congrArg Prod.snd (hx _ (left_ne_zero_of_mul h)) :)

/-- The product of two summands that do not fit. -/
theorem mul_eq_zero_of_ne {d c b a : Matching n} {x y : ArcAlgebra n} (hx : x ∈ summand d c)
    (hy : y ∈ summand b a) (h : c ≠ b) : x * y = 0 := by
  funext ⟨⟨a', d'⟩, ℓ⟩
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun ℓ₁ _ =>
    Finset.sum_eq_zero fun ℓ₂ _ => ?_
  by_contra h'
  have h' := left_ne_zero_of_mul h'
  exact h ((congrArg Prod.fst (hx _ (left_ne_zero_of_mul h')) :).symm.trans
    (congrArg Prod.snd (hy _ (right_ne_zero_of_mul h')) :))

/-- The product of `Hⁿ` on `_b(Hⁿ)_b` and `_b(Hⁿ)_a`, in tensors. -/
theorem tensorEquiv_mul_of_left {b a : Matching n} (x : summand b b) (y : summand b a) :
    tensorEquiv b a ⟨x * y, mul_mem_summand x.2 y.2⟩ =
      push ℤ ℤ[ε] (topCircle a b) (tensorEquiv b b x) * tensorEquiv b a y :=
  tensor_mul_of_left a b y x.2

/-- The product of `Hⁿ` on `_b(Hⁿ)_a` and `_a(Hⁿ)_a`, in tensors. -/
theorem tensorEquiv_mul_of_right {b a : Matching n} (y : summand b a) (x : summand a a) :
    tensorEquiv b a ⟨y * x, mul_mem_summand y.2 x.2⟩ =
      tensorEquiv b a y * push ℤ ℤ[ε] (bottomCircle a b) (tensorEquiv a a x) :=
  tensor_mul_of_right a b y x.2

/-- A circle of `W(a) a` is the circle through its top end points. -/
theorem topCircle_self (a : Matching n) : topCircle a a = id := by
  funext C
  refine Quotient.inductionOn C fun p => Quotient.sound ?_
  rcases p with (p | p | p) | p
  · exact p.1.elim0
  · exact Relation.EqvGen.symm _ _ (.rel _ _ (.inl rfl))
  · exact Relation.EqvGen.refl _
  · exact p.elim0

/-- On `_a(Hⁿ)_a` the two products agree. -/
theorem coe_mul {a : Matching n} (x y : summand a a) :
    ((x * y : summand a a) : ArcAlgebra n) = x * y := by
  have h : x * y = ⟨x * y, mul_mem_summand x.2 y.2⟩ := (tensorEquiv a a).injective (by
    rw [tensorEquiv_mul_of_left, tensorEquiv_mul, topCircle_self, push_id])
  exact congrArg Subtype.val h

/-- The unit of `_b(Hⁿ)_a` in coordinates. -/
theorem coe_one_apply (b a : Matching n) (v : Generator (vertical n) (verticalState n)) :
    ((1 : summand b a) : ArcAlgebra n) v =
      if v.1 = (a, b) ∧ ∀ C, v.2 C = false then 1 else 0 := by
  obtain ⟨p, ℓ⟩ := v
  by_cases hp : p = (a, b)
  · subst hp
    refine (evalAt_tensor b a _ ℓ).symm.trans ((congrArg _ (tensorEquiv_one b a)).trans ?_)
    have h : (1 : ⨂[ℤ] _ : Circle (vertical n) (verticalState n) a b, ℤ[ε]) =
        LabelTensor.pure fun _ => false := rfl
    rw [h, LabelTensor.evalAt_pure]
    simp only [funext_iff, true_and]
  · rw [if_neg fun h => hp h.1]
    exact not_not.1 fun h => hp ((1 : summand b a).2 _ h)

/-- The elements `1_a` add up to the unit. -/
theorem sum_coe_one (n : ℕ) : ∑ a : Matching n, ((1 : summand a a) : ArcAlgebra n) = 1 := by
  funext v
  have h : ∀ s : Finset (Matching n), (∑ a ∈ s, ((1 : summand a a) : ArcAlgebra n)) v =
      ∑ a ∈ s, ((1 : summand a a) : ArcAlgebra n) v := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rfl
  refine (h _).trans ?_
  simp only [coe_one_apply]
  show _ = unitVector n v
  obtain ⟨⟨a, b⟩, ℓ⟩ := v
  by_cases hab : a = b
  · subst hab
    refine (Fintype.sum_eq_single a fun c hc => if_neg fun h => hc ?_).trans ?_
    · exact (congrArg Prod.fst h.1 :).symm
    · simp only [unitVector, true_and]
  · refine (Finset.sum_eq_zero fun c _ => if_neg fun h => hab ?_).trans
      (if_neg fun h => hab h.1).symm
    exact (congrArg Prod.fst h.1 :).trans (congrArg Prod.snd h.1 :).symm

/-- The element `1_b` is a left unit for `_b(Hⁿ)_a`. -/
theorem coe_one_mul {b a : Matching n} (y : summand b a) :
    ((1 : summand b b) : ArcAlgebra n) * y = y := by
  have h : (⟨_, mul_mem_summand (1 : summand b b).2 y.2⟩ : summand b a) = y :=
    (tensorEquiv b a).injective (by
      rw [tensorEquiv_mul_of_left, tensorEquiv_one, map_one, one_mul])
  exact congrArg Subtype.val h

/-- The element `1_a` is a right unit for `_b(Hⁿ)_a`. -/
theorem mul_coe_one {b a : Matching n} (y : summand b a) :
    (y : ArcAlgebra n) * (1 : summand a a) = y := by
  have h : (⟨_, mul_mem_summand y.2 (1 : summand a a).2⟩ : summand b a) = y :=
    (tensorEquiv b a).injective (by
      rw [tensorEquiv_mul_of_right, tensorEquiv_one, map_one, mul_one])
  exact congrArg Subtype.val h

/-- The part `1_b x 1_a` of an element `x` lies in `_b(Hⁿ)_a`. -/
theorem coe_one_mul_mul_coe_one_mem (b a : Matching n) (x : ArcAlgebra n) :
    ((1 : summand b b) : ArcAlgebra n) * x * (1 : summand a a) ∈ summand b a := by
  have key : ∀ {y z : ArcAlgebra n} {a d : Matching n} {ℓ}, (y * z) ⟨(a, d), ℓ⟩ ≠ 0 →
      ∃ c ℓ₁ ℓ₂, y ⟨(c, d), ℓ₁⟩ ≠ 0 ∧ z ⟨(a, c), ℓ₂⟩ ≠ 0 := fun {y z a d ℓ} h => by
    rw [mul_apply] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨ℓ₁, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    obtain ⟨ℓ₂, -, h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
    exact ⟨c, ℓ₁, ℓ₂, left_ne_zero_of_mul (left_ne_zero_of_mul h₂),
      right_ne_zero_of_mul (left_ne_zero_of_mul h₂)⟩
  rintro ⟨⟨a', d⟩, ℓ⟩ h
  obtain ⟨c, ℓ₁, ℓ₂, h₁, h₂⟩ := key h
  obtain ⟨c', ℓ₃, ℓ₄, h₃, -⟩ := key h₁
  exact Prod.ext (congrArg Prod.fst ((1 : summand a a).2 _ h₂) :)
    (congrArg Prod.snd ((1 : summand b b).2 _ h₃) :)

/-- An element is the sum of its parts `1_b x 1_a`. -/
theorem sum_coe_one_mul_mul_coe_one (x : ArcAlgebra n) :
    ∑ b : Matching n, ∑ a : Matching n,
      ((1 : summand b b) : ArcAlgebra n) * x * (1 : summand a a) = x := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_coe_one, one_mul, mul_one]

/-- The parts of a central element outside the summands `_a(Hⁿ)_a` vanish. -/
theorem coe_one_mul_mul_coe_one_eq_zero {z : ArcAlgebra n}
    (hz : z ∈ Subring.center (ArcAlgebra n)) {b a : Matching n} (h : b ≠ a) :
    ((1 : summand b b) : ArcAlgebra n) * z * (1 : summand a a) = 0 := by
  rw [Subring.mem_center_iff.1 hz, mul_assoc,
    mul_eq_zero_of_ne (1 : summand b b).2 (1 : summand a a).2 h, mul_zero]

/-- A central element is the sum of its parts in the summands `_a(Hⁿ)_a`. -/
theorem sum_diagonal_of_mem_center {z : ArcAlgebra n} (hz : z ∈ Subring.center (ArcAlgebra n)) :
    ∑ a : Matching n, ((1 : summand a a) : ArcAlgebra n) * z * (1 : summand a a) = z := by
  refine Eq.trans (Finset.sum_congr rfl fun b _ => Eq.symm ?_) (sum_coe_one_mul_mul_coe_one z)
  exact Fintype.sum_eq_single b fun a ha => coe_one_mul_mul_coe_one_eq_zero hz ha.symm

/-- The parts of a central element in `_a(Hⁿ)_a` and `_b(Hⁿ)_b` agree in `_a(Hⁿ)_b`. -/
theorem parts_mul_coe_one {z : ArcAlgebra n} (hz : z ∈ Subring.center (ArcAlgebra n))
    (a b : Matching n) :
    ((1 : summand a a) : ArcAlgebra n) * z * (1 : summand a a) * (1 : summand a b) =
      ((1 : summand a b) : ArcAlgebra n) *
        (((1 : summand b b) : ArcAlgebra n) * z * (1 : summand b b)) := by
  have hc := Subring.mem_center_iff.1 hz
  rw [mul_assoc _ _ ((1 : summand a b) : ArcAlgebra n), coe_one_mul, hc, mul_assoc, coe_one_mul,
    ← mul_assoc, ← mul_assoc, mul_coe_one, hc, mul_assoc, mul_coe_one]

/-- The part of a product of central elements in `_a(Hⁿ)_a` is the product of the parts. -/
theorem coe_one_mul_mul_mul_coe_one {z : ArcAlgebra n} (w : ArcAlgebra n)
    (hz : z ∈ Subring.center (ArcAlgebra n)) (a : Matching n) :
    ((1 : summand a a) : ArcAlgebra n) * (z * w) * (1 : summand a a) =
      ((1 : summand a a) : ArcAlgebra n) * z * (1 : summand a a) *
        (((1 : summand a a) : ArcAlgebra n) * w * (1 : summand a a)) := by
  have hc := Subring.mem_center_iff.1 hz
  have he : ∀ x : ArcAlgebra n, ((1 : summand a a) : ArcAlgebra n) *
      (((1 : summand a a) : ArcAlgebra n) * x) = ((1 : summand a a) : ArcAlgebra n) * x :=
    fun x => by rw [← mul_assoc, coe_one_mul]
  rw [← mul_assoc _ z w, hc]
  simp only [mul_assoc, he]

/-- The sum of a compatible family commutes with every summand. -/
theorem sum_coe_mul_comm {z : ∀ a : Matching n, summand a a}
    (hz : ∀ a b, a ≠ b →
      (z a : ArcAlgebra n) * (1 : summand a b) = ((1 : summand a b) : ArcAlgebra n) * z b)
    {b a : Matching n} (y : summand b a) :
    (∑ c, (z c : ArcAlgebra n)) * y = y * ∑ c, (z c : ArcAlgebra n) := by
  have h₁ : (∑ c, (z c : ArcAlgebra n)) * y = z b * y := by
    rw [Finset.sum_mul]
    exact Fintype.sum_eq_single b fun c hc => mul_eq_zero_of_ne (z c).2 y.2 hc
  have h₂ : (y : ArcAlgebra n) * ∑ c, (z c : ArcAlgebra n) = y * z a := by
    rw [Finset.mul_sum]
    exact Fintype.sum_eq_single a fun c hc => mul_eq_zero_of_ne y.2 (z c).2 hc.symm
  rw [h₁, h₂]
  by_cases hab : b = a
  · subst hab
    rw [← coe_mul, ← coe_mul, mul_comm]
  · have h : (⟨_, mul_mem_summand (z b).2 (1 : summand b a).2⟩ : summand b a) =
        ⟨_, mul_mem_summand (1 : summand b a).2 (z a).2⟩ := Subtype.ext (hz b a hab)
    have h := congrArg (tensorEquiv b a) h
    rw [tensorEquiv_mul_of_left, tensorEquiv_mul_of_right, tensorEquiv_one, mul_one, one_mul] at h
    have h' : (⟨_, mul_mem_summand (z b).2 y.2⟩ : summand b a) =
        ⟨_, mul_mem_summand y.2 (z a).2⟩ := (tensorEquiv b a).injective (by
      rw [tensorEquiv_mul_of_left, tensorEquiv_mul_of_right, h, mul_comm])
    exact congrArg Subtype.val h'

/-- The sum of a compatible family is central. -/
theorem sum_coe_mem_center {z : ∀ a : Matching n, summand a a}
    (hz : ∀ a b, a ≠ b →
      (z a : ArcAlgebra n) * (1 : summand a b) = ((1 : summand a b) : ArcAlgebra n) * z b) :
    ∑ a, (z a : ArcAlgebra n) ∈ Subring.center (ArcAlgebra n) := by
  refine Subring.mem_center_iff.2 fun x => ?_
  rw [← sum_coe_one_mul_mul_coe_one x]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ =>
    (sum_coe_mul_comm hz ⟨_, coe_one_mul_mul_coe_one_mem b a x⟩).symm

/-- The part in `_a(Hⁿ)_a` of the sum of a family is its member at `a`. -/
theorem coe_one_mul_sum_mul_coe_one (z : ∀ a : Matching n, summand a a) (a : Matching n) :
    ((1 : summand a a) : ArcAlgebra n) * (∑ c, (z c : ArcAlgebra n)) * (1 : summand a a) =
      z a := by
  have h : ((1 : summand a a) : ArcAlgebra n) * (∑ c, (z c : ArcAlgebra n)) = z a := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_eq_single a fun c hc =>
      mul_eq_zero_of_ne (1 : summand a a).2 (z c).2 hc.symm).trans (coe_one_mul (z a))
  rw [h, mul_coe_one]

end Published3.ArcAlgebra
