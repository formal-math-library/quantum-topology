import Canon.Published3.GroupTheory.CyclicProduct

/-!
# Hurwitz moves of a free product of cyclic groups

Homomorphisms from a free product of cyclic groups of order `k` are given by elements with trivial
`k`-th powers. The Hurwitz moves are given by their values on the generators, and they satisfy the
relations of the braid group.
-/

namespace Published3.CyclicProduct

variable {ι : Type*} {k : ℕ}

/-- The homomorphism with `x_a ↦ g a`, for elements `g a` of a group with `g a ^ k = 1`. -/
def lift {G : Type*} [Group G] (g : ι → G) (hg : ∀ a, g a ^ k = 1) : CyclicProduct ι k →* G :=
  Monoid.CoprodI.lift fun a => AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift k ⟨zmultiplesHom (Additive G) (Additive.ofMul (g a)), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hg, ofMul_one]⟩)

/-- The homomorphism `lift g hg` sends `x_a` to `g a`. -/
@[simp]
theorem lift_gen {G : Type*} [Group G] (g : ι → G) (hg : ∀ a, g a ^ k = 1) (a : ι) :
    lift g hg (gen a) = g a := by
  rw [gen, lift, Monoid.CoprodI.lift_of, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    Function.comp_apply, toAdd_ofAdd, ← Int.cast_one, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul,
    toMul_ofMul]

/-- Two automorphisms that agree on the generators are equal. -/
theorem aut_ext {f g : MulAut (CyclicProduct ι k)} (h : ∀ a, f (gen a) = g (gen a)) : f = g :=
  MulEquiv.toMonoidHom_injective (hom_ext h)

variable [DecidableEq ι]

/-- The Hurwitz move sends `x_a` to `x_a x_b x_a⁻¹`. -/
theorem twist_gen_left (a b : ι) :
    twist a b (gen a : CyclicProduct ι k) = gen a * gen b * (gen a)⁻¹ :=
  twistHom_gen_left a b

/-- The Hurwitz move sends `x_b` to `x_a`. -/
theorem twist_gen_right (a b : ι) : twist a b (gen b : CyclicProduct ι k) = gen a :=
  twistHom_gen_right a b

/-- The Hurwitz move fixes the other generators. -/
theorem twist_gen_of_ne {a b c : ι} (ha : c ≠ a) (hb : c ≠ b) :
    twist a b (gen c : CyclicProduct ι k) = gen c :=
  twistHom_gen_of_ne ha hb

/-- The Hurwitz moves of two disjoint pairs of factors commute. -/
theorem twist_comm {a b c d : ι} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (twist a b * twist c d : MulAut (CyclicProduct ι k)) = twist c d * twist a b := by
  have ha : twist c d (gen a : CyclicProduct ι k) = gen a := twist_gen_of_ne hac had
  have hb : twist c d (gen b : CyclicProduct ι k) = gen b := twist_gen_of_ne hbc hbd
  have hc : twist a b (gen c : CyclicProduct ι k) = gen c := twist_gen_of_ne hac.symm hbc.symm
  have hd : twist a b (gen d : CyclicProduct ι k) = gen d := twist_gen_of_ne had.symm hbd.symm
  refine aut_ext fun e => ?_
  rw [MulAut.mul_apply, MulAut.mul_apply]
  by_cases h1 : e = a
  · rw [h1, ha, twist_gen_left, map_mul, map_mul, map_inv, ha, hb]
  by_cases h2 : e = b
  · rw [h2, hb, twist_gen_right, ha]
  by_cases h3 : e = c
  · rw [h3, hc, twist_gen_left, map_mul, map_mul, map_inv, hc, hd]
  by_cases h4 : e = d
  · rw [h4, hd, twist_gen_right, hc]
  · rw [twist_gen_of_ne h1 h2, twist_gen_of_ne h3 h4, twist_gen_of_ne h1 h2]

/-- The Hurwitz moves of the pairs `a`, `b` and `b`, `c` satisfy the braid relation. -/
theorem twist_braid {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (twist a b * twist b c * twist a b : MulAut (CyclicProduct ι k)) =
      twist b c * twist a b * twist b c := by
  have ha : twist b c (gen a : CyclicProduct ι k) = gen a := twist_gen_of_ne hab hac
  have hc : twist a b (gen c : CyclicProduct ι k) = gen c := twist_gen_of_ne hac.symm hbc.symm
  refine aut_ext fun e => ?_
  simp only [MulAut.mul_apply]
  by_cases h1 : e = a
  · rw [h1, ha]
    simp only [twist_gen_left, twist_gen_right, map_mul, map_inv, ha, hc]
    group
  by_cases h2 : e = b
  · rw [h2]
    simp only [twist_gen_left, twist_gen_right, map_mul, map_inv, ha, hc]
  by_cases h3 : e = c
  · rw [h3, hc]
    simp only [twist_gen_right, ha]
  · rw [twist_gen_of_ne h1 h2, twist_gen_of_ne h2 h3, twist_gen_of_ne h1 h2, twist_gen_of_ne h2 h3]

end Published3.CyclicProduct
