import Canon.Lemmas.Lie.AssociatorAxioms
import Canon.Lemmas.Lie.TensorPower

/-!
# The terms of the hexagon relations in `U(g)^{⊗ 3}[[ℏ]]`

Lemmas on the series that occur in the two hexagon relations
`(Δ ⊗ id)(R) = Φ³¹² · R₁₃ · (Φ¹³²)⁻¹ · R₂₃ · Φ` and
`(id ⊗ Δ)(R) = (Φ²³¹)⁻¹ · R₁₃ · Φ²¹³ · R₁₂ · Φ⁻¹` for `R = exp(ℏ t / 2)`.

* The permutations of the three tensor factors are cabling maps, and they act on pure tensors
  by permuting the factors (`UniversalEnvelopingAlgebra.legs_equiv_tprod`).
* `PowerSeries.coeff_one_mul_mul_mul_mul` and
  `UniversalEnvelopingAlgebra.coeff_one_eq_of_map_expHalf_eq_mul`: the coefficient of `ℏ` of a
  product of five series, and of a relation of the shape of a hexagon relation.
* `PowerSeries.commute_of_halfExp_add`: two elements commute when their exponential series
  satisfy the exponential law.
* `UniversalEnvelopingAlgebra.coeff_one_single_mul_inv`: the coefficient of `ℏ` of the series
  `c ⊗ 1 ⊗ c⁻¹`.
-/

open scoped TensorProduct

/-- In a monoid, `x = p · y · u` for invertible `p` and `u` exactly when `p⁻¹ · x · u⁻¹ = y`. -/
theorem Units.eq_val_mul_mul_val_iff {M : Type*} [Monoid M] (p u : Mˣ) (x y : M) :
    x = ↑p * y * ↑u ↔ ↑p⁻¹ * x * ↑u⁻¹ = y := by
  constructor
  · rintro rfl
    simp [mul_assoc]
  · rintro rfl
    simp [mul_assoc]

namespace PowerSeries

variable {A B : Type*} [Ring A] [Ring B]

/-- The coefficient of degree one of a product of five series with constant coefficient `1` is
the sum of their coefficients of degree one. -/
theorem coeff_one_mul_mul_mul_mul {P₁ P₂ P₃ P₄ P₅ : PowerSeries A} (h₁ : constantCoeff P₁ = 1)
    (h₂ : constantCoeff P₂ = 1) (h₃ : constantCoeff P₃ = 1) (h₄ : constantCoeff P₄ = 1)
    (h₅ : constantCoeff P₅ = 1) :
    coeff 1 (P₁ * P₂ * P₃ * P₄ * P₅) =
      coeff 1 P₁ + coeff 1 P₂ + coeff 1 P₃ + coeff 1 P₄ + coeff 1 P₅ := by
  have h₁₂ : constantCoeff (P₁ * P₂) = 1 := by rw [map_mul, h₁, h₂, mul_one]
  have h₁₃ : constantCoeff (P₁ * P₂ * P₃) = 1 := by rw [map_mul, h₁₂, h₃, mul_one]
  have h₁₄ : constantCoeff (P₁ * P₂ * P₃ * P₄) = 1 := by rw [map_mul, h₁₃, h₄, mul_one]
  rw [coeff_one_mul_of_constantCoeff_eq_one h₁₄ h₅, coeff_one_mul_of_constantCoeff_eq_one h₁₃ h₄,
    coeff_one_mul_of_constantCoeff_eq_one h₁₂ h₃, coeff_one_mul_of_constantCoeff_eq_one h₁ h₂]

/-- A homomorphism of rings, applied to the coefficients, keeps the constant coefficient `1`. -/
theorem constantCoeff_map_eq_one (f : A →+* B) {P : PowerSeries A} (h : constantCoeff P = 1) :
    constantCoeff (map f P) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h,
    map_one]

/-- The coefficient of degree two of a product of two series. -/
theorem coeff_two_mul_eq (P Q : PowerSeries A) :
    coeff 2 (P * Q) = coeff 0 P * coeff 2 Q + coeff 1 P * coeff 1 Q + coeff 2 P * coeff 0 Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]

variable (k : Type*) [CommRing k] [Algebra ℚ k] [Algebra k A]

/-- The coefficient of degree two of `exp(ℏ a / 2) · P · exp(ℏ b / 2)` for a series `P` with
constant coefficient `1` and no term of degree one. -/
theorem coeff_two_halfExp_mul_mul (a b : A) {P : PowerSeries A} (h0 : coeff 0 P = 1)
    (h1 : coeff 1 P = 0) :
    coeff 2 (halfExp k a * P * halfExp k b) =
      algebraMap ℚ k (1 / 8) • a ^ 2 + coeff 2 P + algebraMap ℚ k (1 / 8) • b ^ 2 +
        algebraMap ℚ k (1 / 4) • (a * b) := by
  have ca0 : ∀ x : A, coeff 0 (halfExp k x) = 1 := fun x => by
    rw [coeff_halfExp]
    simp
  have ca1 : ∀ x : A, coeff 1 (halfExp k x) = algebraMap ℚ k (1 / 2) • x := fun x => by
    rw [coeff_halfExp]
    simp
  have ca2 : ∀ x : A, coeff 2 (halfExp k x) = algebraMap ℚ k (1 / 8) • x ^ 2 := fun x => by
    rw [coeff_halfExp]
    norm_num [Nat.factorial]
  have e0 : coeff 0 (halfExp k a * P) = 1 := by
    rw [coeff_mul]
    simp [ca0, h0]
  have e1 : coeff 1 (halfExp k a * P) = algebraMap ℚ k (1 / 2) • a := by
    rw [coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, ca0, ca1, h0, h1]
  have e2 : coeff 2 (halfExp k a * P) = coeff 2 P + algebraMap ℚ k (1 / 8) • a ^ 2 := by
    rw [coeff_two_mul_eq, ca0, ca1, ca2, h0, h1]
    simp
  rw [coeff_two_mul_eq, e0, e1, e2, ca0, ca1, ca2, smul_mul_smul_comm, ← map_mul]
  norm_num
  abel

/-- If `exp(ℏ (a + b) / 2) = exp(ℏ a / 2) · exp(ℏ b / 2)`, then `a` and `b` commute. -/
theorem commute_of_halfExp_add {a b : A} (h : halfExp k (a + b) = halfExp k a * halfExp k b) :
    Commute a b := by
  have h2 := congrArg (coeff 2) h
  rw [← mul_one (halfExp k a), coeff_two_halfExp_mul_mul k a b (P := 1) (by simp) (by simp),
    coeff_halfExp] at h2
  have h5 := congrArg (fun z => algebraMap ℚ k 8 • z) h2
  simp only [smul_smul, smul_add, ← map_mul] at h5
  norm_num [Nat.factorial] at h5
  rw [map_ofNat, two_smul, pow_two, pow_two, pow_two, add_mul, mul_add, mul_add] at h5
  have h6 : a * b + b * a = a * b + a * b := by
    have h7 := sub_eq_zero.2 h5
    rw [← sub_eq_zero, ← h7]
    abel
  exact (add_left_cancel h6).symm

end PowerSeries

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The map `X ↦ X³¹²` of the third tensor power, which moves the first factor to the third
place, the second to the first and the third to the second, is a cabling map. -/
theorem legs_finRotate_symm :
    legs k g (finRotate 3).symm.toEmbedding =
      tensorPowerMap k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3)) :=
  legs_eq_pull k g _ _ (by decide)

/-- The map `X ↦ X²³¹` of the third tensor power, which moves the first factor to the second
place, the second to the third and the third to the first, is a cabling map. -/
theorem legs_finRotate :
    legs k g (finRotate 3).toEmbedding =
      tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) :=
  legs_eq_pull k g _ _ (by decide)

/-- The map `X ↦ X¹³²` of the third tensor power, which exchanges the last two factors, is a
cabling map. -/
theorem legs_swap_one_two :
    legs k g (Equiv.swap (1 : Fin 3) 2).toEmbedding =
      tensorPowerMap k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3)) :=
  legs_eq_pull k g _ _ (by decide)

/-- The map `X ↦ X²¹³` of the third tensor power, which exchanges the first two factors, is a
cabling map. -/
theorem legs_swap_zero_one :
    legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) :=
  legs_eq_pull k g _ _ (by decide)

/-- Moving the tensor factors along a permutation `σ` of the indices, on a pure tensor: the
factor `i` of the result is the factor `σ⁻¹ i` of the pure tensor, that is, the factor `j` of the
pure tensor has gone to the place `σ j`. -/
theorem legs_equiv_tprod {n : ℕ} (σ : Equiv.Perm (Fin n))
    (a : Fin n → UniversalEnvelopingAlgebra k g) :
    legs k g σ.toEmbedding (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (fun i => a (σ.symm i)) := by
  rw [legs_eq_pull k g σ.toEmbedding (fun c => some (σ.symm c))
    (fun i j => by rw [Option.some_inj, Equiv.symm_apply_eq]; exact eq_comm)]
  exact pull_equiv_tprod k g σ.symm a

/-- A series placed in one tensor factor and moved along an injection of the indices is the
series placed in the image factor. -/
theorem map_legs_map_singleAlgHom {m n : ℕ} (e : Fin m ↪ Fin n) (i : Fin m)
    (c : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (legs k g e).toRingHom
        (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin m => UniversalEnvelopingAlgebra k g) i).toRingHom c) =
      PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) (e i)).toRingHom c := by
  ext d
  simp only [PowerSeries.coeff_map]
  exact legs_singleAlgHom k g e i _

section Linearisation

variable [Algebra ℚ k]

/-- The coefficient of `ℏ` of a relation of the shape of a hexagon relation,
`c(R) = f₁(P₁) · e₁(R) · f₂(P₂) · e₂(R) · P₃` with `R = exp(ℏ t / 2)`, homomorphisms applied to
the coefficients and series `P₁`, `P₂`, `P₃` with constant coefficient `1`. -/
theorem coeff_one_eq_of_map_expHalf_eq_mul (t : g ⊗[k] g)
    (c e₁ e₂ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
    (f₁ f₂ : (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
    {P₁ P₂ P₃ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h₁ : PowerSeries.constantCoeff P₁ = 1) (h₂ : PowerSeries.constantCoeff P₂ = 1)
    (h₃ : PowerSeries.constantCoeff P₃ = 1)
    (h : PowerSeries.map c.toRingHom (expHalf k g t) =
      PowerSeries.map f₁.toRingHom P₁ * PowerSeries.map e₁.toRingHom (expHalf k g t) *
        PowerSeries.map f₂.toRingHom P₂ * PowerSeries.map e₂.toRingHom (expHalf k g t) * P₃) :
    algebraMap ℚ k (1 / 2) • c (legPair k g 2 0 1 t) =
      f₁ (PowerSeries.coeff 1 P₁) + algebraMap ℚ k (1 / 2) • e₁ (legPair k g 2 0 1 t) +
        f₂ (PowerSeries.coeff 1 P₂) + algebraMap ℚ k (1 / 2) • e₂ (legPair k g 2 0 1 t) +
        PowerSeries.coeff 1 P₃ := by
  have hR : PowerSeries.constantCoeff (expHalf k g t) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_expHalf]
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [PowerSeries.coeff_one_mul_mul_mul_mul (PowerSeries.constantCoeff_map_eq_one _ h₁)
    (PowerSeries.constantCoeff_map_eq_one _ hR) (PowerSeries.constantCoeff_map_eq_one _ h₂)
    (PowerSeries.constantCoeff_map_eq_one _ hR) h₃] at h1
  simpa only [PowerSeries.coeff_map, coeff_one_expHalf, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_smul] using h1

end Linearisation

section Character

variable {k g}

/-- The value of a character of the tensor power on `(a ⊗ b)_{ij}` is the product of the values
of the characters of the factors `i` and `j` at `a` and `b`. -/
theorem tensorChar_legPair_tmul_pure {R : Type*} [CommRing R] [Algebra k R] (n : ℕ)
    (χ : Fin n → g →ₗ[k] R) (hχ : ∀ i, ∀ x y : g, χ i ⁅x, y⁆ = 0) (i j : Fin n) (a b : g) :
    tensorChar n χ hχ (legPair k g n i j (a ⊗ₜ[k] b)) = χ i a * χ j b := by
  rw [legPair_tmul, map_mul, tensorChar_legι, tensorChar_legι]

end Character

section Single

/-- The series `c ⊗ 1 ⊗ c⁻¹` has constant coefficient `1` when `c` has. -/
theorem constantCoeff_single_mul_inv (c : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ)
    (hc : PowerSeries.constantCoeff (c : PowerSeries (UniversalEnvelopingAlgebra k g)) = 1) :
    PowerSeries.constantCoeff
      ((Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0).toRingHom).toMonoidHom c *
        (Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2).toRingHom).toMonoidHom c)⁻¹ :
        (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = 1 := by
  rw [Units.val_mul, map_mul, ← map_inv]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [PowerSeries.constantCoeff_map_eq_one _ hc, PowerSeries.constantCoeff_map_eq_one _
    (PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one c hc), mul_one]

/-- The coefficient of `ℏ` of the series `c ⊗ 1 ⊗ c⁻¹`, for `c = 1 + ℏ x + ⋯`, is
`x ⊗ 1 ⊗ 1 - 1 ⊗ 1 ⊗ x`. -/
theorem coeff_one_single_mul_inv (c : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ)
    (hc : PowerSeries.constantCoeff (c : PowerSeries (UniversalEnvelopingAlgebra k g)) = 1) :
    PowerSeries.coeff 1
      ((Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0).toRingHom).toMonoidHom c *
        (Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2).toRingHom).toMonoidHom c)⁻¹ :
        (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0
          (PowerSeries.coeff 1 (c : PowerSeries (UniversalEnvelopingAlgebra k g))) -
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2
          (PowerSeries.coeff 1 (c : PowerSeries (UniversalEnvelopingAlgebra k g))) := by
  rw [Units.val_mul, ← map_inv]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [PowerSeries.coeff_one_mul_of_constantCoeff_eq_one
    (PowerSeries.constantCoeff_map_eq_one _ hc) (PowerSeries.constantCoeff_map_eq_one _
      (PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one c hc)),
    PowerSeries.coeff_map, PowerSeries.coeff_map,
    PowerSeries.coeff_one_inv_of_constantCoeff_eq_one c hc]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg]
  abel

end Single

end UniversalEnvelopingAlgebra
