import Canon.Associator.Drinfeld
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.KZAssociator.DegreeThree
import Canon.Lemmas.KZAssociator.Values
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.Lie.TensorPower

/-!
# Values of the Knizhnik–Zamolodchikov associator on two elements of an algebra

The series `KZ.phi` in two noncommuting variables is evaluated on two elements `a`, `b` of a
complex algebra by `Associator.eval`.  The value is `1` modulo terms of degree two, its term of
degree two is `-ζ(2) (a b - b a)`, its term of degree three is `-ζ(3) [a + b, [a, b]]`, it is
`1` when `a` and `b` commute, its coefficients lie in
every subalgebra that contains `a` and `b`, and its coefficient of degree `d` is homogeneous of
degree `d` in the pair `(a, b)`.  Algebra maps carry values to values, and exchanging `a` and `b`
inverts the value.

The last section computes the commutator `[t₁₂, t₂₃]`, which is `24` times the term of degree two
of the associator of a Lie algebra with a two-tensor `t`, for a Lie algebra of matrices: it does
not vanish for `𝔤𝔩₂` and `t = E₁₂ ⊗ E₂₁`.  It also computes `[t₁₂ + t₂₃, [t₁₂, t₂₃]]`, a multiple
of the term of degree three, which does not vanish for `𝔤𝔩₂` and
`t = (E₁₂ + E₂₁) ⊗ (E₁₁ - E₂₂)`.
-/

open PowerSeries

namespace KZAssociator

variable {S : Type*} [Ring S] [Algebra ℂ S]

/-- The coefficient of `T ^ d` in the value of the Knizhnik–Zamolodchikov associator on two
elements `a`, `b` of an algebra is the part of degree `d` of the series with `a` and `b` put for
the two letters. -/
theorem coeff_eval_phi (a b : S) (d : ℕ) :
    coeff d (Associator.eval KZ.phi a b) =
      FreeAlgebra.lift ℂ ![a, b]
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d
          (kzPhi (letter (0 : Fin 2)) (letter 1))) := by
  rw [Associator.eval, coeff_map, phi_eq_kzPhi]
  rfl

/-- The value of the associator on two elements begins with `1`. -/
theorem coeff_zero_eval_phi (a b : S) : coeff 0 (Associator.eval KZ.phi a b) = 1 := by
  rw [coeff_eval_phi, component_zero_kzPhi, map_one]

/-- The value of the associator on two elements has no term of degree one. -/
theorem coeff_one_eval_phi (a b : S) : coeff 1 (Associator.eval KZ.phi a b) = 0 := by
  rw [coeff_eval_phi, component_one_kzPhi, map_zero]

/-- The term of degree two of the value of the associator on `a`, `b` is `-ζ(2) (a b - b a)`,
with `ζ(2) = π ^ 2 / 6`. -/
theorem coeff_two_eval_phi (a b : S) :
    coeff 2 (Associator.eval KZ.phi a b) = -((Real.pi ^ 2 / 6 : ℝ) : ℂ) • (a * b - b * a) := by
  rw [coeff_eval_phi, component_two_kzPhi, map_smul, map_sub, map_mul, map_mul]
  simp [letter]

/-- The term of degree two of the value of the associator on `c₁ a`, `c₂ b` is
`-c₁ c₂ ζ(2) (a b - b a)`. -/
theorem coeff_two_eval_phi_smul_smul (c₁ c₂ : ℂ) (a b : S) :
    coeff 2 (Associator.eval KZ.phi (c₁ • a) (c₂ • b)) =
      -(c₁ * c₂ * ((Real.pi ^ 2 / 6 : ℝ) : ℂ)) • (a * b - b * a) := by
  rw [coeff_two_eval_phi, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c₂ c₁, ← smul_sub,
    smul_smul, neg_mul, mul_comm]

/-- The term of degree three of the value of the associator on `a`, `b` is
`-ζ(3) [a + b, [a, b]]`. -/
theorem coeff_three_eval_phi (a b : S) :
    coeff 3 (Associator.eval KZ.phi a b) =
      -riemannZeta 3 • ((a + b) * (a * b - b * a) - (a * b - b * a) * (a + b)) := by
  rw [coeff_eval_phi, component_three_kzPhi, li3_one, map_smul, map_add, map_sub, map_sub,
    map_mul, map_mul, map_mul, map_mul, map_sub, map_mul, map_mul]
  simp only [letter, FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  noncomm_ring

/-- The value of the associator on two commuting elements is `1`. -/
theorem eval_phi_of_commute {a b : S} (h : a * b = b * a) : Associator.eval KZ.phi a b = 1 := by
  ext d
  rw [coeff_eval_phi, apply_component_kzPhi_of_commute (FreeAlgebra.lift ℂ ![a, b]) (letter 0)
    (letter 1) (by simpa [letter] using h), coeff_one]

/-- Every noncommutative polynomial in two elements of a subalgebra lies in the subalgebra. -/
theorem lift_mem (S' : Subalgebra ℂ S) {a b : S} (ha : a ∈ S') (hb : b ∈ S')
    (x : FreeAlgebra ℂ (Fin 2)) : FreeAlgebra.lift ℂ ![a, b] x ∈ S' := by
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact S'.algebraMap_mem r
  | grade1 i =>
    rw [FreeAlgebra.lift_ι_apply]
    fin_cases i
    · exact ha
    · exact hb
  | mul x y hx hy =>
    rw [map_mul]
    exact S'.mul_mem hx hy
  | add x y hx hy =>
    rw [map_add]
    exact S'.add_mem hx hy

/-- The coefficients of the value of the associator on two elements of a subalgebra lie in the
subalgebra. -/
theorem coeff_eval_phi_mem (S' : Subalgebra ℂ S) {a b : S} (ha : a ∈ S') (hb : b ∈ S') (d : ℕ) :
    coeff d (Associator.eval KZ.phi a b) ∈ S' := by
  rw [coeff_eval_phi]
  exact lift_mem S' ha hb _

/-- On a noncommutative polynomial homogeneous of degree `d`, scaling the two elements put for
the letters by `c` multiplies the value by `c ^ d`. -/
theorem lift_smul_of_mem_gradedPart (c : ℂ) (a b : S) {d : ℕ} {x : FreeAlgebra ℂ (Fin 2)}
    (hx : x ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d) :
    FreeAlgebra.lift ℂ ![c • a, c • b] x = c ^ d • FreeAlgebra.lift ℂ ![a, b] x := by
  have h1 : ∀ m ∈ Submodule.span ℂ (Set.range (FreeAlgebra.ι ℂ (X := Fin 2))),
      FreeAlgebra.lift ℂ ![c • a, c • b] m = c • FreeAlgebra.lift ℂ ![a, b] m := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨i, rfl⟩ := hm
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      fin_cases i <;> rfl
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
    | smul r x _ hx => rw [map_smul, map_smul, hx, smul_comm]
  rw [FreeAlgebra.gradedPart] at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | mem_mul m hm i x _ hx =>
    rw [map_mul, map_mul, hx, h1 m hm, smul_mul_smul_comm, pow_succ']

/-- The coefficient of degree `d` of the value of the associator is homogeneous of degree `d`
in the pair of elements. -/
theorem coeff_eval_phi_smul (c : ℂ) (a b : S) (d : ℕ) :
    coeff d (Associator.eval KZ.phi (c • a) (c • b)) =
      c ^ d • coeff d (Associator.eval KZ.phi a b) := by
  rw [coeff_eval_phi, coeff_eval_phi]
  exact lift_smul_of_mem_gradedPart c a b (GradedCompletion.component_mem d _)

/-- Values of the associator are carried along by algebra maps: `F (φ(a, b)) = φ(F a, F b)`,
term by term. -/
theorem map_eval_phi {S' : Type*} [Ring S'] [Algebra ℂ S'] (F : S →ₐ[ℂ] S') (a b : S) :
    PowerSeries.map F.toRingHom (Associator.eval KZ.phi a b) =
      Associator.eval KZ.phi (F a) (F b) := by
  have h : F.comp (FreeAlgebra.lift ℂ ![a, b]) = FreeAlgebra.lift ℂ ![F a, F b] := by
    ext i
    fin_cases i <;> simp
  ext d
  rw [coeff_map, coeff_eval_phi, coeff_eval_phi, ← h]
  rfl

/-- Exchanging the two elements inverts the value of the associator: `φ(b, a) φ(a, b) = 1`. -/
theorem eval_phi_swap_mul (a b : S) :
    Associator.eval KZ.phi b a * Associator.eval KZ.phi a b = 1 := by
  have hσ : ∀ d, ∀ x ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d,
      FreeAlgebra.lift ℂ ![FreeAlgebra.ι ℂ (1 : Fin 2), FreeAlgebra.ι ℂ 0] x ∈
        FreeAlgebra.gradedPart ℂ (Fin 2) d := fun d x hx =>
    FreeAlgebra.lift_mem_of_mem_gradedPart (𝒜 := FreeAlgebra.gradedPart ℂ (Fin 2))
      (fun i => by fin_cases i <;> exact (letter _).2) d x hx
  have h0 : mapPart (FreeAlgebra.lift ℂ ![FreeAlgebra.ι ℂ (1 : Fin 2), FreeAlgebra.ι ℂ 0]) hσ 1
      (letter 0) = letter 1 := Subtype.ext (by simp [mapPart, letter])
  have h1 : mapPart (FreeAlgebra.lift ℂ ![FreeAlgebra.ι ℂ (1 : Fin 2), FreeAlgebra.ι ℂ 0]) hσ 1
      (letter 1) = letter 0 := Subtype.ext (by simp [mapPart, letter])
  have hcomp : (FreeAlgebra.lift ℂ ![a, b]).comp
      (FreeAlgebra.lift ℂ ![FreeAlgebra.ι ℂ (1 : Fin 2), FreeAlgebra.ι ℂ 0]) =
        FreeAlgebra.lift ℂ ![b, a] := by
    ext i
    fin_cases i <;> simp
  have key : kzPhi (letter (1 : Fin 2)) (letter 0) =
      GradedCompletion.map (FreeAlgebra.lift ℂ ![FreeAlgebra.ι ℂ (1 : Fin 2), FreeAlgebra.ι ℂ 0])
        hσ (kzPhi (letter (0 : Fin 2)) (letter 1)) := by
    rw [map_kzPhi, h0, h1]
  have hba : Associator.eval KZ.phi b a =
      PowerSeries.map (FreeAlgebra.lift ℂ ![a, b]).toRingHom
        ((kzPhi (letter (1 : Fin 2)) (letter 0) :
          GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
            PowerSeries (FreeAlgebra ℂ (Fin 2))) := by
    ext d
    rw [coeff_eval_phi, coeff_map, key, ← hcomp]
    exact congrArg (FreeAlgebra.lift ℂ ![a, b]) (GradedCompletion.component_map
      (FreeAlgebra.lift ℂ ![FreeAlgebra.ι ℂ (1 : Fin 2), FreeAlgebra.ι ℂ 0]) hσ d _).symm
  have hab : Associator.eval KZ.phi a b =
      PowerSeries.map (FreeAlgebra.lift ℂ ![a, b]).toRingHom
        ((kzPhi (letter (0 : Fin 2)) (letter 1) :
          GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
            PowerSeries (FreeAlgebra ℂ (Fin 2))) := by
    rw [Associator.eval, phi_eq_kzPhi]
  rw [hba, hab, ← map_mul, ← MulMemClass.coe_mul, kzPhi_swap_mul, OneMemClass.coe_one, map_one]

end KZAssociator

namespace UniversalEnvelopingAlgebra

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- For an associative algebra `M` with the commutator bracket and the tensor `t = a ⊗ b`, the
homomorphism from the third tensor power of the enveloping algebra to `M ⊗ M ⊗ M` given by the
identity of `M` in each factor sends `[t₁₂, t₂₃]` to `a ⊗ (b a - a b) ⊗ b`. -/
theorem tensorRep₃_legPair_commutator (M : Type*) [Ring M] [Algebra ℂ M] (a b : M) :
    tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : M →ₗ⁅ℂ⁆ M))
        (legPair ℂ M 3 0 1 (a ⊗ₜ[ℂ] b) * legPair ℂ M 3 1 2 (a ⊗ₜ[ℂ] b) -
          legPair ℂ M 3 1 2 (a ⊗ₜ[ℂ] b) * legPair ℂ M 3 0 1 (a ⊗ₜ[ℂ] b)) =
      a ⊗ₜ[ℂ] ((b * a - a * b) ⊗ₜ[ℂ] b) := by
  rw [map_sub, map_mul, map_mul, legPair_tmul, legPair_tmul, map_mul, map_mul,
    tensorRep₃_legι_zero, tensorRep₃_legι_one, tensorRep₃_legι_two, tensorRep₃_legι_one,
    UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  simp only [LieHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [← TensorProduct.tmul_sub, ← TensorProduct.sub_tmul]

/-- For `𝔤𝔩₂` and the tensor `t = E₁₂ ⊗ E₂₁` the commutator `[t₁₂, t₂₃]` is not zero. -/
theorem legPair_commutator_gl_two_ne_zero :
    legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 0 1
          (Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 0 (1 : ℂ)) *
        legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 1 2
          (Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 0 (1 : ℂ)) -
      legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 1 2
          (Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 0 (1 : ℂ)) *
        legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 0 1
          (Matrix.single 0 1 (1 : ℂ) ⊗ₜ[ℂ] Matrix.single 1 0 (1 : ℂ)) ≠ 0 := by
  intro h
  have h2 := tensorRep₃_legPair_commutator (Matrix (Fin 2) (Fin 2) ℂ)
    (Matrix.single 0 1 (1 : ℂ)) (Matrix.single 1 0 (1 : ℂ))
  rw [h, map_zero] at h2
  have h3 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℂ ℂ 0 1)
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℂ ℂ 1 1)
        (Matrix.entryLinearMap ℂ ℂ 1 0))) h2
  simp at h3

/-- For an associative algebra `M` with the commutator bracket and the tensor `t = a ⊗ b`, the
homomorphism from the third tensor power of the enveloping algebra to `M ⊗ M ⊗ M` given by the
identity of `M` in each factor sends `[t₁₂ + t₂₃, [t₁₂, t₂₃]]` to
`a² ⊗ [b, [b, a]] ⊗ b + a ⊗ [a, [b, a]] ⊗ b²`. -/
theorem tensorRep₃_legPair_double_commutator (M : Type*) [Ring M] [Algebra ℂ M] (a b : M) :
    tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : M →ₗ⁅ℂ⁆ M))
        ⁅legPair ℂ M 3 0 1 (a ⊗ₜ[ℂ] b) + legPair ℂ M 3 1 2 (a ⊗ₜ[ℂ] b),
          ⁅legPair ℂ M 3 0 1 (a ⊗ₜ[ℂ] b), legPair ℂ M 3 1 2 (a ⊗ₜ[ℂ] b)⁆⁆ =
      (a * a) ⊗ₜ[ℂ] ((b * (b * a - a * b) - (b * a - a * b) * b) ⊗ₜ[ℂ] b) +
        a ⊗ₜ[ℂ] ((a * (b * a - a * b) - (b * a - a * b) * a) ⊗ₜ[ℂ] (b * b)) := by
  have h01 : tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : M →ₗ⁅ℂ⁆ M))
      (legPair ℂ M 3 0 1 (a ⊗ₜ[ℂ] b)) = a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] (1 : M)) := by
    rw [legPair_tmul, map_mul, tensorRep₃_legι_zero, tensorRep₃_legι_one,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    simp only [LieHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have h12 : tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : M →ₗ⁅ℂ⁆ M))
      (legPair ℂ M 3 1 2 (a ⊗ₜ[ℂ] b)) = (1 : M) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] b) := by
    rw [legPair_tmul, map_mul, tensorRep₃_legι_one, tensorRep₃_legι_two,
      UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    simp only [LieHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have hc : tensorRep₃ (UniversalEnvelopingAlgebra.lift ℂ (LieHom.id : M →ₗ⁅ℂ⁆ M))
      (legPair ℂ M 3 0 1 (a ⊗ₜ[ℂ] b) * legPair ℂ M 3 1 2 (a ⊗ₜ[ℂ] b) -
        legPair ℂ M 3 1 2 (a ⊗ₜ[ℂ] b) * legPair ℂ M 3 0 1 (a ⊗ₜ[ℂ] b)) =
      a ⊗ₜ[ℂ] ((b * a - a * b) ⊗ₜ[ℂ] b) := tensorRep₃_legPair_commutator M a b
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul, map_add, hc, h01, h12]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, add_mul, mul_add]
  rw [add_sub_add_comm, ← TensorProduct.tmul_sub, ← TensorProduct.sub_tmul,
    ← TensorProduct.tmul_sub, ← TensorProduct.sub_tmul]

/-- For `𝔤𝔩₂` and the tensor `t = (E₁₂ + E₂₁) ⊗ (E₁₁ - E₂₂)` the element
`[t₁₂ + t₂₃, [t₁₂, t₂₃]]` is not zero. -/
theorem legPair_double_commutator_gl_two_ne_zero :
    ⁅legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 0 1
          ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] !![1, 0; 0, -1]) +
        legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 1 2
          ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] !![1, 0; 0, -1]),
      ⁅legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 0 1
          ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] !![1, 0; 0, -1]),
        legPair ℂ (Matrix (Fin 2) (Fin 2) ℂ) 3 1 2
          ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] !![1, 0; 0, -1])⁆⁆ ≠ 0 := by
  intro h
  have h2 := tensorRep₃_legPair_double_commutator (Matrix (Fin 2) (Fin 2) ℂ)
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) !![1, 0; 0, -1]
  rw [h, map_zero] at h2
  have h3 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℂ ℂ 0 1)
        (Matrix.entryLinearMap ℂ ℂ 0 0))) h2
  simp [Matrix.trace_fin_two] at h3
  norm_num at h3

end UniversalEnvelopingAlgebra
