/-
The duals of the modules `V_α` at the sixth root of unity.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SlTwo.Splits
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical

/-!
# The dual modules of the `V_α` at `r = 3`

The dual of `V_b` is `V_(-b)` when `b` is not an integer: there is an isomorphism that takes the
highest vector `v₀` to the coefficient of `v₂`
(`QuantumGroup.SemiRestricted.WeightRep.exists_dualIso`). The two pairings of `V_b` with `V_(-b)`
that such isomorphisms give, with the evaluation on either side, are equal
(`QuantumGroup.SemiRestricted.WeightRep.pairing_eq`).
-/

open CategoryTheory MonoidalCategory TensorProduct CGP PivotalCategoryB

namespace QuantumGroup.SemiRestricted.WeightRep

open UnrolledSl2 (rootQ)

variable {W : WeightRep 3}

/-- A vector of the dual module as a functional. -/
def functional (φ : (Wᘁ : WeightRep 3).obj.V) : W.obj.V →ₗ[ℂ] ℂ := φ

/-- The functional of a multiple. -/
theorem functional_smul (c : ℂ) (φ : (Wᘁ : WeightRep 3).obj.V) :
    functional (c • φ) = c • functional φ :=
  rfl

/-- The action of `F` on functionals. -/
theorem functional_F (φ : (Wᘁ : WeightRep 3).obj.V) (x : W.obj.V) :
    functional ((Wᘁ : WeightRep 3).obj.ρ (QuantumSlTwo.F _) φ) x =
      -functional φ (W.obj.ρ (QuantumSlTwo.K _) (W.obj.ρ (QuantumSlTwo.F _) x)) := by
  have h : HopfAlgebra.antipode ℂ (QuantumSlTwo.F (rootQ 3)) =
      -(QuantumSlTwo.K _ * QuantumSlTwo.F _) :=
    congrArg MulOpposite.unop (QuantumSlTwo.antipodeAlgHom_F _)
  change functional φ (W.obj.ρ (HopfAlgebra.antipode ℂ (QuantumSlTwo.F (rootQ 3))) x) = _
  rw [h, map_neg, map_mul, LinearMap.neg_apply, map_neg]
  rfl

/-- The action of `E` on functionals. -/
theorem functional_E (φ : (Wᘁ : WeightRep 3).obj.V) (x : W.obj.V) :
    functional ((Wᘁ : WeightRep 3).obj.ρ (QuantumSlTwo.E _) φ) x =
      -functional φ (W.obj.ρ (QuantumSlTwo.E _) (W.obj.ρ (QuantumSlTwo.Kinv _) x)) := by
  have h : HopfAlgebra.antipode ℂ (QuantumSlTwo.E (rootQ 3)) =
      -(QuantumSlTwo.E _ * QuantumSlTwo.Kinv _) :=
    congrArg MulOpposite.unop (QuantumSlTwo.antipodeAlgHom_E _)
  change functional φ (W.obj.ρ (HopfAlgebra.antipode ℂ (QuantumSlTwo.E (rootQ 3))) x) = _
  rw [h, map_neg, map_mul, LinearMap.neg_apply, map_neg]
  rfl

/-- The action of `K` on functionals. -/
theorem functional_K (φ : (Wᘁ : WeightRep 3).obj.V) (x : W.obj.V) :
    functional ((Wᘁ : WeightRep 3).obj.ρ (QuantumSlTwo.K _) φ) x =
      functional φ (W.obj.ρ (QuantumSlTwo.Kinv _) x) := by
  have h : HopfAlgebra.antipode ℂ (QuantumSlTwo.K (rootQ 3)) = QuantumSlTwo.Kinv _ :=
    congrArg MulOpposite.unop (QuantumSlTwo.antipodeAlgHom_K _)
  change functional φ (W.obj.ρ (HopfAlgebra.antipode ℂ (QuantumSlTwo.K (rootQ 3))) x) = _
  rw [h]

variable {a b : ℂ}

/-- Functionals that agree on the basis are equal. -/
theorem functional_ext {φ ψ : ((typical 3 b)ᘁ : WeightRep 3).obj.V}
    (h : ∀ s, functional φ (vec b s) = functional ψ (vec b s)) : φ = ψ := by
  refine LinearMap.ext fun u => ?_
  change functional φ u = functional ψ u
  obtain ⟨x, y, z, rfl⟩ := eq_sum_vec u
  simp only [map_add, map_smul, h]

/-- The functional that gives the coefficient of `v₂`. -/
noncomputable def lastCoord (b : ℂ) : ((typical 3 b)ᘁ : WeightRep 3).obj.V :=
  (LinearMap.proj 2 : (Fin 3 → ℂ) →ₗ[ℂ] ℂ)

/-- The coefficient of `v₂` in a basis vector. -/
theorem functional_lastCoord (b : ℂ) (s : Fin 3) :
    functional (lastCoord b) (vec b s) = if s = 2 then 1 else 0 := by
  change (Pi.single s 1 : Fin 3 → ℂ) 2 = _
  simp [Pi.single_apply, eq_comm]

/-- The coefficient of `v₂` is a highest vector of the dual module. -/
theorem E_lastCoord :
    ((typical 3 b)ᘁ : WeightRep 3).obj.ρ (QuantumSlTwo.E _) (lastCoord b) = 0 := by
  refine functional_ext fun s => ?_
  rw [functional_E, Kinv_apply (K_vec b s), map_smul, map_smul]
  change _ = 0
  fin_cases s
  · simp [E_vec_zero]
  · simp [E_vec_one, functional_lastCoord]
  · simp [E_vec_two, functional_lastCoord]

/-- The weight of the coefficient of `v₂` is that of the highest vector of `V_(-b)`. -/
theorem K_lastCoord (h : a + b = 0) :
    ((typical 3 b)ᘁ : WeightRep 3).obj.ρ (QuantumSlTwo.K _) (lastCoord b) =
      qPow 3 (a + 2) • lastCoord b := by
  refine functional_ext fun s => ?_
  rw [functional_K, Kinv_apply (K_vec b s), map_smul, functional_smul, LinearMap.smul_apply,
    functional_lastCoord]
  fin_cases s
  · simp
  · simp
  · simp
    congr 1
    linear_combination -h

/-- The pairing that a morphism to the dual module gives, on vectors. -/
theorem evaluation_apply {V : WeightRep 3} (f : V ⟶ (Wᘁ : WeightRep 3)) (y : V.obj.V)
    (x : W.obj.V) : (f ▷ W ≫ ε_ W (Wᘁ : WeightRep 3)).hom.1 (y ⊗ₜ[ℂ] x) =
      functional (f.hom.1 y) x := by
  rfl

/-- The pairing with the evaluation on the other side, on vectors. -/
theorem pivotal_evaluation_apply {V : WeightRep 3} (f : W ⟶ (Vᘁ : WeightRep 3)) (y : V.obj.V)
    (x : W.obj.V) : (V ◁ f ≫ (pivotalIso V).hom ▷ (Vᘁ : WeightRep 3) ≫
        ε_ (Vᘁ : WeightRep 3) ((Vᘁ : WeightRep 3)ᘁ : WeightRep 3)).hom.1 (y ⊗ₜ[ℂ] x) =
      functional (f.hom.1 x) (V.obj.ρ (QuantumSlTwo.Kinv _ ^ (3 - 1)) y) := by
  rfl

section Values

variable {f : typical 3 a ⟶ ((typical 3 b)ᘁ : WeightRep 3)} (hf : f.hom.1 (vec a 0) = lastCoord b)

include hf

/-- The functional of `v₁` when `v₀` gives the coefficient of `v₂`. -/
theorem functional_vec_one (s : Fin 3) :
    functional (f.hom.1 (vec a 1)) (vec b s) = if s = 1 then -qPow 3 (b - 2) else 0 := by
  rw [← F_vec_zero, map_rho, hf, functional_F]
  fin_cases s
  · simp [F_vec_zero, K_vec, functional_lastCoord]
  · simp [F_vec_one, K_vec, functional_lastCoord]
    congr 1
    ring
  · simp [F_vec_two]

/-- The functional of `v₂` when `v₀` gives the coefficient of `v₂`. -/
theorem functional_vec_two (s : Fin 3) :
    functional (f.hom.1 (vec a 2)) (vec b s) =
      if s = 0 then qPow 3 b * qPow 3 (b - 2) else 0 := by
  rw [← F_vec_one, map_rho, functional_F]
  fin_cases s
  · simp [F_vec_zero, K_vec, functional_vec_one hf]
  · simp [F_vec_one, K_vec, functional_vec_one hf]
  · simp [F_vec_two]

end Values

/-- Morphisms from `V_a ⊗ V_b` that agree on the products of basis vectors are equal. -/
theorem hom_ext_tensor {f g : typical 3 a ⊗ typical 3 b ⟶ W}
    (h : ∀ p s, f.hom.1 (vec a p ⊗ₜ[ℂ] vec b s) = g.hom.1 (vec a p ⊗ₜ[ℂ] vec b s)) : f = g := by
  refine ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (TensorProduct.ext' fun x y => ?_))
  obtain ⟨x₀, x₁, x₂, rfl⟩ := eq_sum_vec x
  obtain ⟨y₀, y₁, y₂, rfl⟩ := eq_sum_vec y
  simp only [tmul_add, add_tmul, tmul_smul, ← smul_tmul', map_add, map_smul, h]

/-- The pairings of `V_b` with `V_a` that the two isomorphisms with the duals give are equal. -/
theorem pairing_eq {f : typical 3 a ⟶ ((typical 3 b)ᘁ : WeightRep 3)}
    {g : typical 3 b ⟶ ((typical 3 a)ᘁ : WeightRep 3)} (h : a + b = 0)
    (hf : f.hom.1 (vec a 0) = lastCoord b) (hg : g.hom.1 (vec b 0) = lastCoord a) :
    g ▷ typical 3 a ≫ ε_ (typical 3 a) ((typical 3 a)ᘁ : WeightRep 3) =
      typical 3 b ◁ f ≫ (pivotalIso (typical 3 b)).hom ▷ ((typical 3 b)ᘁ : WeightRep 3) ≫
        ε_ ((typical 3 b)ᘁ : WeightRep 3) (((typical 3 b)ᘁ : WeightRep 3)ᘁ : WeightRep 3) := by
  refine hom_ext_tensor fun p s => ?_
  rw [evaluation_apply, pivotal_evaluation_apply]
  have hK : (typical 3 b).obj.ρ (QuantumSlTwo.Kinv _ ^ (3 - 1)) (vec b p) =
      (qPow 3 (-(b + 2 - 2 * (p : ℕ))) * qPow 3 (-(b + 2 - 2 * (p : ℕ)))) • vec b p := by
    rw [show 3 - 1 = 2 from rfl, pow_two, map_mul, Module.End.mul_apply, Kinv_apply (K_vec b p),
      map_smul, Kinv_apply (K_vec b p), smul_smul]
  rw [hK, map_smul]
  have h3 : qPow 3 3 = -1 := by exact_mod_cast qPow_cast_self (r := 3) three_ne_zero
  have key : ∀ x y : ℂ, x = y + 6 → qPow 3 x = qPow 3 y := by
    rintro x y rfl
    rw [← qPow_mul_qPow, show (6 : ℂ) = 3 + 3 by norm_num, ← qPow_mul_qPow, h3]
    norm_num
  have hf1 := functional_vec_one hf
  have hf2 := functional_vec_two hf
  have hg1 := functional_vec_one hg
  have hg2 := functional_vec_two hg
  obtain rfl : b = -a := by linear_combination h
  fin_cases p <;> fin_cases s
  all_goals simp [hf, hg, functional_lastCoord, hf1, hf2, hg1, hg2, qPow_mul_qPow]
  · rw [← qPow_zero_eq_one 3]
    exact key _ _ (by ring)
  · congr 1
    ring
  · exact (key _ _ (by ring)).symm

/-- The dual of `V_b` is `V_a` for `a + b = 0`, when these are not integers. -/
theorem exists_dualIso (h : a + b = 0) (hb : ∀ z : ℤ, b ≠ z) :
    ∃ f : typical 3 a ≅ ((typical 3 b)ᘁ : WeightRep 3), f.hom.hom.1 (vec a 0) = lastCoord b := by
  obtain ⟨f, hf⟩ := exists_hom_vec E_lastCoord (K_lastCoord h)
  obtain ⟨d, hC, -⟩ := exists_isRelativeSpherical (r := 3)
  have ha : ∀ z : ℤ, a ≠ z := fun z hz => hb (-z) (by push_cast; linear_combination h - hz)
  have : IsIso f := hC.isIso_of_ne_zero (isGenericSimple_typical ha)
    (hC.isGenericSimple_rightDual (isGenericSimple_typical hb)) f fun h0 => by
      have h1 := functional_lastCoord b 2
      rw [← hf, h0] at h1
      exact one_ne_zero (h1.symm.trans rfl)
  exact ⟨asIso f, hf⟩

end QuantumGroup.SemiRestricted.WeightRep
