/-
Embeddings of the modules `V_α` at the sixth root of unity into products of two.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SlTwo.Recoupling
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightRepSpherical

/-!
# Standard embeddings of the modules `V_α` at `r = 3`

A highest weight vector of a weight module gives a morphism from some `V_c`
(`QuantumGroup.SemiRestricted.WeightRep.exists_hom_vec`). The product `V_a ⊗ V_b` has the standard
highest weight vectors `QuantumGroup.SemiRestricted.WeightRep.standardVec` for `c = a + b + 2` and
for `c = a + b`, which give the standard embeddings of `V_c`.
-/

open CategoryTheory MonoidalCategory TensorProduct RelativeModular CGP

namespace QuantumGroup.SemiRestricted.WeightRep

open UnrolledSl2 (rootQ)

/-- The relation between `E` and `F` on an eigenvector of `K`. -/
theorem E_F_apply {W : WeightRep 3} {μ : ℂ} {u : W.obj.V}
    (hK : W.obj.ρ (QuantumSlTwo.K _) u = qPow 3 μ • u) :
    W.obj.ρ (QuantumSlTwo.E _) (W.obj.ρ (QuantumSlTwo.F _) u) =
      W.obj.ρ (QuantumSlTwo.F _) (W.obj.ρ (QuantumSlTwo.E _) u) +
        (qBrace 3 μ / qBrace 3 1) • u := by
  have h := LinearMap.congr_fun (congrArg W.obj.ρ (QuantumSlTwo.E_mul_F_sub_F_mul_E (rootQ 3))) u
  rw [map_sub, map_mul, map_mul, map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, hK, Kinv_apply hK, Module.End.mul_apply, Module.End.mul_apply, ← sub_smul,
    smul_smul] at h
  rw [← sub_eq_iff_eq_add', h]
  congr 1
  rw [div_eq_inv_mul]
  congr 2
  change qPow 3 1 - (qPow 3 1)⁻¹ = _
  rw [qBrace, qPow_neg_eq_inv]

/-- The operator `F` lowers the weight by `2`. -/
theorem K_F_apply {W : WeightRep 3} {μ : ℂ} {u : W.obj.V}
    (hK : W.obj.ρ (QuantumSlTwo.K _) u = qPow 3 μ • u) :
    W.obj.ρ (QuantumSlTwo.K _) (W.obj.ρ (QuantumSlTwo.F _) u) =
      qPow 3 (μ - 2) • W.obj.ρ (QuantumSlTwo.F _) u := by
  have h := LinearMap.congr_fun (congrArg W.obj.ρ (QuantumSlTwo.K_mul_F (rootQ 3))) u
  rw [map_mul, map_smul, map_mul, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    hK, map_smul, smul_smul] at h
  rw [h]
  congr 1
  rw [sub_eq_add_neg, ← qPow_mul_qPow, mul_comm, qPow_neg_eq_inv,
    show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, qPow_natCast_eq_pow]
  change _ * qPow 3 1 ^ (-2 : ℤ) = _
  rw [zpow_neg]
  rfl

/-- A highest weight vector gives a morphism from `V_c`. -/
theorem exists_hom_vec {c : ℂ} {W : WeightRep 3} {w : W.obj.V}
    (hE : W.obj.ρ (QuantumSlTwo.E _) w = 0)
    (hK : W.obj.ρ (QuantumSlTwo.K _) w = qPow 3 (c + 2) • w) :
    ∃ f : typical 3 c ⟶ W, f.hom.1 (vec c 0) = w := by
  let F := W.obj.ρ (QuantumSlTwo.F (rootQ 3))
  let T : (Fin 3 → ℂ) →ₗ[ℂ] W.obj.V := (Pi.basisFun ℂ (Fin 3)).constr ℂ ![w, F w, F (F w)]
  have hT : ∀ j, T (Pi.single j 1) = ![w, F w, F (F w)] j := fun j => by
    rw [← Pi.basisFun_apply]
    exact Module.Basis.constr_basis ..
  have hK1 := K_F_apply hK
  have hK2 := K_F_apply hK1
  have hE1 := E_F_apply hK
  rw [hE, map_zero, zero_add] at hE1
  have hE2 := E_F_apply hK1
  have hF3 : F (F (F w)) = 0 := by
    have h := LinearMap.congr_fun W.property.2.2 w
    simpa [pow_succ] using h
  let T' : (typical 3 c).obj.V →ₗ[ℂ] W.obj.V := T
  have h0 : T' (vec c 0) = w := hT 0
  have h1 : T' (vec c 1) = F w := hT 1
  have h2 : T' (vec c 2) = F (F w) := hT 2
  have ext : ∀ {f g : (typical 3 c).obj.V →ₗ[ℂ] W.obj.V}, f (vec c 0) = g (vec c 0) →
      f (vec c 1) = g (vec c 1) → f (vec c 2) = g (vec c 2) → f = g := fun {f g} e0 e1 e2 =>
    LinearMap.ext fun u => by
      obtain ⟨x, y, z, rfl⟩ := eq_sum_vec u
      simp only [map_add, map_smul, e0, e1, e2]
  refine ⟨ObjectProperty.homMk ⟨T', (hopfGenerators 3).isRepHom_of_comm (ext ?_ ?_ ?_)
    (ext ?_ ?_ ?_) (ext ?_ ?_ ?_)⟩, h0⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, E_vec_zero, h0, map_zero, hE]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, E_vec_one, map_smul, h0, h1, hE1]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, E_vec_two, map_smul, h1, h2, hE2, hE1, map_smul,
      ← add_smul]
    congr 1
    rw [← add_div]
    congr 1
    rw [show c + 2 - 2 = c by ring, qBrace_add_two, qBrace_add_one, qBrace, qPow_neg_eq_inv]
    ring
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, F_vec_zero, h0, h1]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, F_vec_one, h1, h2]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, F_vec_two, h2, map_zero, hF3]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, K_vec, map_smul, h0, hK]
    simp
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, K_vec, map_smul, h1, hK1]
    simp [F]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, K_vec, map_smul, h2, hK2]
    congr 2
    simp
    ring

open Classical in
/-- The standard highest weight vector of `V_a ⊗ V_b` that generates a copy of `V_c`, for
`c = a + b` and otherwise for `c = a + b + 2`. -/
noncomputable def standardVec (a b c : ℂ) : (typical 3 a ⊗ typical 3 b : WeightRep 3).obj.V :=
  if c = a + b then (qBrace 3 (a + 2) * qPow 3 (b + 2)) • (vec a 0 ⊗ₜ[ℂ] vec b 1) -
    qBrace 3 (b + 2) • (vec a 1 ⊗ₜ[ℂ] vec b 0)
  else vec a 0 ⊗ₜ[ℂ] vec b 0

variable {a b c : ℂ}

/-- The standard vector of the middle component. -/
theorem standardVec_mid (h : c = a + b) : standardVec a b c =
    (qBrace 3 (a + 2) * qPow 3 (b + 2)) • (vec a 0 ⊗ₜ[ℂ] vec b 1) -
      qBrace 3 (b + 2) • (vec a 1 ⊗ₜ[ℂ] vec b 0) :=
  if_pos h

/-- The standard vector of the highest component. -/
theorem standardVec_top (h : c = a + b + 2) : standardVec a b c = vec a 0 ⊗ₜ[ℂ] vec b 0 :=
  if_neg fun h' => by simp [h'] at h

/-- The standard vector is a highest weight vector. -/
theorem E_standardVec : (typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.E _)
    (standardVec a b c) = 0 := by
  rw [standardVec]
  split_ifs
  · rw [map_sub, map_smul, map_smul, E_tmul, E_tmul, E_vec_zero, E_vec_zero, E_vec_one, E_vec_one,
      zero_tmul, tmul_zero, add_zero, zero_add, K_vec, tmul_smul, smul_tmul_smul, smul_smul,
      smul_smul, ← sub_smul]
    convert zero_smul ℂ _ using 2
    simp
    ring
  · rw [E_tmul, E_vec_zero, E_vec_zero, tmul_zero, zero_tmul, add_zero]

/-- The weight of the standard vector. -/
theorem K_standardVec (h : c = a + b ∨ c = a + b + 2) :
    (typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.K _) (standardVec a b c) =
      qPow 3 (c + 2) • standardVec a b c := by
  obtain h | h := h
  · rw [standardVec_mid h, map_sub, map_smul, map_smul, K_tmul, K_tmul, K_vec, K_vec, K_vec, K_vec,
      smul_tmul_smul, smul_tmul_smul, qPow_mul_qPow, qPow_mul_qPow, smul_sub, smul_comm,
      smul_comm (qBrace 3 (b + 2))]
    congr 3 <;> simp [h] <;> ring
  · rw [standardVec_top h, K_tmul, K_vec, K_vec, smul_tmul_smul, qPow_mul_qPow, h]
    congr 2
    simp
    ring

/-- `{c + j}` is not zero when `c` is not an integer. -/
theorem qBrace_add_ne_zero (hc : ∀ z : ℤ, c ≠ z) (j : ℤ) : qBrace 3 (c + j) ≠ 0 := fun h => by
  obtain ⟨n, hn⟩ := (QBrace.eq_zero_iff three_ne_zero _).1 h
  exact hc (n * 3 - j) (by push_cast at hn ⊢; linear_combination hn)

/-- The coefficient of a product of basis vectors. -/
theorem exists_coord (a b : ℂ) (p q : Fin 3) :
    ∃ φ : (typical 3 a ⊗ typical 3 b : WeightRep 3).obj.V →ₗ[ℂ] ℂ, ∀ p' q',
      φ (vec a p' ⊗ₜ vec b q') = if p' = p ∧ q' = q then 1 else 0 := by
  refine ⟨LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj (φ := fun _ => ℂ) p)
    (LinearMap.proj (φ := fun _ => ℂ) q), fun p' q' => ?_⟩
  change (Pi.single p' 1 : Fin 3 → ℂ) p * (Pi.single q' 1 : Fin 3 → ℂ) q = _
  simp only [Pi.single_apply, eq_comm (a := p), eq_comm (a := q)]
  split_ifs <;> simp_all

/-- The standard highest weight vectors are not zero. -/
theorem standardVec_ne_zero (hb : ∀ z : ℤ, b ≠ z) : standardVec a b c ≠ 0 := by
  rw [standardVec]
  split_ifs
  · obtain ⟨φ, hφ⟩ := exists_coord a b 1 0
    intro h
    have h1 := congrArg φ h
    rw [map_sub, map_smul, map_smul, hφ, hφ, map_zero] at h1
    have := qBrace_add_ne_zero hb 2
    simp at h1
    exact this (by exact_mod_cast h1)
  · obtain ⟨φ, hφ⟩ := exists_coord a b 0 0
    intro h
    have h1 := congrArg φ h
    rw [hφ, map_zero] at h1
    simp at h1

/-- The degree of `V_c` is generic when `c` is not an integer. -/
theorem degree_notMem (hc : ∀ n : ℤ, c ≠ n) :
    ((c + (3 : ℕ) - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∉
      Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  rintro ⟨n, hn⟩
  rw [eq_comm, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hn
  obtain ⟨k, hk⟩ := hn
  refine hc (n - 2 * k - 2) ?_
  push_cast at hk ⊢
  rw [zsmul_eq_mul] at hk
  linear_combination hk

/-- The modules `V_c` with `c` not an integer are generic simple objects. -/
theorem isGenericSimple_typical (hc : ∀ n : ℤ, c ≠ n) :
    IsGenericSimple ℂ (hasDegree 3)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (typical 3 c) :=
  ⟨isSimple_typical (by norm_num) hc, _, degree_notMem hc, hasDegree_typical c⟩

end QuantumGroup.SemiRestricted.WeightRep
