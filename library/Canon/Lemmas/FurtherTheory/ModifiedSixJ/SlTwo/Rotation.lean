/-
Cyclically symmetric highest vectors in products of two modules `V_α` at the sixth root of unity.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.SlTwo.Duality

/-!
# Highest vectors and the cyclic isomorphisms at `r = 3`

The product `V_a ⊗ V_b` has the highest vectors
`QuantumGroup.SemiRestricted.WeightRep.splitVec` that generate copies of `V_c` for `c = a + b - 2`,
`c = a + b` and `c = a + b + 2`. For `a + a' = 0` and `c + c' = 0` the embedding of `V_c'` into
`V_a ⊗ V_b` and that of `V_a'` into `V_b ⊗ V_c` correspond to each other: lowering the first factor
of the one and the last factor of the other gives the same morphism `V_a' ⊗ V_c' ⟶ V_b`
(`QuantumGroup.SemiRestricted.WeightRep.rotate_splitVec`).

With its last factor lowered, the embedding of `V_a` into `V_c ⊗ V_(-b)` is a morphism
`V_a ⊗ V_b ⟶ V_c`, which takes the standard highest vector to `{c+1} {c+2} v₀`
(`QuantumGroup.SemiRestricted.WeightRep.lower_splitVec`).
-/

open CategoryTheory MonoidalCategory TensorProduct CGP PivotalCategoryB

namespace QuantumGroup.SemiRestricted.WeightRep

open UnrolledSl2 (rootQ)

variable {a b c : ℂ} {W : WeightRep 3}

/-! ### Lowering a factor -/

/-- The first factor of a split lowered, at a vector of the lowered factor. -/
theorem exists_contraction_left {A A' B D : WeightRep 3} (w : A' ⟶ (Aᘁ : WeightRep 3))
    (s : D ⟶ A ⊗ B) (v : A'.obj.V) :
    ∃ L : (A ⊗ B : WeightRep 3).obj.V →ₗ[ℂ] B.obj.V,
      (∀ x y, L (x ⊗ₜ[ℂ] y) = functional (w.hom.1 v) x • y) ∧
        ∀ u, (A' ◁ s ≫ (α_ A' A B).inv ≫ (w ▷ A ≫ ε_ A (Aᘁ : WeightRep 3)) ▷ B ≫
          (λ_ B).hom).hom.1 (v ⊗ₜ[ℂ] u) = L (s.hom.1 u) :=
  ⟨((α_ A' A B).inv ≫ (w ▷ A ≫ ε_ A (Aᘁ : WeightRep 3)) ▷ B ≫ (λ_ B).hom).hom.1 ∘ₗ
    TensorProduct.mk ℂ A'.obj.V (A ⊗ B : WeightRep 3).obj.V v, fun _ _ => rfl, fun _ => rfl⟩

/-- The last factor of a split lowered, at a vector of the lowered factor. -/
theorem exists_contraction_right {A B D D' : WeightRep 3} (w : D ⟶ (D'ᘁ : WeightRep 3))
    (s : A ⟶ B ⊗ D) (u : D'.obj.V) :
    ∃ R : (B ⊗ D : WeightRep 3).obj.V →ₗ[ℂ] B.obj.V,
      (∀ x y, R (x ⊗ₜ[ℂ] y) = functional (w.hom.1 y) u • x) ∧
        ∀ v, (s ▷ D' ≫ (α_ B D D').hom ≫ B ◁ (w ▷ D' ≫ ε_ D' (D'ᘁ : WeightRep 3)) ≫
          (ρ_ B).hom).hom.1 (v ⊗ₜ[ℂ] u) = R (s.hom.1 v) :=
  ⟨((α_ B D D').hom ≫ B ◁ (w ▷ D' ≫ ε_ D' (D'ᘁ : WeightRep 3)) ≫ (ρ_ B).hom).hom.1 ∘ₗ
    (TensorProduct.mk ℂ (B ⊗ D : WeightRep 3).obj.V D'.obj.V).flip u, fun _ _ => rfl, fun _ => rfl⟩

/-- Morphisms from `V_a ⊗ V_b` that agree at the products with the highest vector are equal. -/
theorem hom_ext_highest {f g : typical 3 a ⊗ typical 3 b ⟶ W}
    (h : ∀ s, f.hom.1 (vec a 0 ⊗ₜ[ℂ] vec b s) = g.hom.1 (vec a 0 ⊗ₜ[ℂ] vec b s)) : f = g := by
  have h0 : ∀ y, f.hom.1 (vec a 0 ⊗ₜ[ℂ] y) = g.hom.1 (vec a 0 ⊗ₜ[ℂ] y) := fun y => by
    obtain ⟨y₀, y₁, y₂, rfl⟩ := eq_sum_vec y
    simp only [tmul_add, tmul_smul, map_add, map_smul, h]
  have step : ∀ x : (typical 3 a).obj.V, ∀ μ : ℂ,
      (typical 3 a).obj.ρ (QuantumSlTwo.Kinv _) x = μ • x →
      (∀ y, f.hom.1 (x ⊗ₜ[ℂ] y) = g.hom.1 (x ⊗ₜ[ℂ] y)) →
      ∀ y, f.hom.1 ((typical 3 a).obj.ρ (QuantumSlTwo.F _) x ⊗ₜ[ℂ] y) =
        g.hom.1 ((typical 3 a).obj.ρ (QuantumSlTwo.F _) x ⊗ₜ[ℂ] y) := by
    intro x μ hx hxy y
    have e := F_tmul (V := typical 3 a) (W := typical 3 b) x y
    rw [hx, ← smul_tmul'] at e
    rw [← sub_eq_iff_eq_add'.2 e]
    simp only [map_sub, map_smul, map_rho, hxy]
  have h1 := step _ _ (Kinv_apply (K_vec a 0)) h0
  rw [F_vec_zero] at h1
  have h2 := step _ _ (Kinv_apply (K_vec a 1)) h1
  rw [F_vec_one] at h2
  exact hom_ext_tensor fun p s => by fin_cases p; exacts [h0 _, h1 _, h2 _]

/-- The value at `v₁` of a morphism from `V_c`. -/
theorem map_vec_one (f : typical 3 c ⟶ W) :
    f.hom.1 (vec c 1) = W.obj.ρ (QuantumSlTwo.F _) (f.hom.1 (vec c 0)) := by
  rw [← F_vec_zero, map_rho]

/-- The value at `v₂` of a morphism from `V_c`. -/
theorem map_vec_two (f : typical 3 c ⟶ W) : f.hom.1 (vec c 2) =
    W.obj.ρ (QuantumSlTwo.F _) (W.obj.ρ (QuantumSlTwo.F _) (f.hom.1 (vec c 0))) := by
  rw [← F_vec_one, map_rho, map_vec_one]

/-- The eigenvalue of `K⁻¹` at `v₂`. -/
theorem qPow_neg_weight_two (a : ℂ) :
    qPow 3 (-(a + 2 - 2 * ((2 : Fin 3) : ℕ))) = (qPow 3 a)⁻¹ * (qPow 3 1 - 1) := by
  rw [← qPow_three_two, ← qPow_neg_eq_inv, qPow_mul_qPow]
  congr 1
  simp
  ring

/-- The action of `F` on a product with a basis vector. -/
theorem F_vec_tmul (p : Fin 3) (y : (typical 3 b).obj.V) :
    (typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a p ⊗ₜ[ℂ] y) =
      qPow 3 (-(a + 2 - 2 * (p : ℕ))) • (vec a p ⊗ₜ[ℂ] (typical 3 b).obj.ρ (QuantumSlTwo.F _) y) +
        (typical 3 a).obj.ρ (QuantumSlTwo.F _) (vec a p) ⊗ₜ[ℂ] y := by
  rw [F_tmul, Kinv_apply (K_vec a p), ← smul_tmul']

/-- The coefficient of `v₂` in the first factor of `F u` and of `F (F u)`, for products `u` with a
basis vector. -/
theorem contraction_F
    {L : (typical 3 a ⊗ typical 3 b : WeightRep 3).obj.V →ₗ[ℂ] (typical 3 b).obj.V}
    (hL : ∀ p y, L (vec a p ⊗ₜ[ℂ] y) = (if p = 2 then (1 : ℂ) else 0) • y) :
    (∀ y, L ((typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a 0 ⊗ₜ[ℂ] y)) = 0) ∧
    (∀ y, L ((typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a 1 ⊗ₜ[ℂ] y)) = y) ∧
    (∀ y, L ((typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a 2 ⊗ₜ[ℂ] y)) =
      ((qPow 3 a)⁻¹ * (qPow 3 1 - 1)) • (typical 3 b).obj.ρ (QuantumSlTwo.F _) y) ∧
    (∀ y, L ((typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _)
      ((typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a 0 ⊗ₜ[ℂ] y))) = y) ∧
    (∀ y, L ((typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _)
      ((typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a 1 ⊗ₜ[ℂ] y))) =
      ((qPow 3 a)⁻¹ * qPow 3 1) • (typical 3 b).obj.ρ (QuantumSlTwo.F _) y) ∧
    (∀ y, L ((typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _)
      ((typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a 2 ⊗ₜ[ℂ] y))) =
      ((qPow 3 a)⁻¹ * (qPow 3 1 - 1)) ^ 2 •
        (typical 3 b).obj.ρ (QuantumSlTwo.F _) ((typical 3 b).obj.ρ (QuantumSlTwo.F _) y)) := by
  have h0 : ∀ y, (typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a 0 ⊗ₜ[ℂ] y) =
      ((qPow 3 a)⁻¹ * -qPow 3 1) • (vec a 0 ⊗ₜ[ℂ] (typical 3 b).obj.ρ (QuantumSlTwo.F _) y) +
      vec a 1 ⊗ₜ[ℂ] y := fun y => by rw [F_vec_tmul, F_vec_zero, qPow_neg_weight_zero]
  have h1 : ∀ y, (typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a 1 ⊗ₜ[ℂ] y) =
      (qPow 3 a)⁻¹ • (vec a 1 ⊗ₜ[ℂ] (typical 3 b).obj.ρ (QuantumSlTwo.F _) y) +
      vec a 2 ⊗ₜ[ℂ] y := fun y => by rw [F_vec_tmul, F_vec_one, qPow_neg_weight_one]
  have h2 : ∀ y, (typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.F _) (vec a 2 ⊗ₜ[ℂ] y) =
      ((qPow 3 a)⁻¹ * (qPow 3 1 - 1)) •
        (vec a 2 ⊗ₜ[ℂ] (typical 3 b).obj.ρ (QuantumSlTwo.F _) y) :=
    fun y => by rw [F_vec_tmul, F_vec_two, qPow_neg_weight_two, zero_tmul, add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y <;>
    simp only [h0, h1, h2, map_add, map_smul, hL, ↓reduceIte, Fin.reduceEq, zero_smul, one_smul,
      smul_zero, zero_add, add_zero, smul_smul]
  · module
  · rw [pow_two]

/-! ### The highest vectors -/

open Classical in
/-- The highest weight vector of `V_a ⊗ V_b` that generates a copy of `V_c`, for `c = a + b - 2`,
`c = a + b` and `c = a + b + 2`, and zero otherwise. -/
noncomputable def splitVec (a b c : ℂ) : (typical 3 a ⊗ typical 3 b : WeightRep 3).obj.V :=
  if c = a + b - 2 then
    (qBrace 3 (a + 1) * qBrace 3 (a + 2) * qPow 3 (b + 1) ^ 2) • (vec a 0 ⊗ₜ[ℂ] vec b 2) -
      (qBrace 3 (a + 1) * qBrace 3 (b + 1) * qPow 3 (b + 2)) • (vec a 1 ⊗ₜ[ℂ] vec b 1) +
      (qBrace 3 (b + 1) * qBrace 3 (b + 2)) • (vec a 2 ⊗ₜ[ℂ] vec b 0)
  else if c = a + b ∨ c = a + b + 2 then standardVec a b c else 0

/-- The vector of the lowest component. -/
theorem splitVec_low (h : c = a + b - 2) : splitVec a b c =
    (qBrace 3 (a + 1) * qBrace 3 (a + 2) * qPow 3 (b + 1) ^ 2) • (vec a 0 ⊗ₜ[ℂ] vec b 2) -
      (qBrace 3 (a + 1) * qBrace 3 (b + 1) * qPow 3 (b + 2)) • (vec a 1 ⊗ₜ[ℂ] vec b 1) +
      (qBrace 3 (b + 1) * qBrace 3 (b + 2)) • (vec a 2 ⊗ₜ[ℂ] vec b 0) :=
  if_pos h

/-- The vectors of the other two components are the standard ones. -/
theorem splitVec_standard (h : c = a + b ∨ c = a + b + 2) :
    splitVec a b c = standardVec a b c := by
  have h2 : c ≠ a + b - 2 := by
    rintro rfl
    obtain h | h := h
    · exact two_ne_zero (α := ℂ) (by linear_combination -h)
    · exact (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination -h)
  rw [splitVec, if_neg h2, if_pos h]

/-- There are no other components. -/
theorem splitVec_zero (h : c ≠ a + b - 2) (h' : ¬(c = a + b ∨ c = a + b + 2)) :
    splitVec a b c = 0 := by
  rw [splitVec, if_neg h, if_neg h']

/-- The vectors are highest vectors. -/
theorem E_splitVec :
    (typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.E _) (splitVec a b c) = 0 := by
  rw [splitVec]
  split_ifs
  · simp only [map_add, map_sub, map_smul, E_tmul, E_vec_zero, E_vec_one, E_vec_two, zero_tmul,
      tmul_zero, zero_add, K_vec, tmul_smul, ← smul_tmul', smul_add, smul_smul,
      qPow_weight_zero, qPow_weight_one, ← qPow_mul_qPow, qPow_three_two]
    match_scalars
    · linear_combination (qBrace 3 (a + 1) * qBrace 3 (a + 2) * qPow 3 b ^ 2 * qBrace 3 (b + 1) *
        (qBrace 3 1)⁻¹) * qPow_three_one_sq
    · ring
  · exact E_standardVec
  · exact map_zero _

/-- The weights of the vectors. -/
theorem K_splitVec : (typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.K _) (splitVec a b c) =
    qPow 3 (c + 2) • splitVec a b c := by
  by_cases h : c = a + b - 2
  · have hK : ∀ p s : Fin 3, (p : ℕ) + s = 2 →
        (typical 3 a ⊗ typical 3 b).obj.ρ (QuantumSlTwo.K _) (vec a p ⊗ₜ[ℂ] vec b s) =
          qPow 3 (c + 2) • (vec a p ⊗ₜ[ℂ] vec b s) := fun p s hps => by
      rw [K_tmul, K_vec, K_vec, smul_tmul_smul, qPow_mul_qPow, h]
      congr 2
      have : ((p : ℕ) : ℂ) + ((s : ℕ) : ℂ) = 2 := by exact_mod_cast hps
      linear_combination -2 * this
    rw [splitVec_low h]
    simp only [map_add, map_sub, map_smul, hK 0 2 rfl, hK 1 1 rfl, hK 2 0 rfl]
    module
  by_cases h' : c = a + b ∨ c = a + b + 2
  · rw [splitVec_standard h', K_standardVec h']
  · rw [splitVec_zero h h', map_zero, smul_zero]

/-- The embedding of `V_c` with the highest vector `splitVec a b c`. -/
theorem exists_split (a b c : ℂ) :
    ∃ s : typical 3 c ⟶ typical 3 a ⊗ typical 3 b, s.hom.1 (vec c 0) = splitVec a b c :=
  exists_hom_vec E_splitVec K_splitVec

/-- The highest vectors of the three components are not zero. -/
theorem splitVec_ne_zero (hb : ∀ z : ℤ, b ≠ z) (h : c = a + b - 2 ∨ c = a + b ∨ c = a + b + 2) :
    splitVec a b c ≠ 0 := by
  obtain h | h := h
  · obtain ⟨φ, hφ⟩ := exists_coord a b 2 0
    intro h0
    have h1 := congrArg φ h0
    rw [splitVec_low h] at h1
    simp only [map_add, map_sub, map_smul, hφ, map_zero] at h1
    have b1 : qBrace 3 (b + 1) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero hb 1
    have b2 : qBrace 3 (b + 2) ≠ 0 := by exact_mod_cast qBrace_add_ne_zero hb 2
    simp [b1, b2] at h1
  · rw [splitVec_standard h]
    exact standardVec_ne_zero hb

/-! ### The cyclic isomorphism -/

/-- For `a + a' = 0` and `c + c' = 0` the embeddings `V_c' ⟶ V_a ⊗ V_b` and `V_a' ⟶ V_b ⊗ V_c` with
the chosen highest vectors give the same morphism `V_a' ⊗ V_c' ⟶ V_b`. -/
theorem rotate_splitVec {a' c' : ℂ} (ha : a + a' = 0) (hc : c + c' = 0)
    {s : typical 3 c' ⟶ typical 3 a ⊗ typical 3 b} {s' : typical 3 a' ⟶ typical 3 b ⊗ typical 3 c}
    (hs : s.hom.1 (vec c' 0) = splitVec a b c') (hs' : s'.hom.1 (vec a' 0) = splitVec b c a')
    {w : typical 3 a' ⟶ ((typical 3 a)ᘁ : WeightRep 3)} (hw : w.hom.1 (vec a' 0) = lastCoord a)
    {u : typical 3 c ⟶ ((typical 3 c')ᘁ : WeightRep 3)} (hu : u.hom.1 (vec c 0) = lastCoord c') :
    typical 3 a' ◁ s ≫ (α_ _ _ _).inv ≫
        (w ▷ typical 3 a ≫ ε_ (typical 3 a) ((typical 3 a)ᘁ : WeightRep 3)) ▷ typical 3 b ≫
          (λ_ (typical 3 b)).hom =
      s' ▷ typical 3 c' ≫ (α_ _ _ _).hom ≫ typical 3 b ◁
        (u ▷ typical 3 c' ≫ ε_ (typical 3 c') ((typical 3 c')ᘁ : WeightRep 3)) ≫
          (ρ_ (typical 3 b)).hom := by
  refine hom_ext_highest fun t => ?_
  obtain ⟨L, hL, hL'⟩ := exists_contraction_left w s (vec a' 0)
  obtain ⟨R, hR, hR'⟩ := exists_contraction_right u s' (vec c' t)
  rw [hL', hR', hs']
  have hL0 : ∀ p (y : (typical 3 b).obj.V),
      L (vec a p ⊗ₜ[ℂ] y) = (if p = 2 then (1 : ℂ) else 0) • y :=
    fun p y => by rw [hL, hw, functional_lastCoord]
  obtain ⟨l0, l1, l2, l00, l11, l22⟩ := contraction_F hL0
  have qc' : qPow 3 c' = (qPow 3 c)⁻¹ := by
    rw [← qPow_neg_eq_inv]
    congr 1
    linear_combination hc
  have qc2 : qPow 3 (c' - 2) = (qPow 3 c)⁻¹ * -qPow 3 1 := by
    rw [← qPow_three_neg_two, ← qc', qPow_mul_qPow]
    rfl
  have hR0 : ∀ x, R (x ⊗ₜ[ℂ] vec c 0) = (if t = 2 then (1 : ℂ) else 0) • x := fun x => by
    rw [hR, hu, functional_lastCoord]
  have hR1 : ∀ x, R (x ⊗ₜ[ℂ] vec c 1) =
      (if t = 1 then (qPow 3 c)⁻¹ * qPow 3 1 else 0) • x := fun x => by
    rw [hR, functional_vec_one hu, qc2, mul_neg, neg_neg]
  have hR2 : ∀ x, R (x ⊗ₜ[ℂ] vec c 2) =
      (if t = 0 then (qPow 3 c)⁻¹ * ((qPow 3 c)⁻¹ * -qPow 3 1) else 0) • x := fun x => by
    rw [hR, functional_vec_two hu, qc2, qc']
  have hA : qPow 3 a ≠ 0 := QPow.ne_zero 3 a
  have hB : qPow 3 b ≠ 0 := QPow.ne_zero 3 b
  have w2 := qPow_three_one_sq
  have hw1 : qPow 3 1 - 1 ≠ 0 := by
    rw [← qPow_three_two]
    exact QPow.ne_zero 3 2
  have ht : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  by_cases h2 : a + b + c = 2
  · rw [splitVec_low (show c' = a + b - 2 by linear_combination hc - h2)] at hs
    rw [splitVec_low (show a' = b + c - 2 by linear_combination ha - h2)]
    have qc : qPow 3 c = (qPow 3 1 - 1) * ((qPow 3 a)⁻¹ * (qPow 3 b)⁻¹) := by
      rw [← qPow_three_two, ← qPow_neg_eq_inv, ← qPow_neg_eq_inv, qPow_mul_qPow, qPow_mul_qPow]
      congr 1
      linear_combination h2
    obtain rfl | rfl | rfl := ht t
    · simp [hs, hL0, hR0, hR1, hR2, ← qPow_mul_qPow, qPow_three_two, qc, qBrace_add_one,
        qBrace_add_two]
      match_scalars
      field_simp
      generalize qPow 3 a = A, qPow 3 b = B, qPow 3 1 = q at w2 ⊢
      clear * - w2
      grind
    · rw [map_vec_one s, hs]
      simp only [map_add, map_sub, map_smul, l0, l1, l2, hR0, hR1, hR2, F_vec_zero]
      simp only [← qPow_mul_qPow, qPow_three_two, qc, qBrace_add_one, qBrace_add_two, ↓reduceIte,
        Fin.reduceEq, smul_zero, zero_smul, add_zero, zero_sub]
      match_scalars
      field_simp
      generalize qPow 3 a = A, qPow 3 b = B, qPow 3 1 = q at w2 ⊢
      clear * - w2
      grind
    · rw [map_vec_two s, hs]
      simp only [map_add, map_sub, map_smul, l00, l11, l22, hR0, hR1, hR2, F_vec_zero, F_vec_one]
      simp only [← qPow_mul_qPow, qPow_three_two, qc, qBrace_add_one, qBrace_add_two, ↓reduceIte,
        Fin.reduceEq, smul_zero, zero_smul, zero_add, sub_zero]
      match_scalars
      field_simp
      generalize qPow 3 a = A, qPow 3 b = B, qPow 3 1 = q at w2 ⊢
      clear * - w2
      grind
  by_cases h0 : a + b + c = 0
  · rw [splitVec_standard (.inl (show c' = a + b by linear_combination hc - h0)),
      standardVec_mid (show c' = a + b by linear_combination hc - h0)] at hs
    rw [splitVec_standard (.inl (show a' = b + c by linear_combination ha - h0)),
      standardVec_mid (show a' = b + c by linear_combination ha - h0)]
    have qc : qPow 3 c = (qPow 3 a)⁻¹ * (qPow 3 b)⁻¹ := by
      rw [← qPow_neg_eq_inv, ← qPow_neg_eq_inv, qPow_mul_qPow]
      congr 1
      linear_combination h0
    obtain rfl | rfl | rfl := ht t
    · simp [hs, hL0, hR0, hR1]
    · rw [map_vec_one s, hs]
      simp only [map_sub, map_smul, l0, l1, hR0, hR1]
      simp only [← qPow_mul_qPow, qPow_three_two, qc, qBrace_add_two, ↓reduceIte, Fin.reduceEq,
        smul_zero, zero_smul, sub_zero, zero_sub]
      match_scalars
      field_simp
      generalize qPow 3 a = A, qPow 3 b = B, qPow 3 1 = q at w2 ⊢
      clear * - w2
      grind
    · rw [map_vec_two s, hs]
      simp only [map_sub, map_smul, l00, l11, hR0, hR1, F_vec_zero]
      simp only [← qPow_mul_qPow, qPow_three_two, qc, qBrace_add_two, ↓reduceIte, Fin.reduceEq,
        smul_zero, zero_smul, zero_sub]
      match_scalars
      field_simp
      generalize qPow 3 a = A, qPow 3 b = B, qPow 3 1 = q at w2 ⊢
      clear * - w2
      grind
  by_cases h1 : a + b + c = -2
  · rw [splitVec_standard (.inr (show c' = a + b + 2 by linear_combination hc - h1)),
      standardVec_top (show c' = a + b + 2 by linear_combination hc - h1)] at hs
    rw [splitVec_standard (.inr (show a' = b + c + 2 by linear_combination ha - h1)),
      standardVec_top (show a' = b + c + 2 by linear_combination ha - h1)]
    obtain rfl | rfl | rfl := ht t
    · simp [hs, hL0, hR0]
    · rw [map_vec_one s, hs, l0, hR0]
      simp
    · rw [map_vec_two s, hs, l00, hR0]
      simp
  · rw [splitVec_zero (fun h => h2 (by linear_combination hc - h)) (by
      rintro (h | h)
      · exact h0 (by linear_combination hc - h)
      · exact h1 (by linear_combination hc - h))] at hs
    rw [splitVec_zero (fun h => h2 (by linear_combination ha - h)) (by
      rintro (h | h)
      · exact h0 (by linear_combination ha - h)
      · exact h1 (by linear_combination ha - h)), map_zero]
    have : s = 0 := hom_ext_vec (by rw [hs]; rfl)
    rw [this]
    exact map_zero L

/-! ### The morphism from a product of two -/

/-- The embedding of `V_a` into `V_c ⊗ V_(-b)` with its last factor lowered, at the standard vector
of `V_a ⊗ V_b`. -/
theorem lower_splitVec {b' : ℂ} (hb : b' + b = 0) (h : c = a + b ∨ c = a + b + 2)
    {s : typical 3 a ⟶ typical 3 c ⊗ typical 3 b'} (hs : s.hom.1 (vec a 0) = splitVec c b' a)
    {w : typical 3 b' ⟶ ((typical 3 b)ᘁ : WeightRep 3)} (hw : w.hom.1 (vec b' 0) = lastCoord b) :
    (s ▷ typical 3 b ≫ (α_ _ _ _).hom ≫ typical 3 c ◁
      (w ▷ typical 3 b ≫ ε_ (typical 3 b) ((typical 3 b)ᘁ : WeightRep 3)) ≫
        (ρ_ (typical 3 c)).hom).hom.1 (standardVec a b c) =
      (qBrace 3 (c + 1) * qBrace 3 (c + 2)) • vec c 0 := by
  have hw1 := functional_vec_one hw
  have hw2 := functional_vec_two hw
  obtain rfl : b' = -b := by linear_combination hb
  have hB : qPow 3 b ≠ 0 := QPow.ne_zero 3 b
  have hC : qPow 3 c ≠ 0 := QPow.ne_zero 3 c
  have w2 := qPow_three_one_sq
  have qb : qPow 3 (b - 2) = qPow 3 b * -qPow 3 1 := by
    rw [← qPow_three_neg_two, qPow_mul_qPow]
    rfl
  rcases h with h | h
  · have ha : a = c + -b := by linear_combination -h
    rw [splitVec_standard (.inl ha), standardVec_mid ha] at hs
    have qa : qPow 3 a = qPow 3 c * (qPow 3 b)⁻¹ := by
      rw [← qPow_neg_eq_inv, qPow_mul_qPow, ha]
    obtain ⟨R, hR, hR'⟩ := exists_contraction_right w s (vec b 0)
    obtain ⟨S, hS, hS'⟩ := exists_contraction_right w s (vec b 1)
    rw [standardVec_mid h, map_sub, map_smul, map_smul, hS', hR', hs, map_vec_one s, hs]
    simp only [map_sub, map_smul, map_add, F_vec_tmul, F_vec_zero, F_vec_one, hR, hS, hw, hw1, hw2,
      functional_lastCoord, ↓reduceIte, Fin.reduceEq, zero_smul, smul_zero, add_zero, sub_zero,
      qPow_neg_weight_zero]
    simp only [qBrace_add_one, qBrace_add_two, ← qPow_mul_qPow, qPow_neg_eq_inv, qPow_three_two, qa,
      qb]
    match_scalars
    field_simp
    generalize qPow 3 c = A, qPow 3 b = B, qPow 3 1 = q at w2 ⊢
    clear * - w2
    grind
  · have ha : a = c + -b - 2 := by linear_combination -h
    rw [splitVec_low ha] at hs
    obtain ⟨R, hR, hR'⟩ := exists_contraction_right w s (vec b 0)
    rw [standardVec_top h, hR', hs]
    simp only [map_add, map_sub, map_smul, hR, hw, hw1, hw2, functional_lastCoord, ↓reduceIte,
      Fin.reduceEq, zero_smul, smul_zero, add_zero, sub_zero]
    simp only [qBrace_add_one, qBrace_add_two, ← qPow_mul_qPow, qPow_neg_eq_inv, qb]
    match_scalars
    field_simp
    generalize qPow 3 c = A, qPow 3 b = B, qPow 3 1 = q at w2 ⊢
    clear * - w2
    grind

end QuantumGroup.SemiRestricted.WeightRep
