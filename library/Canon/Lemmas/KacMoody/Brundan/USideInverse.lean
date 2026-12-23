/-
The decompositions of `E_i F_i` and `F_i E_i` in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Brundan.USide

/-!
# The inverse of Rouquier's map in the 2-category of Khovanov and Lauda

The inversion relations `KacMoody.invRel` of Rouquier's 2-category say that the sideways
crossing `σ_ii` and the caps or cups with dots have a two-sided inverse. By
`KacMoody.U.subst_imgAU_mem_rel_of_mem_invRel` their images are relations of `KacMoody.U`.
This file reads them as equations of 2-morphisms of `U`, at every weight `μ = λ + α_i`:

* `KacMoody.U.exists_inverse_EF`: 2-morphisms `ψ` and `φ_n`, `n < ⟨h_i, μ⟩`, with
  `σ_ii ; ψ + ∑_n x^n ; ε ; φ_n = 1`, and `ψ ; σ_ii = 1` when `⟨h_i, μ⟩ ≥ 0`;
* `KacMoody.U.exists_inverse_FE`: 2-morphisms `ψ` and `χ_n`, `n < -⟨h_i, μ⟩`, with
  `ψ ; σ_ii + ∑_n χ_n ; η ; x^n = 1`, and `σ_ii ; ψ = 1` when `⟨h_i, μ⟩ ≤ 0`.

The sideways crossing enters as a 2-morphism `σ` that is the class of the diagram
`KacMoody.sigma`, so that the statements apply to each way of writing it with the units and
counits of `U`.
-/

universe u v w

open CategoryTheory PresentedBicategory Bicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

/-- In the 2-category of Khovanov and Lauda, at every weight `μ = λ + α_i` there are
2-morphisms `ψ` from `F_i E_i 1_μ` to `E_i F_i 1_μ` and `φ_n` from `1_μ` to `E_i F_i 1_μ`, one
for each `n < ⟨h_i, μ⟩`, with `σ ; ψ + ∑_n x^n ; ε ; φ_n = 1`, `ψ ; x^n ; ε = 0`, `φ_n ; σ = 0`
and `φ_n ; x^m ; ε = δ_mn`, and with `ψ ; σ = 1` when `⟨h_i, μ⟩ ≥ 0`. Here `σ` is the sideways
crossing `σ_ii`, given as the class of `KacMoody.sigma`, with the identity 1-morphism of the
equality `λ + α_i + α_i = λ + α_i + α_i` in its target. -/
theorem U.exists_inverse_EF (i : I) (lam : X)
    (σ : (Presented.F i lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam + α i) :
        U.Pres k α h c Q) ⟶ PresentedBicategory.mk (lam + α i)) ⟶
      (Presented.E i (lam + α i) ≫
        eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α i) (α i)))) ≫
        Presented.F i (lam + α i))
    (hσ : σ = cell _ _ (sigma k α (lam + α i) i i) (by
      have h1 := sigma_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) (lam + α i) i i
      simpa [Presented.E, Presented.F] using h1)) :
    ∃ (ψ : (Presented.E i (lam + α i) ≫
          eqToHom (congrArg PresentedBicategory.mk (add_right_comm lam (α i) (α i)))) ≫
          Presented.F i (lam + α i) ⟶ (Presented.F i lam ≫ Presented.E i lam :
            (PresentedBicategory.mk (lam + α i) : U.Pres k α h c Q) ⟶
              PresentedBicategory.mk (lam + α i)))
      (φ : Fin (h i (lam + α i)).toNat → (𝟙 _ ⟶ Presented.F i lam ≫ Presented.E i lam)),
      σ ≫ ψ + ∑ n : Fin (h i (lam + α i)).toNat,
          Presented.F i lam ◁ (End.of (Presented.dot i lam) ^ (n : ℕ)) ≫
            Presented.counit i lam ≫ φ n = 𝟙 _ ∧
        (0 ≤ h i (lam + α i) → ψ ≫ σ = 𝟙 _) ∧
        (∀ n : Fin (h i (lam + α i)).toNat,
          ψ ≫ Presented.F i lam ◁ (End.of (Presented.dot i lam) ^ (n : ℕ)) ≫
            Presented.counit i lam = 0) ∧
        (∀ n, φ n ≫ σ = 0) ∧
        ∀ m n : Fin (h i (lam + α i)).toNat,
          φ n ≫ Presented.F i lam ◁ (End.of (Presented.dot i lam) ^ (m : ℕ)) ≫
            Presented.counit i lam = if m = n then 𝟙 _ else 0 := by
  subst hσ
  have hθ := imgAU_mem_cells (k := k) (α := α) (h := h) (c := c)
  refine ⟨cell _ _ (subst (imgAU k α h c) (psi k h (lam + α i) i i)) (by
    have h1 := subst_mem_cells hθ (psi_mem_cells (k := k) (α := α) h (lam + α i) i i)
    simpa [Presented.E, Presented.F] using h1),
    fun n => cell _ _ (subst (imgAU k α h c) (phi k h (lam + α i) i n)) (by
    have h1 := subst_mem_cells hθ (phi_mem_cells (k := k) (α := α) h (lam + α i) i n)
    simpa [Presented.E, Presented.F] using h1),
    ?_, fun hd => ?_, fun n => ?_, fun n => ?_, fun m n => ?_⟩
  · have hmem : sigma k α (lam + α i) i i * psi k h (lam + α i) i i +
        ∑ n : Fin (h i (lam + α i)).toNat,
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
            gen k α (lam + α i) [] (Gen.counit i) [] * phi k h (lam + α i) i n - 1 ∈
        invRel k α h (lam + α i) [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, subst_imgAU_sigma,
      subst_imgAU_gen_counit, subst_imgAU_gen_dot] at h1
    simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow,
      whiskerLeft_cell, cell_comp_cell, ← cell_sum, ← cell_add, id_eq_cell, cell_eq_cell_iff]
    simpa [gen, wordAct, act, Presented.E, Presented.F, mul_assoc] using h1
  · have hN : (-h i (lam + α i)).toNat = 0 := by omega
    have : IsEmpty (Fin (-h i (lam + α i)).toNat) := by rw [hN]; infer_instance
    have hmem : psi k h (lam + α i) i i * sigma k α (lam + α i) i i +
        ∑ n : Fin (-h i (lam + α i)).toNat, chi k h (lam + α i) i n *
          gen k α (lam + α i) [] (Gen.unit i) [] *
          gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
        invRel k α h (lam + α i) [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, subst_imgAU_sigma,
      subst_imgAU_gen_unit, subst_imgAU_gen_dot] at h1
    rw [cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    simpa [Presented.E, Presented.F] using h1
  · have hmem : psi k h (lam + α i) i i *
        gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
        gen k α (lam + α i) [] (Gen.counit i) [] ∈
        invRel k α h (lam + α i) [(-1, i), (1, i)] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, rfl, rfl, rfl⟩))))
    have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
    simp only [map_mul, map_pow, subst_imgAU_gen_counit, subst_imgAU_gen_dot] at h1
    simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow, whiskerLeft_cell,
      cell_comp_cell, cell_eq_zero_iff]
    simpa [gen, wordAct, act, Presented.E, Presented.F, mul_assoc] using h1
  · have hmem : phi k h (lam + α i) i n * sigma k α (lam + α i) i i ∈
        invRel k α h (lam + α i) [] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, n, rfl, rfl, rfl⟩)))))
    have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
    simp only [map_mul, subst_imgAU_sigma] at h1
    rw [cell_comp_cell, cell_eq_zero_iff]
    simpa [Presented.E, Presented.F] using h1
  · by_cases hmn : m = n
    · subst hmn
      rw [if_pos rfl]
      have hmem : phi k h (lam + α i) i m *
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
          gen k α (lam + α i) [] (Gen.counit i) [] - 1 ∈ invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, m, rfl, rfl, rfl⟩)))))))
      have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
      simp only [map_sub, map_mul, map_one, map_pow, subst_imgAU_gen_counit,
        subst_imgAU_gen_dot] at h1
      simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow, whiskerLeft_cell,
        id_eq_cell, cell_comp_cell, cell_eq_cell_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1
    · rw [if_neg hmn]
      have hmem : phi k h (lam + α i) i n *
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (m : ℕ) *
          gen k α (lam + α i) [] (Gen.counit i) [] ∈ invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))
      have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
      simp only [map_mul, map_pow, subst_imgAU_gen_counit, subst_imgAU_gen_dot] at h1
      simp only [Presented.counit_eq_cell, Presented.dot_eq_cell, cell_pow, whiskerLeft_cell,
        cell_comp_cell, cell_eq_zero_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1

/-- In the 2-category of Khovanov and Lauda, at every weight `μ = λ + α_i` there are
2-morphisms `ψ` from `F_i E_i 1_μ` to `E_i F_i 1_μ` and `χ_n` from `F_i E_i 1_μ` to `1_μ`, one
for each `n < -⟨h_i, μ⟩`, with `ψ ; σ + ∑_n χ_n ; η ; x^n = 1`, `σ ; χ_n = 0`, `η ; x^n ; ψ = 0`
and `η ; x^m ; χ_n = δ_mn`, and with `σ ; ψ = 1` when `⟨h_i, μ⟩ ≤ 0`. Here `σ` is the sideways
crossing `σ_ii`, given as the class of `KacMoody.sigma`, with target `E_i 1_μ` followed by
`F_i 1_{μ + α_i}`. -/
theorem U.exists_inverse_FE (i : I) (lam : X)
    (σ : (Presented.F i lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam + α i) :
        U.Pres k α h c Q) ⟶ PresentedBicategory.mk (lam + α i)) ⟶
      Presented.E i (lam + α i) ≫ Presented.F i (lam + α i))
    (hσ : σ = cell _ _ (sigma k α (lam + α i) i i) (by
      have h1 := sigma_mem_cells (k := k) (α := α) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) (lam + α i) i i
      simpa [Presented.E, Presented.F] using h1)) :
    ∃ (ψ : Presented.E i (lam + α i) ≫ Presented.F i (lam + α i) ⟶
          (Presented.F i lam ≫ Presented.E i lam : (PresentedBicategory.mk (lam + α i) :
            U.Pres k α h c Q) ⟶ PresentedBicategory.mk (lam + α i)))
      (χ : Fin (-h i (lam + α i)).toNat →
        (Presented.E i (lam + α i) ≫ Presented.F i (lam + α i) ⟶
          𝟙 (PresentedBicategory.mk (lam + α i) : U.Pres k α h c Q))),
      ψ ≫ σ + ∑ n : Fin (-h i (lam + α i)).toNat,
            χ n ≫ Presented.unit i (lam + α i) ≫
              (End.of (Presented.dot i (lam + α i)) ^ (n : ℕ)) ▷ Presented.F i (lam + α i) =
          𝟙 _ ∧
        (h i (lam + α i) ≤ 0 → σ ≫ ψ = 𝟙 _) ∧
        (∀ n, σ ≫ χ n = 0) ∧
        (∀ n : Fin (-h i (lam + α i)).toNat, Presented.unit i (lam + α i) ≫
          (End.of (Presented.dot i (lam + α i)) ^ (n : ℕ)) ▷ Presented.F i (lam + α i) ≫ ψ =
            0) ∧
        ∀ m n : Fin (-h i (lam + α i)).toNat, Presented.unit i (lam + α i) ≫
          (End.of (Presented.dot i (lam + α i)) ^ (m : ℕ)) ▷ Presented.F i (lam + α i) ≫ χ n =
            if m = n then 𝟙 _ else 0 := by
  subst hσ
  have hθ := imgAU_mem_cells (k := k) (α := α) (h := h) (c := c)
  refine ⟨cell _ _ (subst (imgAU k α h c) (psi k h (lam + α i) i i)) (by
    have h1 := subst_mem_cells hθ (psi_mem_cells (k := k) (α := α) h (lam + α i) i i)
    simpa [Presented.E, Presented.F] using h1),
    fun n => cell _ _ (subst (imgAU k α h c) (chi k h (lam + α i) i n))
      (id (subst_mem_cells hθ (chi_mem_cells (k := k) (α := α) h (lam + α i) i n))),
    ?_, fun hd => ?_, fun n => ?_, fun n => ?_, fun m n => ?_⟩
  · have hmem : psi k h (lam + α i) i i * sigma k α (lam + α i) i i +
        ∑ n : Fin (-h i (lam + α i)).toNat, chi k h (lam + α i) i n *
          gen k α (lam + α i) [] (Gen.unit i) [] *
          gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) - 1 ∈
        invRel k α h (lam + α i) [(-1, i), (1, i)] [(-1, i), (1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
    have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, subst_imgAU_sigma,
      subst_imgAU_gen_unit, subst_imgAU_gen_dot] at h1
    simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow,
      cell_whiskerRight, cell_comp_cell, ← cell_sum, ← cell_add, id_eq_cell, cell_eq_cell_iff]
    simpa [gen, wordAct, act, Presented.E, Presented.F, mul_assoc] using h1
  · have hN : (h i (lam + α i)).toNat = 0 := by omega
    have : IsEmpty (Fin (h i (lam + α i)).toNat) := by rw [hN]; infer_instance
    have hmem : sigma k α (lam + α i) i i * psi k h (lam + α i) i i +
        ∑ n : Fin (h i (lam + α i)).toNat,
          gen k α (lam + α i) [] (Gen.dot i) [(-1, i)] ^ (n : ℕ) *
            gen k α (lam + α i) [] (Gen.counit i) [] * phi k h (lam + α i) i n - 1 ∈
        invRel k α h (lam + α i) [(1, i), (-1, i)] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
    simp only [map_sub, map_add, map_mul, map_one, map_sum, map_pow, subst_imgAU_sigma,
      subst_imgAU_gen_counit, subst_imgAU_gen_dot] at h1
    rw [cell_comp_cell, id_eq_cell, cell_eq_cell_iff]
    simpa [Presented.E, Presented.F] using h1
  · have hmem : sigma k α (lam + α i) i i * chi k h (lam + α i) i n ∈
        invRel k α h (lam + α i) [(1, i), (-1, i)] [] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, n, rfl, rfl, rfl⟩))))))))
    have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
    simp only [map_mul, subst_imgAU_sigma] at h1
    rw [cell_comp_cell, cell_eq_zero_iff]
    simpa [Presented.E, Presented.F] using h1
  · have hmem : gen k α (lam + α i) [] (Gen.unit i) [] *
        gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (n : ℕ) * psi k h (lam + α i) i i ∈
        invRel k α h (lam + α i) [] [(1, i), (-1, i)] :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, n, rfl, rfl, rfl⟩)))))))))
    have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
    simp only [map_mul, map_pow, subst_imgAU_gen_unit, subst_imgAU_gen_dot] at h1
    simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
      cell_comp_cell, cell_eq_zero_iff]
    simpa [gen, wordAct, act, Presented.E, Presented.F, mul_assoc] using h1
  · by_cases hmn : m = n
    · subst hmn
      rw [if_pos rfl]
      have hmem : gen k α (lam + α i) [] (Gen.unit i) [] *
          gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) * chi k h (lam + α i) i m - 1 ∈
          invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨i, m, rfl, rfl, rfl⟩))))))))))
      have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
      simp only [map_sub, map_mul, map_one, map_pow, subst_imgAU_gen_unit,
        subst_imgAU_gen_dot] at h1
      simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
        id_eq_cell, cell_comp_cell, cell_eq_cell_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1
    · rw [if_neg hmn]
      have hmem : gen k α (lam + α i) [] (Gen.unit i) [] *
          gen k α (lam + α i) [(-1, i)] (Gen.dot i) [] ^ (m : ℕ) * chi k h (lam + α i) i n ∈
          invRel k α h (lam + α i) [] [] :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨i, m, n, hmn, rfl, rfl, rfl⟩))))))))))
      have h1 := U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q _ _ _ _ hmem
      simp only [map_mul, map_pow, subst_imgAU_gen_unit, subst_imgAU_gen_dot] at h1
      simp only [Presented.unit_eq_cell, Presented.dot_eq_cell, cell_pow, cell_whiskerRight,
        cell_comp_cell, cell_eq_zero_iff]
      simpa [gen, wordAct, act, Presented.F, mul_assoc] using h1

/-- In the 2-category of Khovanov and Lauda the unit `η'` and the counit `ε'` of the second
duality may be rescaled: `a η'` and `b ε'` with `a b = 1` satisfy the first triangle identity.
With `a` the inverse of the bubble parameter this is the duality whose bubbles of degree zero
are the identity. -/
theorem U.leftZigzag_smul_lunit_smul_lcounit (i : I) (lam : X) (a b : k) (hab : a * b = 1) :
    leftZigzag (a • Presented.lunit i lam) (b • Presented.lcounit i lam) =
      (λ_ (Presented.F i lam : (PresentedBicategory.mk (lam + α i) : U.Pres k α h c Q) ⟶
        PresentedBicategory.mk lam)).hom ≫ (ρ_ _).inv := by
  simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.comp_id]
  simp only [Presented.lunit_eq_cell, Presented.lcounit_eq_cell, ← cell_smul,
    associator_hom_eq_cell, leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell,
    cell_whiskerRight, cell_comp_cell, cell_eq_cell_iff]
  have hmem := U.mem_ideal_of_mem_extendedRel (k := k) (α := α) (h := h) (c := c) Q
    (lam := lam + α i) (x := [(-1, i)]) (y := [(-1, i)])
    (ρ := gen k α (lam + α i) [(-1, i)] (Gen.lunit i) [] *
      gen k α (lam + α i) [] (Gen.lcounit i) [(-1, i)] - 1)
    (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
  have key := Submodule.smul_mem _ (a * b) hmem
  rw [hab, one_smul] at key
  simpa [gen, wordAct, Presented.F, smul_mul_assoc, mul_smul_comm, smul_smul, hab, mul_comm b a]
    using key

/-- In the 2-category of Khovanov and Lauda the rescaled unit `a η'` and counit `b ε'` of the
second duality, with `a b = 1`, satisfy the second triangle identity. -/
theorem U.rightZigzag_smul_lunit_smul_lcounit (i : I) (lam : X) (a b : k) (hab : a * b = 1) :
    rightZigzag (a • Presented.lunit i lam) (b • Presented.lcounit i lam) =
      (ρ_ (Presented.E i lam : (PresentedBicategory.mk lam : U.Pres k α h c Q) ⟶
        PresentedBicategory.mk (lam + α i))).hom ≫ (λ_ _).inv := by
  simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, Iso.symm_hom]
  simp only [Presented.lunit_eq_cell, Presented.lcounit_eq_cell, ← cell_smul,
    associator_inv_eq_cell, leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell, whiskerLeft_cell,
    cell_whiskerRight, cell_comp_cell, cell_eq_cell_iff]
  have hmem := U.mem_ideal_of_mem_extendedRel (k := k) (α := α) (h := h) (c := c) Q
    (lam := lam) (x := [(1, i)]) (y := [(1, i)])
    (ρ := gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1)
    (Or.inl ⟨i, rfl, rfl, rfl⟩)
  have key := Submodule.smul_mem _ (a * b) hmem
  rw [hab, one_smul] at key
  simpa [gen, wordAct, Presented.E, smul_mul_assoc, mul_smul_comm, smul_smul, hab,
    mul_comm b a] using key

end KacMoody
