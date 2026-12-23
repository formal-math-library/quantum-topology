import Canon.LambdaLattice.Associated
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.LambdaLattice.TemperleyLieb
import Canon.Lemmas.TensorCat.SelfSolution
import Canon.Lemmas.TensorCat.VecG.MatrixConjugateLaws

/-!
# Lattices that are not the λ-lattice of `ℂⁿ`

For the object `ℂⁿ` of the matrix model of Hilbert spaces, with the solution
`R̄ = R : 1 ↦ ∑ eₐ ⊗ eₐ` of the conjugate equations:

* `LambdaLattice.modulus_eq_natCast_of_isAssociated`: a λ-lattice associated with `ℂⁿ` has
  modulus `n`;
* `LambdaLattice.not_isAssociated_temperleyLieb`: for `n ≥ 2` the Temperley-Lieb-Jones lattice
  of modulus `n` is not associated with `ℂⁿ`;
* `LambdaLattice.not_isAssociated_smul_coev`: no λ-lattice is associated with `ℂ²` and the
  solution `(2 R̄, R / 2)`, which is not standard.
-/

namespace LambdaLattice

open TensorCat TensorCat.MatHilb CategoryTheory MonoidalCategory DaggerCategory

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A λ-lattice associated with `ℂⁿ` and the solution `R̄ = R : 1 ↦ ∑ eₐ ⊗ eₐ` has modulus
`n`, since `R̄† ∘ R̄ = n`. -/
theorem modulus_eq_natCast_of_isAssociated (n : ℕ) [NeZero n] (L : LambdaLattice 𝔄)
    (h : L.IsAssociated (std n) (selfConj MatHilb (std n)) (selfCup (coev n))
      (selfCap (coev n))) : L.modulus = n := by
  obtain ⟨hsol, -⟩ := h
  have h1 := hsol.2.2.2.2.2.2.1 (𝟙_ MatHilb)
  rw [selfCup_comp_dagger (coev n) _ (coev_comp_dagger n) (𝟙_ MatHilb)] at h1
  have : Nonempty (VecG.Obj.ι (𝟙_ MatHilb)) := ⟨PUnit.unit⟩
  have h2 : ((n : ℕ) : ℂ) = ((L.modulus : ℝ) : ℂ) := smul_id_injective (𝟙_ MatHilb) h1
  exact_mod_cast h2.symm

/-- For `n ≥ 2` the Temperley-Lieb-Jones lattice of modulus `n` is not associated with `ℂⁿ`:
its algebra `A 0 1` consists of the scalars, while `ℂⁿ` has endomorphisms that are not
scalars. -/
theorem not_isAssociated_temperleyLieb (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ¬ (temperleyLieb n).IsAssociated (std n) (selfConj MatHilb (std n)) (selfCup (coev n))
      (selfCap (coev n)) := by
  rintro ⟨-, φ, hinj, -, -, halg, -, -⟩
  obtain ⟨f, hf⟩ := exists_ne_smul_id n hn
  have hbot : (temperleyLieb n).alg 0 1 = ⊥ := by
    refine le_antisymm ((temperleyLieb_alg_le_adjoin n 1).trans ?_) bot_le
    have hempty : {a | ∃ j, 1 ≤ j ∧ j + 1 ≤ 1 ∧ a = (temperleyLieb n).e j} =
        (∅ : Set (TensorTower.tlTop n)) := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro a ⟨j, h1, h2, -⟩
      omega
    rw [hempty]
    exact (StarAlgebra.gc (R := ℂ) (A := TensorTower.tlTop n)).l_bot.le
  let η : altTail MatHilb (std n) (selfConj MatHilb (std n)) 0 1 ⟶
      altTail MatHilb (std n) (selfConj MatHilb (std n)) 0 1 :=
    { app := fun c => (c : MatHilb) ◁ f
      naturality := fun c c' g => (whisker_exchange g f).symm }
  have hη : ∀ (c : MatHilb) (y : Side MatHilb MatHilb (altSide 0)),
      altTailDelta MatHilb (std n) (selfConj MatHilb (std n)) 0 1 c y ≫
          MonoidalLeftAction.actionHomRight c (η.app y) =
        η.app (MonoidalLeftAction.actionObj c y) ≫
          altTailDelta MatHilb (std n) (selfConj MatHilb (std n)) 0 1 c y := by
    intro c y
    change ((𝟙 (c ⊗ y)) ▷ std n ≫ (α_ c y (std n)).hom) ≫ c ◁ (y ◁ f) =
      (c ⊗ y) ◁ f ≫ (𝟙 (c ⊗ y)) ▷ std n ≫ (α_ c y (std n)).hom
    simp
  have hmem : 𝟙_ MatHilb ◁ f ∈ altTailEnd MatHilb (std n) (selfConj MatHilb (std n)) 0 1 := by
    refine ⟨η, hη, ?_⟩
    change 𝟙_ MatHilb ◁ f =
      (𝟙 (𝟙_ MatHilb)) ▷ std n ≫ 𝟙_ MatHilb ◁ f ≫ (𝟙 (𝟙_ MatHilb)) ▷ std n
    simp
  have h1 : φ (0 + 1) (𝟙_ MatHilb ◁ f) ∈ (temperleyLieb n).alg 0 1 := by
    have h : φ (0 + 1) (𝟙_ MatHilb ◁ f) ∈
        φ (0 + 1) '' altTailEnd MatHilb (std n) (selfConj MatHilb (std n)) 0 1 :=
      ⟨_, hmem, rfl⟩
    rw [← halg 0 1] at h
    exact h
  rw [hbot] at h1
  obtain ⟨t, ht⟩ := StarSubalgebra.mem_bot.1 h1
  rw [← AlgHom.commutes (φ (0 + 1)) t] at ht
  have h2 : t • 𝟙 (𝟙_ MatHilb ⊗ std n) = 𝟙_ MatHilb ◁ f := by
    rw [← hinj (0 + 1) ht, Algebra.algebraMap_eq_smul_one]
    rfl
  refine hf t ?_
  calc f = (λ_ (std n)).inv ≫ 𝟙_ MatHilb ◁ f ≫ (λ_ (std n)).hom := by simp
    _ = t • 𝟙 (std n) := by rw [← h2]; simp

/-- The morphisms `2 R̄` and `R / 2` satisfy the first conjugate equation for `ℂ²`. -/
theorem smul_coev_zigzag :
    (ρ_ (std 2)).inv ≫ std 2 ◁ ((2 : ℂ)⁻¹ • coev 2) ≫ (α_ (std 2) (std 2) (std 2)).inv ≫
      dagger ((2 : ℂ) • coev 2) ▷ std 2 ≫ (λ_ (std 2)).hom = 𝟙 (std 2) := by
  have hc : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofNat 2
  rw [dagger_smul, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [coev_zigzag 2, hc, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- The morphisms `2 R̄` and `R / 2` satisfy the second conjugate equation for `ℂ²`. -/
theorem smul_coev_zigzag' :
    (ρ_ (std 2)).inv ≫ std 2 ◁ ((2 : ℂ) • coev 2) ≫ (α_ (std 2) (std 2) (std 2)).inv ≫
      dagger ((2 : ℂ)⁻¹ • coev 2) ▷ std 2 ≫ (λ_ (std 2)).hom = 𝟙 (std 2) := by
  have hc : (starRingEnd ℂ) (2 : ℂ)⁻¹ = 2⁻¹ := by rw [map_inv₀, Complex.conj_ofNat]
  rw [dagger_smul, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [coev_zigzag 2, hc, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- No λ-lattice is associated with `ℂ²` and the solution `(2 R̄, R / 2)` of the conjugate
equations: it is not standard, since `(2 R̄)† ∘ (2 R̄) = 8` while `(R / 2)† ∘ (R / 2) = 1 / 2`. -/
theorem not_isAssociated_smul_coev (L : LambdaLattice 𝔄) :
    ¬ L.IsAssociated (std 2) (selfConj MatHilb (std 2)) (selfCup ((2 : ℂ) • coev 2))
      (selfCap ((2 : ℂ)⁻¹ • coev 2)) := by
  rintro ⟨hsol, -⟩
  obtain ⟨t, h1, h2⟩ := hsol.2.2.2.2.2.2.2 (𝟙 (std 2))
  have : Nonempty (VecG.Obj.ι (𝟙_ MatHilb)) := ⟨PUnit.unit⟩
  have e1 : ((2 : ℂ) • coev 2) ≫ 𝟙 (std 2) ▷ std 2 ≫ dagger ((2 : ℂ) • coev 2) =
      (8 : ℂ) • 𝟙 (𝟙_ MatHilb) := by
    have hc : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofNat 2
    rw [dagger_smul, MonoidalCategory.id_whiskerRight, Category.id_comp, Linear.smul_comp,
      Linear.comp_smul, smul_smul, coev_comp_dagger 2, smul_smul, hc]
    norm_num
  have e2 : ((2 : ℂ)⁻¹ • coev 2) ≫ std 2 ◁ 𝟙 (std 2) ≫ dagger ((2 : ℂ)⁻¹ • coev 2) =
      (2 : ℂ)⁻¹ • 𝟙 (𝟙_ MatHilb) := by
    have hc : (starRingEnd ℂ) (2 : ℂ)⁻¹ = 2⁻¹ := by rw [map_inv₀, Complex.conj_ofNat]
    rw [dagger_smul, MonoidalCategory.whiskerLeft_id, Category.id_comp, Linear.smul_comp,
      Linear.comp_smul, smul_smul, coev_comp_dagger 2, smul_smul, hc]
    norm_num
  have k1 := h1 (𝟙_ MatHilb)
  rw [selfCup_comp_map_comp_dagger _ _ _ e1 (𝟙_ MatHilb)] at k1
  have k2 := h2 (𝟙_ MatHilb)
  rw [selfCap_comp_action_comp_dagger _ _ _ e2 (𝟙_ MatHilb)] at k2
  have k3 : (8 : ℂ) = t := smul_id_injective (𝟙_ MatHilb) k1
  have k4 : (2 : ℂ)⁻¹ = t := smul_id_injective (𝟙_ MatHilb) k2
  rw [← k3] at k4
  norm_num at k4

end LambdaLattice
