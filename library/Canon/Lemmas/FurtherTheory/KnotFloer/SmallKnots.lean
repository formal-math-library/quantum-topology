/-
The knot complexes of the unknot, the right-handed trefoil and the torus knot `T(3, 4)`.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.BareCone
import Canon.Lemmas.FurtherTheory.KnotFloer.BottomClass

/-!
# The knot complexes of three knots

The complexes `CFK^∞` of the unknot, with one generator, of the right-handed trefoil, with the
generators `x₀, x₁, x₂` and `∂ x₁ = U x₀ + x₂`, and of the torus knot `T(3, 4)`, with the
generators `x₀, …, x₄` and `∂ x₁ = U x₀ + x₂`, `∂ x₃ = U² x₂ + x₄`.  The columns and rows of the
first and the last have the homology of the three-sphere, so they have exactly one flip equivalence
up to homotopy, and every `A⁺ₛ` is a bare tower.

## Main definitions

* `FurtherTheory.SurgeryCone.unknotComplex`, `FurtherTheory.SurgeryCone.trefoilComplex`,
  `FurtherTheory.SurgeryCone.torusKnotComplex`: the complexes.

## Main results

* `FurtherTheory.SurgeryCone.hasFlipEquivalence_unknotComplex`,
  `FurtherTheory.SurgeryCone.hasFlipEquivalence_torusKnotComplex`: they have one flip equivalence.
* `FurtherTheory.SurgeryCone.isBottomClass_trefoil_zero`,
  `FurtherTheory.SurgeryCone.isBottomClass_trefoil_two`: bottom elements for the trefoil.
* `FurtherTheory.SurgeryCone.vee_unknotComplex`, `FurtherTheory.SurgeryCone.vee_torusKnotComplex`:
  the numbers `Vₛ`.
-/

noncomputable section

open Finsupp KnotFloer KnotFloer.SurgeryFormula KnotFloer.PlusCone

namespace FurtherTheory.SurgeryCone

/-- The polynomials in one variable over the field with two elements. -/
abbrev Coefficient : Type :=
  MvPolynomial (Fin 1) (ZMod 2)

/-- The only exponent of a power of the variable. -/
theorem eq_of_mem_support_X_pow {k : ℕ} {m : Fin 1 →₀ ℕ}
    (hm : m ∈ (MvPolynomial.X 0 ^ k : Coefficient).support) : m 0 = k := by
  rw [MvPolynomial.X_pow_eq_monomial] at hm
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm), single_eq_same]

/-- The term `U ^ k · y` read in the full complex. -/
theorem toInfinity_single_X_pow {G : Type*} (a : ℤ) (k : ℕ) (y : G) :
    toInfinity a (single y (MvPolynomial.X 0 ^ k : Coefficient)) = single (y, a - k) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, toInfinity_single_monomial, single_eq_same]

/-- The term `y` read in the full complex. -/
theorem toInfinity_single_one {G : Type*} (a : ℤ) (y : G) :
    toInfinity a (single y (1 : Coefficient)) = single (y, a) 1 := by
  simpa using toInfinity_single_X_pow a 0 y

/-- The least place of a generator in the region of `A⁺ₛ`. -/
theorem mem_aRegion_iff {G : Type*} (C : KnotComplex G) (s : ℤ) (x : G) (a : ℤ) :
    (x, a) ∈ regionBasis C.alexander (aRegion s) ↔ min 0 (s - C.alexander x) ≤ a := by
  simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff, min_le_iff]
  omega

section Criteria

variable {G : Type*} [Fintype G] [DecidableEq G] {C : KnotComplex G} {x : G}

/-- A generator of degree zero that spans the homology of the column. -/
theorem hasSphereColumn_of_isBottomClass (hx : IsBottomClass C 0 x) (hm : C.maslov x = 0) :
    HasSphereColumn C :=
  ⟨_, isSphereClass_of_shift_zero (isSphereClass_of_isBottomClass isUpperSet_bRegion _ (β := 0)
    (fun _ _ => Iff.rfl) hx (by simpa using hm))⟩

/-- A generator of degree zero that spans the homology of the row. -/
theorem hasSphereRow_of_isBottomClass (hx : IsBottomClass C (-C.alexander) x)
    (hm : C.maslov x = 2 * C.alexander x) : HasSphereRow C :=
  ⟨_, isSphereClass_of_shift_zero (isSphereClass_of_isBottomClass isUpperSet_bRegion' _
    (β := -C.alexander) (fun x a => by simp [regionBasis, bRegion', neg_le_iff_add_nonneg]) hx
    (by simp [hm]))⟩

/-- A generator that spans the homology of `A⁺ₛ` makes it a bare tower. -/
theorem exists_isSphereClass_of_isBottomClass {s : ℤ}
    (hx : IsBottomClass C (fun x => min 0 (s - C.alexander x)) x) {m : ℤ}
    (hm : C.maslov x + 2 * min 0 (s - C.alexander x) = m) :
    ∃ c, ((aTower C s).shift m).IsSphereClass c :=
  ⟨_, isSphereClass_of_isBottomClass (isUpperSet_aRegion s) _ (mem_aRegion_iff C s) hx hm⟩

end Criteria

section Unknot

/-- The knot complex `CFK^∞` of the unknot: one generator and no differential. -/
def unknotComplex : KnotComplex Unit where
  differential := 0
  maslov := 0
  alexander := 0
  finite_generator := inferInstance
  differential_sq := by simp
  maslov_differential := by simp
  alexander_differential := by simp

/-- The generator of the unknot spans the homology of every region. -/
theorem isBottomClass_unknotComplex (β : Unit → ℤ) : IsBottomClass unknotComplex β () := by
  have h : ∀ f, bottomDifferential unknotComplex β f = 0 := fun f => funext fun y => by
    simp [bottomDifferential, infinityDifferential_single, unknotComplex]
  simp only [IsBottomClass, h]
  decide +kernel

/-- The column of the complex of the unknot has the homology of the three-sphere. -/
theorem hasSphereColumn_unknotComplex : HasSphereColumn unknotComplex :=
  hasSphereColumn_of_isBottomClass (isBottomClass_unknotComplex _) rfl

/-- The complex of the unknot has exactly one flip equivalence up to homotopy. -/
theorem hasFlipEquivalence_unknotComplex : HasFlipEquivalence unknotComplex :=
  hasFlipEquivalence hasSphereColumn_unknotComplex
    (hasSphereRow_of_isBottomClass (isBottomClass_unknotComplex _) rfl)

/-- Every `A⁺ₛ` of the unknot is a bare tower. -/
theorem exists_isSphereClass_unknotComplex (s : ℤ) :
    ∃ c, ((aTower unknotComplex s).shift (2 * min 0 s)).IsSphereClass c :=
  exists_isSphereClass_of_isBottomClass (isBottomClass_unknotComplex _) (by simp [unknotComplex])

/-- The numbers `Vₛ` of the unknot. -/
theorem vee_unknotComplex (s : ℤ) : vee unknotComplex s = max 0 (-s) := by
  obtain ⟨c, hc⟩ := exists_isSphereClass_unknotComplex s
  have := two_mul_vee_eq hasSphereColumn_unknotComplex hc
  omega

end Unknot

section Trefoil

/-- The differential of the complex of the trefoil: `∂ x₁ = U x₀ + x₂`. -/
def trefoilDifferential : (Fin 3 →₀ Coefficient) →ₗ[Coefficient] (Fin 3 →₀ Coefficient) :=
  linearCombination Coefficient fun x =>
    if x = 1 then single 0 (MvPolynomial.X 0) + single 2 1 else 0

/-- The terms of the differential of the trefoil. -/
theorem mem_support_trefoilDifferential {x y : Fin 3} {m : Fin 1 →₀ ℕ}
    (h : m ∈ (trefoilDifferential (single x 1) y).support) :
    x = 1 ∧ y = 0 ∧ m 0 = 1 ∨ x = 1 ∧ y = 2 ∧ m 0 = 0 := by
  fin_cases x <;> fin_cases y <;> simp [trefoilDifferential] at h ⊢
  · exact eq_of_mem_support_X_pow (k := 1) (by simpa using h)
  · exact eq_of_mem_support_X_pow (k := 0) (by simpa using h)

/-- The knot complex `CFK^∞` of the right-handed trefoil. -/
def trefoilComplex : KnotComplex (Fin 3) where
  differential := trefoilDifferential
  maslov := ![0, -1, -2]
  alexander := ![1, 0, -1]
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext fun x c => ?_
    rw [← smul_single_one x c]
    fin_cases x <;> simp [trefoilDifferential]
  maslov_differential x y m h := by
    rcases mem_support_trefoilDifferential h with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ <;> simp [hm]
  alexander_differential x y m h := by
    rcases mem_support_trefoilDifferential h with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ <;> simp [hm]

/-- The differential of the full complex of the trefoil. -/
theorem infinityDifferential_trefoil (x : Fin 3) (a : ℤ) :
    infinityDifferential trefoilComplex.differential (single (x, a) 1) =
      (![0, single (0, a - 1) 1 + single (2, a) 1, 0] : Fin 3 → Fin 3 × ℤ →₀ ZMod 2) x := by
  rw [infinityDifferential_single]
  have := toInfinity_single_X_pow a 1 (0 : Fin 3)
  rw [pow_one] at this
  fin_cases x <;> simp [trefoilComplex, trefoilDifferential, toInfinity_single_one, this]

/-- The differential of the bottom elements for the trefoil. -/
theorem bottomDifferential_trefoil (β : Fin 3 → ℤ) (f : Fin 3 → ZMod 2) :
    bottomDifferential trefoilComplex β f =
      ![if β 1 - 1 = β 0 then f 1 else 0, 0, if β 1 = β 2 then f 1 else 0] := by
  funext y
  simp only [bottomDifferential, infinityDifferential_trefoil, Fin.sum_univ_three]
  fin_cases y <;> simp [single_apply]

/-- When the arrow `x₁ → x₂` stays, `x₀` spans the homology. -/
theorem isBottomClass_trefoil_zero {β : Fin 3 → ℤ} (h : β 1 = β 2) :
    IsBottomClass trefoilComplex β 0 := by
  simp only [IsBottomClass, bottomDifferential_trefoil, if_pos h]
  split_ifs <;> decide +kernel

/-- When the arrow `x₁ → x₀` stays, `x₂` spans the homology. -/
theorem isBottomClass_trefoil_two {β : Fin 3 → ℤ} (h : β 1 - 1 = β 0) :
    IsBottomClass trefoilComplex β 2 := by
  simp only [IsBottomClass, bottomDifferential_trefoil, if_pos h]
  split_ifs <;> decide +kernel

end Trefoil

section TorusKnot

/-- The differential of the complex of `T(3, 4)`: `∂ x₁ = U x₀ + x₂` and `∂ x₃ = U² x₂ + x₄`. -/
def torusKnotDifferential : (Fin 5 →₀ Coefficient) →ₗ[Coefficient] (Fin 5 →₀ Coefficient) :=
  linearCombination Coefficient fun x =>
    if x = 1 then single 0 (MvPolynomial.X 0) + single 2 1 else
      if x = 3 then single 2 (MvPolynomial.X 0 ^ 2) + single 4 1 else 0

/-- The terms of the differential of `T(3, 4)`. -/
theorem mem_support_torusKnotDifferential {x y : Fin 5} {m : Fin 1 →₀ ℕ}
    (h : m ∈ (torusKnotDifferential (single x 1) y).support) :
    x = 1 ∧ y = 0 ∧ m 0 = 1 ∨ x = 1 ∧ y = 2 ∧ m 0 = 0 ∨ x = 3 ∧ y = 2 ∧ m 0 = 2 ∨
      x = 3 ∧ y = 4 ∧ m 0 = 0 := by
  fin_cases x <;> fin_cases y <;> simp [torusKnotDifferential] at h ⊢
  · exact eq_of_mem_support_X_pow (k := 1) (by simpa using h)
  · exact eq_of_mem_support_X_pow (k := 0) (by simpa using h)
  · exact eq_of_mem_support_X_pow (k := 2) (by simpa using h)
  · exact eq_of_mem_support_X_pow (k := 0) (by simpa using h)

/-- The knot complex `CFK^∞` of the torus knot `T(3, 4)`. -/
def torusKnotComplex : KnotComplex (Fin 5) where
  differential := torusKnotDifferential
  maslov := ![0, -1, -2, -5, -6]
  alexander := ![3, 2, 0, -2, -3]
  finite_generator := inferInstance
  differential_sq := by
    refine Finsupp.lhom_ext fun x c => ?_
    rw [← smul_single_one x c]
    fin_cases x <;> simp [torusKnotDifferential]
  maslov_differential x y m h := by
    rcases mem_support_torusKnotDifferential h with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ |
      ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ <;> simp [hm]
  alexander_differential x y m h := by
    rcases mem_support_torusKnotDifferential h with ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ |
      ⟨rfl, rfl, hm⟩ | ⟨rfl, rfl, hm⟩ <;> simp [hm]

/-- The differential of the full complex of `T(3, 4)`. -/
theorem infinityDifferential_torusKnot (x : Fin 5) (a : ℤ) :
    infinityDifferential torusKnotComplex.differential (single (x, a) 1) =
      (![0, single (0, a - 1) 1 + single (2, a) 1, 0, single (2, a - 2) 1 + single (4, a) 1, 0] :
        Fin 5 → Fin 5 × ℤ →₀ ZMod 2) x := by
  rw [infinityDifferential_single]
  have := toInfinity_single_X_pow a 1 (0 : Fin 5)
  rw [pow_one] at this
  fin_cases x <;> simp [torusKnotComplex, torusKnotDifferential, toInfinity_single_one, this,
    toInfinity_single_X_pow]

/-- The differential of the bottom elements for `T(3, 4)`. -/
theorem bottomDifferential_torusKnot (β : Fin 5 → ℤ) (f : Fin 5 → ZMod 2) :
    bottomDifferential torusKnotComplex β f = ![if β 1 - 1 = β 0 then f 1 else 0, 0,
      (if β 1 = β 2 then f 1 else 0) + (if β 3 - 2 = β 2 then f 3 else 0), 0,
      if β 3 = β 4 then f 3 else 0] := by
  funext y
  simp only [bottomDifferential, infinityDifferential_torusKnot, Fin.sum_univ_five]
  fin_cases y <;> simp [single_apply]

/-- When the arrows `x₁ → x₂` and `x₃ → x₄` stay, `x₀` spans the homology. -/
theorem isBottomClass_torusKnot_zero {β : Fin 5 → ℤ} (h₁ : β 1 = β 2) (h₃ : β 3 = β 4) :
    IsBottomClass torusKnotComplex β 0 := by
  simp only [IsBottomClass, bottomDifferential_torusKnot, if_pos h₁, if_pos h₃]
  split_ifs <;> decide +kernel

/-- When the arrows `x₁ → x₀` and `x₃ → x₄` stay, `x₂` spans the homology. -/
theorem isBottomClass_torusKnot_two {β : Fin 5 → ℤ} (h₀ : β 1 - 1 = β 0) (h₃ : β 3 = β 4) :
    IsBottomClass torusKnotComplex β 2 := by
  simp only [IsBottomClass, bottomDifferential_torusKnot, if_pos h₀, if_pos h₃]
  split_ifs <;> decide +kernel

/-- When the arrows `x₁ → x₀` and `x₃ → x₂` stay, `x₄` spans the homology. -/
theorem isBottomClass_torusKnot_four {β : Fin 5 → ℤ} (h₀ : β 1 - 1 = β 0) (h₂ : β 3 - 2 = β 2) :
    IsBottomClass torusKnotComplex β 4 := by
  simp only [IsBottomClass, bottomDifferential_torusKnot, if_pos h₀, if_pos h₂]
  split_ifs <;> decide +kernel

/-- The column of the complex of `T(3, 4)` has the homology of the three-sphere. -/
theorem hasSphereColumn_torusKnotComplex : HasSphereColumn torusKnotComplex :=
  hasSphereColumn_of_isBottomClass (isBottomClass_torusKnot_zero rfl rfl) rfl

/-- The complex of `T(3, 4)` has exactly one flip equivalence up to homotopy. -/
theorem hasFlipEquivalence_torusKnotComplex : HasFlipEquivalence torusKnotComplex :=
  hasFlipEquivalence hasSphereColumn_torusKnotComplex
    (hasSphereRow_of_isBottomClass (isBottomClass_torusKnot_four rfl rfl) rfl)

/-- The numbers `Vₛ` of `T(3, 4)`, by a formula. -/
def torusKnotVee (s : ℤ) : ℤ :=
  if 3 ≤ s then 0 else if 0 ≤ s then 1 else if s = -1 then 2 else if s = -2 then 3 else -s

/-- Every `A⁺ₛ` of `T(3, 4)` is a bare tower with its bottom in degree `-2 Vₛ`. -/
theorem exists_isSphereClass_torusKnotComplex (s : ℤ) :
    ∃ c, ((aTower torusKnotComplex s).shift (-(2 * torusKnotVee s))).IsSphereClass c := by
  unfold torusKnotVee
  rcases lt_or_ge s (-2) with h | h
  · refine exists_isSphereClass_of_isBottomClass (isBottomClass_torusKnot_four ?_ ?_) ?_ <;>
      simp [torusKnotComplex] <;> [skip; skip; split_ifs] <;> omega
  rcases lt_or_ge s 2 with h' | h'
  · refine exists_isSphereClass_of_isBottomClass (isBottomClass_torusKnot_two ?_ ?_) ?_ <;>
      simp [torusKnotComplex] <;> [skip; skip; split_ifs] <;> omega
  · refine exists_isSphereClass_of_isBottomClass (isBottomClass_torusKnot_zero ?_ ?_) ?_ <;>
      simp [torusKnotComplex] <;> [skip; skip; split_ifs] <;> omega

/-- The numbers `Vₛ` of `T(3, 4)`. -/
theorem vee_torusKnotComplex (s : ℤ) : vee torusKnotComplex s = torusKnotVee s := by
  obtain ⟨c, hc⟩ := exists_isSphereClass_torusKnotComplex s
  have := two_mul_vee_eq hasSphereColumn_torusKnotComplex hc
  omega

end TorusKnot

end FurtherTheory.SurgeryCone
