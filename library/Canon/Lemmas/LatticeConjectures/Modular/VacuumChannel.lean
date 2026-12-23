import Canon.Lemmas.LatticeConjectures.Modular.PartialTrace

/-!
# The vacuum channel of a product

The projection onto the vacuum summands is natural, fixes every morphism out of the unit, and on
a product of two labels it is the annihilation of the pair followed by its creation, divided by
the loop.

## Main results

* `LatticeConjectures.vacuumProjection_natural`
* `LatticeConjectures.comp_vacuumProjection`
* `LatticeConjectures.vacuumProjection_pair`, `LatticeConjectures.vacuumProjection_pair_of_ne`
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The projection onto the vacuum summands is their projection at the vacuum alone. -/
theorem component_comp_vacuumProjection {Z : T.Obj} {c : M} (z : Z.carrier c) :
    component z ≫ vacuumProjection Z = if c = T.one then component z else 0 := by
  simp only [vacuumProjection, Preadditive.comp_sum, ← Category.assoc]
  split_ifs with hc
  · subst hc
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hy
      simp [component_comp_coordinate, Ne.symm hy]
    · simp
  · exact Finset.sum_eq_zero fun y _ => by
      rw [component_comp_coordinate_of_ne hc, Limits.zero_comp]

/-- The projection onto the vacuum summands is natural. -/
theorem vacuumProjection_natural {X Y : T.Obj} (f : X ⟶ Y) :
    vacuumProjection X ≫ f = f ≫ vacuumProjection Y := by
  refine hom_ext_component fun c x => ?_
  rw [← Category.assoc, component_comp_vacuumProjection, ← Category.assoc]
  split_ifs with hc
  · subst hc
    conv_rhs =>
      rw [← Category.comp_id (component x ≫ f), Category.assoc _ (𝟙 Y),
        ← sum_coordinate_comp_component Y]
    conv_lhs =>
      rw [← Category.comp_id (component x ≫ f), ← sum_coordinate_comp_component Y]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
      component_comp_vacuumProjection]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases ha : a = T.one
    · rw [if_pos ha]
    · have h : (component x ≫ f) ≫ coordinate y = 0 := hom_simpleObj_eq_zero (Ne.symm ha) _
      rw [if_neg ha]
      simp only [← Category.assoc, h, Limits.zero_comp, Limits.comp_zero]
  · rw [Limits.zero_comp]
    refine (hom_ext_coordinate fun b y => ?_)
    rw [Limits.zero_comp, Category.assoc]
    by_cases hb : b = T.one
    · have h : component x ≫ f ≫ vacuumProjection Y ≫ coordinate y = 0 :=
        hom_simpleObj_eq_zero (by rw [hb]; exact hc) _
      simpa only [Category.assoc] using h.symm
    · have h : vacuumProjection Y ≫ coordinate y = 0 := by
        simp only [vacuumProjection, Preadditive.sum_comp, Category.assoc]
        exact Finset.sum_eq_zero fun w _ => by
          rw [component_comp_coordinate_of_ne (Ne.symm hb), Limits.comp_zero]
      simp [h]

/-- The unit is its own vacuum summand. -/
theorem vacuumProjection_unit : vacuumProjection (𝟙_ T.Obj) = 𝟙 _ := by
  refine hom_ext_component fun c z => ?_
  obtain rfl : c = T.one := z.2
  rw [component_comp_vacuumProjection, if_pos rfl, Category.comp_id]

/-- Morphisms out of the unit land in the vacuum summands. -/
theorem comp_vacuumProjection {Z : T.Obj} (f : 𝟙_ T.Obj ⟶ Z) :
    f ≫ vacuumProjection Z = f := by
  rw [← vacuumProjection_natural, vacuumProjection_unit, Category.id_comp]

/-- Morphisms into the unit start in the vacuum summands. -/
theorem vacuumProjection_comp {Z : T.Obj} (f : Z ⟶ 𝟙_ T.Obj) :
    vacuumProjection Z ≫ f = f := by
  rw [vacuumProjection_natural, vacuumProjection_unit, Category.comp_id]

/-- The vacuum projection of a product of two labels sums over the vacuum splittings. -/
theorem vacuumProjection_tensor_simpleObj (a b : M) :
    vacuumProjection (simpleObj T a ⊗ simpleObj T b) =
      ∑ i : T.V a b T.one, adjointHom (splitting i) ≫ splitting i := by
  rw [← Category.comp_id (vacuumProjection _), ← sum_adjointHom_splitting_comp a b]
  simp only [Preadditive.comp_sum]
  rw [Finset.sum_eq_single T.one]
  · refine Finset.sum_congr rfl fun i _ => ?_
    erw [← Category.assoc, vacuumProjection_natural, Category.assoc]
    rw [show vacuumProjection (simpleObj T T.one) = 𝟙 _ from vacuumProjection_unit,
      Category.id_comp]
  · intro c _ hc
    refine Finset.sum_eq_zero fun i _ => ?_
    have h : vacuumProjection (simpleObj T c) = 0 := hom_ext_component fun b z => by
      obtain rfl : b = c := z.2
      rw [component_comp_vacuumProjection, if_neg hc, Limits.comp_zero]
    erw [← Category.assoc, vacuumProjection_natural, Category.assoc]
    simp [h]
  · simp

/-- The vacuum channel of a label and its dual is the annihilation and the creation of the pair,
over the quantum dimension. -/
theorem vacuumProjection_pair (a : M) :
    vacuumProjection (simpleObj T a ⊗ simpleObj T (T.dual a)) =
      (T.qdim a : ℂ)⁻¹ • (adjointHom (labelCoevaluation a) ≫ labelCoevaluation a) := by
  have := T.subsingleton_V_one a (T.dual a)
  rw [vacuumProjection_tensor_simpleObj, Fintype.sum_subsingleton _ (T.cup a), labelCoevaluation,
    adjointHom_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, smul_smul,
    Complex.star_def, Complex.conj_ofReal, mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (T.qdim_pos a).le,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (T.qdim_pos a).ne'), one_smul]

/-- Two labels that are not dual have no vacuum channel. -/
theorem vacuumProjection_pair_of_ne {a b : M} (h : b ≠ T.dual a) :
    vacuumProjection (simpleObj T a ⊗ simpleObj T b) = 0 := by
  have : IsEmpty (T.V a b T.one) := ⟨fun i => h (T.eq_dual_of_V_one i)⟩
  rw [vacuumProjection_tensor_simpleObj, Fintype.sum_empty]

end LatticeConjectures
