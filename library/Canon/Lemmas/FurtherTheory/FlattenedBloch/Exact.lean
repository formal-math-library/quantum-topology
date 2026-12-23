/-
The kernel of the map that forgets the integers of a flattening.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.RogersHom
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Chi
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerHom

/-!
# The extended pre-Bloch group as an extension of the pre-Bloch group

The sequence `0 → ℂˣ → P̂(ℂ) → P(ℂ) → 0` of `χ` and of the map that forgets the integers is exact.
Modulo the values of `χ` the class of a flattening depends on the shape alone and satisfies the
five-term relation, which gives the kernel; `χ` is injective as the extended Rogers dilogarithm
takes the value `π i Log z / 2` at `χ z`.

## Main results

* `FurtherTheory.FlattenedBlochGroup.toPreBloch_surjective`.
* `FurtherTheory.FlattenedBlochGroup.ker_toPreBloch`: the kernel is the image of `χ`.
* `FurtherTheory.FlattenedBlochGroup.chi_injective`.
-/

noncomputable section

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Additive Complex

open scoped Real

/-- The value of the forgetful map on a class. -/
theorem toPreBloch_symbol (F : Flattening) :
    toPreBloch (PreBlochGroup.symbol F) = PreBloch.Group.symbol F.z :=
  (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)

/-- Homomorphisms from the extended pre-Bloch group agree when they agree on the classes of the
flattenings. -/
theorem hom_ext {G : Type*} [AddCommGroup G] {f g : PreBlochGroup →+ G}
    (h : ∀ F, f (PreBlochGroup.symbol F) = g (PreBlochGroup.symbol F)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun F => AddMonoidHom.ext_int (h F))

/-- Every class of the pre-Bloch group comes from the extended group. -/
theorem toPreBloch_surjective : Function.Surjective toPreBloch := by
  intro x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction r using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by rw [map_add, hu, hv, QuotientAddGroup.mk_add]⟩
  | single z n =>
    refine ⟨n • PreBlochGroup.symbol ⟨z, 0, 0⟩, ?_⟩
    rw [map_zsmul, toPreBloch_symbol, PreBloch.Group.symbol, ← map_zsmul, Finsupp.smul_single_one]
    rfl

/-- The class of a shape in the extended pre-Bloch group modulo the image of `χ`. -/
def shapeClass (z : PreBloch.Shape) : PreBlochGroup ⧸ chi.range :=
  QuotientAddGroup.mk' chi.range (PreBlochGroup.symbol ⟨z, 0, 0⟩)

/-- Modulo the image of `χ` the integers of a flattening do not matter. -/
theorem mk_symbol (F : Flattening) :
    QuotientAddGroup.mk' chi.range (PreBlochGroup.symbol F) = shapeClass F.z := by
  have h : ∀ t, QuotientAddGroup.mk' chi.range (chi t) = 0 := fun t =>
    (QuotientAddGroup.eq_zero_iff _).2 ⟨t, rfl⟩
  rw [symbol_eq_add_chi, map_add, map_add, map_zsmul, map_zsmul, h, h]
  simp [shapeClass]

/-- The map from the pre-Bloch group that sends `[z]` to the classes `[z; p, q]` modulo the image
of `χ`. -/
def lift : PreBloch.Group →+ PreBlochGroup ⧸ chi.range :=
  QuotientAddGroup.lift _ (Finsupp.liftAddHom fun z => zmultiplesHom _ (shapeClass z)) <|
    (AddSubgroup.closure_le _).2 <| by
      rintro _ ⟨x, hx, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sum, map_zsmul,
        Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
      set s : Fin 5 → PreBloch.Shape := fun i =>
        PreBloch.shape (x ∘ i.succAbove) (hx.comp Fin.succAbove_right_injective) with hs
      obtain ⟨r₂, r₃, r₄⟩ := FiniteTypeFoundations.crossRatio_five x hx s fun _ => rfl
      have n : ∀ i, (1 : ℂ) - (s i).1 ≠ 0 := fun i => sub_ne_zero.2 (s i).2.2.symm
      have h₀₁ : s 0 ≠ s 1 := fun e => (s 2).2.2 (by
        rw [← e] at r₂
        exact (mul_eq_right₀ (s 0).2.1).1 r₂)
      obtain ⟨u, v, w, k, hu, hv, hw, h⟩ := exists_configuration _ _ h₀₁
      have e₂ : u = s 2 := Subtype.ext (by rw [hu, div_eq_iff (s 0).2.1, r₂])
      have e₄ : w = s 4 := Subtype.ext (by rw [hw, div_eq_iff (n 1), r₄])
      have e₃ : v = s 3 := Subtype.ext (by
        have h₀ := (s 0).2.1
        have h₁ := (s 1).2.1
        have h₂ : (s 1).1 - 1 ≠ 0 := sub_ne_zero.2 (s 1).2.2
        rw [hv, ← mul_left_inj' (mul_ne_zero h₀ (n 1)), r₃]
        field_simp
        ring)
      have h' := congrArg (QuotientAddGroup.mk' chi.range) (fiveTerm_eq_zero (h 0 0 0 0 0))
      simp only [map_add, map_sub, map_zero, mk_symbol, Matrix.cons_val, e₂, e₃, e₄] at h'
      rw [Fin.sum_univ_five, ← h']
      simp [hs]
      abel

/-- The value of the map at the class of a flattening without its integers. -/
theorem lift_toPreBloch (x : PreBlochGroup) :
    lift (toPreBloch x) = QuotientAddGroup.mk' chi.range x := by
  refine DFunLike.congr_fun (hom_ext (f := lift.comp toPreBloch) fun F => ?_) x
  rw [AddMonoidHom.comp_apply, toPreBloch_symbol, mk_symbol]
  exact (Finsupp.liftAddHom_apply_single _ _ _).trans (one_zsmul _)

/-- The values of `χ` have no shape. -/
theorem toPreBloch_chi (t : Additive ℂˣ) : toPreBloch (chi t) = 0 := by
  by_cases h : (t.toMul : ℂ) = 1
  · rw [show t = 0 from Additive.toMul.injective (Units.ext h), map_zero, map_zero]
  · have e := chi_units_fst ⟨t.toMul, t.toMul.ne_zero, h⟩ 0 0
    rw [show PreBloch.Shape.units ⟨t.toMul, t.toMul.ne_zero, h⟩ = (t, _) from
      Prod.ext (Additive.toMul.injective (Units.ext rfl)) rfl] at e
    rw [e, map_sub, toPreBloch_symbol, toPreBloch_symbol, sub_self]

/-- The elements without a shape are the values of `χ`. -/
theorem ker_toPreBloch : toPreBloch.ker = chi.range := by
  refine le_antisymm (fun x hx => ?_) ?_
  · rw [← QuotientAddGroup.ker_mk' chi.range, AddMonoidHom.mem_ker, ← lift_toPreBloch,
      (AddMonoidHom.mem_ker).1 hx, map_zero]
  · rintro _ ⟨t, rfl⟩
    exact toPreBloch_chi t

/-- The extended Rogers dilogarithm of `χ z` is `π i Log z / 2` modulo `π²`. -/
theorem rogersHom_chi (t : Additive ℂˣ) :
    ChernSimons.rogersHom (chi t) = ((π * I / 2 * log t.toMul : ℂ) : ℂ ⧸ _) := by
  by_cases h : (t.toMul : ℂ) = 1
  · rw [show t = 0 from Additive.toMul.injective (Units.ext h), map_zero, map_zero]
    simp
  · have e := chi_units_fst ⟨t.toMul, t.toMul.ne_zero, h⟩ 0 0
    rw [show PreBloch.Shape.units ⟨t.toMul, t.toMul.ne_zero, h⟩ = (t, _) from
      Prod.ext (Additive.toMul.injective (Units.ext rfl)) rfl] at e
    rw [e, map_sub, ChernSimons.rogersHom_symbol, ChernSimons.rogersHom_symbol,
      FiniteTypeFoundations.extendedRogers, FiniteTypeFoundations.extendedRogers,
      ← QuotientAddGroup.mk_sub]
    congr 1
    push_cast
    ring

/-- The homomorphism `χ` is injective. -/
theorem chi_injective : Function.Injective chi := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  have h := rogersHom_chi t
  rw [ht, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul] at hk
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hl : log t.toMul = (-k : ℤ) * (2 * π * I) := by
    refine mul_left_cancel₀ (mul_ne_zero hπ I_ne_zero) ?_
    push_cast
    linear_combination -2 * hk + 2 * k * π ^ 2 * I_sq
  refine Additive.toMul.injective (Units.ext ?_)
  rw [← exp_log t.toMul.ne_zero, hl, exp_int_mul_two_pi_mul_I]
  rfl

end FurtherTheory.FlattenedBlochGroup

end
