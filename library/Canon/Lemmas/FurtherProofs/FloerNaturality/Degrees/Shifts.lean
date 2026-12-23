/-
Morphisms of complexes that shift degrees.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.HomotopySums
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Morphisms that shift degrees

Let the members of a basis of a complex over the field with two elements have rational degrees,
which the variable lowers by two and the differential by one.  A morphism between two such complexes
shifts the degrees by `r` when it is the class of a chain map that does.  Every morphism has a part
of each shift, so the shift of a composite and of one factor that can be cancelled determine that
of the other factor.

## Main definitions

* `FurtherProofs.FloerNaturality.Degrees`: bases with degrees.
* `FurtherProofs.FloerNaturality.Degrees.HasShift`: morphisms that shift the degrees.

## Main results

* `FurtherProofs.FloerNaturality.Degrees.exists_part`: the parts of a morphism.
* `FurtherProofs.FloerNaturality.Degrees.HasShift.eq_zero`: the shift is unique.
* `FurtherProofs.FloerNaturality.Degrees.HasShift.zero_of_comp_eq_id`: retracts.
* `FurtherProofs.FloerNaturality.Degrees.hasShift_summand`: summands.
-/

open CategoryTheory FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A basis of a complex whose members have degrees. -/
structure Degrees (C : VariableComplex.{0, 0} (ZMod 2)) where
  /-- The members of the basis. -/
  Index : Type
  /-- The basis. -/
  basis : Module.Basis Index (ZMod 2) C.carrier
  /-- The degree. -/
  degree : Index → ℚ

variable {C C' C'' : VariableComplex.{0, 0} (ZMod 2)}

namespace Degrees

variable (d : Degrees C) (d' : Degrees C') (d'' : Degrees C'') (r a : ℚ)

/-- The map `F` shifts the degrees by `r`. -/
def Shifts (F : C.carrier →ₗ[ZMod 2] C'.carrier) : Prop :=
  ∀ p q, d'.basis.repr (F (d.basis p)) q ≠ 0 → d'.degree q = d.degree p + r

/-- The variable lowers the degrees by two, the differential by one. -/
structure IsGraded : Prop where
  /-- The variable. -/
  variableMap : d.Shifts d (-2) C.variableMap
  /-- The differential. -/
  differential : d.Shifts d (-1) C.differential

/-- The morphism is the class of a chain map that shifts the degrees by `r`. -/
def HasShift (φ : C ⟶ C') : Prop :=
  ∃ F h, d.Shifts d' r F ∧ φ = VariableComplex.homMk F h

open Classical in
/-- The part of a map that shifts the degrees by `r`. -/
def part (F : C.carrier →ₗ[ZMod 2] C'.carrier) : C.carrier →ₗ[ZMod 2] C'.carrier :=
  d.basis.constr (ZMod 2) fun p => d'.basis.repr.symm
    ((d'.basis.repr (F (d.basis p))).filter fun q => d'.degree q = d.degree p + r)

variable {d d' d'' r a} {F G : C.carrier →ₗ[ZMod 2] C'.carrier}
  {A : C'.carrier →ₗ[ZMod 2] C''.carrier}

open Classical in
/-- The coefficients of the part of one shift. -/
theorem repr_part (p q) : d'.basis.repr (part d d' r F (d.basis p)) q =
    if d'.degree q = d.degree p + r then d'.basis.repr (F (d.basis p)) q else 0 := by
  rw [part, Module.Basis.constr_basis, LinearEquiv.apply_symm_apply, Finsupp.filter_apply]

/-- Maps with the same coefficients are equal. -/
theorem ext_repr (h : ∀ p q, d'.basis.repr (F (d.basis p)) q = d'.basis.repr (G (d.basis p)) q) :
    F = G :=
  d.basis.ext fun p => d'.basis.repr.injective (Finsupp.ext (h p))

/-- The coefficients of an image. -/
theorem repr_apply (x : C'.carrier) (s) : d''.basis.repr (A x) s =
    (d'.basis.repr x).sum fun q c => c * d''.basis.repr (A (d'.basis q)) s := by
  conv_lhs => rw [← d'.basis.linearCombination_repr x, Finsupp.linearCombination_apply,
    map_finsuppSum, map_finsuppSum, Finsupp.sum_apply]
  simp

/-- The part of a map that shifts the degrees. -/
theorem Shifts.part_eq (h : d.Shifts d' r F) : part d d' r F = F :=
  ext_repr fun p q => by
    rw [repr_part]
    exact ite_eq_left_iff.2 fun h' => (by_contra fun h0 => h' (h p q (Ne.symm h0)))

/-- The other parts of a map that shifts the degrees. -/
theorem Shifts.part_eq_zero (h : d.Shifts d' a F) (ha : a ≠ r) : part d d' r F = 0 :=
  ext_repr fun p q => by
    rw [repr_part, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    refine ite_eq_right_iff.2 fun h' => by_contra fun h0 => ha ?_
    exact add_left_cancel ((h p q h0).symm.trans h')

/-- The part of a map shifts the degrees. -/
theorem shifts_part : d.Shifts d' r (part d d' r F) := fun p q h => by
  rw [repr_part] at h
  exact by_contra fun h' => h (if_neg h')

/-- The parts of a composite whose last factor shifts the degrees. -/
theorem Shifts.part_comp (hA : d'.Shifts d'' a A) :
    part d d'' (r + a) (A ∘ₗ F) = A ∘ₗ part d d' r F :=
  ext_repr fun p s => by
    classical
    rw [repr_part, LinearMap.comp_apply, LinearMap.comp_apply, repr_apply (d' := d'),
      repr_apply (d' := d') (part d d' r F _), part, Module.Basis.constr_basis,
      LinearEquiv.apply_symm_apply, Finsupp.sum_filter_index, Finsupp.support_filter,
      Finset.sum_filter, Finsupp.sum, ← boole_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : d''.basis.repr (A (d'.basis q)) s = 0
    · simp [h]
    · rw [boole_mul]
      exact if_congr (by rw [hA q s h, ← add_assoc, add_left_inj]) rfl rfl

/-- The parts of a composite whose first factor shifts the degrees. -/
theorem Shifts.comp_part (hF : d.Shifts d' a F) :
    part d d'' (a + r) (A ∘ₗ F) = part d' d'' r A ∘ₗ F :=
  ext_repr fun p s => by
    classical
    rw [repr_part, LinearMap.comp_apply, LinearMap.comp_apply, repr_apply (d' := d'),
      repr_apply (d' := d') (A := part d' d'' r A), Finsupp.sum, Finsupp.sum, ← boole_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [repr_part, hF p q (Finsupp.mem_support_iff.1 hq), add_assoc, mul_ite, mul_zero, boole_mul]

/-- Composites of maps that shift the degrees. -/
theorem Shifts.comp (hF : d.Shifts d' r F) (hA : d'.Shifts d'' a A) :
    d.Shifts d'' (r + a) (A ∘ₗ F) := by
  rw [← hF.part_eq, ← hA.part_comp]
  exact shifts_part

/-- The parts of a difference. -/
theorem part_sub : part d d' r (F - G) = part d d' r F - part d d' r G :=
  ext_repr (d := d) (d' := d') fun p q => by
    simp only [repr_part, LinearMap.sub_apply, map_sub, Finsupp.sub_apply]
    split_ifs <;> simp

/-- The parts of a sum. -/
theorem part_add : part d d' r (F + G) = part d d' r F + part d d' r G :=
  ext_repr (d := d) (d' := d') fun p q => by
    simp only [repr_part, LinearMap.add_apply, map_add, Finsupp.add_apply]
    split_ifs <;> simp

section Graded

variable (hd : d.IsGraded) (hd' : d'.IsGraded)
include hd hd'

/-- The parts of a chain map. -/
theorem isEquivariantChainMap_part
    (h : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential F) :
    IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential
      (part d d' r F) :=
  ⟨by rw [← hd.variableMap.comp_part, ← hd'.variableMap.part_comp, h.1, add_comm],
    by rw [← hd.differential.comp_part, ← hd'.differential.part_comp, h.2, add_comm]⟩

/-- The parts of homotopic maps are homotopic. -/
theorem areEquivariantlyHomotopic_part
    (h : AreEquivariantlyHomotopic C.variableMap C.differential C'.variableMap C'.differential
      F G) : AreEquivariantlyHomotopic C.variableMap C.differential C'.variableMap C'.differential
        (part d d' r F) (part d d' r G) := by
  obtain ⟨hF, hG, H, hU, hH⟩ := h
  refine ⟨isEquivariantChainMap_part hd hd' hF, isEquivariantChainMap_part hd hd' hG,
    part d d' (r + 1) H, ?_, ?_⟩
  · rw [← hd.variableMap.comp_part, ← hd'.variableMap.part_comp, hU, add_comm]
  · rw [← part_sub, hH, part_add, ← hd.differential.comp_part, ← hd'.differential.part_comp]
    congr 2 <;> ring

/-- **The shift** of a morphism that is not zero is unique. -/
theorem HasShift.eq_zero {φ : C ⟶ C'} (h : d.HasShift d' r φ) (h' : d.HasShift d' a φ)
    (ha : a ≠ r) : φ = 0 := by
  obtain ⟨F, hF, hr, rfl⟩ := h
  obtain ⟨G, hG, hs, e⟩ := h'
  have key := areEquivariantlyHomotopic_part (r := r) hd hd'
    ((VariableComplex.homMk_eq_iff hF hG).1 e)
  rw [hr.part_eq, hs.part_eq_zero ha] at key
  exact (VariableComplex.homMk_eq_iff hF .zero).2 key

/-- **The part of a morphism** that shifts the degrees by `r`. -/
theorem exists_part (χ : C ⟶ C') (r : ℚ) : ∃ χ', d.HasShift d' r χ' ∧
    (∀ {B : VariableComplex.{0, 0} (ZMod 2)} {e : Degrees B} {a} {φ : B ⟶ C}, e.IsGraded →
      e.HasShift d a φ → e.HasShift d' (a + r) (φ ≫ χ) → φ ≫ χ' = φ ≫ χ) ∧
    ∀ {B : VariableComplex.{0, 0} (ZMod 2)} {e : Degrees B} {a} {ψ : C' ⟶ B}, e.IsGraded →
      d'.HasShift e a ψ → d.HasShift e (r + a) (χ ≫ ψ) → χ' ≫ ψ = χ ≫ ψ := by
  induction χ using Quotient.inductionOn with
  | h F =>
    refine ⟨VariableComplex.homMk (part d d' r F.1) (isEquivariantChainMap_part hd hd' F.2),
      ⟨_, _, shifts_part, rfl⟩, ?_, ?_⟩
    · rintro B e a _ he ⟨A, hA, hs, rfl⟩ ⟨G, hG, hr, h⟩
      have h₁ := (VariableComplex.homMk_eq_iff (F.2.comp hA) hG).1 h
      have h₂ := areEquivariantlyHomotopic_part (r := a + r) he hd' h₁
      rw [hr.part_eq, hs.comp_part] at h₂
      exact (VariableComplex.homMk_eq_iff _ (F.2.comp hA)).2 (h₂.trans h₁.symm)
    · rintro B e a _ he ⟨A, hA, hs, rfl⟩ ⟨G, hG, hr, h⟩
      have h₁ := (VariableComplex.homMk_eq_iff (hA.comp F.2) hG).1 h
      have h₂ := areEquivariantlyHomotopic_part (r := r + a) hd he h₁
      rw [hr.part_eq, hs.part_comp] at h₂
      exact (VariableComplex.homMk_eq_iff _ (hA.comp F.2)).2 (h₂.trans h₁.symm)

end Graded

variable {φ : C ⟶ C'} {ψ : C' ⟶ C''}

/-- Composites of morphisms that shift the degrees. -/
theorem HasShift.comp (hφ : d.HasShift d' r φ) (hψ : d'.HasShift d'' a ψ) :
    d.HasShift d'' (r + a) (φ ≫ ψ) := by
  obtain ⟨F, hF, hr, rfl⟩ := hφ
  obtain ⟨A, hA, hs, rfl⟩ := hψ
  exact ⟨_, hA.comp hF, hr.comp hs, rfl⟩

/-- Morphisms before and after that do not shift the degrees. -/
theorem HasShift.conj {B B' : VariableComplex.{0, 0} (ZMod 2)} {e : Degrees B} {e' : Degrees B'}
    {α : B ⟶ C} {β : C' ⟶ B'} (hα : e.HasShift d 0 α) (hφ : d.HasShift d' r φ)
    (hβ : d'.HasShift e' 0 β) : e.HasShift e' r (α ≫ φ ≫ β) := by
  simpa using hα.comp (hφ.comp hβ)

/-- The identity does not shift the degrees. -/
theorem hasShift_id (d : Degrees C) : d.HasShift d 0 (𝟙 C) := by
  refine ⟨_, .id, fun p q h => ?_, rfl⟩
  rw [LinearMap.id_apply, Module.Basis.repr_self] at h
  rw [add_zero, (Finsupp.single_apply_ne_zero.1 h).1]

/-- The shift of the last factor of a composite. -/
theorem HasShift.of_epi (hd : d.IsGraded) (hd' : d'.IsGraded) (hd'' : d''.IsGraded) [Epi φ]
    (hφ : d.HasShift d' a φ) (h : d.HasShift d'' (a + r) (φ ≫ ψ)) : d'.HasShift d'' r ψ := by
  obtain ⟨ψ', h', e, -⟩ := exists_part hd' hd'' ψ r
  exact (cancel_epi φ).1 (e hd hφ h) ▸ h'

/-- The shift of the first factor of a composite. -/
theorem HasShift.of_mono (hd : d.IsGraded) (hd' : d'.IsGraded) (hd'' : d''.IsGraded) [Mono ψ]
    (hψ : d'.HasShift d'' a ψ) (h : d.HasShift d'' (r + a) (φ ≫ ψ)) : d.HasShift d' r φ := by
  obtain ⟨φ', h', -, e⟩ := exists_part hd hd' φ r
  exact (cancel_mono ψ).1 (e hd'' hψ h) ▸ h'

/-- The zero morphism has every shift. -/
theorem hasShift_zero : d.HasShift d' r 0 :=
  ⟨0, .zero, fun p q h => absurd (by simp) h, rfl⟩

/-- **A retract by morphisms of one shift** does not shift the degrees. -/
theorem HasShift.zero_of_comp_eq_id (hd : d.IsGraded) {φ : C ⟶ C'} {ψ : C' ⟶ C}
    (hφ : d.HasShift d' r φ) (hψ : d'.HasShift d r ψ) (h : φ ≫ ψ = 𝟙 C) :
    d.HasShift d' 0 φ ∧ d'.HasShift d 0 ψ := by
  obtain rfl | hr := eq_or_ne r 0
  · exact ⟨hφ, hψ⟩
  · have h0 : 𝟙 C = 0 := d.hasShift_id.eq_zero hd hd (h ▸ hφ.comp hψ) fun e => hr (by linarith)
    rw [← Category.id_comp φ, ← Category.comp_id ψ, h0, Limits.zero_comp, Limits.comp_zero]
    exact ⟨hasShift_zero, hasShift_zero⟩

/-- Summands by morphisms that do not shift the degrees. -/
theorem hasShift_summand {ι : Type*} [Fintype ι] {A : ι → VariableComplex.{0, 0} (ZMod 2)}
    {i : ∀ s, A s ⟶ C} {π : ∀ s, C ⟶ A s}
    (h : ∀ s, i s ≫ π s = 𝟙 _) (h0 : ∀ s t, s ≠ t → i s ≫ π t = 0) (hsum : ∑ s, π s ≫ i s = 𝟙 _)
    {e : ∀ s, Degrees (A s)} (he : ∀ s, (e s).IsGraded) (hd : d.IsGraded)
    (hi : ∀ s, (e s).HasShift d 0 (i s)) (t : ι) : d.HasShift (e t) 0 (π t) := by
  obtain ⟨π', h', hπ, -⟩ := exists_part hd (he t) (π t) 0
  have key : ∀ s, i s ≫ π' = i s ≫ π t := fun s => hπ (he s) (hi s) (by
    obtain rfl | hst := eq_or_ne s t
    · rw [h, zero_add]
      exact hasShift_id _
    · rw [h0 s t hst]
      exact hasShift_zero)
  have e : π' = π t := by
    rw [← Category.id_comp π', ← Category.id_comp (π t), ← hsum, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun s _ => by rw [Category.assoc, Category.assoc, key]
  exact e ▸ h'

end Degrees

end FurtherProofs.FloerNaturality
