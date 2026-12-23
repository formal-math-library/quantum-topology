/-
The F-symbol of a forced measurement in any basis vectors for the states of two anyons.
-/
import Canon.Lemmas.FurtherTheorems.ForcedMeasurement.Bounds
import Canon.FurtherTheorems.ForcedMeasurement

/-!
# Basis vectors for the states of two anyons

## Main results

* `FurtherTheorems.ForcedMeasurement.nonempty_pairBasis`: a model without multiplicities has such
  vectors.
* `FurtherTheorems.ForcedMeasurement.norm_fSymbol_sq`: the F-symbol `[F^{a a* a}_a]_{e0}` has squared
  modulus `d_e / d²`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (atFirst pairFirst)

namespace FurtherTheorems.ForcedMeasurement

open Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- A state of positive norm has a unit multiple. -/
theorem exists_smul_isUnitState {c X : C} [Simple c] {u : c ⟶ X} (hu : u ≠ 0) :
    ∃ z : ℂ, IsUnitState (z • u) := by
  have hpos : 0 < stateNormSq u :=
    (stateNormSq_nonneg u).lt_of_ne fun h => hu ((stateNormSq_eq_zero_iff u).1 h.symm)
  refine ⟨((Real.sqrt (stateNormSq u))⁻¹ : ℝ), ?_⟩
  rw [IsUnitState, stateNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- A model without multiplicities has basis vectors for the states of two anyons. -/
theorem nonempty_pairBasis
    (hN : ∀ x y z : C, Simple x → Simple y → Simple z → fusionCoeff ℂ x y z ≤ 1) :
    Nonempty (PairBasis C) := by
  classical
  have key : ∀ a b c : C, ∃ v : c ⟶ a ⊗ b, Simple a → Simple b → Simple c →
      (fusionCoeff ℂ a b c ≠ 0 → IsUnitState v) ∧ ∀ u : c ⟶ a ⊗ b, ∃ z : ℂ, u = z • v := by
    intro a b c
    by_cases h : ∃ u : c ⟶ a ⊗ b, u ≠ 0
    · by_cases hc : Simple c
      · obtain ⟨u, hu⟩ := h
        obtain ⟨z, hz⟩ := exists_smul_isUnitState hu
        refine ⟨z • u, fun ha hb _ => ⟨fun _ => hz, fun u' => ?_⟩⟩
        have : Module.Finite ℂ (c ⟶ a ⊗ b) := IsLocallyFinite.finite_hom (k := ℂ) _ _
        have hne : z • u ≠ 0 := fun h0 => by
          rw [h0, IsUnitState, (stateNormSq_eq_zero_iff _).2 rfl] at hz
          exact zero_ne_one hz
        obtain ⟨w, hw⟩ := (finrank_eq_one_iff_of_nonzero' (z • u) hne).1
          (le_antisymm (hN a b c ha hb hc)
            (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hne⟩)) u'
        exact ⟨w, hw.symm⟩
      · exact ⟨0, fun _ _ h => absurd h hc⟩
    · push Not at h
      refine ⟨0, fun _ _ _ => ⟨fun h0 => absurd ?_ h0, fun u => ⟨0, by rw [h u, smul_zero]⟩⟩⟩
      have : Subsingleton (c ⟶ a ⊗ b) := ⟨fun x y => (h x).trans (h y).symm⟩
      exact Module.finrank_zero_of_subsingleton
  choose v hv using key
  exact ⟨⟨v, fun a b c ha hb hc => (hv a b c ha hb hc).1, fun a b c ha hb hc =>
    (hv a b c ha hb hc).2⟩⟩

/-- A unit state of a simple charge is an isometry. -/
theorem comp_dagger_of_isUnitState {t X : C} [Simple t] {u : t ⟶ X} (h : IsUnitState u) :
    u ≫ dagger u = 𝟙 t := by
  rw [comp_dagger_self_eq_stateNormSq, h, Complex.ofReal_one, one_smul]

/-- The factor between two unit states is a phase. -/
theorem norm_eq_one_of_isUnitState {t X : C} [Simple t] {u v : t ⟶ X} {z : ℂ}
    (hu : IsUnitState u) (hv : IsUnitState v) (h : u = z • v) : ‖z‖ = 1 := by
  rw [h, IsUnitState, stateNormSq_smul, hv, mul_one] at hu
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 hu

variable {a : C} [Simple a] (p : UnitaryDual a)

/-- If the charge `e` occurs in `a ⊗ a*`, then `a` occurs in `e ⊗ a`. -/
theorem fusionCoeff_out_ne_zero {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≠ 0) : fusionCoeff ℂ e.out a a ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have : Module.Finite ℂ (e.out ⟶ a ⊗ p.dual) := IsLocallyFinite.finite_hom (k := ℂ) _ _
  have : Module.Finite ℂ (a ⟶ e.out ⊗ a) := IsLocallyFinite.finite_hom (k := ℂ) _ _
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero he)
  let _ := p.exactPairing
  let _ := p.dualPairing
  let T := tensorRightHomEquiv a p.dual a e.out
  have h0 : T 0 = 0 := by simp [T, tensorRightHomEquiv]
  refine (Module.finrank_pos_iff_exists_ne_zero.2 ⟨T (dagger v), fun h => hv ?_⟩).ne'
  rw [← dagger_dagger v, T.injective (h.trans h0.symm), map_zero]

/-- The F-symbol `[F^{a a* a}_a]_{e0}` has squared modulus `d_e / d²` if `e` occurs. -/
theorem norm_fSymbol_sq (B : PairBasis C) {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) = 1) :
    ‖B.fSymbol a p.dual a a e.out (𝟙_ C)‖ ^ 2 = FPdim e.out / p.dim ^ 2 := by
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : Simple p.dual :=
    letI := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  have unit : ∀ {x y z : C} [Simple x] [Simple y] [Simple z] {u : z ⟶ x ⊗ y}, u ≠ 0 →
      IsUnitState (B.ket x y z) := fun {x y z} _ _ _ u hu => by
    have : Module.Finite ℂ (z ⟶ x ⊗ y) := IsLocallyFinite.finite_hom (k := ℂ) _ _
    exact B.isUnitState_ket x y z (Module.finrank_pos_iff_exists_ne_zero.2 ⟨u, hu⟩).ne'
  -- the tree with the last two anyons in the vacuum
  have hr : IsUnitState (ρ_ a).inv := by
    refine stateNormSq_eq_of_comp_dagger ?_
    rw [IsUnitaryFusion.dagger_rightUnitor_inv, Iso.inv_hom_id, Complex.ofReal_one, one_smul]
  have hw : IsUnitState p.unitPair' := by
    refine stateNormSq_eq_of_comp_dagger ?_
    rw [p.unitPair'_isometry, Complex.ofReal_one, one_smul]
  have ne : ∀ {t X : C} [Simple t] {u : t ⟶ X}, IsUnitState u → u ≠ 0 := fun {t X} _ u hu h0 => by
    rw [h0, IsUnitState, (stateNormSq_eq_zero_iff _).2 rfl] at hu
    exact zero_ne_one hu
  obtain ⟨z, hz⟩ := B.exists_eq_smul_ket a (𝟙_ C) a (ρ_ a).inv
  obtain ⟨z', hz'⟩ := B.exists_eq_smul_ket p.dual a (𝟙_ C) p.unitPair'
  have hn : ‖z * z'‖ = 1 := by
    rw [norm_mul, norm_eq_one_of_isUnitState hr (unit (ne hr)) hz,
      norm_eq_one_of_isUnitState hw (unit (ne hw)) hz', one_mul]
  have hV : vacuumBehind p = (z * z') • (B.ket a (𝟙_ C) a ≫ a ◁ B.ket p.dual a (𝟙_ C)) := by
    rw [vacuumBehind, hz, hz', MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
  -- the tree with the charge `e` of the first two
  have : Module.Finite ℂ (e.out ⟶ a ⊗ p.dual) := IsLocallyFinite.finite_hom (k := ℂ) _ _
  have he0 : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≠ 0 := he ▸ one_ne_zero
  have h1 := comp_dagger_of_isUnitState
    (B.isUnitState_ket e.out a a (fusionCoeff_out_ne_zero p he0))
  have h2 := comp_dagger_of_isUnitState (B.isUnitState_ket a p.dual e.out he0)
  have hg : (B.ket e.out a a ≫ B.ket a p.dual e.out ▷ a ≫ (α_ a p.dual a).hom) ≫
      atFirst (chargeProj e (a ⊗ p.dual)) a =
      B.ket e.out a a ≫ B.ket a p.dual e.out ▷ a ≫ (α_ a p.dual a).hom := by
    simp only [atFirst, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, comp_chargeProj]
  have hg1 : (B.ket e.out a a ≫ B.ket a p.dual e.out ▷ a ≫ (α_ a p.dual a).hom) ≫
      dagger (B.ket e.out a a ≫ B.ket a p.dual e.out ▷ a ≫ (α_ a p.dual a).hom) = 𝟙 a := by
    simp only [dagger_comp, IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_whiskerRight,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h2, id_whiskerRight, Category.id_comp, h1]
  rw [← norm_daggerInner_vacuumBehind_sq p he.le hg hg1, PairBasis.fSymbol, stateInner,
    ← conj_daggerInner, RCLike.norm_conj, hV, daggerInner_smul_left, norm_mul, hn, one_mul]

end FurtherTheorems.ForcedMeasurement
