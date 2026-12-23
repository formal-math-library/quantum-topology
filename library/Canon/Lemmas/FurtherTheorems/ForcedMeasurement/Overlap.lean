/-
The overlap of the fusion trees of three anyons in a forced measurement.
-/
import Canon.Lemmas.Anyon.TeleportAttempt

/-!
# The overlap of fusion trees in a forced measurement

Of three anyons of charges `a`, `a*`, `a` and total charge `a` the first two may have a definite
charge `e`, or the last two be in the vacuum.

## Main results

* `FurtherTheorems.ForcedMeasurement.vacuumBehind_expectation`: the weight `N_e d_e / d²` of the
  outcome `e` of the first pair when the last pair is in the vacuum.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (atFirst pairFirst)

namespace FurtherTheorems.ForcedMeasurement

open Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] (p : UnitaryDual a)

/-- The contraction of an endomorphism of `a ⊗ a*` with the loop of `a` on the right. -/
noncomputable def contractRight (P : a ⊗ p.dual ⟶ a ⊗ p.dual) : a ⟶ a :=
  (ρ_ a).inv ≫ a ◁ p.coev' ≫ (α_ a p.dual a).inv ≫ P ▷ a ≫ (α_ a p.dual a).hom ≫
    a ◁ dagger p.coev' ≫ (ρ_ a).hom

/-- The trace of an endomorphism of `a ⊗ a*` is the scalar of its contraction times `d`. -/
theorem fpTrace_eq_endScalar_contractRight (P : a ⊗ p.dual ⟶ a ⊗ p.dual) :
    fpTrace (a ⊗ p.dual) P = endScalar ℂ (contractRight p P) * (p.dim : ℂ) := by
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hunit : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  let _ := p.exactPairing
  let _ := p.dualPairing
  have : Simple p.dual := IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  have scalar : ∀ {x x' : C} [Simple x] (q : ExactPairing x x'),
      rightTr q (𝟙 x) = leftTr q (𝟙 x) → rightTr q = leftTr q := fun {x x'} _ q h => by
    refine LinearMap.ext fun f => ?_
    obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ x) f
    rw [← hc]
    change rightTr q (c • 𝟙 x : End x) = leftTr q (c • 𝟙 x : End x)
    rw [map_smul, map_smul]
    exact congrArg (c • ·) h
  have hp : rightTr p.exactPairing = leftTr p.exactPairing := scalar _ (by
    refine smul_id_injective ℂ hunit ?_
    beta_reduce
    rw [rightTr_smul_id, leftTr_smul_id]
    change p.coev ≫ (𝟙 a) ▷ p.dual ≫ dagger p.coev =
      dagger (dagger p.coev') ≫ p.dual ◁ (𝟙 a) ≫ dagger p.coev'
    rw [dagger_dagger, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, p.balanced])
  have hq : rightTr p.dualPairing = leftTr p.dualPairing := scalar _ (by
    refine smul_id_injective ℂ hunit ?_
    beta_reduce
    rw [rightTr_smul_id, leftTr_smul_id]
    change dagger (dagger p.coev') ≫ (𝟙 p.dual) ▷ a ≫ dagger (dagger (dagger p.coev')) =
      dagger (dagger p.coev) ≫ a ◁ (𝟙 p.dual) ≫ dagger p.coev
    simp only [dagger_dagger, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      p.balanced])
  let t : ExactPairing (a ⊗ p.dual) (a ⊗ p.dual) :=
    @ExactPairing.tensor C _ _ a p.dual p.dual a p.exactPairing p.dualPairing
  have ht := rightTr_tensor_eq_leftTr_tensor p.exactPairing p.dualPairing hp hq
  obtain ⟨Z₀, t₀, hR, hL⟩ := exists_exactPairing_trace_eq_fpTrace (a ⊗ p.dual)
  have hfp : rightTr t = fpTrace (a ⊗ p.dual) :=
    rightTr_eq_fpTrace_of_rightTr_eq_leftTr t₀ hR hL t ht
  have c1 : η_ (a ⊗ p.dual) (a ⊗ p.dual) ≫ P ▷ (a ⊗ p.dual) ≫
      dagger (η_ (a ⊗ p.dual) (a ⊗ p.dual)) =
      η_ a p.dual ≫ contractRight p P ▷ p.dual ≫ dagger (η_ a p.dual) := by
    have he : contractRight p P = (ρ_ a).inv ≫ a ◁ η_ p.dual a ≫ (α_ a p.dual a).inv ≫
        P ▷ a ≫ (α_ a p.dual a).hom ≫ a ◁ dagger (η_ p.dual a) ≫ (ρ_ a).hom := by
      change _ = (ρ_ a).inv ≫ a ◁ dagger (dagger p.coev') ≫ (α_ a p.dual a).inv ≫
        P ▷ a ≫ (α_ a p.dual a).hom ≫ a ◁ dagger (dagger (dagger p.coev')) ≫ (ρ_ a).hom
      rw [dagger_dagger]
      rfl
    rw [he, dagger_tensor_coevaluation, ExactPairing.tensor_coevaluation]
    monoidal
  refine smul_id_injective ℂ hunit ?_
  beta_reduce
  rw [← hfp, rightTr_smul_id]
  refine c1.trans ?_
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ a)
    (contractRight p P)
  rw [← hc, endScalar_smul_id (k := ℂ) (id_nonzero a)]
  change p.coev ≫ (c • 𝟙 a) ▷ p.dual ≫ dagger p.coev = _
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, p.coev_comp_dagger, smul_smul]

/-- The state of the three anyons with the last two in the vacuum. -/
noncomputable abbrev vacuumBehind : a ⟶ a ⊗ (p.dual ⊗ a) := (ρ_ a).inv ≫ a ◁ p.unitPair'

/-- The state with the last two anyons in the vacuum is a unit state. -/
theorem vacuumBehind_isometry : vacuumBehind p ≫ dagger (vacuumBehind p) = 𝟙 a :=
  pairBehind_isometry p.unitPair'_isometry a

/-- The vacuum projection of the last two anyons is the projection onto that state. -/
theorem whiskerLeft_chargeProj_unit :
    a ◁ chargeProj (SimpleClass.unit ℂ C) (p.dual ⊗ a) =
      dagger (vacuumBehind p) ≫ vacuumBehind p := by
  have : Simple p.dual :=
    letI := p.exactPairing
    IsMultitensor.simple_of_exactPairing ℂ a p.dual (h := inferInstance)
  rw [dagger_pairBehind_comp, chargeProj_unit_eq p.dualPairing p.unitPair'_isometry]

/-- With the last two anyons in the vacuum the first two have charge `e` with probability
`N_e d_e / d²`. -/
theorem vacuumBehind_expectation (e : SimpleClass C) :
    vacuumBehind p ≫ atFirst (chargeProj e (a ⊗ p.dual)) a ≫ dagger (vacuumBehind p) =
      (((Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) : ℝ) * FPdim e.out / p.dim ^ 2 : ℝ) : ℂ) •
        𝟙 a := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ a)
    (contractRight p (chargeProj e (a ⊗ p.dual)))
  have h := fpTrace_eq_endScalar_contractRight p (chargeProj e (a ⊗ p.dual))
  rw [← hc, endScalar_smul_id (k := ℂ) (id_nonzero a), fpTrace_chargeProj] at h
  have hw : vacuumBehind p ≫ atFirst (chargeProj e (a ⊗ p.dual)) a ≫ dagger (vacuumBehind p) =
      ((p.dim⁻¹ : ℝ) : ℂ) • contractRight p (chargeProj e (a ⊗ p.dual)) := by
    simp only [vacuumBehind, atFirst, UnitaryDual.unitPair', dagger_comp,
      IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_rightUnitor_inv, dagger_smul,
      Complex.conj_ofReal, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      smul_smul, contractRight, Category.assoc, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt p.dim_pos.le]
  have hd : (p.dim : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.dim_pos.ne'
  rw [hw, ← hc, smul_smul]
  congr 1
  push_cast
  field_simp
  linear_combination -h

/-- With `N_e ≤ 1` the morphisms `a ⟶ e ⊗ a` are the multiples of any one that is not zero. -/
theorem exists_smul_eq_of_finrank_le_one {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≤ 1) {g g' : a ⟶ e.out ⊗ a} (hg : g ≠ 0) :
    ∃ c : ℂ, g' = c • g := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : Module.Finite ℂ (e.out ⟶ a ⊗ p.dual) := IsLocallyFinite.finite_hom (k := ℂ) _ _
  let _ := p.dualPairing
  let T := (tensorRightHomEquiv a p.dual a e.out).symm
  have hT : ∀ (c : ℂ) (h : a ⟶ e.out ⊗ a), T (c • h) = c • T h := fun c h => by
    simp [T, tensorRightHomEquiv, MonoidalLinear.smul_whiskerRight]
  have h0 : T 0 = 0 := by simpa using hT 0 0
  have hne : dagger (T g) ≠ 0 := fun h => hg (T.injective (by
    rw [h0, ← dagger_dagger (T g), h, map_zero]))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (dagger (T g)) hne).1
    (le_antisymm he (Module.finrank_pos_iff_exists_ne_zero.2 ⟨_, hne⟩)) (dagger (T g'))
  refine ⟨starRingEnd ℂ c, T.injective ?_⟩
  rw [hT, ← dagger_dagger (T g'), ← hc, dagger_smul, dagger_dagger]

/-- Without multiplicities there is one state with charge `e` of the first two anyons, up to a
factor: the projection onto that charge is the projection onto any unit one. -/
theorem comp_atFirst_chargeProj {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≤ 1) {f : a ⟶ a ⊗ (p.dual ⊗ a)}
    (hf : f ≫ atFirst (chargeProj e (a ⊗ p.dual)) a = f) (hf1 : f ≫ dagger f = 𝟙 a)
    (g : a ⟶ a ⊗ (p.dual ⊗ a)) :
    g ≫ atFirst (chargeProj e (a ⊗ p.dual)) a = daggerInner g f • f := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨v, hv⟩ := chargeProj_eq_of_finrank_le_one e _ he
  set P := atFirst (chargeProj e (a ⊗ p.dual)) a with hP
  have hPd : dagger P = P := by
    simp only [hP, atFirst, dagger_comp, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_associator_inv,
      dagger_chargeProj, Category.assoc]
  have hfac : ∀ h : a ⟶ a ⊗ (p.dual ⊗ a),
      h ≫ P = (h ≫ (α_ a p.dual a).inv ≫ dagger v ▷ a) ≫ v ▷ a ≫ (α_ a p.dual a).hom := by
    intro h
    simp only [hP, atFirst, hv, comp_whiskerRight, Category.assoc]
  have hne : f ≫ (α_ a p.dual a).inv ≫ dagger v ▷ a ≠ 0 := fun h0 => by
    have h := hfac f
    rw [h0, Limits.zero_comp, hf] at h
    rw [h, Limits.zero_comp] at hf1
    exact id_nonzero a hf1.symm
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_le_one p he
    (g' := g ≫ (α_ a p.dual a).inv ≫ dagger v ▷ a) hne
  have hgc : g ≫ P = c • f := by
    rw [hfac g, hc, Linear.smul_comp, ← hfac f, hf]
  have hfd : P ≫ dagger f = dagger f := by
    rw [← hPd, ← dagger_comp, hf]
  have h1 : g ≫ dagger f = c • 𝟙 a := by
    rw [← hfd, ← Category.assoc, hgc, Linear.smul_comp, hf1]
  rw [comp_dagger_eq_daggerInner_smul] at h1
  rw [hgc, smul_id_injective ℂ (id_nonzero a) h1]

/-- **The modulus of the F-symbol.** Without multiplicities a unit state with charge `e` of the
first two anyons and the state with the last two in the vacuum have an overlap of squared modulus
`d_e / d²`. -/
theorem norm_daggerInner_vacuumBehind_sq {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≤ 1) {f : a ⟶ a ⊗ (p.dual ⊗ a)}
    (hf : f ≫ atFirst (chargeProj e (a ⊗ p.dual)) a = f) (hf1 : f ≫ dagger f = 𝟙 a) :
    ‖daggerInner (vacuumBehind p) f‖ ^ 2 = FPdim e.out / p.dim ^ 2 := by
  have hn : (Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) : ℝ) = 1 := by
    have : Module.Finite ℂ (e.out ⟶ a ⊗ p.dual) := IsLocallyFinite.finite_hom (k := ℂ) _ _
    obtain ⟨v, hv⟩ := chargeProj_eq_of_finrank_le_one e _ he
    have hv0 : v ≠ 0 := fun h0 => by
      have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
      rw [hv, h0, Limits.comp_zero, atFirst, MonoidalPreadditive.zero_whiskerRight,
        Limits.zero_comp, Limits.comp_zero, Limits.comp_zero] at hf
      rw [← hf, Limits.zero_comp] at hf1
      exact id_nonzero a hf1.symm
    exact_mod_cast le_antisymm he (Module.finrank_pos_iff_exists_ne_zero.2 ⟨v, hv0⟩)
  have h := vacuumBehind_expectation p e
  rw [hn, one_mul, ← Category.assoc, comp_atFirst_chargeProj p he hf hf1, Linear.smul_comp,
    comp_dagger_eq_daggerInner_smul, smul_smul] at h
  have h' := smul_id_injective ℂ (id_nonzero a) h
  beta_reduce at h'
  rw [← conj_daggerInner (vacuumBehind p) f, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h'
  exact_mod_cast h'

end FurtherTheorems.ForcedMeasurement
