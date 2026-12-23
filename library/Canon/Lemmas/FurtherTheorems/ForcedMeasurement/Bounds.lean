/-
The bounds for a forced measurement with the wanted pair on the right.
-/
import Canon.Lemmas.FurtherTheorems.ForcedMeasurement.Attempts
import Canon.Lemmas.FurtherTheorems.ForcedMeasurement.Overlap

/-!
# Bounds for the forced measurement of the last two of three anyons

Three anyons of charges `a`, `a*`, `a` start with the first two in the vacuum, and the last two are
to be forced to the vacuum. Without multiplicities an attempt made when the first two have charge
`e` succeeds with probability `d_e / d²`, so that the first `N` attempts all fail with probability
at most `(1 - d⁻²)^N` and the mean number of attempts is at most `d²`.

## Main results

* `FurtherTheorems.ForcedMeasurement.Reached.outcomeProbability_vacuum`: the success of one attempt.
* `FurtherTheorems.ForcedMeasurement.notHaltedProbability_le`: the failure of `N` attempts.
* `FurtherTheorems.ForcedMeasurement.expectedSteps_le`: the mean number of attempts.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory
open TensorCat.Measurement (atFirst pairFirst)

namespace FurtherTheorems.ForcedMeasurement

open Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {a : C} [Simple a] (p : UnitaryDual a)
  {t y : C}

/-- A state left by the outcome `e` of the first two anyons: the state `ψ` carried by a morphism
of the three anyons in the image of the projection onto `e`. -/
def Reached (ψ : t ⟶ y ⊗ a) (e : SimpleClass C) (φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))) : Prop :=
  ∃ f : a ⟶ a ⊗ (p.dual ⊗ a), f ≫ atFirst (chargeProj e (a ⊗ p.dual)) a = f ∧ φ = ψ ≫ y ◁ f

/-- The state before teleportation is left by the vacuum. -/
theorem reached_teleportState_true (ψ : t ⟶ y ⊗ a) :
    Reached p ψ (SimpleClass.unit ℂ C) (teleportState p true ψ) := by
  refine ⟨pairFirst p.unitPair a, ?_, rfl⟩
  rw [atFirst_chargeProj_unit, ← Category.assoc, pairFirst_isometry p.unitPair_isometry,
    Category.id_comp]

variable {p} {ψ : t ⟶ y ⊗ a}

/-- Two further measurements leave a state of the last outcome of the first two anyons. -/
theorem Reached.step {e : SimpleClass C} {φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))}
    (h : Reached p ψ e φ) (k : ℂ) (f e' : SimpleClass C) :
    Reached p ψ e' (k • teleportPairProj p true e' (teleportPairProj p false f φ)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨g, -, rfl⟩ := h
  refine ⟨k • (g ≫ a ◁ chargeProj f (p.dual ⊗ a) ≫ atFirst (chargeProj e' (a ⊗ p.dual)) a),
    ?_, ?_⟩
  · rw [Linear.smul_comp, Category.assoc, Category.assoc, TensorCat.Measurement.atFirst_comp,
      chargeProj_comp_self]
  · simp only [teleportPairProj, atFirst, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      Category.assoc, MonoidalCategory.whiskerLeft_comp]

variable [Simple t]

/-- In a state left by the outcome `e` the weight of the vacuum outcome of the last two anyons is
`d_e / d²` of the whole. -/
theorem Reached.stateNormSq_vacuum {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≤ 1) {φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))}
    (h : Reached p ψ e φ) :
    stateNormSq (teleportPairProj p false (SimpleClass.unit ℂ C) φ) =
      FPdim e.out / p.dim ^ 2 * stateNormSq φ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨f, hf, rfl⟩ := h
  have key : ∀ (c : ℂ) (g : a ⟶ a ⊗ (p.dual ⊗ a)), g ≫ dagger g = 𝟙 a →
      stateNormSq (ψ ≫ y ◁ (c • g)) = ‖c‖ ^ 2 * stateNormSq ψ := fun c g hg => by
    refine stateNormSq_carried ψ _ ?_
    rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, hg, smul_smul, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  -- a unit state with charge `e`, of which `f` is a multiple
  obtain ⟨c, g, hg, hg1, rfl⟩ : ∃ (c : ℂ) (g : a ⟶ a ⊗ (p.dual ⊗ a)),
      (c ≠ 0 → g ≫ atFirst (chargeProj e (a ⊗ p.dual)) a = g) ∧ g ≫ dagger g = 𝟙 a ∧
        f = c • g := by
    by_cases h0 : f = 0
    · exact ⟨0, vacuumBehind p, fun h => absurd rfl h, vacuumBehind_isometry p, by simp [h0]⟩
    · have hpos : 0 < stateNormSq f :=
        (stateNormSq_nonneg f).lt_of_ne fun h => h0 ((stateNormSq_eq_zero_iff f).1 h.symm)
      set s := Real.sqrt (stateNormSq f)
      have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hpos).ne'
      refine ⟨s, (s : ℂ)⁻¹ • f, fun _ => by rw [Linear.smul_comp, hf], ?_, ?_⟩
      · rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, comp_dagger_self_eq_stateNormSq,
          smul_smul, smul_smul, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne'),
          one_smul]
      · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hv : teleportPairProj p false (SimpleClass.unit ℂ C) (ψ ≫ y ◁ (c • g)) =
      ψ ≫ y ◁ ((c * daggerInner g (vacuumBehind p)) • vacuumBehind p) := by
    rw [teleportPairProj, whiskerLeft_chargeProj_unit, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Linear.smul_comp, comp_dagger_comp_self, smul_smul]
  rw [hv, key _ _ (vacuumBehind_isometry p), key _ _ hg1, norm_mul, mul_pow]
  by_cases hc : c = 0
  · simp [hc]
  rw [← norm_daggerInner_vacuumBehind_sq p he (hg hc) hg1, ← conj_daggerInner g, RCLike.norm_conj]
  ring

variable (hm : ∀ e : SimpleClass C, Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≤ 1)
  (hψ : IsUnitState ψ)

include hψ in
/-- Before an attempt the state is a unit state left by the last outcome of the first two anyons,
the vacuum at the start. -/
theorem reached_teleportState (h : List (SimpleClass C))
    (hn : (forcedMeasurement C).next h = some true)
    (hp : 0 < (forcedMeasurement C).probability stateInner (fun b => teleportPairProj p !b) h
      (teleportState p true ψ)) :
    Reached p ψ (h.getLast?.getD (SimpleClass.unit ℂ C))
        ((forcedMeasurement C).finalState stateInner (fun b => teleportPairProj p !b) h
          (teleportState p true ψ)) ∧
      IsUnitState ((forcedMeasurement C).finalState stateInner (fun b => teleportPairProj p !b) h
        (teleportState p true ψ)) :=
  reached_finalState (S := Reached p ψ) stateNormSq_nonneg stateNormSq_smul
    (act := fun b => teleportPairProj p !b)
    (fun m o z w => by cases m <;> exact Linear.smul_comp _ _ _ z w _)
    (fun b => re_stateInner_teleportPairProj p !b) (fun e v hv c f e' => hv.step c f e') h _ _
    (reached_teleportState_true p ψ) (isUnitState_teleportState_true p hψ) hn hp

/-- The outcome that left a unit state occurs. -/
theorem Reached.finrank_ne_zero {e : SimpleClass C} {φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))}
    (h : Reached p ψ e φ) (hφ : IsUnitState φ) :
    Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≠ 0 := fun h0 => by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have : Module.Finite ℂ (e.out ⟶ a ⊗ p.dual) := IsLocallyFinite.finite_hom (k := ℂ) _ _
  have := Module.finrank_zero_iff.1 h0
  obtain ⟨v, hv⟩ := chargeProj_eq_of_finrank_le_one e (a ⊗ p.dual) (h0.trans_le zero_le_one)
  obtain ⟨f, hf, rfl⟩ := h
  rw [hv, Subsingleton.elim v 0, Limits.comp_zero, atFirst, MonoidalPreadditive.zero_whiskerRight,
    Limits.zero_comp, Limits.comp_zero, Limits.comp_zero] at hf
  rw [← hf, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, IsUnitState,
    (stateNormSq_eq_zero_iff _).2 rfl] at hφ
  exact zero_ne_one hφ

/-- **The success of one attempt.** In a unit state left by the outcome `e` of the first two anyons
the last two are found in the vacuum with probability `d_e / d²`. -/
theorem Reached.outcomeProbability_vacuum {e : SimpleClass C}
    (he : Module.finrank ℂ (e.out ⟶ a ⊗ p.dual) ≤ 1) {φ : t ⟶ y ⊗ (a ⊗ (p.dual ⊗ a))}
    (h : Reached p ψ e φ) (hφ : IsUnitState φ) :
    outcomeProbability stateInner (teleportPairProj p false (SimpleClass.unit ℂ C)) φ =
      FPdim e.out / p.dim ^ 2 := by
  rw [outcomeProbability, re_stateInner_teleportPairProj, h.stateNormSq_vacuum he, hφ, mul_one]

include hm hψ

/-- **The failure of `N` attempts** has probability at most `(1 - d⁻²)^N`. -/
theorem notHaltedProbability_le (N : ℕ) :
    (forcedMeasurement C).notHaltedProbability stateInner (fun b => teleportPairProj p !b) (2 * N)
      (teleportState p true ψ) ≤ (1 - 1 / p.dim ^ 2) ^ N := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hu : stateNormSq (teleportState p true ψ) = 1 := isUnitState_teleportState_true p hψ
  rw [AdaptiveProtocol.notHaltedProbability_eq stateNormSq_nonneg stateNormSq_eq_zero_iff
    stateNormSq_smul (fun m o z w => by cases m <;> exact Linear.smul_comp _ _ _ z w _)
    (fun b => re_stateInner_teleportPairProj p !b) _ _ hu]
  have h := notHaltedWeight_le (S := Reached p ψ) (act := fun b => teleportPairProj p !b)
    ((div_le_one (pow_pos p.dim_pos 2)).2 (one_le_pow₀ p.one_le_dim))
    ((stateNormSq_eq_zero_iff _).2 rfl) (fun b v => sum_stateNormSq_teleportPairProj p (!b) v)
    (fun e v hv f e' => by simpa using hv.step 1 f e') (fun e v hv => ?_) N _ _
    (reached_teleportState_true p ψ)
  · rwa [hu, mul_one] at h
  · refine (mul_le_mul_of_nonneg_right ?_ (stateNormSq_nonneg v)).trans_eq
      (hv.stateNormSq_vacuum (hm e)).symm
    exact div_le_div_of_nonneg_right
      (FrobeniusPerron.one_le_FPdim ℂ e.out (Simple.not_isZero _)) (pow_nonneg p.dim_pos.le 2)

/-- **The mean number of attempts** is at most `d²`. -/
theorem expectedSteps_le :
    (forcedMeasurement C).expectedSteps stateInner (fun b => teleportPairProj p !b)
      (teleportState p true ψ) (· = true) ≤ ENNReal.ofReal (p.dim ^ 2) := by
  have h1 : 1 / p.dim ^ 2 ≤ 1 :=
    (div_le_one (pow_pos p.dim_pos 2)).2 (one_le_pow₀ p.one_le_dim)
  have hr1 : |1 - 1 / p.dim ^ 2| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    linarith [div_pos one_pos (pow_pos p.dim_pos 2)]
  refine (expectedSteps_eq _ _ _).trans_le ((ENNReal.tsum_le_tsum fun N =>
    ENNReal.ofReal_le_ofReal (notHaltedProbability_le hm hψ N)).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun N => pow_nonneg (sub_nonneg.2 h1) N)
    (summable_geometric_of_abs_lt_one hr1), tsum_geometric_of_abs_lt_one hr1, sub_sub_cancel,
    one_div, inv_inv]

end FurtherTheorems.ForcedMeasurement
