/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.AffineModules.ConformalWeight
import Canon.Lemmas.FurtherProofs.AffineModules.Dual
import Canon.Lemmas.FurtherProofs.AffineModules.Duality
import Canon.Lemmas.FurtherProofs.AffineModules.Universal
import Canon.Lemmas.FurtherProofs.LevelVacua.LevelData

/-!
# The integrable modules of a simple Lie algebra

The weights of level at most `K` of a simple Lie algebra, with one integrable module for each, make
the data of the vacua.

## Main definitions

* `LieAlgebra.AffineDatum.levelData`: the modules of level `K`.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

open AffineLaurent

/-- There are finitely many weights of bounded level. -/
theorem finite_label {ι g : Type*} [Fintype ι] [LieRing g] [LieAlgebra ℂ g] (D : AffineDatum ι g)
    (hD : ∀ i, 0 < D.comark i) (K : ℕ) : Finite (D.Label K) := by
  have h : ∀ (w : D.Label K) i, w.1 i < K + 1 := fun w i => Nat.lt_succ_of_le <|
    ((Nat.le_mul_of_pos_left (w.1 i) (hD i)).trans (Finset.single_le_sum
      (f := fun i => D.comark i * w.1 i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans w.2
  exact Finite.of_injective (fun w i => (⟨w.1 i, h w i⟩ : Fin (K + 1))) fun w w' e =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))

/-- The level `0` of a graded module is stable under the loops without pole. -/
theorem loop_apply_mem_level_zero {ι g : Type*} [Fintype ι] [LieRing g] [LieAlgebra ℂ g]
    {D : AffineDatum ι g} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    {ρ : D.LevelModule ℓ M} {hρ : IsSmoothModule ρ} (G : (currents ρ hρ).Grading)
    {c : LaurentSeries ℂ} (hc : ∀ k < 0, c.coeff k = 0) (x : g) {u : M} (hu : u ∈ G.level 0) :
    ρ.toLieHom (loop _ _ (c ⊗ₜ x)) u ∈ G.level 0 := by
  obtain ⟨N, hN⟩ := hρ u
  rw [loop_apply_eq_sum ρ (fun d hd => hN d x hd) (lo := 0) (hi := N) hc (by omega)]
  refine sum_mem fun k hk => Submodule.smul_mem _ _ ?_
  have h : modeMap ρ k x u ∈ G.level (0 - k) := G.mode_mem k x 0 u hu
  rcases (Finset.mem_Icc.1 hk).1.eq_or_lt with rfl | hk
  · rwa [sub_zero] at h
  · rw [G.level_neg _ (by omega), Submodule.mem_bot] at h
    rw [h]
    exact zero_mem _

variable {ι g : Type} [Fintype ι] [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsSimple ℂ g] (D : AffineDatum ι g) (K : ℕ)

/-- Every weight of level at most `K` has an integrable module. -/
theorem exists_moduleCat (w : D.Label K) : ∃ (M : ModuleCat.{0} ℂ)
    (ρ : D.LevelModule (K : ℂ) M) (v : M), D.IsIntegrable ρ (fun i => (w.1 i : ℂ)) v := by
  obtain ⟨M, _, _, ρ, v, h⟩ := D.exists_isIntegrable K w
  exact ⟨ModuleCat.of ℂ M, ρ, v, h⟩

/-- The integrable module of a weight. -/
def integrableModule (w : D.Label K) : ModuleCat.{0} ℂ := (D.exists_moduleCat K w).choose

/-- The action of the affine algebra on the integrable module of a weight. -/
def integrableRep (w : D.Label K) : D.LevelModule (K : ℂ) (D.integrableModule K w) :=
  (D.exists_moduleCat K w).choose_spec.choose

/-- The highest weight vector of the integrable module of a weight. -/
def integrableVector (w : D.Label K) : D.integrableModule K w :=
  (D.exists_moduleCat K w).choose_spec.choose_spec.choose

theorem isIntegrable_integrableVector (w : D.Label K) :
    D.IsIntegrable (D.integrableRep K w) (fun i => (w.1 i : ℂ)) (D.integrableVector K w) :=
  (D.exists_moduleCat K w).choose_spec.choose_spec.choose_spec

theorem isSmoothModule_integrableRep (w : D.Label K) : IsSmoothModule (D.integrableRep K w) :=
  isSmoothModule_of_cyclic (D.isIntegrable_integrableVector K w).pos
    (D.isIntegrable_integrableVector K w).gen

variable [DecidableEq ι]

/-- The graded dual of an integrable module is the integrable module of a weight. -/
theorem exists_dualLabel (w : D.Label K) : ∃ (w' : D.Label K)
    (G : (currents (D.integrableRep K w) (D.isSmoothModule_integrableRep K w)).Grading)
    (e : D.integrableModule K w' ≃ₗ[ℂ] G.boundedDual),
    D.integrableVector K w ∈ G.level 0 ∧ (∀ d, (G.level d).FG) ∧
      G.level 0 =
        (currents (D.integrableRep K w) (D.isSmoothModule_integrableRep K w)).singularVectors ∧
      (∀ d, 0 < d → G.level d ≤ ⨆ (k : ℤ) (_ : 0 < k),
        Submodule.map₂ (modeMap (D.integrableRep K w) (-k)) ⊤ (G.level (d - k))) ∧
      ∀ m x u' u,
        (e (modeMap (D.integrableRep K w') m x u') : Module.Dual ℂ (D.integrableModule K w)) u =
          -(e u' : Module.Dual ℂ (D.integrableModule K w))
            (modeMap (D.integrableRep K w) (-m) x u) := by
  obtain ⟨_, G, σ, w', φ, hv, hfg, h0, hspan, hσ, hφ⟩ :=
    (D.isIntegrable_integrableVector K w).exists_dual
  obtain ⟨e, -, he⟩ := (D.isIntegrable_integrableVector K w').exists_equiv hφ
  refine ⟨w', G, e, hv, hfg, h0, hspan, fun m x u' u => ?_⟩
  rw [← hσ]
  exact congrArg (fun ψ : G.boundedDual => (ψ : Module.Dual ℂ (D.integrableModule K w)) u) (he _ u')

/-- The weight of the dual module. -/
def dualLabel (w : D.Label K) : D.Label K := (D.exists_dualLabel K w).choose

theorem dualLabel_dualLabel (w : D.Label K) : D.dualLabel K (D.dualLabel K w) = w := by
  obtain ⟨G, e, hv, -, -, -, he⟩ := (D.exists_dualLabel K w).choose_spec
  obtain ⟨G', e', -, -, -, hspan, he'⟩ := (D.exists_dualLabel K (D.dualLabel K w)).choose_spec
  have h := (D.isIntegrable_integrableVector K w).eq_of_dual_dual
    (D.isIntegrable_integrableVector K _) G hv e he G' hspan e' he'
  exact Subtype.ext (funext fun i => Nat.cast_injective (congrFun h i))

theorem dualLabel_of_eq_zero {w : D.Label K} (hw : w.1 = 0) : (D.dualLabel K w).1 = 0 := by
  obtain ⟨G, e, hv, -, -, -, he⟩ := (D.exists_dualLabel K w).choose_spec
  have h0 := D.isIntegrable_integrableVector K w
  rw [show (fun i => ((w.1 i : ℕ) : ℂ)) = 0 from funext fun _ => by rw [hw]; exact Nat.cast_zero]
    at h0
  have h := h0.eq_zero_of_dual (D.isIntegrable_integrableVector K _) G hv e he
  exact funext fun i => Nat.cast_eq_zero.1 (congrFun h i)

/-- **The integrable modules of level `K`** of a simple Lie algebra. -/
def levelData (hD : ∀ i, 0 < D.comark i) : LevelVacua.LevelData where
  index := ι
  algebra := g
  datum := D
  form_nondegenerate := D.form_nondegenerate
  sum_lie_lie_dualBasis b x := D.sum_lie_lie_dualBasis b x
  nilpotents := D.exists_span_nilpotent.choose
  span_nilpotents := D.exists_span_nilpotent.choose_spec.1
  E_mem_nilpotents := D.exists_span_nilpotent.choose_spec.2.1
  level := K
  finiteLabel := D.finite_label hD K
  dual := D.dualLabel K
  dual_dual := D.dualLabel_dualLabel K
  dual_zero := Subtype.ext (D.dualLabel_of_eq_zero K rfl)
  module := D.integrableModule K
  rep := D.integrableRep K
  highestVector := D.integrableVector K
  isIntegrable := D.isIntegrable_integrableVector K
  isSmoothModule_rep := D.isSmoothModule_integrableRep K
  eq_bot_or_top w _ := (D.isIntegrable_integrableVector K w).eq_bot_or_top
  mem_span_highestVector w _ := (D.isIntegrable_integrableVector K w).mem_span
  exists_pow_apply_eq_zero w x hx := D.exists_span_nilpotent.choose_spec.2.2.2.2
    (D.isIntegrable_integrableVector K w) x hx
  exists_fg_stable w := by
    obtain ⟨G, -, hv, hfg, -⟩ := (D.exists_dualLabel K w).choose_spec
    exact ⟨G.level 0, hfg 0, hv, fun c hc x u => loop_apply_mem_level_zero G hc x⟩
  exists_hom w := (D.isIntegrable_integrableVector K w).exists_hom
  exists_pairing w := (D.exists_dualLabel K w).choose_spec
  conformalWeight w := ((D.isIntegrable_integrableVector K w).exists_energy_nonneg
    (hρ := D.isSmoothModule_integrableRep K w)).choose
  sugawara_zero_highestVector w :=
    (D.isIntegrable_integrableVector K w).exists_energy_nonneg.choose_spec.2.2

variable {D} {K}

theorem conformalWeight_nonneg (hD : ∀ i, 0 < D.comark i) (w : D.Label K) :
    0 ≤ (D.levelData K hD).conformalWeight w :=
  (D.isIntegrable_integrableVector K w).exists_energy_nonneg.choose_spec.1

theorem conformalWeight_pos (hD : ∀ i, 0 < D.comark i) {w : D.Label K} (hw : w.1 ≠ 0) :
    0 < (D.levelData K hD).conformalWeight w :=
  (D.isIntegrable_integrableVector K w).exists_energy_nonneg.choose_spec.2.1 hw

end LieAlgebra.AffineDatum
