/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Sewing.Contragredient
import Canon.Lemmas.FurtherProofs.AffineModules.Irreducible
import Canon.Lemmas.FurtherProofs.AffineModules.Vacuum

/-!
# Dual weights

The graded dual of an integrable module of the affine algebra is an integrable module again.  Its
weight is `0` if the weight of the module is `0`, and the dual of the dual has the first weight.

## Main results

* `LieAlgebra.AffineDatum.IsIntegrable.eq_zero_of_dual`: the dual of the weight `0`.
* `LieAlgebra.AffineDatum.IsIntegrable.eq_of_dual_dual`: the dual of the dual weight.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

/-- A vector of a level is detected by the bounded linear forms. -/
theorem Currents.Grading.exists_apply_ne_zero {k g M : Type*} [Field k] [LieRing g]
    [LieAlgebra k g] [AddCommGroup M] [Module k M] {κ : LinearMap.BilinForm k g} {ℓ : k}
    {J : Currents κ ℓ M} (G : J.Grading) {d : ℤ} {v : M} (hv : v ∈ G.level d) (hv0 : v ≠ 0) :
    ∃ φ : G.boundedDual, (φ : Module.Dual k M) v ≠ 0 := by
  by_contra! h
  refine hv0 (congrArg Subtype.val ((Module.forall_dual_apply_eq_zero_iff k
    (⟨v, hv⟩ : G.level d)).1 fun f => ?_))
  obtain ⟨φ, hφ, hφf⟩ := G.exists_extend d f
  rw [← hφf]
  exact h ⟨φ, G.dualLevel_le d hφ⟩

namespace AffineDatum

open AffineLaurent LaurentSeries

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}
  {ℓ : ℂ} {M M' M'' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup M''] [Module ℂ M''] {ρ : D.LevelModule ℓ M} {ρ' : D.LevelModule ℓ M'}
  {ρ'' : D.LevelModule ℓ M''} {w w' : ι → ℂ} {v : M} {v' : M'}

/-- **The weight `0` is its own dual.** -/
theorem IsIntegrable.eq_zero_of_dual [LieAlgebra.IsSimple ℂ g] (h : D.IsIntegrable ρ 0 v)
    (h' : D.IsIntegrable ρ' w' v') {hρ : IsSmoothModule ρ} (G : (currents ρ hρ).Grading)
    (hv : v ∈ G.level 0) (e : M' ≃ₗ[ℂ] G.boundedDual)
    (he : ∀ m x u' u, (e (modeMap ρ' m x u') : Module.Dual ℂ M) u =
      -(e u' : Module.Dual ℂ M) (modeMap ρ (-m) x u)) : w' = 0 := by
  have hreg : ∀ m x, 0 ≤ m → modeMap ρ m x v = 0 := fun m x hm =>
    h.regular_apply _ (fun k hk => HahnSeries.coeff_single_of_ne (by omega)) x
  have hf : ∀ o u', (e (ρ'.toLieHom (D.f o) u') : Module.Dual ℂ M) v = 0 := fun o u' => by
    have h0 : ∀ m x, m ≤ 0 → (e (modeMap ρ' m x u') : Module.Dual ℂ M) v = 0 := fun m x hm => by
      rw [he, hreg _ _ (by omega), map_zero, neg_zero]
    cases o with
    | none => exact h0 (-1) D.E (by decide)
    | some i => exact h0 0 (D.gen.f i) le_rfl
  have hne : (e v' : Module.Dual ℂ M) v ≠ 0 := fun h0 => by
    obtain ⟨φ, hφ⟩ := G.exists_apply_ne_zero hv h.ne_zero
    obtain ⟨u', rfl⟩ := e.surjective φ
    refine hφ ?_
    have hle : (⊤ : Submodule ℂ M') ≤
        LinearMap.ker ((G.boundedDual.subtype ∘ₗ e.toLinearMap).flip v) := by
      rw [← span_words_eq_top h'.toIsHighest h'.gen, Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      cases s with
      | nil => exact h0
      | cons o s => exact hf o _
    exact hle (Submodule.mem_top (x := u'))
  funext i
  have h1 := he 0 (D.gen.h i) v' v
  rw [hreg _ _ (by decide), map_zero, neg_zero] at h1
  have h2 : modeMap ρ' 0 (D.gen.h i) v' = w' i • v' := h'.weight i
  rw [h2, map_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_right hne

/-- The pairing of a graded module with its dual is bounded in the levels of the dual. -/
theorem mem_boundedDual_of_dual {hρ : IsSmoothModule ρ} (G : (currents ρ hρ).Grading)
    {hρ' : IsSmoothModule ρ'} (G' : (currents ρ' hρ').Grading)
    (hspan : ∀ d, 0 < d → G'.level d ≤
      ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap ρ' (-k)) ⊤ (G'.level (d - k)))
    {B : M' →ₗ[ℂ] Module.Dual ℂ M}
    (hB : ∀ m x u' u, B (modeMap ρ' m x u') u = -B u' (modeMap ρ (-m) x u)) (u : M) :
    B.flip u ∈ G'.boundedDual := by
  have key : ∀ (n : ℕ) (a d : ℤ), a < n → a < d → ∀ u ∈ G.level a, ∀ u' ∈ G'.level d,
      B u' u = 0 := fun n => by
    induction n with
    | zero =>
      intro a d ha _ u hu u' _
      rw [G.level_neg a ha, Submodule.mem_bot] at hu
      rw [hu, map_zero]
    | succ n ih =>
      intro a d ha had u hu u' hu'
      rcases lt_or_ge a 0 with h | h
      · rw [G.level_neg a h, Submodule.mem_bot] at hu
        rw [hu, map_zero]
      have hle : G'.level d ≤ LinearMap.ker (B.flip u) :=
        (hspan d (by omega)).trans (iSup₂_le fun k hk => Submodule.map₂_le.2 fun x _ u₁ hu₁ => by
          have hu₂ : modeMap ρ k x u ∈ G.level (a - k) := G.mode_mem k x a u hu
          rw [LinearMap.mem_ker, LinearMap.flip_apply, hB, neg_neg,
            ih (a - k) (d - k) (by push_cast at ha; omega) (by omega) _ hu₂ _ hu₁, neg_zero])
      exact hle hu'
  have hle : ⨆ a, G.level a ≤ G'.boundedDual.comap B.flip :=
    iSup_le fun a u hu => ⟨a, fun d hd u' hu' => key (a.toNat + 1) a d (by omega) hd u hu u' hu'⟩
  exact hle (G.iSup_level ▸ Submodule.mem_top)

/-- **The dual of the dual weight** is the first weight. -/
theorem IsIntegrable.eq_of_dual_dual [DecidableEq ι] [LieAlgebra.IsSimple ℂ g]
    [FiniteDimensional ℂ g] {K : ℕ} {ρ : D.LevelModule (K : ℂ) M} {ρ' : D.LevelModule (K : ℂ) M'}
    {ρ'' : D.LevelModule (K : ℂ) M''} {w w'' : ι → ℂ} {v : M} {v'' : M''}
    (h : D.IsIntegrable ρ w v) (h'' : D.IsIntegrable ρ'' w'' v'')
    {hρ : IsSmoothModule ρ} (G : (currents ρ hρ).Grading) (hv : v ∈ G.level 0)
    (e : M' ≃ₗ[ℂ] G.boundedDual)
    (he : ∀ m x u' u, (e (modeMap ρ' m x u') : Module.Dual ℂ M) u =
      -(e u' : Module.Dual ℂ M) (modeMap ρ (-m) x u))
    {hρ' : IsSmoothModule ρ'} (G' : (currents ρ' hρ').Grading)
    (hspan : ∀ d, 0 < d → G'.level d ≤
      ⨆ (k : ℤ) (_ : 0 < k), Submodule.map₂ (modeMap ρ' (-k)) ⊤ (G'.level (d - k)))
    (e' : M'' ≃ₗ[ℂ] G'.boundedDual)
    (he' : ∀ m x u'' u', (e' (modeMap ρ'' m x u'') : Module.Dual ℂ M') u' =
      -(e' u'' : Module.Dual ℂ M') (modeMap ρ' (-m) x u')) : w'' = w := by
  let B : M' →ₗ[ℂ] Module.Dual ℂ M := G.boundedDual.subtype ∘ₗ e.toLinearMap
  let T : M →ₗ[ℂ] M'' := e'.symm.toLinearMap ∘ₗ
    B.flip.codRestrict G'.boundedDual (mem_boundedDual_of_dual G G' hspan he)
  have hT : ∀ u u', (e' (T u) : Module.Dual ℂ M') u' = (e u' : Module.Dual ℂ M) u := fun u u' => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e'.apply_symm_apply]
    rfl
  have hmode : ∀ m x u, modeMap ρ'' m x (T u) = T (modeMap ρ m x u) := fun m x u =>
    e'.injective (Subtype.ext (LinearMap.ext fun u' => by rw [he', hT, hT, he, neg_neg, neg_neg]))
  have hne : T v ≠ 0 := fun h0 => by
    obtain ⟨φ, hφ⟩ := G.exists_apply_ne_zero hv h.ne_zero
    obtain ⟨u', rfl⟩ := e.surjective φ
    exact hφ (by rw [← hT, h0, map_zero]; rfl)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h''.mem_span (u := T v) fun o => by
    cases o with
    | none => exact (hmode 1 D.F v).trans ((congrArg T (h.e_apply none)).trans (map_zero T))
    | some i => exact (hmode 0 (D.gen.e i) v).trans ((congrArg T (h.raise i)).trans (map_zero T)))
  funext i
  have h1 : modeMap ρ'' 0 (D.gen.h i) (T v) = w i • T v :=
    (hmode 0 (D.gen.h i) v).trans ((congrArg T (h.weight i)).trans (map_smul T _ _))
  have h2 : modeMap ρ'' 0 (D.gen.h i) (T v) = w'' i • T v := by
    rw [← hc, map_smul, smul_comm]
    exact congrArg _ (h''.weight i)
  exact smul_left_injective ℂ hne (h2.symm.trans h1)

end AffineDatum

end LieAlgebra
