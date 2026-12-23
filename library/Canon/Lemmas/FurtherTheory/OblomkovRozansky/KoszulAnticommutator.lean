/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.KoszulDegree

/-!
# Multiplications and the differential of a push-forward

If a differential anticommutes with the multiplications by generators, up to terms that do not raise
the degree, then so does its extension, and the error of the extension does not raise the degree.

## Main results

* `FurtherTheory.Equation.liftDiff_anticomm_mem`: the extension.
* `FurtherTheory.Equation.curvature_apply_empty_mem`: its error.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory.Equation

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z S : BorelSpace G R₀ n ℓ}
  (E : Equation Z S) {F : S.Point → ℂ} (X : MixedFactorization Z fun z => F (E.toFun z))
  {ι : Type*} [Fintype ι] {γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ X.carrier}
  {g : ι → Z.Point → ℂ} (hg : ∀ k, g k ∈ Z.ring)

variable (ha : ∀ z x k, ∀ v ∈ degreeLT γ k,
  X.diff ∅ z (γ (x, 0) v) + γ (x, 0) (X.diff ∅ z v) ∈ degreeLT γ k)
include ha

omit [Fintype ι] in
/-- The lifted differential anticommutes with multiplications, up to terms that do not raise the
degree. -/
theorem liftDiff_anticomm_mem (s : S.Point) (x : ι → ℂ) {k : ℕ} {v : X.carrier}
    (hv : v ∈ degreeLT γ k) :
    E.liftDiff X ∅ s (γ (x, 0) v) + γ (x, 0) (E.liftDiff X ∅ s v) ∈ degreeLT γ k := by
  have hr := (isHomogeneousFor_top X.homogeneous).regular ∅
  have hL : (fun z => γ (x, 0) (X.diff ∅ z v)) ∈ regularMaps Z.ring X.carrier :=
    linearMap_comp_mem_regularMaps (γ (x, 0)) (hr v)
  have e : γ (x, 0) (E.liftDiff X ∅ s v) = E.liftMap hL s :=
    E.map_liftMap (hr v) (γ (x, 0)) hL (fun _ => rfl) s
  rw [e]
  refine (E.liftMap_add (hr (γ (x, 0) v)) hL s).symm ▸ ?_
  exact E.liftMap_mem_of_forall _ (fun z => ha z x k v hv) s

variable (hd : ∀ T z k, ∀ v ∈ degreeLT γ k, X.diff T z v - raiseField γ g T z v ∈ degreeLT γ k)
  (hγ : ∀ u v, γ u (γ u v) = (∑ k, u.1 k * u.2 k) • v)
include hg hd hγ

/-- The square of the lifted differential does not raise the degree. -/
theorem liftDiff_liftDiff_mem (s : S.Point) {k : ℕ} {v : X.carrier} (hv : v ∈ degreeLT γ k) :
    E.liftDiff X ∅ s (E.liftDiff X ∅ s v) ∈ degreeLT γ k := by
  let x : ι → ℂ := fun k => (E.lift ⟨g k, hg k⟩).1 s
  have h₁ : ∀ {w}, w ∈ degreeLT γ k → E.liftDiff X ∅ s w - γ (x, 0) w ∈ degreeLT γ k := fun hw => by
    have h := E.liftDiff_sub_mem X hg hd ∅ s hw
    rwa [raiseField, Forms.single_apply_self] at h
  have h₂ := E.liftDiff_anticomm_mem X ha s x hv
  have h₃ := h₁ (h₁ hv)
  have h₄ : γ (x, 0) (γ (x, 0) v) = 0 := by simp [hγ]
  have h₅ := add_mem h₂ h₃
  rw [map_sub, map_sub, h₄] at h₅
  convert h₅ using 1
  abel

/-- The error of the lifted differential does not raise the degree. -/
theorem curvature_apply_empty_mem (hF : F ∈ S.ring) (s : S.Point) {k : ℕ} {v : X.carrier}
    (hv : v ∈ degreeLT γ k) : (E.curvature X hF (constC v)).1 ∅ s ∈ degreeLT γ k := by
  let c : S.cochains X.carrier := ⟨Forms.single ∅ ((E.curvature X hF (constC v)).1 ∅),
    single_mem_cochains ∅ ((E.curvature X hF (constC v)).2 ∅)⟩
  have hc (s : S.Point) : c.1 ∅ s = (E.curvature X hF (constC v)).1 ∅ s := by
    simp only [c]
    rw [Forms.single_apply_self]
  have e (s : S.Point) : E.fn.1 s • (E.curvature X hF (constC v)).1 ∅ s =
      E.liftDiff X ∅ s (E.liftDiff X ∅ s v) - F s • v := by
    have e := congrFun₂ (congrArg Subtype.val (E.mulC_curvature X hF (constC v))) ∅ s
    rw [coe_mulC, Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, liftTotal_apply_empty,
      liftTotal_apply_empty, coe_mulC, coe_constC, Forms.single_apply_self] at e
    exact e
  have h : c ∈ valuedIn (degreeLT γ k) := E.mem_valuedIn_of_mulC_fn fun T s => by
    rw [coe_mulC]
    by_cases hT : T = ∅
    · rw [hT, hc, e]
      exact sub_mem (E.liftDiff_liftDiff_mem X hg ha hd hγ s hv) (Submodule.smul_mem _ _ hv)
    · have h0 : c.1 T s = 0 := by
        simp only [c]
        rw [Forms.single_apply_ne hT]
        rfl
      rw [h0, smul_zero]
      exact zero_mem _
  exact hc s ▸ h ∅ s

end FurtherTheory.Equation
