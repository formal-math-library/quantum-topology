/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SymbolPrimitive
import Canon.Lemmas.KTheory.Spinors.GradedSymbol
import Canon.Lemmas.KTheory.Spinors.LinesSymbol

/-!
# The Bott class generates

For the trivial group the Bott class of coordinates is no proper multiple.  So in an infinite
cyclic group a class that a homomorphism takes to the Bott class is a generator, and it is plus or
minus every other generator.

## Main results

* `KTheory.eq_one_or_neg_one_of_bottClass_eq_zsmul`: the Bott class is not a proper multiple.
* `KTheory.eq_or_eq_neg_of_map_eq_bottClass`: the generator of an infinite cyclic group.
-/

open Matrix Topology
open scoped OnePoint

noncomputable section

namespace KTheory

variable {K W : Type*} [Group K] [TopologicalSpace K] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [T2Space W] {k : ℕ}

/-- Pairs of real coordinates are complex coordinates, with the same sum of squares. -/
theorem exists_complexCoordinates (k : ℕ) :
    ∃ g : (Fin (2 * k) → ℝ) ≃L[ℝ] (Fin k → ℂ), ∀ u, linesNorm (g u) = u ⬝ᵥ u := by
  let σ : Fin k × Fin 2 ≃ Fin (2 * k) :=
    (Equiv.prodComm _ _).trans finProdFinEquiv
  let f : (Fin (2 * k) → ℝ) ≃ₗ[ℝ] (Fin k → ℂ) :=
    { toFun := fun u i => ⟨u (σ (i, 0)), u (σ (i, 1))⟩
      invFun := fun z a => if (σ.symm a).2 = 0 then (z (σ.symm a).1).re else (z (σ.symm a).1).im
      map_add' := fun u v => funext fun i => Complex.ext (by simp) (by simp)
      map_smul' := fun r u => funext fun i => Complex.ext (by simp) (by simp)
      left_inv := fun u => funext fun a => by
        rcases h : σ.symm a with ⟨i, b⟩
        rw [σ.symm_apply_eq] at h
        subst h
        fin_cases b <;> simp
      right_inv := fun z => funext fun i => Complex.ext (by simp) (by simp) }
  refine ⟨f.toContinuousLinearEquiv, fun u => ?_⟩
  show ∑ i, ‖(⟨u (σ (i, 0)), u (σ (i, 1))⟩ : ℂ)‖ ^ 2 = ∑ a, u a * u a
  rw [← σ.sum_comp fun a => u a * u a, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_mk]

variable [Subsingleton K]

/-- **For the trivial group the Bott class is not a proper multiple.** -/
theorem eq_one_or_neg_one_of_bottClass_eq_zsmul (e : W ≃L[ℝ] (Fin (2 * k) → ℝ))
    {z : equivariantK0 (onePointAction (WithTrivialAction K W) (1 : K →* (ℂ →ₐ[ℂ] ℂ))
      fun _ => continuous_id)} {r : ℤ} (h : bottClass K e = r • z) : r = 1 ∨ r = -1 := by
  obtain ⟨g, hg⟩ := exists_complexCoordinates k
  let e' : WithTrivialAction K W ≃L[ℝ] (Fin k → ℂ) := e.trans g
  let χ : Fin k → (K →ₜ* Circle) := fun _ => 1
  set S := standardSpinors K e
  have he : ∀ (a : K) v i, e' (a • v) i = (χ i a : ℂ) * e' v i := fun a v i => by
    rw [WithTrivialAction.smul_eq]
    simp [χ]
  have hq : ∀ v : WithTrivialAction K W,
      e (WithTrivialAction.out v) ⬝ᵥ e (WithTrivialAction.out v) = linesNorm (e' v) :=
    fun v => (hg _).symm
  let f : WithTrivialAction K W ≃ₜ LinesSpace χ :=
    e'.toHomeomorph.trans (Homeomorph.piCongrRight fun i => WeightLine.toComplex (χ i)).symm
  have hf : ∀ v, linesCoord (f v) = e' v := fun v => funext fun i =>
    (WeightLine.toComplex (χ i)).apply_symm_apply (e' v i)
  have hfe : ∀ (a : K) v, f (a • v) = a • f v := fun a v => funext fun i =>
    (WeightLine.toComplex (χ i)).injective <| by
      rw [Pi.smul_apply, WeightLine.toComplex_smul]
      exact ((congrFun (hf (a • v)) i).trans (he a v i)).trans
        (congrArg _ (congrFun (hf v) i).symm)
  have hfe' : ∀ (a : K) y, f.symm (a • y) = a • f.symm y := fun a y =>
    f.injective (by rw [f.apply_symm_apply, hfe, f.apply_symm_apply])
  have hL := S.isLinearSymbol e' he hq
  have hclass : bottClass K e =
      (hL.isProperSymbol.comp_homeomorph f hfe).symbolClass S.continuous_evenRep
        S.continuous_oddRep := by
    suffices ∀ c q', c = S.halfClifford → (q' = fun v : WithTrivialAction K W =>
        e (WithTrivialAction.out v) ⬝ᵥ e (WithTrivialAction.out v)) →
        ∀ hc : IsProperSymbol S.evenRep S.oddRep c q',
          S.isProperSymbol.symbolClass S.continuous_evenRep S.continuous_oddRep =
            hc.symbolClass S.continuous_evenRep S.continuous_oddRep from
      this _ _ (funext fun v => by simp [SpinorModule.linesClifford, hf])
        (funext fun v => by rw [hf, hq]) _
    rintro c q' rfl rfl hc
    rfl
  refine hL.eq_one_or_neg_one_of_eq_zsmul (S.card_parts e')
    (equivariantK0.map (onePointPullback f.symm)
      (onePointPullback_onePointAction hfe' (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id) z) r ?_
  rw [← map_zsmul, ← h, hclass, ← hL.isProperSymbol.map_symbolClass_comp f hfe]
  symm
  refine (k0_map_map_eq _ _ _ _ (AlgHom.id ℂ _) (fun _ _ => rfl) (fun F => ?_) _).trans
    (k0_map_id (fun _ _ => rfl) _)
  refine ContinuousMap.ext fun x => ?_
  induction x using OnePoint.rec <;> simp

/-- **In an infinite cyclic group a class over the Bott class is a generator.** -/
theorem eq_or_eq_neg_of_map_eq_bottClass (e : W ≃L[ℝ] (Fin (2 * k) → ℝ)) {A : Type*}
    [AddCommGroup A] (ψ : A ≃+ ℤ)
    {f : A →+ equivariantK0 (onePointAction (WithTrivialAction K W) (1 : K →* (ℂ →ₐ[ℂ] ℂ))
      fun _ => continuous_id)} {w : A} (hw : f w = bottClass K e) :
    w = ψ.symm 1 ∨ w = -ψ.symm 1 := by
  have h1 : ψ w = 1 ∨ ψ w = -1 :=
    eq_one_or_neg_one_of_bottClass_eq_zsmul e (z := f (ψ.symm 1)) <| by
      rw [← hw, ← map_zsmul, ← map_zsmul, zsmul_one, Int.cast_id, ψ.symm_apply_apply]
  exact h1.imp (fun h => by rw [← h, ψ.symm_apply_apply])
    fun h => by rw [← map_neg, ← h, ψ.symm_apply_apply]

end KTheory

end
