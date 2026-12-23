/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BigCell
import Canon.Lemmas.FurtherProofs.BasicBundle.WordOperator

/-!
# Change of parameters in the words of root loops

The action of loops with coefficients in a `ℂ`-algebra `R`, the loops of words and their vectors are
compatible with maps `R → R'`.

## Main results

* `LieAlgebra.AffineLaurent.rTensor_seriesAction`: the action of loops.
* `HopfAlgebra.CellDatum.pointsMap_wordLoop`: the loop of a word.
* `HopfAlgebra.CellDatum.rTensor_wordVector`: the vector of a word.
-/

noncomputable section

open LieAlgebra.AffineLaurent
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R R' : Type*} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] (φ : R →ₐ[ℂ] R')

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ)

/-- Change of parameters in the action of a loop. -/
theorem rTensor_seriesAction (f : LaurentSeries R) (x : g) (w : R ⊗[ℂ] V) :
    φ.toLinearMap.rTensor V (seriesAction hρ R (f ⊗ₜ x) w) =
      seriesAction hρ R' (f.map φ ⊗ₜ x) (φ.toLinearMap.rTensor V w) := by
  induction w with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul r v =>
    have hr : ∀ w : R ⊗[ℂ] V, φ.toLinearMap.rTensor V (r • w) = φ r • φ.toLinearMap.rTensor V w :=
      fun w => by
        induction w with
        | zero => simp
        | add w w' hw hw' => simp only [smul_add, map_add, hw, hw']
        | tmul s v => simp [TensorProduct.smul_tmul']
    rw [LinearMap.rTensor_tmul, seriesAction_tmul, seriesAction_tmul, hr]
    exact congrArg _ ((φ.toLinearMap.rTensor V).toAddMonoidHom.map_finsum
      (finite_support_tmul_modeMap hρ f x v))

/-- Change of parameters in the values of a linear form. -/
theorem evalForm_rTensor (ψ : Module.Dual ℂ V) (w : R ⊗[ℂ] V) :
    evalForm R' ψ (φ.toLinearMap.rTensor V w) = φ (evalForm R ψ w) := by
  induction w with
  | zero => simp
  | add w w' hw hw' => simp only [map_add, hw, hw']
  | tmul r v => simp [evalForm]

end LieAlgebra.AffineLaurent

namespace HopfAlgebra.CellDatum

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum ℂ H ι X Y)

/-- Change of parameters in the loop of a word. -/
theorem pointsMap_wordLoop (Φ : LaurentSeries R →ₐ[ℂ] LaurentSeries R')
    (w : List (ι × LaurentSeries R)) :
    pointsMap ℂ H Φ (D.wordLoop w) = D.wordLoop (w.map (Prod.map id Φ)) := by
  rw [wordLoop, wordLoop, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => pointsMap_rootPoint Φ (D.root p.1) p.2

variable {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ)

/-- Change of parameters in the vector of a word. -/
theorem rTensor_wordVector
    (hn : ∀ (i : ι) (m : ℤ) (v : V), ∃ k, (modeMap ρ m (D.rootVector i) ^ k) v = 0) (v₀ : V)
    (w : List (ι × LaurentSeries R)) : φ.toLinearMap.rTensor V (D.wordVector hρ v₀ w) =
      D.wordVector hρ v₀ (w.map (Prod.map id fun f => f.map φ)) := by
  induction w with
  | nil => simp [wordVector]
  | cons p w ih =>
    obtain ⟨N, hN⟩ := exists_pow_restrictScalars_apply_eq_zero hρ
      (D.form_rootVector_self p.1 hκ) (hn p.1) p.2 (D.wordVector hρ v₀ w)
    have hpow : ∀ n, φ.toLinearMap.rTensor V
        (((seriesAction hρ R (p.2 ⊗ₜ D.rootVector p.1)).restrictScalars ℂ ^ n)
          (D.wordVector hρ v₀ w)) =
        ((seriesAction hρ R' (p.2.map φ ⊗ₜ D.rootVector p.1)).restrictScalars ℂ ^ n)
          (D.wordVector hρ v₀ (w.map (Prod.map id fun f => f.map φ))) := fun n => by
      induction n with
      | zero => exact ih
      | succ n hn =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← hn]
        exact rTensor_seriesAction φ hρ _ _ _
    have h1 : D.wordVector hρ v₀ (p :: w) = LieAlgebra.expSum (k := ℂ)
        ((seriesAction hρ R (p.2 ⊗ₜ D.rootVector p.1)).restrictScalars ℂ)
          (D.wordVector hρ v₀ w) := rfl
    have h2 : D.wordVector hρ v₀ ((p :: w).map (Prod.map id fun f => f.map φ)) =
        LieAlgebra.expSum (k := ℂ)
          ((seriesAction hρ R' (p.2.map φ ⊗ₜ D.rootVector p.1)).restrictScalars ℂ)
            (D.wordVector hρ v₀ (w.map (Prod.map id fun f => f.map φ))) := rfl
    rw [h1, h2, LieAlgebra.expSum_eq_sum hN,
      LieAlgebra.expSum_eq_sum (by rw [← hpow, hN, map_zero]), map_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [map_smul, hpow]

end HopfAlgebra.CellDatum
