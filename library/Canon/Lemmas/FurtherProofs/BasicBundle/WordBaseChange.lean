/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopBaseChange
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Change of parameters in the words on a curve

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.GluesSame.map`: points that glue isomorphic bundles.
* `HopfAlgebra.CellDatum.VacuumModule.value_map`: the values of vacua at words.
-/

noncomputable section

open HopfAlgebra LieAlgebra.AffineLaurent TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- Points that glue isomorphic bundles still do so after a change of parameters. -/
theorem GluesSame.map {γ γ' : Points k H (R ⊗[k] C.A)} (h : C.GluesSame γ γ') (f : R →ₐ[k] R') :
    C.GluesSame (pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A)) γ)
      (pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A)) γ') := by
  obtain ⟨ε, δ, rfl⟩ := h
  refine ⟨pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)) ε,
    pointsMap k H (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)) δ, ?_⟩
  have h₀ : (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k) =
      ((C.res₀ R').restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₀)) :=
    Algebra.TensorProduct.ext' fun r a => by simp
  have h₁ : (Algebra.TensorProduct.map f (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k) =
      ((C.res₁ R').restrictScalars k).comp (Algebra.TensorProduct.map f (AlgHom.id k C.A₁)) :=
    Algebra.TensorProduct.ext' fun r a => by simp
  rw [map_mul, map_mul, pointsMap_pointsMap, pointsMap_pointsMap, pointsMap_pointsMap,
    pointsMap_pointsMap, h₀, h₁]

end ClassicalLanglands.Picard.TwoChartCurve

namespace HopfAlgebra.CellDatum

section

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R']

/-- Change of parameters in the product of a word. -/
theorem map_word (f : R →ₐ[k] R') (w : List (ι × R)) :
    pointsMap k H f (D.word w) = D.word (w.map (Prod.map id f)) := by
  rw [word, word, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun p _ => D.map_x f p.1 p.2

end

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℕ}
  (N : D.VacuumModule hκ hκs ℓ) {C : TwoChartCurve ℂ} (E : C.Disc)

/-- Change of parameters in the value of a linear form at a word. -/
theorem VacuumModule.value_map {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R']
    [Algebra ℂ R'] (f : R →ₐ[ℂ] R') (φ : Module.Dual ℂ N.V) (w : List (ι × R ⊗[ℂ] C.A)) :
    N.value E φ (w.map (Prod.map id (Algebra.TensorProduct.map f (AlgHom.id ℂ C.A)))) =
      f (N.value E φ w) := by
  rw [value, value, ← evalForm_rTensor, D.rTensor_wordVector f N.isSmooth
    N.isVacuumModule.exists_pow_apply_eq_zero, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun p _ => Prod.ext rfl ?_
  exact (DFunLike.congr_fun (LaurentSeries.mapCoeffAlgHom_comp_expand E.exp f) p.2).symm

end HopfAlgebra.CellDatum
