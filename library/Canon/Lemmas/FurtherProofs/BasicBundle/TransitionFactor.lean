/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.CurveWords
import Canon.Lemmas.FurtherProofs.BasicBundle.DiscPlace
import Canon.Lemmas.FurtherProofs.LoopAtlas.Generation

/-!
# The factor between two words of one bundle

## Main result

* `HopfAlgebra.CellDatum.exists_factor`: the values of the vacua at two words that glue isomorphic
  bundles differ by the powers of one number.
-/

noncomputable section

open HopfAlgebra LieAlgebra LieAlgebra.AffineLaurent StackVerlinde.Bridge TensorProduct
open AlgebraicSet CurveField CurveField.Complex
open ClassicalLanglands.Picard (TwoChartCurve)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {C : TwoChartCurve ℂ}

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra in
/-- Expansions of functions over the complex numbers. -/
theorem Disc.expand_eq (E : C.Disc) (a : ℂ ⊗[ℂ] C.A) :
    LaurentSeries.expand E.exp ℂ a = E.exp (Algebra.TensorProduct.lid ℂ C.A a) := by
  induction a with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul r a =>
    rw [LaurentSeries.expand_tmul, Algebra.TensorProduct.lid_tmul, Algebra.smul_def, map_mul,
      E.exp_algebraMap]
    congr 1

/-- Functions on the first chart over the complex numbers. -/
theorem lid_res₀ (a : ℂ ⊗[ℂ] C.A₀) : Algebra.TensorProduct.lid ℂ C.A (C.res₀ ℂ a) =
    C.i₀ (Algebra.TensorProduct.lid ℂ C.A₀ a) := by
  induction a with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r a => simp

/-- Functions on the second chart over the complex numbers. -/
theorem lid_res₁ (a : ℂ ⊗[ℂ] C.A₁) : Algebra.TensorProduct.lid ℂ C.A (C.res₁ ℂ a) =
    C.i₁ (Algebra.TensorProduct.lid ℂ C.A₁ a) := by
  induction a with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul r a => simp

end ClassicalLanglands.Picard.TwoChartCurve

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {C : TwoChartCurve ℂ}

/-- The value of a linear form at a word over the complex numbers. -/
theorem VacuumModule.value_eq_wordApply {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ) (E : C.Disc)
    (φ : Module.Dual ℂ N.V) (w : List (ι × ℂ ⊗[ℂ] C.A)) :
    N.value E φ w = φ (D.wordApply N.ρ
      (w.map (Prod.map id fun a => E.exp (Algebra.TensorProduct.lid ℂ C.A a))) N.v₀) := by
  have h : (w.map fun p => (p.1, LaurentSeries.expand E.exp ℂ p.2)) =
      w.map (Prod.map id fun a => E.exp (Algebra.TensorProduct.lid ℂ C.A a)) :=
    List.map_congr_left fun p _ => Prod.ext rfl (E.expand_eq p.2)
  rw [value, h, wordVector_eq_tmul]
  simp [evalForm]

variable [Algebra.FiniteType ℂ H] [IsSimple ℂ (PointDerivation ℂ H)] [Module.Finite ℤ X]
  (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) {I : Type} [Fintype I]
  {A : AffineDatum I (PointDerivation ℂ H)}
  (hA : ∀ a, ∃ z : I → ℂ, ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = z i • D.rootVector a)
  {hκ : A.form.lieInvariant (PointDerivation ℂ H)} {hκs : A.form.IsSymm}

include hD hA in
/-- **Two words that glue isomorphic bundles**: the values of the vacua of all levels differ by the
powers of one number. -/
theorem exists_factor (E : C.Disc) (N₁ : D.VacuumModule hκ hκs 1) {w w' : List (ι × ℂ ⊗[ℂ] C.A)}
    (h : C.GluesSame (D.word w) (D.word w')) :
    ∃ c : ℂˣ, ∀ (ℓ : ℕ) (N : D.VacuumModule hκ hκs ℓ), ∀ φ ∈ N.vacua E,
      N.value E φ w = c ^ ℓ * N.value E φ w' := by
  obtain ⟨_, x, π, ε, hπ, hε, hexp, hreg⟩ := E.exists_place
  obtain ⟨γ, δ, h⟩ := h
  let q : ℂ ⊗[ℂ] C.A →ₐ[ℂ] FractionRing C.A :=
    (IsScalarTower.toAlgHom ℂ C.A _).comp (Algebra.TensorProduct.lid ℂ C.A).toAlgHom
  obtain ⟨u, hu⟩ := D.exists_word_eq (γ := pointsMap ℂ H (q.comp ((C.res₀ ℂ).restrictScalars ℂ)) γ)
    (D.elementary_eq_top hD (FractionRing C.A) ▸ Subgroup.mem_top _)
  have h₁ : (D.word u * D.word (w'.map (Prod.map id q)))⁻¹ * D.word (w.map (Prod.map id q)) =
      pointsMap ℂ H (q.comp ((C.res₁ ℂ).restrictScalars ℂ)) δ := by
    rw [← D.map_word, ← D.map_word, h, map_mul, map_mul, pointsMap_pointsMap_apply,
      pointsMap_pointsMap_apply, hu, inv_mul_cancel_left]
  obtain ⟨c, hc⟩ := exists_factor_of_curveField hA N₁ hπ hε (u := u) (w := w.map (Prod.map id q))
    (w' := w'.map (Prod.map id q)) (fun y hy a => by
      rw [hu]
      exact (hreg _).2 ⟨_, congrArg _ (C.lid_res₀ (γ.toAlgHom a)).symm⟩ y hy) fun a => by
      rw [h₁]
      have h₂ : E.exp (C.i₁ (Algebra.TensorProduct.lid ℂ C.A₁ (δ.toAlgHom a))) ∈
          LaurentSeries.degreeGE 0 := (E.mem_range_iff _).1 ⟨_, rfl⟩
      rw [← C.lid_res₁] at h₂
      exact hexp _ ▸ h₂
  refine ⟨c, fun ℓ N φ hφ => ?_⟩
  have h1 := hc ℓ N φ fun f hf a v => by
    obtain ⟨b, rfl⟩ := (hreg f).1 hf
    rw [hexp]
    exact hφ b a v
  have h2 (w : List (ι × ℂ ⊗[ℂ] C.A)) : (w.map (Prod.map id q)).map (Prod.map id ε) =
      w.map (Prod.map id fun a => E.exp (Algebra.TensorProduct.lid ℂ C.A a)) := by
    rw [List.map_map]
    exact List.map_congr_left fun p _ => Prod.ext rfl (hexp _)
  rwa [h2, h2, ← N.value_eq_wordApply, ← N.value_eq_wordApply] at h1

end HopfAlgebra.CellDatum
