import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordExample
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedFock

/-!
# The vacuum of a bordism is not zero

## Main results

* `FurtherTheory.Bordism.IsFockModule.vacuum_ne_zero`: the vacuum of a bordism is not zero if there
  are operators with its relations.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{0}} {Y₀ Y₁ : Collar S} {B : Bordism Y₀ Y₁} {A : Type} [NormedRing A]
  [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The continuous linear map `k` represents the spinors on the core of a collar over the point by
operators with the relations of the Clifford algebra. -/
structure Collar.IsRepresentation (Y : Collar S) (k : Y.core.oddFunctions ⊤ →ₗ[ℂ] A) : Prop where
  continuous : @Continuous _ _ ((Y.core.functionsTopology ⊤).induced Subtype.val) _ k
  anticommute : ∀ a b w, Y.IsPairing a b w → k a * k b + k b * k a = w • 1

variable {A₀ A₁ V : ModuleSheaf S} {m₀ : Bilinear A₀ A₀ A₀} {e₀ : A₀.sections ⊤}
  {j₀ : Y₀.core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤} {m₁ : Bilinear A₁ A₁ A₁} {e₁ : A₁.sections ⊤}
  {j₁ : Y₁.core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤} {l : Bilinear A₁ V V} {r : Bilinear V A₀ V}
  {v : (B.closedSpinors [⋀^Fin 0]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤}

/-- The vacuum of a bordism without closed spinors is not zero if the spinors on its two collars are
represented by operators and an operator that is not zero commutes with the boundary values of
harmonic spinors. -/
theorem Bordism.IsFockModule.vacuum_ne_zero (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v)
    {k₀ : Y₀.core.oddFunctions ⊤ →ₗ[ℂ] A} (h₀ : Y₀.IsRepresentation k₀)
    {k₁ : Y₁.core.oddFunctions ⊤ →ₗ[ℂ] A} (h₁ : Y₁.IsRepresentation k₁) {w : A} (hw : w ≠ 0)
    (hB : ∀ a₁ a₀, B.IsBoundaryValue a₁ a₀ → k₁ a₁ * w = w * k₀ a₀) :
    v (.constOfIsEmpty ℂ _ _ 1) ≠ 0 := by
  obtain ⟨W, m, i, ε, hm, h1, hi, hp, hmul⟩ := exists_doubledAlgebra h.1.1 A
  have hε {Y : Collar S} {k : Y.core.oddFunctions ⊤ →ₗ[ℂ] A} (hk : Y.IsRepresentation k) :
      Y.IsCliffordMap m (i 1) (ε.toLinearMap ∘ₗ k) := by
    let := (Y.core.functionsTopology ⊤).induced (Subtype.val : Y.core.oddFunctions ⊤ → _)
    refine ⟨hm, h1, ε.continuous.comp hk.continuous, fun a => (hp _).2, fun a b w hw => ?_⟩
    refine (congrArg₂ (· + ·) (hmul _ _).2.2 (hmul _ _).2.2).trans ?_
    rw [← map_add, ← map_smul, hk.anticommute a b w hw]
  obtain ⟨L₀, ⟨h₀e, h₀m, h₀j⟩, -⟩ := h.1.2.2 m (i 1) _ (hε h₀)
  obtain ⟨L₁, ⟨h₁e, h₁m, h₁j⟩, -⟩ := h.2.1.2.2 m (i 1) _ (hε h₁)
  have hW : IsBimodule m₀ e₀ m₁ e₁ (m.precomp L₁ (.id W)) (m.precomp (.id W) L₀) :=
    ⟨fun x => ⟨(congrArg (m.app ⊤ · x) h₁e).trans (h1 x).1,
        (congrArg (m.app ⊤ x) h₀e).trans (h1 x).2⟩,
      fun a b x => (congrArg (m.app ⊤ · x) (h₁m a b)).trans (hm _ _ _),
      fun x a b => (congrArg (m.app ⊤ x) (h₀m a b)).trans (hm _ _ _).symm,
      fun a x b => (hm _ _ _).symm⟩
  have hv (d : B.closedSpinors [⋀^Fin 0]→ₗ[ℂ] ℂ) : B.IsVacuum j₀ j₁ (m.precomp L₁ (.id W))
      (m.precomp (.id W) L₀) 0 (vacua ![] (i w) d) := by
    refine ⟨?_, fun a₁ a₀ ha => ?_⟩
    · rw [HasDegree, pow_zero, one_smul]
      exact (map_smul (W.parity ⊤) _ _).trans (congrArg _ (hp w).1)
    · rw [pow_zero, one_smul]
      change m.app ⊤ (L₁.app ⊤ (j₁ a₁)) (d ![] • i w) = m.app ⊤ (d ![] • i w) (L₀.app ⊤ (j₀ a₀))
      rw [h₁j, h₀j, map_smul, LinearMap.map_smul₂]
      exact congrArg _ ((hmul _ _).2.1.trans ((congrArg ε (hB a₁ a₀ ha)).trans
        (hmul _ _).1.symm))
  obtain ⟨L, ⟨-, -, hL⟩, -⟩ := h.2.2.2.2.2 _ _ hW _ hv
  intro h0
  have h2 := (hL (.constOfIsEmpty ℂ _ _ 1)).symm.trans ((congrArg (L.app ⊤) h0).trans (map_zero _))
  exact hw (hi (((one_smul ℂ _).symm.trans h2).trans (map_zero i).symm))

end FurtherTheory

end
