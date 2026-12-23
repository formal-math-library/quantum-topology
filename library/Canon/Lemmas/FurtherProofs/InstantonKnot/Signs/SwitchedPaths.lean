/-
Switched equations on paths of vectors which are read as paths of sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareCongr
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedSigns

/-!
# Switched equations on paths of vectors

Paths of vectors become paths of sections of a bundle through an isometry.  Equations on the paths
look like each other before if and only if they do afterwards.  Over the cylinder, terms which
depend on two times become operators with slice terms.

## Main definition

* `FurtherProofs.InstantonKnot.weightedTerms U B δ`: the terms `B` read through the isometry `U`,
  for the products of the paths with `exp (δ t)`.
* `FurtherProofs.InstantonKnot.MetricFrame.earlyEnd T`: the early end of the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.ArePaths.congr`, `AreLocalForms.congr`, `LooksLike.congr`: paths
  read through an isometry.
* `FurtherProofs.InstantonKnot.isSwitched_earlyEnd`: switched equations on paths of vectors.
-/

open Set Filter Topology Manifold UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {X : Type*}
  [AddCommGroup X] [Module ℝ X] {U₀ U₁ : Submodule ℝ X} {S : Type*} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] (U : S ≃ₗᵢ[ℝ] SmoothSection F) {Φ : U₀ →ₗ[ℝ] ℝ → S} {ν : Seminorm ℝ S}

/-- Paths are moved in time before or after they are read. -/
theorem ArePaths.congr {τ : ℝ → X → X} (h : ArePaths τ Φ ν) :
    ArePaths τ (pathsCongr U Φ) (ν.comp U.symm.toLinearEquiv.toLinearMap) where
  injective v w hvw := h.injective (funext fun t => U.injective (congrFun hvw t))
  exists_move c w := by
    obtain ⟨v, hv, hvw⟩ := h.exists_move c w
    exact ⟨v, hv, fun t => congrArg U (hvw t)⟩
  continuous_size w := by
    refine (h.continuous_size w).congr fun t => ?_
    exact congrArg ν (U.symm_apply_apply _).symm

/-- Forms are local before or after the paths are read. -/
theorem AreLocalForms.congr {Q₀ : Set (X → ℝ)} (h : AreLocalForms Φ ν Q₀) :
    AreLocalForms (pathsCongr U Φ) (ν.comp U.symm.toLinearEquiv.toLinearMap) Q₀ := by
  intro q hq
  obtain ⟨h1, t, C, hC⟩ := h q hq
  refine ⟨h1, t, C, fun u => (hC u).trans_eq ?_⟩
  exact congrArg (C * ν ·) (U.symm_apply_apply _).symm

/-- **Equations look like each other** before or after the paths are read. -/
theorem LooksLike.congr {ι : Type*} {l : Filter ι} {D : ι → X → X} {c r : ι → ℝ} {D₁ : X → X}
    (h : LooksLike Φ ν l D c r U₁ D₁) :
    LooksLike (pathsCongr U Φ) (ν.comp U.symm.toLinearEquiv.toLinearMap) l D c r U₁ D₁ := by
  have h1 (u w : U₀) (a s t : ℝ) : a • pathsCongr U Φ u s - pathsCongr U Φ w t =
      U (a • Φ u s - Φ w t) := by
    rw [map_sub, map_smul]
    rfl
  have h2 (x : S) : ν.comp U.symm.toLinearEquiv.toLinearMap (U x) = ν x :=
    congrArg ν (U.symm_apply_apply x)
  intro w w₁ hw hw₁ u g hu hnorm hg t
  simp only [IsLocallySmall, h1, h2, coe_normSeminorm, U.norm_map] at hnorm hg ⊢
  exact h w w₁ hw hw₁ u g hu hnorm hg t

end Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {U : S ≃ₗᵢ[ℝ] SmoothSection F} {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)}

/-- Evolution operators as operators over the cylinder with slice terms. -/
theorem MetricBundle.evolution_eq_lineOperator (β : Fin n → V →L[ℝ] V)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    F.evolution β b = F.lineOperator F.cylinder (cylinderSymbol β) (.id ℝ V) (.id ℝ V) b := by
  have h1 (f : Lp V 2 Ψ.frame.cylinder.volume) :
      (ContinuousLinearMap.id ℝ V).compLpL 2 Ψ.frame.cylinder.volume f = f :=
    Lp.ext (ContinuousLinearMap.coeFn_compLpL _ f)
  refine ContinuousLinearMap.ext fun J => ?_
  refine Eq.trans ?_ (MetricBundle.diracOperator_eq_add J).symm
  simp only [MetricBundle.evolution, ContinuousLinearMap.comp_apply, h1, add_apply]

variable (U B) in
/-- The terms of an equation read through the isometry `U`, for the products of the solutions with
`exp (δ t)`. -/
def weightedTerms (δ : ℝ) :
    C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :=
  ⟨fun z => termCongr U (B z) - δ • .id ℝ _, by fun_prop⟩

theorem weightedTerms_apply (δ : ℝ) (z : EReal × EReal) :
    weightedTerms U B δ z = termCongr U (B z - δ • .id ℝ _) := by
  rw [map_sub, map_smul]
  exact congrArg (termCongr U (B z) - δ • ·) (ContinuousLinearMap.ext fun x =>
    ((completionCongr U).apply_symm_apply x).symm)

/-- The terms on smooth sections. -/
theorem weightedTerms_coe {δ : ℝ} {z : EReal × EReal} {v w : S} (h : B z v = w) :
    weightedTerms U B δ z (U v) = ((U w - δ • U v : SmoothSection F) : Completion _) := by
  have h1 := termCongr_apply U (B z) v
  rw [h, completionCongr_coe, completionCongr_coe] at h1
  rw [Completion.coe_sub, Completion.coe_smul, ← h1]
  rfl

theorem weightedTerm_diagonal (δ : ℝ) (p q : EReal) :
    weightedTerm U (hasRates_mul δ) (diagonal B p q) = diagonal (weightedTerms U B δ) p q :=
  BoundedContinuousFunction.ext fun t => by
    rw [weightedTerm_apply, diagonal_apply, diagonal_apply]
    simp [weightedTerms]

/-- The operators over the cylinder with terms which depend on two times. -/
theorem evolution_weightedTerm (β : Fin n → V →L[ℝ] V) (δ : ℝ) (p q : EReal) :
    F.evolution β (weightedTerm U (hasRates_mul δ) (diagonal B p q)) =
      diagonalOperator (cylinderSymbol β) (weightedTerms U B δ) p q := by
  rw [weightedTerm_diagonal, MetricBundle.evolution_eq_lineOperator]
  rfl

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N]

/-- The slices of an end carry the Borel sets. -/
local instance earlySliceMeasurable : MeasurableSpace N := borel N

/-- The slices of an end carry the Borel sets. -/
local instance earlySliceBorel : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X]
  {U₀ : Submodule ℝ X} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {U : S ≃ₗᵢ[ℝ] SmoothSection F} {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F}
  {ν : Seminorm ℝ (SmoothSection F)} {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)}

variable (T) in
/-- The early end of the cylinder. -/
abbrev MetricFrame.earlyEnd : T.cylinder.End I := T.cylinderEnd (-1) (by norm_num)

/-- **Switched equations** on paths of vectors. -/
theorem isSwitched_earlyEnd {δ : ℝ} {β : Fin n → V →L[ℝ] V} {h : IsSquareSpace Φ fun t => δ * t}
    {hφ : ContDiff ℝ ∞ fun t => δ * t} {D : EReal → EReal → X → X}
    (hD : ∀ p q, (h.weakSpaces hφ).Realises (D p q)
      (F.evolution β (weightedTerm U (hasRates_mul δ) (diagonal B p q))))
    (hD' : ∀ {ι : Type} {l : Filter ι} {p q c : ι → ℝ} {p₀ q₀ : EReal} (r : ι → ℝ),
      Tendsto (fun i => ((p i + c i : ℝ) : EReal)) l (𝓝 p₀) →
        Tendsto (fun i => ((q i + c i : ℝ) : EReal)) l (𝓝 q₀) →
          LooksLike Φ ν l (fun i => D (p i) (q i)) c r U₀ (D p₀ q₀)) :
    IsSwitched (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β) (weightedTerms U B δ) h hφ ν D where
  realises p q :=
    evolution_weightedTerm (Ψ := T.earlyEnd) (F := F) (U := U) (B := B) β δ p q ▸ hD p q
  looksLike := hD'

end Slice

end FurtherProofs.InstantonKnot
