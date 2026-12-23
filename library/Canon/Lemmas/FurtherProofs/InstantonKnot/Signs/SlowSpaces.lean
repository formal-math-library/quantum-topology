/-
Spaces of paths which decay late and grow slowly early, as square integrable sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SlowGrowth
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PathSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SmallerPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareIntegrablePaths

/-!
# Spaces of slow paths

The operators which orient critical connections act on paths of smooth sections that decay
exponentially late and grow less than every exponential early.  They also act on the paths that
decay faster than a given exponential.  After a small exponential weight these paths are square
integrable over the cylinder, and evolution equations are realised on them by operators on the
sections of class `L²_1`.

## Main definitions

* `FurtherProofs.InstantonKnot.IsSlowSpace hT Φ δ`: the space of the paths that decay faster than
  `exp (-δ t)`.
* `FurtherProofs.InstantonKnot.fasterPart hT Φ δ`: the paths of a space which decay faster than
  `exp (-δ t)`.

## Main results

* `FurtherProofs.InstantonKnot.exists_realises_evolution`: evolution equations.
* `FurtherProofs.InstantonKnot.IsSlowSpace.exists_gains`: solutions decay like their right hand
  sides.
-/

open Asymptotics Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (RegularOperator SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- The rates of a product of two weights. -/
theorem HasRates.add {φ ψ : ℝ → ℝ} {a b c d : ℝ} (h : HasRates φ a b) (h' : HasRates ψ c d) :
    HasRates (φ + ψ) (a + c) (b + d) where
  contDiff := h.contDiff.add h'.contDiff
  eventuallyEq_atBot := by
    obtain ⟨p, hp⟩ := h.eventuallyEq_atBot
    obtain ⟨q, hq⟩ := h'.eventuallyEq_atBot
    exact ⟨p + q, (hp.add hq).trans (.of_forall fun t => by simp only [Pi.add_apply]; ring)⟩
  eventuallyEq_atTop := by
    obtain ⟨p, hp⟩ := h.eventuallyEq_atTop
    obtain ⟨q, hq⟩ := h'.eventuallyEq_atTop
    exact ⟨p + q, (hp.add hq).trans (.of_forall fun t => by simp only [Pi.add_apply]; ring)⟩

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}

section Paths

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {Φ : U →ₗ[ℝ] ℝ → S} {δ η : ℝ} {φ : ℝ → ℝ}

variable (hT Φ δ) in
/-- The space `U` is by `Φ` the space of the paths which, in every order, decay faster than
`exp (-δ t)` late and grow less than every exponential early. -/
abbrev IsSlowSpace : Prop :=
  IsPathSpace hT Φ (fun (_ : Ioi δ) (j : Ioi (0 : ℝ)) => (j : ℝ)) fun i _ => (i : ℝ)

/-- **The paths are square integrable** after a small weight. -/
theorem IsSlowSpace.memLp (h : IsSlowSpace hT Φ δ) (hη : 0 < η) (hφ : HasRates φ η δ) (u : U) :
    MemLp (fun t => Real.exp (φ t) • (Φ u t : Completion S)) 2 volume := by
  obtain ⟨r, hr⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
  have hε : 0 < min (η / 2) (r - δ) := lt_min (half_pos hη) (sub_pos.2 r.2)
  set ε := min (η / 2) (r - δ)
  obtain ⟨hc, C, hC⟩ := (hasRates_weightExponent (η + -ε) (δ + ε)).weightedBounded_le
    (hφ.add (hasRates_weightExponent (-ε) ε))
    (weightedBounded_weightExponent_mono (a := η + -ε) (b := δ + ε)
      (by linarith [min_le_left (η / 2) (r - δ)]) (by linarith [min_le_right (η / 2) (r - δ)])
        (coe_mem_weightedBounded (hr ⟨η / 2, half_pos hη⟩)))
  refine memLp_of_mem_weightedBounded hε ⟨hφ.contDiff.continuous.rexp.smul hc, C, fun t => ?_⟩
  rw [smul_smul, ← Real.exp_add, add_comm]
  exact hC t

variable (hT Φ δ) in
/-- The paths of the space which decay faster than `exp (-δ t)` late. -/
def fasterPart : Submodule ℝ X where
  carrier := {v | ∃ u : U, u = v ∧ ∃ r > δ, ∀ ε > 0, Φ u ∈ weightedPaths hT ε r}
  zero_mem' := ⟨0, rfl, δ + 1, lt_add_one δ, fun ε _ => by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl, r, hr, hu⟩ ⟨v, rfl, s, hs, hv⟩
    refine ⟨u + v, rfl, min r s, lt_min hr hs, fun ε hε => ?_⟩
    rw [map_add]
    exact add_mem (weightedPaths_mono le_rfl (min_le_left r s) (hu ε hε))
      (weightedPaths_mono le_rfl (min_le_right r s) (hv ε hε))
  smul_mem' := by
    rintro c _ ⟨u, rfl, r, hr, hu⟩
    refine ⟨c • u, rfl, r, hr, fun ε hε => ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ c (hu ε hε)

theorem fasterPart_le : fasterPart hT Φ δ ≤ U := by
  rintro _ ⟨u, rfl, -⟩
  exact u.2

variable (hT Φ δ) in
/-- The faster paths. -/
def fasterPaths : fasterPart hT Φ δ →ₗ[ℝ] ℝ → S := Φ ∘ₗ Submodule.inclusion fasterPart_le

/-- **The faster paths** of a space of slow paths. -/
theorem IsSlowSpace.faster (h : IsSlowSpace hT Φ 0) (hδ : 0 ≤ δ) :
    IsSlowSpace hT (fasterPaths hT Φ δ) δ where
  injective := h.injective.comp (Submodule.inclusion_injective fasterPart_le)
  mem_range_iff p := by
    constructor
    · rintro ⟨⟨_, u, rfl, r, hr, hu⟩, rfl⟩
      exact ⟨⟨r, hr⟩, fun j => hu j j.2⟩
    · rintro ⟨r, hr⟩
      obtain ⟨u, rfl⟩ := (h.mem_range_iff p).2 ⟨⟨r, hδ.trans_lt r.2⟩, hr⟩
      exact ⟨⟨u, u, rfl, r, r.2, fun ε hε => hr ⟨ε, hε⟩⟩, rfl⟩

/-- **Solutions gain decay** from the right hand side, and there are no eigenvalues with a small
positive real part. -/
theorem IsSlowSpace.exists_gains (h : IsSlowSpace hT Φ 0) (hc : HasSmoothCore hT)
    {B₁ : Completion S →L[ℝ] Completion S} {Q' : End ℝ S}
    (hQ' : ∀ v : S, ContinuousLinearMap.adjoint B₁ v = Q' v) : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      (∀ τ x y, IsWeakEigenvector (-T + Q') δ τ x y → x = 0 ∧ y = 0) ∧
      ∀ {K : ℝ → End ℝ S} {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {D : X → X},
        IsOrderZero hT K B → Tendsto B atTop (𝓝 B₁) → IsPathOperator T K Φ D →
          Gains U (fasterPart hT Φ δ) D := by
  obtain ⟨γ, hγ, h1, h2⟩ := hT.toRegularOperator.exists_isBigO_atTop_of_decay hQ'
  refine ⟨γ, hγ, fun δ hδ hδγ => ⟨fun τ x y => h1 δ τ x y hδ.ne' ((abs_of_pos hδ).trans_le hδγ.le),
    fun {K B D} hK hB hD u hu ⟨w, hw, r, hr, hwr⟩ => ?_⟩⟩
  obtain ⟨r₀, hr₀⟩ := (h.mem_range_iff _).1 ⟨⟨u, hu⟩, rfl⟩
  have hs := hK.isWeak ((h.solvesPath_iff hc hK hD (u := ⟨u, hu⟩) (w := w)).2 hw.symm)
  obtain ⟨s, hδs, hs'⟩ := exists_between (lt_min hr hδγ)
  refine ⟨⟨u, hu⟩, rfl, s, hδs, fun ε hε => ?_⟩
  have hx := coe_mem_weightedBounded (hr₀ ⟨ε, hε⟩)
  have hf := coe_mem_weightedBounded (hwr ε hε)
  have h3 := h2 hs B.continuous hf.1 hx.1 hB r₀ r₀.2 (isBigO_atTop_of_mem_weightedBounded hx)
    (min r γ) (min_le_right r γ) (isBigO_atTop_of_mem_weightedBounded
      (weightedBounded_weightExponent_mono le_rfl (min_le_left r γ) hf)) s hs'
  obtain ⟨p, hp, -, hp'⟩ := hK.exists_mem_weightedPaths hc
    (weightedPaths_mono le_rfl (hs'.le.trans (min_le_left r γ)) (hwr ε hε))
    (mem_weightedBounded_of_isBigO hx.1 (isBigO_atBot_of_mem_weightedBounded hx le_rfl) h3) hs
  rwa [← show p = Φ ⟨u, hu⟩ from funext fun t => Completion.coe_injective S (hp' t)]

end Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {A : End ℝ (SmoothSection F)}
  {hA : SolvableOperator A} {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {δ η : ℝ} {φ : ℝ → ℝ}

omit [MeasurableSpace N] [BorelSpace N] in
/-- **The paths as square integrable sections** after a small weight. -/
theorem IsSlowSpace.isSquareSpace (h : IsSlowSpace hA Φ δ) (hη : 0 < η) (hφ : HasRates φ η δ) :
    IsSquareSpace Φ φ :=
  IsPathSpace.isSquareSpace h (h.memLp hη hφ)

/-- Terms which are read through the identity. -/
theorem termCongr_refl {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (B : Completion S →L[ℝ] Completion S) : termCongr (.refl ℝ S) B = B := by
  have h (x : Completion S) : completionCongr (.refl ℝ S) x = x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (completionCongr _).continuous continuous_id
    | ih x => exact completionCongr_coe _ x
  refine ContinuousLinearMap.ext fun x => ?_
  rw [← h x, termCongr_apply, h, h]

variable (hA) in
/-- **Evolution equations on slow paths** are realised over the cylinder after a small weight, which
only depends on the early limit. -/
theorem exists_realises_evolution (hc : HasSmoothCore hA)
    (hL : IsTimeOperator A (F.cylinder.diracOperator (cylinderSymbol β) 0))
    (B₀ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) : ∃ η₀ > 0,
    ∀ {δ η : ℝ} {φ : ℝ → ℝ} {U : Submodule ℝ X} {Φ : U →ₗ[ℝ] ℝ → SmoothSection F}
      (h : IsSlowSpace hA Φ δ) (hη : 0 < η) (hφ : HasRates φ η δ) {K : ℝ → End ℝ (SmoothSection F)}
      {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      {B₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      {Q' : End ℝ (SmoothSection F)} {D : X → X}, η ≤ η₀ → IsOrderZero hA K B →
      Tendsto B atBot (𝓝 B₀) → Tendsto B atTop (𝓝 B₁) →
      (∀ v : SmoothSection F, ContinuousLinearMap.adjoint B₁ v = Q' v) →
      (∀ τ x y, IsWeakEigenvector (-A + Q') δ τ x y → x = 0 ∧ y = 0) → IsPathOperator A K Φ D →
      ((h.isSquareSpace hη hφ).weakSpaces hφ.contDiff).Realises D
        (F.evolution β (weightedTerm (.refl ℝ _) hφ B)) := by
  obtain ⟨η₀, hη₀, key⟩ := hA.toRegularOperator.exists_mem_weightedBounded B₀
  refine ⟨η₀, hη₀, fun {δ η φ U Φ} h hη hφ {K B B₁ Q' D} hle hK hB₀ hB₁ hQ' hgap hD => ?_⟩
  refine IsPathSpace.realises h hφ.contDiff (h.memLp hη hφ) hc hK hD hL (fun t => ?_)
    fun r f x hf hx hw => ?_
  · rw [weightedTerm_apply, termCongr_refl]
  · obtain ⟨r', hr', hrr', h1⟩ := key B.continuous hB₀ hB₁ hQ' hgap hw r r.2
      (fun ε hε => hf ⟨ε, hε⟩) η hle (hφ.weightedBounded_le (hasRates_weightExponent η δ) hx)
    exact ⟨⟨r', hr'⟩, fun j => ⟨h1 j j.2, j, le_rfl, hrr'⟩⟩

end FurtherProofs.InstantonKnot
