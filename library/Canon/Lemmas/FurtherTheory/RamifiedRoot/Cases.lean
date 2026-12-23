/-
The non-perturbative root with a ramification point or another point as its base point.
-/
import Canon.FurtherTheory.RamifiedRoot

/-!
# The two kinds of base points

## Main results

* `Supplements.RamifiedRoot.isRamifiedRoot_iff_of_notMem`: if the base point is no ramification
  point, the root is that of the kernel as it stands.
* `Supplements.RamifiedRoot.isRamifiedRoot_and_mem_iff`: if it is one, the root is that of the
  kernel with finite parts.
-/

noncomputable section

open Filter Set TopologicalRecursion FurtherTheory
open scoped Topology Manifold ContDiff

namespace Supplements.RamifiedRoot

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : X → X} {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ}
  {μ ν : Fin g → ℂ} {γ : ℝ → X} {v z : ℝ → ℂ} {ħ r : ℂ} {T : PowerSeries ℂ}

/-- If the base point is no ramification point, the root is the square root of the kernel. -/
theorem isRamifiedRoot_iff_of_notMem (h0 : γ 0 ∉ S.ramification) :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ↔
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) ∧
        ContinuousOn z (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) ∧
        IsNonperturbativeRoot S hσ vA vB μ ν γ v ħ r T := by
  constructor
  · rintro ⟨h, hv, _, h1, h2, h3, h4, h5, -, h6, rfl, h7⟩
    exact ⟨h1, h2, h3, h4, h, hv, h6, congrArg Prod.fst (h5 h0), congrArg Prod.snd (h5 h0), h7⟩
  · rintro ⟨h1, h2, h3, h4, h, hv, h6, h5, h5', h7⟩
    exact ⟨h, hv, _, h1, h2, h3, h4, fun _ => Prod.ext h5 h5', fun h => (h0 h).elim, h6, rfl, h7⟩

/-- If the base point is a ramification point, the number of the root is the square root of the
limit of the numbers of the kernels with base points near it, times the coordinate, and its series
is that of the series with finite parts. -/
theorem isRamifiedRoot_and_mem_iff :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ∧ γ 0 ∈ S.ramification ↔
      ∃ (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
        (hv : IsLogBranch ℓ γ v), ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧
          (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S.ramification ↔ s = 0) ∧ ContinuousOn z (Icc 0 1) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) ∧ r ≠ 0 ∧
          Tendsto (fun s => z s * (nonperturbativeKernel S (γ := ![cut s γ, σ ∘ cut s γ])
            (v := ![cut s v, -cut s v]) h (Fin.forall_fin_two.2
              ⟨isLogBranch_cut hv s, (isLogBranch_cut hv s).neg hσ⟩) μ ν ħ).1) (𝓝[>] 0)
                (𝓝 (r ^ 2)) ∧
          T ^ 2 = IsRamifiedRoot.thetaQuotient τ μ ν
            (thetaArgument τ (fun i => ∫ t in (0 : ℝ)..1, vA i t * formAlong S.du (A i) t)
              (fun i => ∫ t in (0 : ℝ)..1, vB i t * formAlong S.du (B i) t) ħ)
            (fun i => integralAlong (η i) γ + integralAlong (η i) (σ ∘ γ))
            (fun p => finitePartSeries S z (Sum.elim (fun _ => 1) p) (Sum.elim ![γ, σ ∘ γ] B))
            (fun p => chainSeries S p B) ∧
          PowerSeries.constantCoeff T = 1 := by
  constructor
  · rintro ⟨⟨h, hv, _, h1, h2, h3, h4, -, h5, h6, rfl, h7⟩, h0⟩
    exact ⟨h, hv, h1, fun s hs => ⟨fun h => by_contra fun hs0 =>
      h2 s ⟨hs.1.lt_of_ne' hs0, hs.2⟩ h, fun hs => hs ▸ h0⟩, h3, h4, h6, (h5 h0).1, (h5 h0).2, h7⟩
  · rintro ⟨h, hv, h1, h2, h3, h4, h6, h5, h5', h7⟩
    have h0 := (h2 0 (left_mem_Icc.2 zero_le_one)).2 rfl
    exact ⟨⟨h, hv, _, h1, fun s hs h => hs.1.ne' ((h2 s (Ioc_subset_Icc_self hs)).1 h), h3, h4,
      fun h => (h h0).elim, fun _ => ⟨h5, h5'⟩, h6, rfl, h7⟩, h0⟩

end Supplements.RamifiedRoot

end
