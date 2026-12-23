/-
Necks with a flow that turns the planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CutOffNeck
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckPlanes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneFlow

/-!
# Necks with a flow that turns the planes

A flow that turns the planes, and is cut off far out, does not move some of the coordinates at all.
There the structures over a neck are those of a product, and the velocity of the flow is zero.

## Main results

* `SymplecticKhovanov.IsPlaneFlow.fibres_cutOffNeck`: the structures.
* `SymplecticKhovanov.IsPlaneFlow.velocity_eq_zero`: the velocity.
-/

open EmbeddedKahler Filter HeegaardFloer SeidelSmith Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {κ : M × (Fin N → ℂ) → PlaneSpace E N} {C C' : Set M} {S : Set ℂ} {R R' σ : ℝ} {l : ℝ → ℝ}
  {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)} {B₀ : Set (M × (Fin N → ℂ))}
  {K : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} {ψ : M × (Fin N → ℂ) → ℝ}
  {Y : M × (Fin N → ℂ) → Fin (d + N) → ℂ}

/-- The coordinates in the planes that do not move. -/
theorem IsPlaneFlow.snd_eq_of_mem (hF : IsPlaneFlow (d := d) κ C S R l F) (hR : R ≤ R')
    (hl : ∀ r, R' < |r| → l r = 0) (t : ℝ) (p : M × (Fin N → ℂ)) (k : Fin N)
    (hk : p.2 k ∈ S ∪ {ζ | R' < ‖ζ‖}) : (F t p).2 k = p.2 k := by
  rcases hk with hk | hk
  · exact hF.snd_eq t p k hk
  · rw [hF.snd_eq_exp t p k (hR.trans (le_of_lt hk)), hl _ (by rwa [abs_norm])]
    simp

/-- Off `C` the derivative of the flow keeps the part of a tangent vector in `M`. -/
theorem IsPlaneFlow.fst_flowDeriv (hF : IsPlaneFlow (d := d) κ C S R l F) (hC : IsClosed C) (t : ℝ)
    {p : M × (Fin N → ℂ)} (hp : p.1 ∉ C) (v : Fin (d + N) → ℂ) :
    ((joinEquiv d N).symm (flowDeriv F t p v)).1 = ((joinEquiv d N).symm v).1 := by
  have h1 : (fun p => (F t p).1) =ᶠ[𝓝 p] fun p => p.1 := by
    filter_upwards [(hC.isOpen_compl.preimage continuous_fst).mem_nhds hp] with q hq
      using hF.fst_eq t q (.inl hq)
  have h2 := (hasMFDerivAt_joinFst (F t p)).comp p
    ((hF.contMDiff_apply t).mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  exact congrArg (fun L : (Fin (d + N) → ℂ) →L[ℝ] (Fin d → ℂ) => L v)
    (hasMFDerivAt_unique h2 ((hasMFDerivAt_joinFst p).congr_of_eventuallyEq h1))

/-- **The structures over a half annulus** are those of a product in the planes, far out and over
`S`, and in `M`, off `C'`. -/
theorem IsPlaneFlow.fibres_cutOffNeck (hF : IsPlaneFlow (d := d) κ C S R l F) (hC : IsClosed C)
    (hS : IsOpen S) (hR : R ≤ R') (hl : ∀ r, R' < |r| → l r = 0) (hCC' : C ⊆ C')
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∉ B₀, K t p = complexStructurePath (d := d + N) _ t p)
    (hB₀ : ∀ p ∈ B₀, p.1 ∈ C' ∧ ∀ k, ‖p.2 k‖ < R ∧ p.2 k ∉ S) (a r : ℝ) (b : Bool) (t : ℝ) :
    CoversPlanes (S ∪ {ζ | R' < ‖ζ‖}) ((cutOffNeck F ψ Y K σ).fibres a r b t) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ p, p.1 ∉ C' → ∀ u : Fin (d + N) → ℂ,
        ((joinEquiv d N).symm ((cutOffNeck F ψ Y K σ).fibres a r b t x p u)).1 =
          Complex.I • ((joinEquiv d N).symm u).1 := by
  have hK' (q x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (p) (hp : p ∉ B₀) (u : Fin (d + N) → ℂ) :
      (joinEquiv d N).symm ((cutOffNeck F ψ Y K σ).family q x p u) =
        Complex.I • (joinEquiv d N).symm u :=
    (congrArg (fun L : (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ) => (joinEquiv d N).symm (L u))
      (hK (Real.smoothTransition q * x) ⟨mul_nonneg (Real.smoothTransition.nonneg _) hx.1,
        mul_le_one₀ (Real.smoothTransition.le_one _) hx.1 hx.2⟩ p hp)).trans
          (joinEquiv_symm_smul Complex.I u)
  refine ⟨coversPlanes_fibres hF.toIsSymplecticFlow (hS.union (isOpen_lt continuous_const
    continuous_norm)) (hF.snd_eq_of_mem hR hl) (fun q x hx p k hk u => ?_) a r b t,
      fun x hx p hp u => ?_⟩
  · refine congrFun (congrArg Prod.snd (hK' q x hx p (fun h => ?_) u)) k
    obtain ⟨h1, h2⟩ := (hB₀ p h).2 k
    exact hk.elim h2 (h1.trans_le hR).not_gt
  · have hpC : p.1 ∉ C := fun h => hp (hCC' h)
    have h1 (τ : ℝ) : (F τ p).1 = p.1 := hF.fst_eq τ p (.inl hpC)
    refine (hF.fst_flowDeriv hC _ ((h1 _).symm ▸ hpC) _).trans ?_
    exact (congrArg Prod.fst (hK' _ _ (half_add_neckAngle_mem hx) _ (fun h =>
      hp (h1 _ ▸ (hB₀ _ h).1)) _)).trans (congrArg (Complex.I • ·) (hF.fst_flowDeriv hC _ hpC u))

/-- **The velocity of the flow** has no part in the planes, far out and over `S`, and no part in
`M`, off `C`. -/
theorem IsPlaneFlow.velocity_eq_zero (hF : IsPlaneFlow (d := d) κ C S R l F) (hR : R ≤ R')
    (hl : ∀ r, R' < |r| → l r = 0)
    (hY : ∀ t p, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) (fun t => F t p) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Y (F t p)))) (p : M × (Fin N → ℂ)) :
    (p.1 ∉ C → ((joinEquiv d N).symm (Y p)).1 = 0) ∧
      ∀ k, p.2 k ∈ S ∪ {ζ | R' < ‖ζ‖} → ((joinEquiv d N).symm (Y p)).2 k = 0 := by
  have h1 {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {A : (Fin (d + N) → ℂ) →L[ℝ] G}
      (hA : A.comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (Y (F 0 p))) = 0) : A (Y p) = 0 := by
    simpa [hF.zero] using congrArg (fun L : ℝ →L[ℝ] G => L 1) hA
  refine ⟨fun hp => h1 (A := (joinSplitting d N).fst) (hasMFDerivAt_unique
    (((hasMFDerivAt_joinFst (F 0 p)).comp 0 (hY 0 p)).congr_of_eventuallyEq (f₁ := fun _ => p.1)
      (.of_forall fun t => (hF.fst_eq t p (.inl hp)).symm)) (hasMFDerivAt_const p.1 0)),
    fun k hk => (derivAt_plane (F 0 p) k (Y p)).symm.trans (h1 (hasMFDerivAt_unique
      ((((contMDiff_plane k).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
        (hY 0 p)).congr_of_eventuallyEq (f₁ := fun _ => p.2 k)
          (.of_forall fun t => (hF.snd_eq_of_mem hR hl t p k hk).symm))
            (hasMFDerivAt_const (p.2 k) 0)))⟩

end SymplecticKhovanov
