/-
Solutions on the product of the line with a three-manifold, with a short gap of the perturbation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineRigidity
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.ConstantGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.FlatSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.GapRigid

/-!
# Solutions on a tube

On the product of the line with a closed three-manifold let the perturbation be a term of the
connections on the slices, which is switched off in a short interval of times.  If all critical
points of the term are flat and regular, then the solutions of the smallest index are the constant
paths of critical points.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsFlatSystem.exists_forall_isSolution`: solutions on a tube.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] {G κ : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

namespace SliceTerm.IsFlatSystem

variable [T2Space N] [CompactSpace N] [ConnectedSpace N] [Finite G] [Finite κ]
  {S : SliceTerm f.isFrame q} {x : κ → Form N} {m : κ → ℝ} (hS : S.IsFlatSystem x m)
  (ht' : IsTwist f.toFun q)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
include hS ht'

/-- **Solutions on a tube** with a short gap: their index is positive, or they are constant up to
gauge transformations. -/
theorem exists_forall_isSolution (h : IsProductPart G f.toFun e univ τ R j) (ht : IsTwist e q) :
    ∃ a > 0, ∀ ρ (P : Perturbation (I := I) e q) A k l, IsGap a ρ → P.IsProductTerm S R j ρ →
      IsSolution he P A →
      (∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame (productForm R j A) (x k) (-t) ε) →
      (∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame (productForm R j A) (x l) t ε) →
      1 ≤ 2 * charge he A + m l - m k ∨ k = l ∧ charge he A = 0 ∧ ∀ X, IsConnection I q X →
        (∀ t, IsConstantAt R j X (x k) t) → IsGaugeEquivalent e q A X := by
  obtain ⟨P', π, hP'⟩ := hS.isHolonomyGradient.exists_gradient_eq
  obtain ⟨β, hβ⟩ := hS.exists_abs_function_le
  obtain ⟨a, ha, H⟩ := (isRegularSystem hP' hS.isCritical hS.isRegular
    hS.exists_gaugeTransform_eq).exists_forall_of_gap hP' (hS.isQuietSystem ht') ht' hβ
  refine ⟨a, ha, fun ρ P A k l hρ hP hA hk hl => ?_⟩
  rcases H ρ (productForm R j A) k l (charge he A) hρ (h.isConnectionOver he ht ht' hA.isConnection)
    (fun t i y => h.curvature_add_eq_zero hP hA t i y) hk hl
    (h.tendsto_integral_chargeDensity f.isFrame hA) with ⟨n, hn, h1⟩ | h1
  · refine .inl ?_
    rw [← hn] at h1 ⊢
    exact hS.one_le_of_lt k l n h1
  · obtain ⟨h2, h3⟩ := h.isGaugeEquivalent_of_isNearSlice he ht ht' hA.isConnection h1
      (hS.isCritical k).1 (hS.isCritical l).1 (fun ε hε => ((hk ε hε).exists).imp' _ fun _ h => h)
        fun ε hε => (hl ε hε).exists
    refine .inr ⟨hS.eq_of_isGaugeEquivalent k l h2, ?_, h3⟩
    obtain ⟨X, hX, hXx⟩ := h.exists_isConnection he ht ht' h.contMDiff_time.continuous isOpen_univ
      isClosed_univ subset_rfl (hS.isCritical k).1
    have h4 := h.energyDensity_eq_zero (he := he) ht ht' hX (fun t y => (hXx t trivial y).1)
      (fun t => funext₂ fun i y => (hXx t trivial y).2 i) (hS.curvature_eq_zero k)
    obtain ⟨u, hu, rfl⟩ := h3 X hX fun t => hXx t trivial
    have h5 : ∀ x, chargeDensity he (gaugeTransform e u A) x = 0 := fun x =>
      abs_nonpos_iff.1 ((abs_chargeDensity_le he _ x).trans_eq (congrFun h4 x))
    rw [← charge_gaugeTransform hu hA.isConnection]
    simp [charge, h5]

end SliceTerm.IsFlatSystem

end FurtherProofs.PropertyP
