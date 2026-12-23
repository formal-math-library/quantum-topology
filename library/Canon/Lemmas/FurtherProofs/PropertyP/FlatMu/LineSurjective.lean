/-
The linearised equation at a constant path of flat connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineEquation
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakOperator
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SliceKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CriticalKernel

/-!
# The linearised equation at a constant path of flat connections

On the product of the line with a closed three-manifold, the perturbation is a slice term, whose
function is greatest at a flat connection `B`, multiplied by a function of the time that falls from
`1` to `-1`.  If the term is small, then the linearised equation at the constant path `B` is onto,
and the dimension of its kernel is at least that of the space of closed forms modulo covariant
derivatives on the slices.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_surjective_of_isLinearization`
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory Filter Module
open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N] [MeasurableSpace N]
  [BorelSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {B : Form N}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The linearised equation** at a constant path of flat connections is onto, and its kernel is
not smaller than the space of closed forms modulo covariant derivatives on the slices. -/
theorem IsProductPart.exists_surjective_of_isLinearization
    (h : IsProductPart G f.toFun e univ τ R j) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hB : IsConnection (𝓡 3) q B)
    (hB0 : ∀ i k y, curvature f.isFrame B i k y = 0) {n : ℕ}
    (v : Fin n → Form N) (hv : ∀ m, IsConnection (𝓡 3) q (v m))
    (hvd : ∀ m i k y, covExtDeriv f.isFrame B (v m) i k y = 0)
    (hv0 : ∀ (c : Fin n → ℝ) (u : N → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u → (∀ y, (u y).re = 0) →
      IsTwisted q u → (∀ i y, ∑ m, c m • v m i y = covDeriv f.toFun B u i y) → c = 0) :
    ∃ ε > 0, ∀ (S : SliceTerm f.isFrame q) (ρ : ℝ → ℝ) (P : Perturbation (I := I) e q)
      (A₀ : Fin 4 → M → ℍ[ℝ]) (D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)),
      S.IsPeak B ε → S.IsHolonomyGradient → S.IsRegular B → IsTurn ρ → P.IsProductTerm S R j ρ →
      IsConnection I q A₀ → (∀ t y, productForm R j A₀ 0 (t, y) = 0) →
      (∀ t, sliceForm R j A₀ t = B) → IsLinearization he P A₀ D →
      Function.Surjective D ∧ n ≤ finrank ℝ D.ker := by
  have := completeSpace_frameSobolevJets (V := FormSpace) f.isFrame
  have : CompleteSpace (TwistedJets (twistForm q) imaginaryForms f.isFrame) :=
    (isClosed_twistedJets f.isFrame imaginaryForms.closed_of_finiteDimensional).completeSpace_coe
  obtain ⟨μ, hμ, hμT⟩ := exists_forall_isSmallNegative
    (compactResolvent_connectionOperator ht' f.isFrame hB)
  obtain ⟨σ, hσ, hσt, -, -⟩ := h.exists_isExhaustion_hasTranslations he
  obtain ⟨C, hC⟩ := hσt.exists_structureFunction_le he (hσ.isCompact_le 1)
  obtain ⟨Φ, Ψ, hΦ, hΨ⟩ := h.exists_isSliceIsometry_line f.isFrame he ht ht'
  refine ⟨μ, hμ, fun S ρ P A₀ D hS hS' hreg hρ hP hA₀ hA₀0 hA₀B hD => ?_⟩
  obtain ⟨P', π, hP'⟩ := hS'.exists_gradient_eq
  have h1 := hD.surjective_and_finrank_le hΦ hΨ h f.isFrame he ht ht' hB hA₀ hA₀0 hA₀B hρ hP hσ hC
    hμ hμT ⟨SliceTerm.operator_mem_symmOps ht' hB, hS.norm_operator_sq_le ht' hB⟩ fun a ha => ?_
  · exact ⟨h1.1, (le_finrank_ker_sliceOperator ht' hB hB0 v hv hvd hv0).trans h1.2⟩
  · refine SliceTerm.injective_of_isRegular ht' hB
      (fun b hb => SliceTerm.gradientDeriv_eq hP' hB hb) hreg
        (((add_assoc _ _ _).symm.trans ha).trans (map_zero _).symm)

end FurtherProofs.PropertyP
