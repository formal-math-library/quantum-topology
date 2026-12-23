/-
Bends of the surface of a framed Heegaard diagram of genus zero.
-/
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CurveChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ConstantFrame
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.FlatChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StabilisedScalar

/-!
# Bends of a surface of genus zero

A framed Heegaard diagram without circles becomes one of genus one: near a point of the surface away
from the base point there is a chart in which the framing is made constant and the surface is bent.

## Main results

* `IsLooseElement.exists_one`: a diagram of genus one with the same scalar.
-/

open CategoryTheory MonoidalCategory Set Kuperberg Metric FloerAnalysis Manifold
open Canon.BirthModel (flat)
open scoped Manifold ContDiff Topology

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ}
  {χ : EuclideanSpace ℝ (Fin 3) → M} {z : End (𝟙_ C)}

omit [T2Space M] [CompactSpace M] in
/-- **Charts for a bend.** In every neighbourhood of a regular point of the surface there is a chart
which preserves the orientation at the origin and shows the surface as a plane. -/
theorem exists_bendChart (o : Manifold.Orientation (𝓡 3) M) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {w : M} (hw : h w = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h w ≠ 0) {U : Set M} (hU : U ∈ 𝓝 w) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ψ.target = univ ∧ ψ.source ⊆ U ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o ψ.symm 0 ∧
        ∀ y, SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y) := by
  obtain ⟨ψ, hψ, ht, hs, -, hsign⟩ := exists_flatChart hh hw hreg hU
  obtain ⟨s, S, hs1, hS, ho⟩ := exists_reflection_preserves o (ψ := ψ.symm) fun y =>
    isLocalDiffeomorphAt_chart_symm hψ (ht ▸ mem_univ y)
  refine ⟨_, trans_continuousLinearEquiv_mem_maximalAtlas hψ S.symm.toContinuousLinearEquiv, ?_, ?_,
    ho 0, fun y => ?_⟩
  · simp [ht]
  · simpa using hs
  · refine (hsign (S y)).trans ?_
    rw [flat, flat, (hS y).1, (hS y).2.1, (hS y).2.2]
    rcases hs1 with rfl | rfl <;> ring_nf

/-- **A diagram without circles can be bent.** Where a framing has a scalar from a diagram without
circles, a framing homotopic to it has the same scalar from a diagram of genus one. -/
theorem IsLooseElement.exists_one {α β : Fin 0 → Circle → M}
    (hz : IsLooseElement P o F h α β χ z) :
    ∃ (F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h' : M → ℝ)
      (α' β' : Fin 1 → Circle → M) (χ' : EuclideanSpace ℝ (Fin 3) → M),
      Manifold.FramingHomotopic o F F' ∧ IsLooseElement P o F' h' α' β' χ' z := by
  have hχ := hz.1.chart
  obtain ⟨-, _, _, _, _, _, _, hc, -⟩ := id hz
  have hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0 := fun p hp h0 => by
    obtain ⟨i, hi⟩ := hc.regular p hp
    exact hi (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (F p _)) h0)
  have hw : h (χ !₂[2, 0, 0]) = 0 := by
    rw [← sign_eq_zero_iff, hχ.2.2.2]
    simp
  have hU : (χ '' closedBall 0 1)ᶜ ∈ 𝓝 (χ !₂[2, 0, 0]) := by
    refine ((isCompact_closedBall 0 1).image hχ.1.continuous).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨v, hv, he⟩
    rw [hχ.2.1 he, mem_closedBall_zero_iff] at hv
    have h1 := (PiLp.norm_apply_le (!₂[2, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0).trans hv
    norm_num at h1
  obtain ⟨ψ, hψ, ht, hs, ho, hsign⟩ := exists_bendChart o hc.contMDiff hw (hreg _ hw) hU
  have hball : ∀ r, closedBall 0 r ⊆ ψ.target := fun r => ht ▸ subset_univ _
  have hh : ∀ x ∈ ψ.source, SignType.sign (h x) = SignType.sign (flat 1 (-1) (ψ x)) :=
    fun x hx => by rw [← hsign, ψ.left_inv hx]
  have hψχ := disjoint_compl_left.mono_left hs
  obtain ⟨F', hF, hz', hF'⟩ := hz.exists_eq_constant hψ (by norm_num) (hball 128) ho (fun x hx => by
    rw [hh x hx, flat, one_mul, neg_one_mul, ← sub_eq_add_neg]) (fun i => i.elim0)
    (fun i => i.elim0) hψχ
  obtain ⟨h', hb⟩ := exists_isBentSurface hc.contMDiff hreg hψ (hball 128) fun y _ => hsign y
  obtain ⟨χ', -, hz''⟩ := hz'.bend hb hF' (fun i => i.elim0) (fun i => i.elim0) hψχ
  obtain ⟨-, _, _, _, _, _, _, hc', -⟩ := hz'
  exact ⟨_, h', _, _, χ', hF.trans (framingHomotopic_lastTurnFrame hc'.isFraming
    (continuous_chartAngle (hball 128) continuous_bendAngle)), hz''⟩

end FurtherProofs.KuperbergFramed
