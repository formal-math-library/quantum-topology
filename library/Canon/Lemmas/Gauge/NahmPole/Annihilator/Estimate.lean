/-
The annihilator estimate of the linearisation at a Nahm pole on an adapted atlas.
-/
import Canon.Lemmas.Gauge.NahmPole.Annihilator.Adapted
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole

/-!
# The annihilators of the linearisation on an adapted atlas

With windows close enough to `y = 0` in the charts of a pole cover, the functionals that vanish
on the range of the linearisation are bounded by a compact operator, for `-1/2 < λ < 3/2`.

## Main results

* `KapustinWitten.exists_annihilator_estimate_of_model`: the estimate for a model.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Matrix Matrix.Norms.Frobenius RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe u v w

namespace KapustinWitten

/-- **The annihilator estimate for a model of the Lie algebra.**  The estimate for an inner
product space that is identified with the span of the Lie algebra and carries the adjoint action
of a triple with the Casimir bound.  The weight is free where no chart meets the boundary. -/
theorem exists_annihilator_estimate_of_model {W : Type v} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
    {F : Fields P} (Q : PoleCover g o t F) {lam : ℝ}
    (hlam : Fin Q.size → lam ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
    (hinc : LinearMap.range inc = Submodule.span ℝ (Gauge.lieAlgebra G))
    (hproj : ∀ X, proj (inc X) = X)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cad : Fin 3 → V →ₗ[ℝ] V} (hskew : ∀ a p q, ⟪cad a p, q⟫ = -⟪p, cad a q⟫)
    (htriple : IsTriple cad) (hcas : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cad p⟫)
    (hcad : ∀ a X, inc (cad a X) = t a * inc X - inc X * t a) :
    ∃ δ₀ : Fin Q.size → ℝ, (∀ j, 0 < δ₀ j) ∧ ∀ δ : Fin Q.size → ℝ,
      (∀ j, 0 < δ j) → (∀ j, δ j ≤ δ₀ j) → ∀ A : AdaptedAtlas Q δ,
      ∀ T : EdgeSobolev A.atlas lam →L[ℝ] EdgeLebesgue A.atlas (lam - 1),
      IsLinearisationOn g F T →
      ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
        (S : Submodule ℝ (StrongDual ℝ (EdgeLebesgue A.atlas (lam - 1)))),
        (∀ ℓ, ℓ ∈ S ↔ ℓ.comp T = 0) ∧ ∃ K : S →L[ℝ] Z, IsCompactOperator K ∧
          ∃ C : ℝ, ∀ ℓ, ‖ℓ‖ ≤ C * ‖K ℓ‖ := by
  have hlam' : ∀ _ : Fin Q.size, |lam - 1 / 2| < 1 := fun j =>
    abs_lt.2 ⟨by linarith [(hlam j).1], by linarith [(hlam j).2]⟩
  choose e u v he a G' c₀ C₀ hd ha hG' hc₀ hpos hnear using fun j =>
    (Q.isPoleChart j).exists_poleSystem (Q.isCompact_box j) (Q.box_subset j) (Q.init_box_subset j)
      hproj hcad hskew htriple hcas
  choose δ₁ hδ₁ η hη hb using fun j => exists_hasCompactBoundOn_pole (Q := Q) (lam := lam) (hd j)
    (ha j) (hG' j) (Q.isCompact_box j) (hc₀ j) (hpos j) (hlam' j) hinc hproj hlie
  choose δ₂ hδ₂ hn using fun j => exists_remainder_le_div Q.pos (C₀ j) (hη j)
  refine ⟨fun j => min (δ₁ j) (δ₂ j), fun j => lt_min (hδ₁ j) (hδ₂ j),
    fun δ _ hδ A T hT => ?_⟩
  set L := (ContinuousLinearMap.compL ℝ (EdgeSobolev A.atlas lam)
    (EdgeLebesgue A.atlas (lam - 1)) ℝ).flip T
  set S := LinearMap.ker L.toLinearMap
  have hS : ∀ ℓ, ℓ ∈ S ↔ ℓ.comp T = 0 := fun ℓ => LinearMap.mem_ker
  have : CompleteSpace S := L.isClosed_ker.completeSpace_coe
  refine ⟨Fin A.atlas.size → Option (Fin 3) → Lp (Blocks V) 2 (volume : Measure Coord),
    inferInstance, inferInstance, S, hS, ?_⟩
  refine EdgeLebesgue.exists_isCompactOperator_norm_le A.isOpen_smallCore A.exists_mem_smallCore
    fun c => ?_
  rcases A.pole_or_interior c with ⟨j, hch, htr, hbox, hwin⟩ | ⟨hbox, hc, -, -⟩
  · refine hb j A T hT S (fun ℓ h => (hS ℓ).1 h) c hbox.le
      (fun z hz => (show z 3 < δ j from hwin hz).trans_le ((hδ j).trans (min_le_left _ _)))
      (by rw [hch]; exact he j) fun z hz => ?_
    rw [hch, htr]
    obtain ⟨h3, hi, hb₀⟩ := hnear j z (hbox ▸ interior_subset (A.window_subset c hz.1)) hz.2
    exact ⟨h3, hi, hb₀.trans (hn j (z 3) hz.2
      ((show z 3 < δ j from hwin hz.1).trans_le ((hδ j).trans (min_le_right _ _))))⟩
  · exact AdaptedAtlas.hasCompactBoundOn_interior hT S (fun ℓ h => (hS ℓ).1 h) c hc hbox hinc
      hproj hlie

end KapustinWitten

end
