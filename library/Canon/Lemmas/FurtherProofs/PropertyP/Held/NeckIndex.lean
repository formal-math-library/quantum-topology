/-
The index of the deformation operator with a weight on the product of the line with the neck of
genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChargeLoss
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.ReversedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Held.LineIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.KernelDimension

/-!
# The index with a weight on the product with the neck of genus two

On the product of the line with the neck of genus two let a connection of charge two be constant far
out on both ends, with limits which are trivial as connections of rotations.  Then the deformation
operator with a small weight of each solution which is exponentially close to this connection has
the index two.

## Main result

* `FurtherProofs.PropertyP.IsFramedNeck.exists_forall_index_eq_two`
-/

open scoped Manifold ContDiff ENNReal Quaternion
open Set Filter Manifold MeasureTheory Module
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A trivialisation in the opposite frame. -/
theorem IsTrivialisation.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {G : Type*} [CommGroup G] [MulAction G M] {ι : Type*}
    {e : ι → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]} {A : ι → M → ℍ[ℝ]} {O : Set M}
    {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h : IsTrivialisation I e q A O T) :
    IsTrivialisation I (fun i x => -e i x) q (-A) O T where
  contMDiffOn := h.contMDiffOn
  exists_eq := h.exists_eq
  smul_eq := h.smul_eq
  frameDeriv_eq i x hx v := by
    rw [frameDeriv_neg_frame, h.frameDeriv_eq i x hx v, ← map_neg]
    simp [Ring.lie_def, neg_add_eq_sub]

/-- Connections which are constant on a slice, with the time in the other direction. -/
theorem IsConstantAt.neg {M N : Type*} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j j' : ℝ × N → M}
    {A : Fin 4 → M → ℍ[ℝ]} {γ : Fin 3 → N → ℍ[ℝ]} {t : ℝ} (h : IsConstantAt R j A γ (-t))
    (hj : ∀ t y, j' (t, y) = j (-t, y)) : IsConstantAt (fun y => -R y) j' A (-γ) t := fun y => by
  have h1 : ∀ i, productForm (fun y => -R y) j' A i (t, y) = -productForm R j A i (-t, y) :=
    fun i => by simp only [productForm, hj, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]
  exact ⟨by rw [h1, (h y).1, neg_zero], fun i => by rw [h1, (h y).2]; rfl⟩

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M]
  {o : Manifold.Orientation (𝓡 3) N} {f f₁ : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {τ σ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {γ γ' : Fin 3 → N → ℍ[ℝ]} {T T' : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **The index with a weight is two** on the product of the line with the neck of genus two, for
solutions near a connection of charge two. -/
theorem IsFramedNeck.exists_forall_index_eq_two
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (h : IsProductPart (Fin 2 → ℤˣ) f₁.toFun e univ τ R j) (ht : IsTwist e pairTwist)
    (ht₁ : IsTwist f₁.toFun pairTwist) (hσ : IsExhaustion e σ)
    (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (hσG : ∀ (g : Fin 2 → ℤˣ) (x : M), σ (g • x) = σ x) (hA₀ : IsConnection I pairTwist A₀)
    (hE : Integrable (energyDensity he A₀) (frameVolume e)) (hc : charge he A₀ = 2)
    (hγ : IsConnection (𝓡 3) pairTwist γ) (hγ' : IsConnection (𝓡 3) pairTwist γ')
    (hT : IsTrivialisation (𝓡 3) f₁.toFun pairTwist γ univ T)
    (hT' : IsTrivialisation (𝓡 3) f₁.toFun pairTwist γ' univ T')
    (hγA : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t)
    (hγA' : ∀ᶠ t in atBot, IsConstantAt R j A₀ γ' t) :
    ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ,
      ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e pairTwist) A₀,
      (∃ m > 0, ∃ K : ℝ, ∀ z, ‖toForm (A - A₀) z‖ ≤ K * Real.exp (-(m * |τ z|))) →
      ∀ (hA : IsConnection I pairTwist A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)),
        (weightedDeformation ht hA hm hσ hσG δ).toLinearMap.index = 2 := by
  have : Nonempty N := ⟨up 0⟩
  obtain ⟨j', h', hj'⟩ := h.exists_neg
  obtain ⟨o', f', hf'⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun f₁.isFrame)
  rw [← hf'] at h'
  have ht' : IsTwist f'.toFun pairTwist := hf' ▸ ht₁.neg
  have h1 := h.exists_forall_index_eq h' he ht ht₁ ht' hσ hσt hσG
  obtain ⟨μ, hμ, h2⟩ := h1
  refine ⟨μ, hμ, fun δ hδ A hAs hAm hA hm => ?_⟩
  have h3 := h2 δ hδ A A₀ hA hm γ (-γ') T T' hAs.1.integrable hγ hγ'.neg hT (hf' ▸ hT'.neg) hγA
    ((tendsto_neg_atTop_atBot.eventually hγA').mono fun _ h4 => h4.neg hj') hAm
  have h4 := (hAs.2.charge_eq hσ hA hA₀ hAs.1.integrable hE).trans hc
  have h5 : ∀ (a : ℝ) (n : ℕ), a = 2 → n = 2 → 2 * a - n = (2 : ℤ) := fun a n ha hn => by
    norm_num [ha, hn]
  exact Int.cast_injective (h3.trans (h5 _ _ h4 (hN.finrank_ker_sliceOperator ht₁)))

end FurtherProofs.PropertyP
