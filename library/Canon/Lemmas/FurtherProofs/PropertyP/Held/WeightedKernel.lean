/-
The kernel of the deformation operator with a weight on the product of the line with the neck of
genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.EmptyHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Held.NeckIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Held.WeightedFredholm

/-!
# The kernel with a weight on the product with the neck of genus two

On the product of the line with the neck of genus two let the slices carry a complex structure, and
let a connection of charge two be constant far out on both ends.  Suppose that for the
anti-self-dual connections near it the solutions of the adjoint equation vanish which grow slowly
and whose function part and component along the Kähler form are zero.  Then the deformation operator
with a small weight is onto for all these connections, and its kernel has dimension two.

## Main results

* `FurtherProofs.PropertyP.IsTrivialisation.exists_forall_injective`: small weights.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_forall_surjective_weightedDeformation`
-/

open scoped ContDiff ENNReal Manifold NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FarTopology.InstantonClosed (perturbed)
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- Small numbers are no eigenvalues of the operator of a connection which is trivial as a
connection of rotations. -/
theorem IsTrivialisation.exists_forall_injective {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N]
    [MeasurableSpace N] [BorelSpace N] [T2Space N] {G : Type*} [CommGroup G] [IsKleinFour G]
    [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]} {o : Manifold.Orientation (𝓡 3) N}
    {f : OrientedFrame o} {β : Fin 3 → N → ℍ[ℝ]} {T : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hT : IsTrivialisation (𝓡 3) f.toFun q β univ T) (ht : IsTwist f.toFun q)
    (hβ : IsConnection (𝓡 3) q β) : ∃ μ > (0 : ℝ), ∀ r ∈ Ioc 0 μ,
      Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame)
          (connectionTerm ht f.isFrame hβ + -r • ContinuousLinearMap.id ℝ _)) :=
  (exists_boundedFlow_isTrivialisation ht).imp fun _ h =>
    ⟨h.1, fun r hr => ((h.2 r hr).2 β hβ T hT).1⟩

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
  {A₀ : Fin 4 → M → ℍ[ℝ]} {γ γ' : Fin 3 → N → ℍ[ℝ]} {T T' : N → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {s : M → ℍ[ℝ]}
  {b : ℝ}

/-- **The deformation operator with a small weight is onto** at all solutions near a connection of
charge two, and its kernel has dimension two. -/
theorem IsFramedNeck.exists_forall_surjective_weightedDeformation
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (h : IsProductPart (Fin 2 → ℤˣ) f₁.toFun e univ τ R j) (ht : IsTwist e pairTwist)
    (ht₁ : IsTwist f₁.toFun pairTwist) (hσ : IsExhaustion e σ) (hσT : HasTranslations e σ)
    (hσt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) σ)
    (hσG : ∀ (g : Fin 2 → ℤˣ) (x : M), σ (g • x) = σ x) (hA₀ : IsConnection I pairTwist A₀)
    (hE : Integrable (energyDensity he A₀) (frameVolume e)) (hc : charge he A₀ = 2)
    (hγ : IsConnection (𝓡 3) pairTwist γ) (hγ' : IsConnection (𝓡 3) pairTwist γ')
    (hT : IsTrivialisation (𝓡 3) f₁.toFun pairTwist γ univ T)
    (hT' : IsTrivialisation (𝓡 3) f₁.toFun pairTwist γ' univ T')
    (hγA : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t) (hγA' : ∀ᶠ t in atBot, IsConstantAt R j A₀ γ' t)
    (hs : IsComplexField he (Fin 2 → ℤˣ) s) (h0 : ∀ x, leftCommutator he s x = 0)
    (hgap : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ A, IsConnection I pairTwist A →
      Integrable (energyDensity he A) (frameVolume e) →
        ∫ x, energyDensity he A x ∂frameVolume e ≤ b → HasGap (I := I) e pairTwist A C) (hb : 0 < b)
    (hco : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e pairTwist) A₀, ∀ m > 0,
      (∃ K : ℝ, ∀ x, ‖toForm (A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|))) →
      ∀ w : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ w →
        IsCarried (twistForm pairTwist) imaginaryForms w →
        (∀ x, deformationAdjointAt he A w x = 0) → (∀ x, w x 0 = 0) →
        (∀ x, formLeft (s x) (w x) 0 = 0) →
        ∀ C, (∀ x, ‖w x‖ ≤ C * Real.exp (b * |τ x|)) → w = 0) :
    ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ, ∀ m > δ,
      ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e pairTwist) A₀,
        (∃ K : ℝ, ∀ x, ‖toForm (A - A₀) x‖ ≤ K * Real.exp (-(m * |τ x|))) →
          ∀ (hA : IsConnection I pairTwist A)
            (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)),
            Function.Surjective (weightedDeformation ht hA hm hσ hσG δ) ∧
              finrank ℝ (weightedDeformation ht hA hm hσ hσG δ).ker = 2 := by
  have : Nonempty N := ⟨up 0⟩
  obtain ⟨j', h', hj'⟩ := h.exists_neg
  obtain ⟨o', f', hf'⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun f₁.isFrame)
  rw [← hf'] at h'
  have ht' : IsTwist f'.toFun pairTwist := hf' ▸ ht₁.neg
  have hγ₁ : ∀ᶠ t in atTop, IsConstantAt (fun y => -R y) j' A₀ (-γ') t :=
    (tendsto_neg_atTop_atBot.eventually hγA').mono fun _ h4 => h4.neg hj'
  have hT₁ : IsTrivialisation (𝓡 3) f'.toFun pairTwist (-γ') univ T' := hf' ▸ hT'.neg
  have H₁ := hT.exists_forall_injective ht₁ hγ
  have H₂ := hT₁.exists_forall_injective ht' hγ'.neg
  have H₃ := hN.exists_forall_index_eq_two h ht ht₁ hσ hσt hσG hA₀ hE hc hγ hγ' hT hT' hγA hγA'
  refine H₁.elim fun μ₁ H₁ => H₂.elim fun μ₂ H₂ => H₃.elim fun μ₃ H₃ => ?_
  refine (hgap (4 * Real.pi ^ 2 * 2)).elim fun C₀ hC₀ => hσ.exists_bound.elim fun B hB =>
    ⟨min (min μ₁ μ₂) (min μ₃ (min b (C₀ * (4 * |B|) + 1)⁻¹)), lt_min (lt_min H₁.1 H₂.1)
      (lt_min H₃.1 (lt_min hb (by positivity))), fun δ hδ m hm A hAs hK hA hA1 => ?_⟩
  have hm0 : 0 < m := hδ.1.trans hm
  have hEA : Integrable (energyDensity he A) (frameVolume e) := hAs.1.integrable
  have hC : HasGap (I := I) e pairTwist A C₀ := hC₀ A hA hEA (by
    rw [hAs.1.integral_energyDensity_eq, hAs.2.charge_eq hσ hA hA₀ hEA hE, hc])
  have hδb : δ ≤ b := hδ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hδC : C₀ * (4 * Real.nnabs B * δ) < 1 := by
    have h1 : δ ≤ (C₀ * (4 * |B|) + 1)⁻¹ := hδ.2.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 : (0 : ℝ) < C₀ * (4 * |B|) + 1 := by positivity
    rw [le_inv_comm₀ hδ.1 h2, ← one_div, le_div_iff₀ hδ.1] at h1
    rw [Real.coe_nnabs]
    linarith [hδ.1]
  have h1 : Function.Surjective (weightedDeformation ht hA hA1 hσ hσG δ) :=
    h.surjective_weightedDeformation h' ht ht₁ ht' hγ hγ'.neg hγA hγ₁ hσ hσT hσt hσG hδ.1
      (H₁.2 δ ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩)
      (H₂.2 δ ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩) hA hA1
      (fun i x => (add_zero _).symm.trans (hAs.1.selfDualCurvature_add i x)) hm0 hK hC
      (fun x i => (hB x i).trans ((le_abs_self B).trans_eq (Real.coe_nnabs B).symm)) hδC hs h0
      fun w hw hwc hD hw0 hw1 C hwC => hco A hAs m hm0 hK w hw hwc hD hw0 hw1
        (|C| * Real.exp δ) fun x => (hwC x).trans ?_
  · have h2 := H₃.2 δ ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩ A hAs
      ⟨m, hm0, hK⟩ hA hA1
    rw [LinearMap.index_of_surjective h1] at h2
    exact ⟨h1, by exact_mod_cast h2⟩
  · rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    linarith [mul_le_mul_of_nonneg_left (hσt.le_abs_add_one x) hδ.1.le,
      mul_le_mul_of_nonneg_right hδb (abs_nonneg (τ x))]

end FurtherProofs.PropertyP
