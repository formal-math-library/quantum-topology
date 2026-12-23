/-
The index of the adjoints of operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Index
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeOperators

/-!
# The index of adjoint operators over a line

The adjoint of a Fredholm operator has the opposite index, and a product in the other order has the
same one.  So the adjoints of the operators over a line have the opposite index, also if the time
runs in the other direction.

## Main result

* `FurtherProofs.InstantonKnot.exists_index_eq_of_carriedClass`: the adjoints of the opposite
  operators.
-/

open scoped Topology BoundedContinuousFunction
open Filter MeasureTheory Module
open ContinuousLinearMap (adjoint)
open FloerAnalysis (fibreMul)
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- **Products in the other order** have the same index. -/
private theorem index_id_add_comp {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N]
    [Module ℝ N] (f : M →ₗ[ℝ] N) (g : N →ₗ[ℝ] M) :
    (.id + g ∘ₗ f : M →ₗ[ℝ] M).index = (.id + f ∘ₗ g : N →ₗ[ℝ] N).index := by
  set K : M →ₗ[ℝ] M := .id + g ∘ₗ f
  set L : N →ₗ[ℝ] N := .id + f ∘ₗ g
  have h1 (x : M) : L (f x) = f (K x) := by simp [K, L]
  have h2 (y : N) : K (-g y) = -g (L y) := by simp [K, L, add_comm]
  have h3 (x : M) : x - K x = -g (f x) := by simp [K]
  have h4 (y : N) : y - L y = f (-g y) := by simp [L]
  have a : K.ker ≃ₗ[ℝ] L.ker := .ofLinearMap
    (f.restrict fun x (hx : K x = 0) => show L (f x) = 0 by rw [h1, hx, map_zero])
    ((-g).restrict fun y (hy : L y = 0) => show K (-g y) = 0 by rw [h2, hy, map_zero, neg_zero])
    (LinearMap.ext fun y => Subtype.ext ((h4 y).symm.trans (by rw [y.2]; simp)))
    (LinearMap.ext fun x => Subtype.ext ((h3 x).symm.trans (by rw [x.2]; simp)))
  have b : (M ⧸ K.range) ≃ₗ[ℝ] N ⧸ L.range := .ofLinearMap
    (K.range.mapQ L.range f (by rintro _ ⟨x, rfl⟩; exact ⟨f x, h1 x⟩))
    (L.range.mapQ K.range (-g) (by rintro _ ⟨y, rfl⟩; exact ⟨-g y, h2 y⟩))
    (Submodule.linearMap_qext _ (LinearMap.ext fun y => (Submodule.Quotient.eq _).2
      ⟨-y, show L (-y) = f (-g y) - y by rw [map_neg, ← h4, sub_sub_cancel_left]⟩))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x => (Submodule.Quotient.eq _).2
      ⟨-x, show K (-x) = -g (f x) - x by rw [map_neg, ← h3, sub_sub_cancel_left]⟩))
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, a.finrank_eq, b.finrank_eq]

/-- **The index of the adjoint.** -/
private theorem isFredholm_adjoint {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {K : X →L[ℝ] X} (hK : K.IsFredholm) :
    (adjoint K).IsFredholm ∧ (adjoint K).toLinearMap.index = -K.toLinearMap.index := by
  have h1 : (adjoint K).IsFredholm := by
    obtain ⟨S, h1, h2⟩ := hK.exists_isQuasiInverse
    have h3 {A B : X →L[ℝ] X} (h : (A ∘L B - .id ℝ X : X →L[ℝ] X).toLinearMap.HasFiniteRange) :
        IsCompactOperator (adjoint B ∘L adjoint A - ContinuousLinearMap.id ℝ X) := by
      have h3 := isCompactOperator_of_mem_approximable (adjoint_mem_approximable
        (finiteRank_le_approximable (mem_finiteRank_iff.2
          (Module.Finite.iff_fg.2 (LinearMap.hasFiniteRange_iff_range.1 h)))))
      rwa [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at h3
    exact FloerAnalysis.isFredholm_of_inverse_mod_compact
      (h3 (A := K) (B := S) (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 h2))
      (h3 (A := S) (B := K) (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 h1))
  have h2 {K : X →L[ℝ] X} (hK : K.IsFredholm) :
      finrank ℝ (X ⧸ K.range) = finrank ℝ (adjoint K).ker := by
    have := hK.isClosed_range.completeSpace_coe
    rw [← ContinuousLinearMap.orthogonal_range]
    exact (Submodule.quotientEquivOfIsCompl _ _ (Submodule.isCompl_orthogonal _)).finrank_eq
  have h3 := h2 h1
  rw [ContinuousLinearMap.adjoint_adjoint] at h3
  exact ⟨h1, by rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub, h3, ← h2 hK,
    neg_sub]⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R K : PathOperator H} {β₀ β₁ : H →L[ℝ] H}

/-- **The index of operators with the adjoint terms.** -/
private theorem index_greenOperator_adjoint {b : ℝ →ᵇ H →L[ℝ] H}
    (h : (greenOperator R b).IsFredholm) :
    (greenOperator (adjoint R) (adjointTerm b)).toLinearMap.index =
      -(greenOperator R b).toLinearMap.index := by
  rw [← (isFredholm_adjoint h).2]
  have h1 : adjoint (greenOperator R b) =
      .id ℝ _ + adjoint R ∘L fibreMul volume 2 (adjointTerm b) := by
    rw [greenOperator, map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id,
      adjoint_fibreMul]
  rw [h1]
  exact index_id_add_comp (adjoint R).toLinearMap (fibreMul volume 2 (adjointTerm b)).toLinearMap

/-- **The adjoints of opposite operators** have the opposite index. -/
private theorem exists_index_eq_neg (hK : K ∈ greenOperators 1 R β₀ β₁) (h : K.IsFredholm) :
    ∃ T ∈ greenOperators 1 (adjoint (oppositeOperator R)) (-adjoint β₁) (-adjoint β₀),
      T.toLinearMap.index = -K.toLinearMap.index := by
  obtain ⟨b, h₀, h₁, rfl⟩ := hK
  simp only [one_mul] at h₀ h₁
  let b' : ℝ →ᵇ H →L[ℝ] H := -b.compContinuous ⟨Neg.neg, continuous_neg⟩
  have h1 := FloerAnalysis.isFredholm_equiv_comp h backwardPath.toContinuousLinearEquiv
    backwardPath.toContinuousLinearEquiv
  have h2 : greenOperator (oppositeOperator R) b' = backwardOperator (greenOperator R b) :=
    greenOperator_oppositeOperator fun _ => rfl
  have h3 (β : H →L[ℝ] H) {l l' : Filter ℝ} (hb : Tendsto b l (𝓝 β)) (hl : Tendsto Neg.neg l' l) :
      Tendsto (fun t => adjointTerm b' (1 * t)) l' (𝓝 (-adjoint β)) := by
    simp only [one_mul, ← map_neg]
    exact (ContinuousLinearMap.adjoint.continuous.tendsto _).comp (hb.comp hl).neg
  refine ⟨greenOperator (adjoint (oppositeOperator R)) (adjointTerm b'),
    ⟨_, h3 _ h₁ tendsto_neg_atBot_atTop, h3 _ h₀ tendsto_neg_atTop_atBot, rfl⟩, ?_⟩
  rw [index_greenOperator_adjoint (h2 ▸ h1.1), h2]
  exact congrArg Neg.neg h1.2

/-- **The adjoints of opposite operators** have the opposite index.  Here the operators over the
line come from a class `𝒟` of operators between other spaces. -/
theorem exists_index_eq_of_carriedClass {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a : E ≃L[ℝ] SquarePaths H} {b : F ≃L[ℝ] SquarePaths H}
    {𝒟 : Set (E →L[ℝ] F)} {β : H →L[ℝ] H}
    (h : carriedClass a b 𝒟 = greenOperators 1 R (β₀ - β) (β₁ - β)) {K : E →L[ℝ] F} (hK : K ∈ 𝒟)
    (hK' : K.IsFredholm) {n : ℤ} (hn : K.toLinearMap.index = -n) :
    ∃ T ∈ greenHull 1 (adjoint (oppositeOperator R)) (adjoint (β - β₁)) (adjoint (β - β₀)),
      T.toLinearMap.index = n := by
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hK' a.symm b
  have h3 : b.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap ∈ carriedClass a b 𝒟 :=
    (congrArg (· ∈ 𝒟) (ContinuousLinearMap.ext fun x => by simp)).mpr hK
  obtain ⟨T, hT, h4⟩ := exists_index_eq_neg (h ▸ h3) h1
  have h5 (γ : H →L[ℝ] H) : -adjoint (γ - β) = adjoint (β - γ) := by rw [← map_neg, neg_sub]
  rw [h5, h5] at hT
  exact ⟨T, subset_hull _ hT, h4.trans (neg_eq_iff_eq_neg.2 (h2.trans hn))⟩

end FurtherProofs.InstantonKnot
