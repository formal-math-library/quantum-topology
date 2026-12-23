/-
Four-chains under a change of the parametrisation and of the sign of the vector field.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Four-chains under a change of data

## Main results

* `SkeinCount.IsFourChain.neg`: a four-chain for `v` is one for `-v`.
* `SkeinCount.IsFourChain.smul`: a four-chain does not depend on the length of `v`.
* `SkeinCount.IsFourChain.comp`: a four-chain does not depend on the parametrisation of `L`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {v : ∀ m : M, TangentSpace IM m}

/-- The field `J v` changes its sign with `v`. -/
theorem turnedField_neg (m : M) : turnedField J i (-v) m = -turnedField J i v m :=
  (congrArg (J (i m)) (map_neg (mfderiv IM 𝓘(ℝ, E) i m) (v m))).trans (map_neg (J (i m)) _)

/-- The field `J v` is multiplied by a function with `v`. -/
theorem turnedField_smul (c : M → ℝ) (m : M) :
    turnedField J i (fun m => c m • v m) m = c m • turnedField J i v m :=
  (congrArg (J (i m)) (map_smul (mfderiv IM 𝓘(ℝ, E) i m) _ _)).trans (map_smul (J (i m)) _ _)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ F]
  [IsManifold IM ∞ M] {o : Manifold.Orientation IM M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace HM M'] [IsManifold IM ∞ M']
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {w : Manifold.Orientation (𝓡∂ 4) W} {f : W → X} {e : M ⊕ M → W}

/-- A four-chain for the field `v` is one for `-v`, with the two copies of `L` exchanged. -/
theorem IsFourChain.neg (h : IsFourChain J i o v w f e) :
    IsFourChain J i o (-v) w f (e ∘ Sum.swap) where
  isAlmostComplexStructure := h.isAlmostComplexStructure
  exists_isLagrangianEmbedding := h.exists_isLagrangianEmbedding
  contMDiff_field := h.contMDiff_field.neg_section
  field_ne_zero m := neg_ne_zero.2 (h.field_ne_zero m)
  contMDiff := h.contMDiff
  isProperMap := h.isProperMap
  isBoundary := h.isBoundary.comp_sumSwap
  apply_edge m := (h.apply_edge _).trans (by rcases m with m | m <;> rfl)
  mem_range p hp := by
    obtain ⟨m, rfl⟩ := h.mem_range p hp
    exact ⟨m.swap, congrArg e m.swap_swap⟩
  exists_ray m := by
    obtain ⟨ν, h1, h2⟩ := h.exists_ray m.swap
    refine ⟨ν, h1, h2.trans ?_⟩
    rcases m with m | m
    · exact ((congrArg Neg.neg (turnedField_neg m)).trans (neg_neg _)).symm
    · exact (turnedField_neg m).symm

/-- A four-chain for the field `v` is one for its positive multiples. -/
theorem IsFourChain.smul (h : IsFourChain J i o v w f e) {c : M → ℝ}
    (hcs : ContMDiff IM 𝓘(ℝ, ℝ) ∞ c) (hc : ∀ m, 0 < c m) :
    IsFourChain J i o (fun m => c m • v m) w f e where
  isAlmostComplexStructure := h.isAlmostComplexStructure
  exists_isLagrangianEmbedding := h.exists_isLagrangianEmbedding
  contMDiff_field := hcs.smul_section h.contMDiff_field
  field_ne_zero m := smul_ne_zero (hc m).ne' (h.field_ne_zero m)
  contMDiff := h.contMDiff
  isProperMap := h.isProperMap
  isBoundary := h.isBoundary
  apply_edge := h.apply_edge
  mem_range := h.mem_range
  exists_ray m := by
    obtain ⟨ν, h1, h2⟩ := h.exists_ray m
    obtain ⟨h3, h4⟩ := (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 h1
    refine ⟨c (Sum.elim id id m) • ν, (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
      ⟨h3, mul_neg_of_pos_of_neg (hc _) h4⟩, (map_smul _ _ _).trans ((congrArg _ h2).trans ?_)⟩
    rcases m with m | m
    · exact (smul_neg _ _).trans (congrArg Neg.neg (turnedField_smul c m).symm)
    · exact (turnedField_smul c m).symm

/-- A four-chain does not depend on the parametrisation of `L`. -/
theorem IsFourChain.comp (h : IsFourChain J i o v w f e) {φ : M' → M} (hφ : ContMDiff IM IM ∞ φ)
    (hh : IsHomeomorph φ) {o' : Manifold.Orientation IM M'} (ho : o'.Preserves o φ)
    {v' : ∀ m : M', TangentSpace IM m}
    (hvs : ContMDiff IM IM.tangent ∞ fun m => (⟨m, v' m⟩ : TangentBundle IM M'))
    (hv : ∀ m, mfderiv IM IM φ m (v' m) = v (φ m)) :
    IsFourChain J (i ∘ φ) o' v' w f (e ∘ Sum.map φ φ) where
  isAlmostComplexStructure := h.isAlmostComplexStructure
  exists_isLagrangianEmbedding := by
    obtain ⟨σ, hσ, hi, hd, h0⟩ := h.exists_isLagrangianEmbedding
    have hc : ∀ m, mfderiv IM 𝓘(ℝ, E) (i ∘ φ) m = _ := fun m =>
      mfderiv_comp m ((hi.contMDiff _).mdifferentiableAt (by simp))
        ((hφ m).mdifferentiableAt (by simp))
    refine ⟨σ, hσ, ⟨hi.isEmbedding.comp hh.isEmbedding, hi.contMDiff.comp hφ, fun m => ?_⟩, hd,
      fun m a b => ?_⟩
    · rw [hc]
      obtain ⟨A, hA, -⟩ := ho m
      exact (hi.injective_mfderiv _).comp (funext hA ▸ A.injective)
    · rw [hc]
      exact h0 _ _ _
  contMDiff_field := hvs
  field_ne_zero m h0 := h.field_ne_zero (φ m) ((hv m).symm.trans ((congrArg _ h0).trans
    (map_zero _)))
  contMDiff := h.contMDiff
  isProperMap := h.isProperMap
  isBoundary := h.isBoundary.comp_of_preserves ((hφ.of_le (by simp)).sumMap (hφ.of_le (by simp)))
    (hh.sumMap hh).isEmbedding (hh.sumMap hh).surjective (ho.sumMap ho)
  apply_edge m := (h.apply_edge _).trans (by rcases m with m | m <;> rfl)
  mem_range p := by
    rintro ⟨m, hm⟩
    obtain ⟨m, rfl⟩ := h.mem_range p ⟨φ m, hm⟩
    obtain ⟨m, rfl⟩ := (hh.sumMap hh).surjective m
    exact ⟨m, rfl⟩
  exists_ray m := by
    obtain ⟨ν, h1, h2⟩ := h.exists_ray (m.map φ φ)
    have key : ∀ m, turnedField J (i ∘ φ) v' m = turnedField J i v (φ m) := fun m => by
      obtain ⟨σ, -, hi, -⟩ := h.exists_isLagrangianEmbedding
      have h3 := mfderiv_comp m ((hi.contMDiff (φ m)).mdifferentiableAt (by simp))
        ((hφ m).mdifferentiableAt (by simp))
      exact congrArg (J (i (φ m))) ((DFunLike.congr_fun h3 (v' m)).trans
        (congrArg (mfderiv IM 𝓘(ℝ, E) i (φ m)) (hv m)))
    refine ⟨ν, h1, h2.trans ?_⟩
    rcases m with m | m
    · exact (congrArg Neg.neg (key m)).symm
    · exact (key m).symm

end SkeinCount
